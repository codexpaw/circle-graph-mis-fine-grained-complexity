"""Linear reduction to unweighted chord MIS; the accompanying DP is only an oracle."""
from array import array
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from random import Random


@dataclass(slots=True)
class Chord:
    kind: str
    src: int
    dst: int
    left: int = -1
    right: int = -1


@dataclass(slots=True)
class Instance:
    chords: list[Chord]
    main_anchors: list[int]
    private_anchors: list[int]
    selectors: list[tuple[int, int]]

    @property
    def baseline(self):
        return len(self.main_anchors) + len(self.private_anchors)


def reduce_ordered_dag(n, edges, demands, *, compact=False):
    """Vertices are 0..n-1 in topological order. Every input edge has u < v."""
    if n < 0 or any(not 0 <= u < v < n for u, v in edges):
        raise ValueError("edges must follow the supplied topological order")
    if any(not (0 <= u < n and 0 <= v < n) for u, v in demands):
        raise ValueError("demand endpoint out of range")
    q = len(demands)
    total = n + 2*q
    chords = []

    def add(kind, src, dst):
        idx = len(chords)
        chords.append(Chord(kind, src, dst))
        return idx

    incoming = [[] for _ in range(total)]
    for u, v in edges:
        incoming[q+v].append(add("edge", q+u, q+v))
    for j, (u, v) in enumerate(demands):
        incoming[q+u].append(add("edge", j, q+u))
        d = n+q+j
        incoming[d].append(add("edge", q+v, d))

    # Bucketing by destination and then that block's arrival order sorts each
    # real outgoing list by its final right endpoint, without comparison sort.
    outgoing = [[] for _ in range(total)]
    for block in incoming:
        for idx in block:
            outgoing[chords[idx].src].append(idx)
    dummy = [add("dummy", u, total) for u in range(total)]
    anchors = [add("main", u, u) for u in range(total)]
    private = [] if compact else [add("private", j, j) for j in range(q)]
    gates = [(add("selector", j, n+q+j), add("selector", j, n+q+j))
             for j in range(q)]

    pos = 0

    def place(idx, closing=False):
        nonlocal pos
        if closing:
            chords[idx].right = pos
        else:
            chords[idx].left = pos
        pos += 1

    for v in range(total):
        place(anchors[v])
        for idx in incoming[v]:
            place(idx, True)
        if v < q:
            outer, inner = gates[v]
            if not compact:
                place(private[v])
            place(outer)
            place(inner)
            if not compact:
                place(private[v], True)
        is_terminal = v >= n+q
        if is_terminal and compact:
            place(dummy[v])
        if is_terminal:
            outer, inner = gates[v-n-q]
            place(inner, True)
            place(outer, True)
        for idx in outgoing[v]:
            place(idx)
        if not (is_terminal and compact):
            place(dummy[v])
        place(anchors[v], True)
    for idx in dummy:
        place(idx, True)
    assert pos == 2*len(chords) == 2*(2*n + len(edges) + (8 if compact else 9)*q)
    return Instance(chords, anchors, private, gates)


def split_dag_ports(n, edges, demands):
    """Split each original vertex into an ordered path of entry/exit ports.

    Each edge retains one entry and one exit. Each demand uses a reserved entry
    and exit port for the auxiliary edges added later by reduce_ordered_dag.
    """
    m, q = len(edges), len(demands)
    incoming = [[] for _ in range(n)]
    outgoing = [[] for _ in range(n)]
    head, tail = [-1]*(m+q), [-1]*(m+q)
    for i, (u, v) in enumerate(edges):
        outgoing[u].append(i)
        incoming[v].append(i)
    for j, (u, v) in enumerate(demands):
        incoming[u].append(m+j)
        outgoing[v].append(m+j)
    new_n, new_edges = 0, []
    for v in range(n):
        prv = None
        for port, ids in ((head,incoming[v]), ([],[0]), (tail,outgoing[v])):
            for i in ids:
                if port:
                    port[i] = new_n
                if prv is not None:
                    new_edges.append((prv,new_n))
                prv = new_n
                new_n += 1
    new_edges.extend((tail[i],head[i]) for i in range(m))
    new_pairs = [(head[m+j],tail[m+j]) for j in range(q)]
    return new_n, new_edges, new_pairs


def recover_reachable_demand(inst, chosen):
    """Linear witness decode, assuming a feasible set of size baseline+1."""
    if len(chosen) != inst.baseline+1:
        raise ValueError("the supplied set must have value baseline+1")
    source = set(chosen)
    matches = [j for j, (outer, inner) in enumerate(inst.selectors)
               if outer in source and inner in source]
    if len(matches) != 1:
        raise ValueError("exactly one selector group is required")
    j = matches[0]
    real_next = {inst.chords[i].src: inst.chords[i].dst for i in chosen
                 if inst.chords[i].kind == "edge"}
    target = inst.chords[inst.selectors[j][0]].dst
    u, path = j, [j]
    while u != target:
        v = real_next.get(u, -1)
        if not u < v <= target:
            raise ValueError("selected chords do not encode the needed path")
        path.append(v)
        u = v
    q = len(inst.selectors)
    return j, [v-q for v in path[1:-1]]


def crossing(a, b):
    return a.left < b.left < a.right < b.right or b.left < a.left < b.right < a.right


def interval_oracle(inst):
    """Reference interval DP (quadratic), intentionally not a fast MIS solver."""
    cs, limit = inst.chords, 2*len(inst.chords)
    opening = {a.left: i for i, a in enumerate(cs)}
    f = [array("I", [0])*(limit+1) for _ in range(limit+1)]
    for l in range(limit-1, -1, -1):
        idx = opening.get(l)
        b = cs[idx].right if idx is not None else limit
        cur, omit = f[l], f[l+1]
        for r in range(l+1, min(limit, b)+1):
            cur[r] = omit[r]
        if b < limit:
            take = 1+omit[b]
            suffix = f[b+1]
            for r in range(b+1, limit+1):
                cur[r] = max(omit[r], take+suffix[r])
    chosen, stack = [], [(0,limit)]
    while stack:
        l, r = stack.pop()
        while l < r and f[l][r] == f[l+1][r]:
            l += 1
        if l == r:
            continue
        idx = opening[l]
        b = cs[idx].right
        chosen.append(idx)
        stack.extend(((l+1,b),(b+1,r)))
    return f, chosen


def direct_conflict_oracle(inst):
    """Independent second check: explicit crossing graph, exact root branching."""
    cs = inst.chords
    nbr = [sum(1 << j for j, b in enumerate(cs) if crossing(a,b)) for a in cs]

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0
        remain, best, deg = mask, 0, -1
        while remain:
            b = remain & -remain
            i = b.bit_length()-1
            d = (nbr[i] & mask).bit_count()
            if d > deg:
                best, deg = i, d
            remain ^= b
        without = mask ^ (1 << best)
        if not deg:
            return 1+solve(without)
        return max(solve(without), 1+solve(without & ~nbr[best]))

    return solve((1 << len(cs))-1)


def layered_cycle_to_dag(colors, edges, k):
    """One color-coding round for a directed simple cycle of exactly length k."""
    if k < 2 or any(not 0 <= c < k for c in colors):
        raise ValueError("expected colors 0..k-1")
    blocks = [[] for _ in range(k)]
    for v, c in enumerate(colors):
        blocks[c].append(v)
    rank = [0]*len(colors)
    for i, v in enumerate(v for block in blocks for v in block):
        rank[v] = i
    dag, demands = [], []
    for u, v in edges:
        if colors[v] != (colors[u]+1) % k:
            continue
        if colors[u] == k-1:
            demands.append((rank[v], rank[u]))
        else:
            dag.append((rank[u], rank[v]))
    return dag, demands


def selftest(*, compact=False):
    counts = [0]*6
    split_count = 0

    def run(n, edges, pairs, second=False):
        cs = reduce_ordered_dag(n, edges, pairs, compact=compact)
        f, ids = interval_oracle(cs)
        reach = [1 << i for i in range(n)]
        out = [[] for _ in range(n)]
        for u, v in edges:
            out[u].append(v)
        for u in range(n-1,-1,-1):
            for v in out[u]:
                reach[u] |= reach[v]
        answers = [bool(reach[u] & (1 << v)) for u, v in pairs]
        expected = cs.baseline + int(any(answers))
        assert f[0][-1] == len(ids) == expected
        assert all(not crossing(cs.chords[x],cs.chords[y]) for i,x in enumerate(ids) for y in ids[:i])
        if any(answers):
            j, path = recover_reachable_demand(cs, ids)
            assert answers[j]
            assert (path[0],path[-1]) == pairs[j]
            assert all(v in out[u] for u,v in zip(path,path[1:]))
        for j, (_,inner) in enumerate(cs.selectors):
            a = cs.chords[inner]
            b = sum(a.left < cs.chords[x].left < cs.chords[x].right < a.right
                    for x in cs.main_anchors+cs.private_anchors)
            assert f[a.left+1][a.right] == b + int(answers[j])
        if second:
            assert direct_conflict_oracle(cs) == expected
        counts[0] += 1
        counts[1] += sum(answers) > 0
        counts[2] += len(pairs)
        counts[3] += second

    for n in range(1,5):
        possible = [(u,v) for u in range(n) for v in range(u+1,n)]
        pairs = list(product(range(n),repeat=2))
        for mask in range(1 << len(possible)):
            edges = [e for i,e in enumerate(possible) if mask & (1 << i)]
            run(n,edges,[],True)
            for x in pairs:
                run(n,edges,[x],True)
                for y in pairs:
                    run(n,edges,[x,y],n == 1)

    rng = Random(20261223)
    for i in range(480):
        n = rng.randrange(5,26)
        edges = [(u,v) for u in range(n) for v in range(u+1,n)
                 if rng.randrange(20) < i%8]
        pairs = [(rng.randrange(n),rng.randrange(n)) for _ in range(rng.randrange(1,11))]
        run(n,edges,pairs)
        if compact and i < 120:
            nn, ee, qq = split_dag_ports(n,edges,pairs)
            inst = reduce_ordered_dag(nn,ee,qq,compact=True)
            got, _ = interval_oracle(inst)
            neighbors = [[] for _ in range(n)]
            for x,y in edges:
                neighbors[x].append(y)
            def reachable(x,y):
                seen, stack = {x}, [x]
                while stack:
                    v = stack.pop()
                    if v == y:
                        return True
                    for u in neighbors[v]:
                        if u not in seen:
                            seen.add(u)
                            stack.append(u)
                return False
            assert got[0][-1] == inst.baseline + int(any(reachable(x,y) for x,y in pairs))
            anchors = [inst.chords[i] for i in inst.main_anchors]
            assert all(not crossing(a,b) for i,a in enumerate(anchors) for b in anchors[:i])
            non_anchors = [c for c in inst.chords if c.kind!="main"]
            assert max((sum(crossing(a,b) for b in non_anchors) for a in anchors),default=0) <= 5
            assert max((sum(crossing(a,b) for a in anchors) for b in non_anchors),default=0) <= 2
            split_count += 1

    for k in range(2,9):
        for z in range(30):
            w = rng.randrange(2,6)
            colors = [v//w for v in range(k*w)]
            edges = [(c*w+i,((c+1)%k)*w+j) for c in range(k) for i,j in product(range(w),repeat=2)
                     if rng.randrange(10)<2+z%4]
            # Independent cycle oracle on the original labeled graph, before relabeling.
            adj = [[] for _ in colors]
            for u,v in edges:
                adj[u].append(v)
            def returns(s):
                frontier = {s}
                for _ in range(k):
                    frontier = {y for x in frontier for y in adj[x]}
                return s in frontier
            yes = any(returns(s) for s in range(w))
            dag, demands = layered_cycle_to_dag(colors,edges,k)
            cs = reduce_ordered_dag(len(colors),dag,demands,compact=compact)
            f, ids = interval_oracle(cs)
            assert f[0][-1] == len(ids) == cs.baseline + int(yes)
            counts[4] += 1
            counts[5] += yes
    print("verified DAGs, positive, actual inner windows, graph oracle, layered cycles, positives:")
    print(*counts)
    if compact:
        print("verified bounded anchor intersection after port splitting:",split_count)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--compact", action="store_true")
    selftest(compact=parser.parse_args().compact)

