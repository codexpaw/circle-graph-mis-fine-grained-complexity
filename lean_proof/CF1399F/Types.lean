import Std

namespace CF1399F

structure Input (n m q : Nat) where
  edges : Fin m → Fin n × Fin n
  demands : Fin q → Fin n × Fin n
  ordered : ∀ e, (edges e).1.val < (edges e).2.val

inductive EdgeId (m q : Nat) where
  | original (i : Fin m)
  | enter (j : Fin q)
  | exit (j : Fin q)
  deriving DecidableEq, Repr

def EdgeId.index {m q : Nat} : EdgeId m q → Nat
  | .original i => i.val
  | .enter j => m + j.val
  | .exit j => m + q + j.val

theorem EdgeId.index_bound {m q : Nat} (e : EdgeId m q) : e.index < m + 2*q := by
  cases e <;> simp [index] <;> omega

theorem EdgeId.index_inj {m q : Nat} {e f : EdgeId m q}
    (h : e.index = f.index) : e = f := by
  cases e <;> cases f <;> simp [index] at h ⊢
  all_goals first | exact Fin.ext (by omega) | omega

variable {n m q : Nat}

def blocks (n q : Nat) := q+n+q
def terminal (n : Nat) (j : Fin q) := q+n+j.val
def source (j : Fin q) := j.val

def Input.src (I : Input n m q) : EdgeId m q → Nat
  | .original i => q + (I.edges i).1.val
  | .enter j => source j
  | .exit j => q + (I.demands j).2.val

def Input.dst (I : Input n m q) : EdgeId m q → Nat
  | .original i => q + (I.edges i).2.val
  | .enter j => q + (I.demands j).1.val
  | .exit j => terminal n j

theorem Input.edge_up (I : Input n m q) (e : EdgeId m q) :
    I.src e < I.dst e := by
  cases e with
  | original i =>
    simpa [Input.src, Input.dst] using Nat.add_lt_add_left (I.ordered i) q
  | enter j =>
    simp [Input.src, Input.dst, source]
    omega
  | exit j =>
    simp [Input.src, Input.dst, terminal]
    omega

theorem Input.dst_bound (I : Input n m q) (e : EdgeId m q) :
    I.dst e < blocks n q := by
  cases e <;> simp [Input.dst, terminal, blocks] <;> omega

theorem Input.src_bound (I : Input n m q) (e : EdgeId m q) :
    I.src e < blocks n q := Nat.lt_trans (I.edge_up e) (I.dst_bound e)

theorem source_bound (j : Fin q) : source j < blocks n q := by
  simp [source, blocks]
  omega

theorem terminal_bound (j : Fin q) : terminal n j < blocks n q := by
  simp [terminal, blocks]
  all_goals omega

theorem source_lt_terminal (j k : Fin q) : source j < terminal n k := by
  simp [source, terminal] <;> omega

inductive ArcId (m q : Nat) where
  | anchor (block : Nat)
  | dummy (block : Nat)
  | real (e : EdgeId m q)
  | selector (j : Fin q) (inner : Bool)
  | privateAnchor (j : Fin q)
  deriving DecidableEq, Repr

def Valid (n : Nat) (compact : Bool) : ArcId m q → Prop
  | .anchor v | .dummy v => v < blocks n q
  | .real _ | .selector _ _ => True
  | .privateAnchor _ => compact = false

structure Point where
  block : Nat
  band : Nat
  major : Nat
  minor : Nat
  deriving DecidableEq, Repr

def Before (a b : Point) : Prop :=
  a.block < b.block ∨ a.block = b.block ∧
  (a.band < b.band ∨ a.band = b.band ∧
    (a.major < b.major ∨ a.major = b.major ∧ a.minor < b.minor))

theorem before_trans {a b c : Point} (h : Before a b) (h' : Before b c) :
    Before a c := by
  unfold Before at *
  omega

theorem before_not_reverse {a b : Point} (h : Before a b) : ¬ Before b a := by
  unfold Before at *
  omega

def tailStartBand (n q : Nat) (compact : Bool) (v : Nat) : Nat :=
  if compact && decide (q+n ≤ v) then 5 else 8

def Input.left (I : Input n m q) (compact : Bool) : ArcId m q → Point
  | .anchor v => ⟨v, 0, 0, 0⟩
  | .dummy v => ⟨v, tailStartBand n q compact v, 0, 0⟩
  | .real e => ⟨I.src e, 7, I.dst e, e.index⟩
  | .selector j inside => ⟨source j, 3, 0, if inside then 1 else 0⟩
  | .privateAnchor j => ⟨source j, 2, 0, 0⟩

def Input.right (I : Input n m q) : ArcId m q → Point
  | .anchor v => ⟨v, 9, 0, 0⟩
  | .dummy v => ⟨blocks n q, 0, 0, v⟩
  | .real e => ⟨I.dst e, 1, 0, e.index⟩
  | .selector j inside => ⟨terminal n j, 6, 0, if inside then 0 else 1⟩
  | .privateAnchor j => ⟨source j, 4, 0, 0⟩

def Input.cross (I : Input n m q) (c : Bool) (a b : ArcId m q) : Prop :=
  (Before (I.left c a) (I.left c b) ∧ Before (I.left c b) (I.right a) ∧
    Before (I.right a) (I.right b)) ∨
  (Before (I.left c b) (I.left c a) ∧ Before (I.left c a) (I.right b) ∧
    Before (I.right b) (I.right a))

theorem Input.cross_symm {I : Input n m q} {c : Bool} {a b : ArcId m q} :
    I.cross c a b → I.cross c b a := Or.symm

def Independent (I : Input n m q) (c : Bool) (xs : List (ArcId m q)) : Prop :=
  xs.Nodup ∧ (∀ a ∈ xs, Valid n c a) ∧
    (∀ a ∈ xs, ∀ b ∈ xs, ¬ I.cross c a b)

def baseline (n q : Nat) (c : Bool) :=
  if c then blocks n q else blocks n q + q

def ArcId.slot : (n : Nat) → Bool → ArcId m q → (Input n m q) → Nat
  | _, _, .anchor v, _ | _, _, .dummy v, _ => v
  | _, _, .real e, I => I.src e
  | n, c, .selector j _, _ => if c then terminal n j else blocks n q + j.val
  | n, _, .privateAnchor j, _ => blocks n q + j.val

theorem slot_bound (I : Input n m q) (c : Bool) {a : ArcId m q}
    (h : Valid n c a) : a.slot n c I < baseline n q c := by
  cases a with
  | anchor v | dummy v =>
    cases c <;> simp [ArcId.slot, Valid, baseline] at h ⊢ <;> omega
  | real e =>
    have h' := I.src_bound e
    cases c <;> simp [ArcId.slot, baseline] <;> omega
  | selector j k =>
    have hb := terminal_bound (n := n) j
    cases c <;> simp [ArcId.slot, baseline] <;> omega
  | privateAnchor j =>
    have hj := j.isLt
    cases c <;> simp [ArcId.slot, Valid, baseline] at h ⊢ <;> omega

end CF1399F
