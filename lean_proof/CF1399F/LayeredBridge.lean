import CF1399F.Layered
import CF1399F.Trace

/-! Connecting the standalone graph arguments to the concrete chord reduction's input. -/
namespace CF1399F.Layered

theorem reach_map {V W : Type} {e : V → V → Prop} {e' : W → W → Prop}
    (f : V → W) (h : ∀ a b, e a b → e' (f a) (f b)) {a b : V}
    (p : Reach e a b) : Reach e' (f a) (f b) := by
  induction p with
  | refl => exact .refl _
  | head he _ ih => exact .head (h _ _ he) ih

theorem reach_iff_trace {V E : Type} (s t : E → V) (a b : V) :
    Reach (fun x y => ∃ i, x = s i ∧ y = t i) a b ↔ ∃ es, Trace s t a b es := by
  constructor
  · intro h
    induction h with
    | refl a => exact ⟨[],rfl⟩
    | head h _ ih =>
      obtain ⟨i,hi,hj⟩ := h
      obtain ⟨es,he⟩ := ih
      rw [hj] at he
      exact ⟨i::es,hi.symm,he⟩
  · rintro ⟨es,h⟩
    induction es generalizing a with
    | nil =>
      change a=b at h
      subst a
      exact .refl _
    | cons e es ih =>
      exact .head ⟨e,h.1.symm,rfl⟩ (ih _ h.2)

theorem layered_with_input (I : Input n m q)
    (color : Fin n → Fin k) (edge : Fin n → Fin n → Prop) (hk : 0<k)
    (hedge : ∀ a b, forward color edge a b ↔ Ports.origEdge I.edges a b)
    (hdem : ∀ a b, demand color edge a b ↔ ∃ j : Fin q, a=(I.demands j).1 ∧ b=(I.demands j).2) :
    AlignedSimpleCycle color edge hk ↔
      ∃ j : Fin q, ∃ es, OrigTrace I (I.demands j).1 (I.demands j).2 es := by
  rw [cycle_iff_demanded_reach]
  constructor
  · rintro ⟨a,b,h₁,h₂⟩
    obtain ⟨j,rfl,rfl⟩ := (hdem _ _).mp h₁
    exact ⟨j,(reach_iff_trace _ _ _ _).mp (reach_map id (fun a b => (hedge a b).mp) h₂)⟩
  · rintro ⟨j,es,h⟩
    exact ⟨_,_,(hdem _ _).mpr ⟨j,rfl,rfl⟩,
      reach_map id (fun a b => (hedge a b).mpr) ((reach_iff_trace _ _ _ _).mpr ⟨es,h⟩)⟩

namespace Ports
variable {n m q : Nat} (I : Input n m q)
local notation "N" => n+2*(m+q)

/-- The output has exactly N vertices and at most N+m arcs.
The lists enumerate the order and the possible consecutive internal edges. -/
def splitInput : Input N (splitPairs I.edges I.demands).length q where
  edges i := (splitPairs I.edges I.demands)[i.val]
  demands j :=
    (rank I.edges I.demands (.arrival (wantId j)),
     rank I.edges I.demands (.departure (wantId j)))
  ordered := by
    intro i
    let e := (splitPairs I.edges I.demands)[i.val]
    let a := atRank I.edges I.demands e.1
    let b := atRank I.edges I.demands e.2
    have he : e ∈ splitPairs I.edges I.demands := List.getElem_mem i.isLt
    have hs : splitEdge I.edges I.demands a b :=
      (splitPairs_mem_iff I.edges I.demands).mp (by simpa [a,b] using he)
    have hr := split_dense_rank_is_topological I.edges I.demands I.ordered hs
    simpa [a,b] using hr

theorem splitInput_edges_iff (a b : Port n (m+q)) :
    origEdge (splitInput I).edges
      (rank I.edges I.demands a) (rank I.edges I.demands b) ↔
      splitEdge I.edges I.demands a b := by
  rw [← splitPairs_mem_iff I.edges I.demands]
  constructor
  · rintro ⟨i,ha,hb⟩
    have hi : (splitPairs I.edges I.demands)[i.val] ∈ splitPairs I.edges I.demands :=
      List.getElem_mem i.isLt
    have h : (rank I.edges I.demands a,rank I.edges I.demands b) =
        (splitPairs I.edges I.demands)[i.val] := Prod.ext ha hb
    rw [h]
    exact hi
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨i,hi⟩,congrArg Prod.fst he.symm,congrArg Prod.snd he.symm⟩

theorem splitInput_demand_iff (j : Fin q) :
    (∃ es, OrigTrace (splitInput I) ((splitInput I).demands j).1 ((splitInput I).demands j).2 es) ↔
      ∃ es, OrigTrace I (I.demands j).1 (I.demands j).2 es := by
  change (∃ es, Trace _ _ (rank I.edges I.demands (.arrival (wantId j)))
    (rank I.edges I.demands (.departure (wantId j))) es) ↔ ∃ es, Trace _ _ _ _ es
  rw [← reach_iff_trace, ← reach_iff_trace]
  let a := Port.arrival (n:=n) (wantId (m:=m) j)
  let b := Port.departure (n:=n) (wantId (m:=m) j)
  apply Iff.trans _ (demand_port_reach_iff I.edges I.demands j)
  constructor
  · intro h
    have hp := reach_map (atRank I.edges I.demands) (e' := splitEdge I.edges I.demands)
      (fun x y hxy => (splitInput_edges_iff I _ _).mp (by
        change origEdge (splitInput I).edges x y at hxy
        simpa only [rank_atRank] using hxy)) h
    simpa using hp
  · intro h
    exact reach_map (rank I.edges I.demands) (fun x y => (splitInput_edges_iff I x y).mpr) h

#print axioms layered_with_input
#print axioms splitInput_demand_iff

end Ports
end CF1399F.Layered


namespace CF1399F.Layered
variable {n m k : Nat}
variable (color : Fin n → Fin k) (edges : Fin m → Fin n × Fin n)

/-- Group the original vertices by color, retaining every original vertex once. -/
def coloredVertices : List (Fin n) :=
  (List.finRange n).mergeSort (fun a b => decide ((color a).val ≤ (color b).val))

@[simp] theorem colorList_length : (coloredVertices color).length = n := by simp [coloredVertices]
theorem colorList_nodup : (coloredVertices color).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange _)
theorem colorList_mem (x : Fin n) : x ∈ coloredVertices color := by simp [coloredVertices]

def colorRank (x : Fin n) : Fin n :=
  ⟨(coloredVertices color).idxOf x, by
    simpa only [colorList_length] using List.idxOf_lt_length_of_mem (colorList_mem color x)⟩

def colorUnrank (i : Fin n) : Fin n :=
  (coloredVertices color)[i.val]'(by simp)

@[simp] theorem colorUnrank_rank (x : Fin n) : colorUnrank color (colorRank color x) = x :=
  List.getElem_idxOf _

@[simp] theorem colorRank_unrank (i : Fin n) : colorRank color (colorUnrank color i) = i :=
  Fin.ext ((colorList_nodup color).idxOf_getElem i.val (by simp))

theorem colorRank_lt {a b : Fin n} (h : (color a).val < (color b).val) :
    (colorRank color a).val < (colorRank color b).val := by
  rcases Nat.lt_trichotomy (colorRank color a).val (colorRank color b).val with hlt | he | hgt
  · exact hlt
  · have he := congrArg (colorUnrank color) (Fin.ext he)
    simp only [colorUnrank_rank] at he
    subst b
    omega
  · have hs : (coloredVertices color).Pairwise (fun a b => decide ((color a).val ≤ (color b).val)) :=
      List.pairwise_mergeSort (fun a b c => by simp only [decide_eq_true_eq]; omega)
        (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) _
    let i := colorRank color b
    let j := colorRank color a
    have hc := List.pairwise_iff_getElem.mp hs i.val j.val (by simp) (by simp) hgt
    change decide ((color (colorUnrank color i)).val ≤ (color (colorUnrank color j)).val) = true at hc
    simp only [i,j,colorUnrank_rank,decide_eq_true_eq] at hc
    omega

/-- Keep original edges from layer i to i+1, using the grouped rank. -/
def roundArcs : List (Fin n × Fin n) :=
  (List.finRange m).filterMap fun i =>
    let e := edges i
    if (color e.2).val = (color e.1).val+1 then
      some (colorRank color e.1,colorRank color e.2) else none

/-- Turn a wrap edge into its reversed demand; all other edges are discarded. -/
def roundDemands : List (Fin n × Fin n) :=
  (List.finRange m).filterMap fun i =>
    let e := edges i
    if (color e.2).val = 0 ∧ (color e.1).val+1 = k then
      some (colorRank color e.2,colorRank color e.1) else none

def roundInput : Input n (roundArcs color edges).length (roundDemands color edges).length where
  edges i := (roundArcs color edges)[i.val]
  demands j := (roundDemands color edges)[j.val]
  ordered := by
    intro i
    have hm : (roundArcs color edges)[i.val] ∈ roundArcs color edges := List.getElem_mem i.isLt
    simp only [roundArcs,List.mem_filterMap,List.mem_finRange,true_and] at hm
    obtain ⟨j,h⟩ := hm
    split at h
    next he =>
      injection h with h
      change (colorRank color (edges j).1,colorRank color (edges j).2) =
        (roundArcs color edges)[i.val] at h
      rw [← h]
      exact colorRank_lt color (by omega)
    next => contradiction

theorem roundInput_sizes :
    (roundArcs color edges).length ≤ m ∧ (roundDemands color edges).length ≤ m := by
  unfold roundArcs roundDemands
  exact ⟨Nat.le_trans (List.length_filterMap_le _ _) (by simp),
    Nat.le_trans (List.length_filterMap_le _ _) (by simp)⟩

theorem round_origEdge_iff (a b : Fin n) :
    Ports.origEdge (roundInput color edges).edges (colorRank color a) (colorRank color b) ↔
      forward color (Ports.origEdge edges) a b := by
  constructor
  · rintro ⟨i,hi,hj⟩
    have hm : (roundArcs color edges)[i.val] ∈ roundArcs color edges := List.getElem_mem i.isLt
    have he : (colorRank color a, colorRank color b) = (roundArcs color edges)[i.val] := Prod.ext hi hj
    rw [← he] at hm
    simp only [roundArcs,List.mem_filterMap,List.mem_finRange,true_and] at hm
    obtain ⟨j,hm⟩ := hm
    split at hm
    next hj =>
      injection hm with e
      have ea := congrArg (fun x : Fin n × Fin n => colorUnrank color x.1) e
      have eb := congrArg (fun x : Fin n × Fin n => colorUnrank color x.2) e
      simp only [colorUnrank_rank] at ea eb
      exact ⟨⟨j,ea.symm,eb.symm⟩, by rwa [← ea,← eb]⟩
    next => contradiction
  · rintro ⟨⟨i,rfl,rfl⟩,hc⟩
    have h : (colorRank color (edges i).1,colorRank color (edges i).2) ∈ roundArcs color edges := by
      simp only [roundArcs,List.mem_filterMap,List.mem_finRange,true_and]
      exact ⟨i,by simp [hc]⟩
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨j,hj⟩,congrArg Prod.fst he.symm,congrArg Prod.snd he.symm⟩

theorem round_demand_iff (a b : Fin n) :
    (∃ j : Fin (roundDemands color edges).length,
       colorRank color a = ((roundInput color edges).demands j).1 ∧
       colorRank color b = ((roundInput color edges).demands j).2) ↔
      demand color (Ports.origEdge edges) a b := by
  constructor
  · rintro ⟨i,hi,hj⟩
    have hm : (roundDemands color edges)[i.val] ∈ roundDemands color edges := List.getElem_mem i.isLt
    have he : (colorRank color a, colorRank color b) = (roundDemands color edges)[i.val] := Prod.ext hi hj
    rw [← he] at hm
    simp only [roundDemands,List.mem_filterMap,List.mem_finRange,true_and] at hm
    obtain ⟨j,hm⟩ := hm
    split at hm
    next hj =>
      injection hm with e
      have ea := congrArg (fun x : Fin n × Fin n => colorUnrank color x.1) e
      have eb := congrArg (fun x : Fin n × Fin n => colorUnrank color x.2) e
      simp only [colorUnrank_rank] at ea eb
      obtain ⟨hc₁,hc₂⟩ := hj
      exact ⟨⟨j,eb.symm,ea.symm⟩, by rwa [← ea], by rwa [← eb]⟩
    next => contradiction
  · rintro ⟨⟨i,rfl,rfl⟩,ha,hb⟩
    have h : (colorRank color (edges i).2,colorRank color (edges i).1) ∈ roundDemands color edges := by
      simp only [roundDemands,List.mem_filterMap,List.mem_finRange,true_and]
      exact ⟨i,by simp [ha,hb]⟩
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨j,hj⟩,congrArg Prod.fst he.symm,congrArg Prod.snd he.symm⟩

/-- No input-enumeration assumptions: actual colored graph edges are filtered and listed. -/
theorem round_iff_trace (hk : 0 < k) :
    AlignedSimpleCycle color (Ports.origEdge edges) hk ↔
      ∃ j : Fin (roundDemands color edges).length, ∃ es,
        OrigTrace (roundInput color edges)
          ((roundInput color edges).demands j).1 ((roundInput color edges).demands j).2 es := by
  rw [cycle_iff_demanded_reach]
  constructor
  · rintro ⟨a,b,h,p⟩
    obtain ⟨j,hj,hk'⟩ := (round_demand_iff color edges _ _).mpr h
    have reach' := reach_map (colorRank color)
      (fun x y => (round_origEdge_iff color edges x y).mpr) p
    rw [hj,hk'] at reach'
    exact ⟨j,(reach_iff_trace _ _ _ _).mp reach'⟩
  · rintro ⟨j,es,h⟩
    let a := ((roundInput color edges).demands j).1
    let b := ((roundInput color edges).demands j).2
    refine ⟨colorUnrank color a,colorUnrank color b,?_ ,?_⟩
    · apply (round_demand_iff color edges _ _).mp
      exact ⟨j, colorRank_unrank color a, colorRank_unrank color b⟩
    · have p := (reach_iff_trace _ _ a b).mpr ⟨es,h⟩
      exact reach_map (colorUnrank color) (fun x y hxy =>
        (round_origEdge_iff color edges _ _).mp (by
          change Ports.origEdge (roundInput color edges).edges x y at hxy
          simpa only [colorRank_unrank] using hxy)) p

#print axioms round_iff_trace

end CF1399F.Layered
