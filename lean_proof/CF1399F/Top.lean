import CF1399F.Result
import CF1399F.PortAnchors

namespace CF1399F

variable {n m k : Nat}
variable (color : Fin n → Fin k) (edges : Fin m → Fin n × Fin n)
local notation "I" => Layered.roundInput color edges
local notation "r" => List.length (Layered.roundArcs color edges)
local notation "q" => List.length (Layered.roundDemands color edges)
local notation "J" => Layered.Ports.splitInput I
local notation "N" => (n+2*(r+q))

/-- Exact simple directed cycles before choosing a coloring. -/
def SimpleCycle (edge : Fin n → Fin n → Prop) (hk : 0 < k) : Prop :=
  ∃ f : Fin k → Fin n,
    (∀ i j, f i = f j → i = j) ∧
    (∀ i : Nat, ∀ hi : i+1 < k, edge (f ⟨i, by omega⟩) (f ⟨i+1, hi⟩)) ∧
    edge (f ⟨k-1, by omega⟩) (f ⟨0, hk⟩)

theorem simple_cycle_iff_exists_coloring (edge : Fin n → Fin n → Prop) (hk : 0 < k) :
    SimpleCycle edge hk ↔ ∃ color : Fin n → Fin k, Layered.AlignedSimpleCycle color edge hk := by
  classical
  constructor
  · rintro ⟨f,hf,he,hwrap⟩
    let c : Fin n → Fin k := fun v =>
      if h : ∃ i, f i = v then Classical.choose h else ⟨0,hk⟩
    refine ⟨c,f,?_,hf,he,hwrap⟩
    intro i
    have hi : ∃ j, f j = f i := ⟨i,rfl⟩
    simp only [c,dite_eq_left hi]
    exact hf _ _ (Classical.choose_spec hi)
  · rintro ⟨_,f,_,hf,he,hwrap⟩
    exact ⟨f,hf,he,hwrap⟩

/-- One colored round directly creates the integer-endpoint chord instance. -/
theorem round_exact_threshold (c : Bool) (hk : 0 < k) :
    Layered.AlignedSimpleCycle color (Layered.Ports.origEdge edges) hk ↔
      HasSet I c (baseline n q c+1) :=
  (Layered.round_iff_trace color edges hk).trans (exact_threshold I c).symm

/-- One colored round produces the compact, port-split chord instance. -/
theorem round_split_exact_threshold (hk : 0 < k) :
    Layered.AlignedSimpleCycle color (Layered.Ports.origEdge edges) hk ↔
      HasSet J true (N+2*q+1) :=
  (Layered.round_iff_trace color edges hk).trans (split_threshold I).symm

theorem simple_cycle_iff_split_threshold (hk : 0 < k) :
    SimpleCycle (Layered.Ports.origEdge edges) hk ↔
      ∃ color : Fin n → Fin k,
        HasSet (Layered.Ports.splitInput (Layered.roundInput color edges)) true
          (n+2*((Layered.roundArcs color edges).length+(Layered.roundDemands color edges).length)
            +2*(Layered.roundDemands color edges).length+1) := by
  exact (simple_cycle_iff_exists_coloring _ hk).trans
    (exists_congr fun col => round_split_exact_threshold col edges hk)

theorem round_size_bound (c : Bool) :
    (allArcIds n r q c).length ≤ 2*n+10*m := by
  rw [allArcIds_length]
  have ⟨hr,hq⟩ := Layered.roundInput_sizes color edges
  cases c <;> simp <;> omega

theorem round_split_size_bound :
    (allArcIds N (Layered.Ports.portEdgeCount I) q true).length ≤ 3*n+21*m := by
  rw [allArcIds_length]
  simp only [ite_true]
  have hs := Layered.Ports.splitPairs_size (I).edges (I).demands
  have ⟨hr,hq⟩ := Layered.roundInput_sizes color edges
  change Layered.Ports.portEdgeCount I ≤ N+r at hs
  omega

/-- Among normalized integer endpoints, a nonanchor crosses at most two anchors. -/
theorem round_split_nonanchor_degree
    (a : ArcId (Layered.Ports.portEdgeCount I) q) (ha : Valid N true a)
    (xs : List Nat) (hn : xs.Nodup) (hv : ∀ x ∈ xs, x < blocks N q)
    (hc : ∀ x ∈ xs, NumericCross J true a (.anchor x)) : xs.length ≤ 2 := by
  apply (J).compact_nonanchor_degree a ha xs hn hv
  intro x hx
  exact ((J).cross_on_nat true a (.anchor x) ha (by simpa [Valid] using hv x hx)).mpr (hc x hx)

/-- Among normalized integer endpoints, each anchor crosses at most five nonanchors. -/
theorem round_split_anchor_degree
    (x : Nat) (hx : x < blocks N q)
    (xs : List (ArcId (Layered.Ports.portEdgeCount I) q)) (hn : xs.Nodup)
    (hvalid : ∀ a ∈ xs, Valid N true a)
    (hna : ∀ a ∈ xs, ¬ a.IsAnchor)
    (hc : ∀ a ∈ xs, NumericCross J true a (.anchor x)) : xs.length ≤ 5 := by
  apply Layered.Ports.split_compact_anchor_degree I x hx xs hn hvalid hna
  intro a ha
  exact ((J).cross_on_nat true a (.anchor x) (hvalid a ha) (by simpa [Valid] using hx)).mpr (hc a ha)

/-- The compact supplied anchor set is a maximal independent set of the baseline size. -/
theorem round_split_anchor_baseline :
    NumericIndependent J true (anchors N (Layered.Ports.portEdgeCount I) q true) ∧
    (anchors N (Layered.Ports.portEdgeCount I) q true).length = N+2*q := by
  refine ⟨(independent_iff_numeric ..).mp (anchors_independent J true),?_⟩
  rw [anchors_length]
  simp [baseline,blocks] <;> omega

theorem round_split_maximal_anchor
    (a : ArcId (Layered.Ports.portEdgeCount I) q) (ha : Valid N true a)
    (hna : ¬ a.IsAnchor) :
    ∃ x < blocks N q, NumericCross J true a (.anchor x) := by
  obtain ⟨x,hx,h⟩ := (J).compact_nonanchor_meets_anchor a ha hna
  exact ⟨x,hx,((J).cross_on_nat true a (.anchor x) ha (by simpa [Valid] using hx)).mp h⟩

#print axioms round_exact_threshold
#print axioms round_split_exact_threshold
#print axioms simple_cycle_iff_split_threshold
#print axioms round_size_bound
#print axioms round_split_size_bound
#print axioms round_split_anchor_degree
#print axioms round_split_nonanchor_degree
#print axioms round_split_anchor_baseline
#print axioms round_split_maximal_anchor

end CF1399F
