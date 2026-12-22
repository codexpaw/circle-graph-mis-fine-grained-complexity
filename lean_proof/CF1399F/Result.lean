import CF1399F.Decode
import CF1399F.Encode
import CF1399F.FiniteLayout
import CF1399F.LayeredBridge

namespace CF1399F

variable {n m q : Nat} (I : Input n m q)

def DemandReachable : Prop :=
  ∃ j : Fin q, ∃ es : List (Fin m), OrigTrace I (I.demands j).1 (I.demands j).2 es

def NumericCross (c : Bool) (a b : ArcId m q) : Prop :=
  (I.endpointNat c a false < I.endpointNat c b false ∧
   I.endpointNat c b false < I.endpointNat c a true ∧
   I.endpointNat c a true < I.endpointNat c b true) ∨
  (I.endpointNat c b false < I.endpointNat c a false ∧
   I.endpointNat c a false < I.endpointNat c b true ∧
   I.endpointNat c b true < I.endpointNat c a true)

def NumericIndependent (c : Bool) (xs : List (ArcId m q)) : Prop :=
  xs.Nodup ∧ (∀ a ∈ xs, Valid n c a) ∧ (∀ a ∈ xs, ∀ b ∈ xs, ¬ NumericCross I c a b)

theorem independent_iff_numeric (c : Bool) (xs : List (ArcId m q)) :
    Independent I c xs ↔ NumericIndependent I c xs := by
  constructor
  · rintro ⟨hn,hv,hx⟩
    refine ⟨hn,hv,?_⟩
    intro a ha b hb h
    exact hx a ha b hb ((I.cross_on_nat c a b (hv a ha) (hv b hb)).mpr h)
  · rintro ⟨hn,hv,hx⟩
    refine ⟨hn,hv,?_⟩
    intro a ha b hb h
    exact hx a ha b hb ((I.cross_on_nat c a b (hv a ha) (hv b hb)).mp h)

def HasSet (c : Bool) (k : Nat) : Prop :=
  ∃ xs : List (ArcId m q), NumericIndependent I c xs ∧ k ≤ xs.length

theorem numeric_decode (c : Bool) {xs : List (ArcId m q)} (h : NumericIndependent I c xs)
    (hbig : baseline n q c+1 ≤ xs.length) :
    ∃ j : Fin q, ∃ es : List (Fin m),
      OrigTrace I (I.demands j).1 (I.demands j).2 es ∧
      ∀ e ∈ es, .real (.original e) ∈ xs :=
  I.decode_selected c ((independent_iff_numeric I c xs).mpr h) hbig

theorem exact_threshold (c : Bool) : HasSet I c (baseline n q c+1) ↔ DemandReachable I := by
  constructor
  · rintro ⟨xs,hx,hsize⟩
    obtain ⟨j,es,hpath,_⟩ := numeric_decode I c hx hsize
    exact ⟨j,es,hpath⟩
  · rintro ⟨j,es,hp⟩
    have h := trace_lift I j hp
    exact ⟨witness I c j (augment j es),
      (independent_iff_numeric _ _ _).mp (witness_independent I c j h),
      Nat.le_of_eq (witness_length I c j h).symm⟩

def IsMaximum (c : Bool) (k : Nat) : Prop :=
  (∃ xs, NumericIndependent I c xs ∧ xs.length=k) ∧
    (∀ xs, NumericIndependent I c xs → xs.length≤k)

theorem exact_maximum_yes (c : Bool) (h : DemandReachable I) :
    IsMaximum I c (baseline n q c+1) := by
  rcases h with ⟨j,es,he⟩
  have hpath := trace_lift I j he
  refine ⟨⟨witness I c j (augment j es),
      (independent_iff_numeric _ _ _).mp (witness_independent I c j hpath),
      witness_length I c j hpath⟩,?_⟩
  intro xs hi
  exact (I.quota c ((independent_iff_numeric _ _ _).mpr hi)).1

theorem exact_maximum_no (c : Bool) (h : ¬ DemandReachable I) :
    IsMaximum I c (baseline n q c) := by
  refine ⟨⟨anchors n m q c,(independent_iff_numeric _ _ _).mp (anchors_independent I c),
    anchors_length c⟩,?_⟩
  intro xs hi
  by_cases hsize : baseline n q c+1 ≤ xs.length
  · exact False.elim (h ((exact_threshold I c).mp ⟨xs,hi,hsize⟩))
  · omega

theorem compact_exact_threshold : HasSet I true (n+2*q+1) ↔ DemandReachable I := by
  have h := exact_threshold I true
  have hb : baseline n q true=n+2*q := by simp [baseline,blocks] <;> omega
  rwa [hb] at h

theorem old_exact_threshold : HasSet I false (n+3*q+1) ↔ DemandReachable I := by
  have h := exact_threshold I false
  have hb : baseline n q false=n+3*q := by simp [baseline,blocks] <;> omega
  rwa [hb] at h

theorem layered_threshold {k : Nat} (c : Bool)
    (color : Fin n → Fin k) (edge : Fin n → Fin n → Prop) (hk : 0<k)
    (hedge : ∀ a b, Layered.forward color edge a b ↔ Layered.Ports.origEdge I.edges a b)
    (hdem : ∀ a b, Layered.demand color edge a b ↔
      ∃ j : Fin q, a=(I.demands j).1 ∧ b=(I.demands j).2) :
    Layered.AlignedSimpleCycle color edge hk ↔ HasSet I c (baseline n q c+1) :=
  (Layered.layered_with_input I color edge hk hedge hdem).trans (exact_threshold I c).symm

theorem split_threshold :
    HasSet (Layered.Ports.splitInput I) true (n+2*(m+q)+2*q+1)
      ↔ DemandReachable I := by
  rw [compact_exact_threshold]
  constructor
  · rintro ⟨j,es,h⟩
    exact ⟨j,(Layered.Ports.splitInput_demand_iff I j).mp ⟨es,h⟩⟩
  · rintro ⟨j,es,h⟩
    exact ⟨j,(Layered.Ports.splitInput_demand_iff I j).mpr ⟨es,h⟩⟩

theorem layered_split_threshold {k : Nat}
    (color : Fin n → Fin k) (edge : Fin n → Fin n → Prop) (hk : 0<k)
    (hedge : ∀ a b, Layered.forward color edge a b ↔ Layered.Ports.origEdge I.edges a b)
    (hdem : ∀ a b, Layered.demand color edge a b ↔
      ∃ j : Fin q, a=(I.demands j).1 ∧ b=(I.demands j).2) :
    Layered.AlignedSimpleCycle color edge hk ↔
      HasSet (Layered.Ports.splitInput I) true (n+2*(m+q)+2*q+1) :=
  (Layered.layered_with_input I color edge hk hedge hdem).trans (split_threshold I).symm

#print axioms numeric_decode
#print axioms exact_threshold
#print axioms exact_maximum_yes
#print axioms exact_maximum_no
#print axioms compact_exact_threshold
#print axioms old_exact_threshold
#print axioms layered_threshold
#print axioms layered_split_threshold

end CF1399F
