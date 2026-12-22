import CF1399F.Types

namespace CF1399F
variable {n m q : Nat}

def allArcIds (n m q : Nat) (compact : Bool) : List (ArcId m q) :=
  (List.range (blocks n q)).map .anchor ++
  (List.range (blocks n q)).map .dummy ++
  (List.finRange m).map (fun i => .real (.original i)) ++
  (List.finRange q).map (fun j => .real (.enter j)) ++
  (List.finRange q).map (fun j => .real (.exit j)) ++
  (List.finRange q).map (fun j => .selector j false) ++
  (List.finRange q).map (fun j => .selector j true) ++
  (if compact then [] else (List.finRange q).map .privateAnchor)

theorem allArcIds_length (n m q : Nat) (compact : Bool) :
    (allArcIds n m q compact).length =
      2*n+m+(if compact then 8*q else 9*q) := by
  cases compact <;> simp [allArcIds, blocks] <;> omega

theorem mem_allArcIds (compact : Bool) (a : ArcId m q) :
    a ∈ allArcIds n m q compact ↔ Valid n compact a := by
  cases compact <;> cases a <;> simp [allArcIds, Valid, List.mem_finRange]
  all_goals rename_i e; cases e <;> simp

theorem allArcIds_nodup (n m q : Nat) (compact : Bool) :
    (allArcIds n m q compact).Nodup := by
  have hr : List.Pairwise (fun a b : Nat => a ≠ b) (List.range (blocks n q)) :=
    List.nodup_range
  have hm : List.Pairwise (fun a b : Fin m => a ≠ b) (List.finRange m) :=
    List.nodup_finRange m
  have hq : List.Pairwise (fun a b : Fin q => a ≠ b) (List.finRange q) :=
    List.nodup_finRange q
  cases compact <;>
    simp [allArcIds, List.Nodup, List.pairwise_append, List.pairwise_map,
      List.mem_finRange, hr, hm, hq] <;> grind

private theorem band_cases (c : Bool) (v : Nat) :
    tailStartBand n q c v = 5 ∨ tailStartBand n q c v = 8 := by
  unfold tailStartBand
  split <;> simp

theorem Input.endpoints_before (I : Input n m q) (c : Bool) {a : ArcId m q}
    (ha : Valid n c a) : Before (I.left c a) (I.right a) := by
  cases a with
  | anchor v => simp [Input.left, Input.right, Before]
  | dummy v => exact Or.inl ha
  | real e => exact Or.inl (I.edge_up e)
  | selector j b => exact Or.inl (source_lt_terminal j j)
  | privateAnchor j => simp [Input.left, Input.right, Before]

theorem Input.left_injective (I : Input n m q) (c : Bool) (a b : ArcId m q)
    (h : I.left c a = I.left c b) : a = b := by
  cases a <;> cases b
  all_goals simp_all [Input.left, Point.mk.injEq, source]
  all_goals
    have hh := fun v => band_cases (n := n) (q := q) c v
    grind [EdgeId.index_inj, Fin.ext_iff]

theorem Input.right_injective (I : Input n m q) (a b : ArcId m q)
    (h : I.right a = I.right b) : a = b := by
  cases a <;> cases b
  all_goals simp_all [Input.right, Point.mk.injEq, source, terminal]
  all_goals grind [EdgeId.index_inj, Fin.ext_iff]

theorem Input.left_ne_right (I : Input n m q) (c : Bool) (a b : ArcId m q)
    (ha : Valid n c a) : I.left c a ≠ I.right b := by
  intro h
  cases a <;> cases b
  all_goals simp_all [Input.left, Input.right, Point.mk.injEq, Valid]
  all_goals 
    have hh := fun v => band_cases (n := n) (q := q) c v
    grind

def Input.endpoint (I : Input n m q) (c : Bool) (e : ArcId m q × Bool) : Point :=
  if e.2 then I.right e.1 else I.left c e.1

/-- Every actual endpoint position belongs to a unique endpoint of a valid arc. -/
theorem Input.endpoint_injective (I : Input n m q) (c : Bool)
    (a b : ArcId m q × Bool) (ha : Valid n c a.1) (hb : Valid n c b.1)
    (h : I.endpoint c a = I.endpoint c b) : a = b := by
  obtain ⟨a, x⟩ := a
  obtain ⟨b, y⟩ := b
  cases x <;> cases y <;> simp [Input.endpoint] at h ⊢
  · exact I.left_injective c a b h
  · exact False.elim (I.left_ne_right c a b ha h)
  · exact False.elim (I.left_ne_right c b a hb h.symm)
  · exact I.right_injective a b h


private theorem radix_lt_of_lt {x y d e base : Nat}
    (hxy : x < y) (hd : d < base) :
    x*base+d < y*base+e := by
  calc
    x*base+d < x*base+base := Nat.add_lt_add_left hd _
    _ = (x+1)*base := by simp [Nat.add_mul]
    _ ≤ y*base := Nat.mul_le_mul_right base (by omega)
    _ ≤ y*base+e := Nat.le_add_right _ _

private theorem radix_lt_iff {x y d e base : Nat}
    (hd : d < base) (he : e < base) :
    x*base+d < y*base+e ↔ x < y ∨ x = y ∧ d < e := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy x y with hxy | rfl | hyx
    · exact Or.inl hxy
    · exact Or.inr ⟨rfl, by omega⟩
    · have h' := radix_lt_of_lt (d := e) (e := d) hyx he
      omega
  · rintro (h | ⟨rfl, h⟩)
    · exact radix_lt_of_lt h hd
    · omega

def Point.toNat (base : Nat) (a : Point) : Nat :=
  ((a.block*base+a.band)*base+a.major)*base+a.minor

def Point.Digits (base : Nat) (a : Point) : Prop :=
  a.band < base ∧ a.major < base ∧ a.minor < base

theorem Point.toNat_before (base : Nat) {a b : Point}
    (ha : a.Digits base) (hb : b.Digits base) :
    a.toNat base < b.toNat base ↔ Before a b := by
  have step₁ := radix_lt_iff ha.1 hb.1 (x := a.block) (y := b.block)
  have step₂ := radix_lt_iff ha.2.1 hb.2.1
    (x := a.block*base+a.band) (y := b.block*base+b.band)
  have step₃ := radix_lt_iff ha.2.2 hb.2.2
    (x := (a.block*base+a.band)*base+a.major)
    (y := (b.block*base+b.band)*base+b.major)
  have eq₁ : a.block*base+a.band = b.block*base+b.band ↔
      a.block = b.block ∧ a.band = b.band := by
    constructor
    · intro h
      have hnot : ¬ (a.block < b.block ∨ a.block = b.block ∧ a.band < b.band) := by
        rw [← step₁, h]
        exact Nat.lt_irrefl _
      have hnot' : ¬ (b.block < a.block ∨ b.block = a.block ∧ b.band < a.band) := by
        rw [← radix_lt_iff hb.1 ha.1, h]
        exact Nat.lt_irrefl _
      omega
    · rintro ⟨h1,h2⟩; rw [h1,h2]
  have eq₂ : (a.block*base+a.band)*base+a.major =
      (b.block*base+b.band)*base+b.major ↔
      a.block = b.block ∧ a.band = b.band ∧ a.major = b.major := by
    constructor
    · intro h
      have hn : ¬ (a.block*base+a.band < b.block*base+b.band ∨
          a.block*base+a.band = b.block*base+b.band ∧ a.major < b.major) := by
        rw [← step₂, h]
        exact Nat.lt_irrefl _
      have hn' : ¬ (b.block*base+b.band < a.block*base+a.band ∨
          b.block*base+b.band = a.block*base+a.band ∧ b.major < a.major) := by
        rw [← radix_lt_iff hb.2.1 ha.2.1, h]
        exact Nat.lt_irrefl _
      have he : a.block*base+a.band = b.block*base+b.band := by omega
      obtain ⟨hblock, hband⟩ := eq₁.mp he
      exact ⟨hblock,hband,by omega⟩
    · rintro ⟨h1,h2,h3⟩; rw [h1,h2,h3]
  unfold Point.toNat Before
  rw [step₃, step₂, step₁, eq₁, eq₂]
  omega

def layoutBase (n m q : Nat) : Nat := n+m+2*q+10

theorem Input.endpoint_digits (I : Input n m q) (c : Bool)
    (e : ArcId m q × Bool) (h : Valid n c e.1) :
    (I.endpoint c e).Digits (layoutBase n m q) := by
  obtain ⟨a, sd⟩ := e
  cases sd <;> cases a
  all_goals simp [Input.endpoint, Input.left, Input.right, Point.Digits, Valid,
    blocks, layoutBase] at h ⊢
  all_goals first
    | omega
    | (rename_i e; have h1 := e.index_bound; have h2 := I.dst_bound e
       simp [blocks] at h2; omega)
    | (rename_i v; rcases band_cases (n := n) (q := q) c v with hb | hb <;> rw [hb] <;> omega)
    | (cases ‹Bool› <;> simp <;> omega)

theorem Input.endpointNat_before (I : Input n m q) (c : Bool)
    (a b : ArcId m q × Bool) (ha : Valid n c a.1) (hb : Valid n c b.1) :
    (I.endpoint c a).toNat (layoutBase n m q) <
      (I.endpoint c b).toNat (layoutBase n m q) ↔
    Before (I.endpoint c a) (I.endpoint c b) :=
  Point.toNat_before _ (I.endpoint_digits c a ha) (I.endpoint_digits c b hb)

theorem Input.endpointNat_injective (I : Input n m q) (c : Bool)
    (a b : ArcId m q × Bool) (ha : Valid n c a.1) (hb : Valid n c b.1)
    (h : (I.endpoint c a).toNat (layoutBase n m q) =
      (I.endpoint c b).toNat (layoutBase n m q)) : a = b := by
  apply I.endpoint_injective c a b ha hb
  have h₁ : ¬ Before (I.endpoint c a) (I.endpoint c b) := by
    rw [← I.endpointNat_before c a b ha hb, h]
    exact Nat.lt_irrefl _
  have h₂ : ¬ Before (I.endpoint c b) (I.endpoint c a) := by
    rw [← I.endpointNat_before c b a hb ha, h]
    exact Nat.lt_irrefl _
  generalize I.endpoint c a = p at h₁ h₂
  generalize I.endpoint c b = r at h₁ h₂
  cases p; cases r
  simp only [Before, Point.mk.injEq] at *
  omega

def Input.endpointNat (I : Input n m q) (c : Bool) (a : ArcId m q) (side : Bool) : Nat :=
  (I.endpoint c (a,side)).toNat (layoutBase n m q)

theorem Input.cross_on_nat (I : Input n m q) (c : Bool) (a b : ArcId m q)
    (ha : Valid n c a) (hb : Valid n c b) :
    I.cross c a b ↔
    (I.endpointNat c a false < I.endpointNat c b false ∧
     I.endpointNat c b false < I.endpointNat c a true ∧
     I.endpointNat c a true < I.endpointNat c b true) ∨
    (I.endpointNat c b false < I.endpointNat c a false ∧
     I.endpointNat c a false < I.endpointNat c b true ∧
     I.endpointNat c b true < I.endpointNat c a true) := by
  unfold Input.endpointNat
  rw [I.endpointNat_before c (a,false) (b,false) ha hb,
      I.endpointNat_before c (b,false) (a,true) hb ha,
      I.endpointNat_before c (a,true) (b,true) ha hb,
      I.endpointNat_before c (b,false) (a,false) hb ha,
      I.endpointNat_before c (a,false) (b,true) ha hb,
      I.endpointNat_before c (b,true) (a,true) hb ha]
  rfl

#print axioms Input.endpointNat_injective
#print axioms Input.cross_on_nat
#print axioms allArcIds_nodup
#print axioms allArcIds_length
#print axioms Input.endpoints_before
#print axioms Input.endpoint_injective
#print axioms Input.endpointNat_before

end CF1399F

