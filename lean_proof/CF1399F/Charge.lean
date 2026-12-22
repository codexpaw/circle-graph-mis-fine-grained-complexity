import CF1399F.Geometry
import CF1399F.Quota

namespace CF1399F

variable {n m q : Nat} (I : Input n m q)

def ordinary (n q : Nat) (c : Bool) :=
  if c then q+n else blocks n q

theorem baseline_parts (n q : Nat) (c : Bool) :
    baseline n q c = ordinary n q c + q := by
  cases c <;> simp [baseline, ordinary, blocks]

theorem gate_slot (c : Bool) (j : Fin q) (b : Bool) :
    (ArcId.selector j b).slot n c I = ordinary n q c + j.val := by
  cases c <;> simp [ArcId.slot, ordinary, terminal]

theorem ordinary_le_blocks (c : Bool) :
    ordinary n q c ≤ blocks n q := by
  cases c <;> simp [ordinary, blocks]

theorem Input.ordinary_desc (c : Bool) {i : Nat} (hi : i < ordinary n q c)
    {a : ArcId m q} (ha : Valid n c a) (h : a.slot n c I=i) :
    a=.anchor i ∨ a=.dummy i ∨ ∃ e, a=.real e ∧ I.src e=i := by
  cases a with
  | anchor v =>
    change v=i at h
    subst v
    exact Or.inl rfl
  | dummy v =>
    change v=i at h
    subst v
    exact Or.inr (Or.inl rfl)
  | real e => exact Or.inr (Or.inr ⟨e,rfl,h⟩)
  | selector j b =>
    rw [gate_slot I] at h
    omega
  | privateAnchor j =>
    cases c <;> simp [Valid,ordinary,ArcId.slot] at * <;> omega

theorem Input.old_reserved_desc (j : Fin q)
    {a : ArcId m q} (ha : Valid n false a) (h : a.slot n false I=blocks n q+j.val) :
    a=.privateAnchor j ∨ ∃ b, a=.selector j b := by
  cases a with
  | anchor v | dummy v => simp [Valid,ArcId.slot] at ha h; omega
  | real e =>
    have hv := I.src_bound e
    change I.src e=blocks n q+j.val at h
    omega
  | selector k b =>
    have hk : k=j := Fin.ext (by simpa [ArcId.slot] using h)
    subst k
    exact Or.inr ⟨b,rfl⟩
  | privateAnchor k =>
    have hk : k=j := Fin.ext (by simpa [ArcId.slot] using h)
    subst k
    exact Or.inl rfl

theorem Input.compact_reserved_desc (j : Fin q)
    {a : ArcId m q} (ha : Valid n true a) (h : a.slot n true I=terminal n j) :
    a=.anchor (terminal n j) ∨ a=.dummy (terminal n j) ∨ ∃ b, a=.selector j b := by
  cases a with
  | anchor v =>
    change v=terminal n j at h
    subst v
    exact Or.inl rfl
  | dummy v =>
    change v=terminal n j at h
    subst v
    exact Or.inr (Or.inl rfl)
  | real e =>
    have hv := I.src_original_region e
    simp [ArcId.slot,terminal] at h
    omega
  | selector k b =>
    have hk : k=j := Fin.ext (by simpa [ArcId.slot,terminal] using h)
    subst k
    exact Or.inr (Or.inr ⟨b,rfl⟩)
  | privateAnchor k => simp [Valid] at ha

def Opposite {m q : Nat} (j : Fin q) (a b : ArcId m q) : Prop :=
  (a=.selector j false ∧ b=.selector j true) ∨
    (a=.selector j true ∧ b=.selector j false)

theorem opposite_of_normalized {j : Fin q} {x y : Bool}
    (h : (ArcId.selector (m:=m) j x) ≠ .selector j y) :
    Opposite j (.selector (m:=m) j x) (.selector j y) := by
  cases x <;> cases y <;> simp_all [Opposite]

theorem Input.ordinary_unique (c : Bool) {i : Nat} (hi : i < ordinary n q c)
    {a b : ArcId m q} (va : Valid n c a) (vb : Valid n c b)
    (ha : a.slot n c I=i) (hb : b.slot n c I=i) (hc : ¬ I.cross c a b) :
    a=b := by
  have hv : i < blocks n q := Nat.lt_of_lt_of_le hi (ordinary_le_blocks (n:=n) (q:=q) c)
  rcases I.ordinary_desc c hi va ha with rfl|rfl|⟨e,rfl,he⟩
  all_goals rcases I.ordinary_desc c hi vb hb with rfl|rfl|⟨f,rfl,hf⟩
  · rfl
  · exact False.elim (hc (Input.cross_symm (I.dummy_anchor_cross c hv)))
  · exact False.elim (hc (Input.cross_symm (hf ▸ I.real_exits_anchor c f)))
  · exact False.elim (hc (I.dummy_anchor_cross c hv))
  · rfl
  · exact False.elim (hc (Input.cross_symm (hf ▸ I.real_dummy_cross c f)))
  · exact False.elim (hc (he ▸ I.real_exits_anchor c e))
  · exact False.elim (hc (he ▸ I.real_dummy_cross c e))
  · by_cases hef : e=f
    · rw [hef]
    · exact False.elim (hc (I.real_same_source_cross c (he.trans hf.symm) hef))


theorem Input.old_reserved_collision (j : Fin q) {a b : ArcId m q}
    (ha : Valid n false a) (hb : Valid n false b) (hn : a≠b)
    (hs : a.slot n false I=blocks n q+j.val)
    (ht : b.slot n false I=blocks n q+j.val) (hc : ¬ I.cross false a b) :
    Opposite j a b := by
  rcases I.old_reserved_desc j ha hs with rfl|⟨x,rfl⟩
  all_goals rcases I.old_reserved_desc j hb ht with rfl|⟨y,rfl⟩
  · exact False.elim (hn rfl)
  · exact False.elim (hc (Input.cross_symm (I.gate_private_own_cross false y j)))
  · exact False.elim (hc (I.gate_private_own_cross false x j))
  · exact opposite_of_normalized hn

theorem Input.compact_reserved_collision (j : Fin q) {a b : ArcId m q}
    (ha : Valid n true a) (hb : Valid n true b) (hn : a≠b)
    (hs : a.slot n true I=terminal n j)
    (ht : b.slot n true I=terminal n j) (hc : ¬ I.cross true a b) :
    Opposite j a b := by
  have hv := terminal_bound (n:=n) j
  rcases I.compact_reserved_desc j ha hs with rfl|rfl|⟨x,rfl⟩
  all_goals rcases I.compact_reserved_desc j hb ht with rfl|rfl|⟨y,rfl⟩
  · exact False.elim (hn rfl)
  · exact False.elim (hc (Input.cross_symm (I.dummy_anchor_cross true hv)))
  · exact False.elim (hc (Input.cross_symm (I.gate_target_anchor_cross true y j)))
  · exact False.elim (hc (I.dummy_anchor_cross true hv))
  · exact False.elim (hn rfl)
  · exact False.elim (hc (Input.cross_symm (I.gate_compact_target_dummy_cross y j)))
  · exact False.elim (hc (I.gate_target_anchor_cross true x j))
  · exact False.elim (hc (I.gate_compact_target_dummy_cross x j))
  · exact opposite_of_normalized hn

theorem Input.collisions_are_gate_pairs (c : Bool) {a b : ArcId m q}
    (ha : Valid n c a) (hb : Valid n c b) (hn : a≠b)
    (hs : a.slot n c I=b.slot n c I) (hc : ¬ I.cross c a b) :
    ∃ j, Opposite j a b := by
  have aux (i : Nat) (hi : a.slot n c I=i) : ∃ j, Opposite j a b := by
    have hbound : i < baseline n q c := hi ▸ slot_bound I c ha
    by_cases hor : i < ordinary n q c
    · exact False.elim (hn (I.ordinary_unique c hor ha hb hi (hs.symm.trans hi) hc))
    · have hjb : i-ordinary n q c < q := by
        rw [baseline_parts] at hbound
        omega
      let j : Fin q := ⟨i-ordinary n q c,hjb⟩
      have hj : i=ordinary n q c+j.val := by
        dsimp [j]
        omega
      have ha' : a.slot n c I=ordinary n q c+j.val := hi.trans hj
      have hb' : b.slot n c I=ordinary n q c+j.val := hs.symm.trans ha'
      refine ⟨j,?_⟩
      have hbool : c = false ∨ c = true := by cases c <;> simp
      rcases hbool with hf|ht
      · exact I.old_reserved_collision j (hf ▸ ha) (hf ▸ hb) hn
          (by simpa [hf,ordinary] using ha') (by simpa [hf,ordinary] using hb') (hf ▸ hc)
      · exact I.compact_reserved_collision j (ht ▸ ha) (ht ▸ hb) hn
          (by simpa [ht,ordinary,terminal] using ha')
          (by simpa [ht,ordinary,terminal] using hb') (ht ▸ hc)
  exact aux _ rfl

theorem Input.quota (c : Bool) {xs : List (ArcId m q)} (hx : Independent I c xs) :
    xs.length ≤ baseline n q c+1 ∧
      (baseline n q c+1 ≤ xs.length →
        (∃ j : Fin q, .selector j false ∈ xs ∧ .selector j true ∈ xs) ∧
        (∀ i < baseline n q c, ∃ a ∈ xs, a.slot n c I=i)) := by
  have collision : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b →
      a.slot n c I=b.slot n c I → ∃ j, Opposite j a b :=
    fun a ha b hb hn hs => I.collisions_are_gate_pairs c
      (hx.2.1 a ha) (hx.2.1 b hb) hn hs (hx.2.2 a ha b hb)
  have family : ∀ (j k : Fin q) (u v : Bool), .selector j u ∈ xs →
      .selector k v ∈ xs → j=k := by
    intro j k u v ha hb
    by_cases hn : j=k
    · exact hn
    · exact False.elim (hx.2.2 _ ha _ hb (I.gate_families_cross c hn u v))
  have ht := quota_saturation xs (fun a => a.slot n c I) ArcId.selector
    (baseline n q c) hx.1 (fun a ha => slot_bound I c (hx.2.1 a ha)) collision family
  refine ⟨ht.1,?_⟩
  intro h
  obtain ⟨⟨j,hf,htp,_hu⟩,hm⟩ := ht.2 h
  exact ⟨⟨j,hf,htp⟩,hm⟩

theorem Input.packed_main_route_choice (c : Bool) {xs : List (ArcId m q)}
    (hx : Independent I c xs) (j : Fin q) (hg : .selector j false ∈ xs)
    {v : Nat} (hj : source j ≤ v) (hv : v < terminal n j)
    (hn : baseline n q c+1 ≤ xs.length)
    (hanchor : ¬ .anchor v ∈ xs) :
    ∃ e, .real e ∈ xs ∧ I.src e=v := by
  have ht := terminal_bound (n:=n) j
  have hl : v < baseline n q c := by cases c <;> simp [baseline] <;> omega
  obtain ⟨a,ha,hslot⟩ := ((I.quota c hx).2 hn).2 v hl
  cases a with
  | anchor w =>
    change w=v at hslot
    subst w
    exact False.elim (hanchor ha)
  | dummy w =>
    change w=v at hslot
    subst w
    exact False.elim (hx.2.2 _ hg _ ha (I.gate_inner_dummy_cross c false j hj hv))
  | real e => exact ⟨e,ha,hslot⟩
  | selector k b =>
    by_cases hkj : j=k
    · subst k
      rw [gate_slot I] at hslot
      cases c <;> simp [ordinary,blocks,terminal] at hslot hv <;> omega
    · exact False.elim (hx.2.2 _ hg _ ha (I.gate_families_cross c hkj false b))
  | privateAnchor k =>
    simp [ArcId.slot] at hslot
    omega

end CF1399F
