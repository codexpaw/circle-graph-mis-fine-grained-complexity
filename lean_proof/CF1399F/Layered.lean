import Std

/-!
A single colorful round of directed fixed-length cycle detection.
Abstract vertices and directed edges, no graph axioms or counting hypothesis are used.
-/
namespace CF1399F.Layered

universe u
variable {V : Type u} {k : Nat}

/-- Reflexive-transitive directed reachability via actual forward edges. -/
inductive Reach (edge : V → V → Prop) : V → V → Prop where
  | refl (x : V) : Reach edge x x
  | head {x y z : V} : edge x y → Reach edge y z → Reach edge x z

theorem Reach.snoc {e : V → V → Prop} {x y z : V}
    (p : Reach e x y) (h : e y z) : Reach e x z := by
  induction p with
  | refl => exact .head h (.refl _)
  | head h₁ _ ih => exact .head h₁ (ih h)

/-- Non-wrap edges retained after removing the final-to-first layer. -/
def forward (color : V → Fin k) (edge : V → V → Prop) (x y : V) : Prop :=
  edge x y ∧ (color y).val = (color x).val + 1

/-- A removed edge y → x becomes the reachability demand (x,y). -/
def demand (color : V → Fin k) (edge : V → V → Prop) (x y : V) : Prop :=
  edge y x ∧ (color x).val = 0 ∧ (color y).val + 1 = k

/-- Consecutive-layer and wrap edges selected by one color coding round. -/
def roundEdge (color : V → Fin k) (edge : V → V → Prop) (x y : V) : Prop :=
  forward color edge x y ∨ demand color edge y x

theorem forward_not_wrap (color : V → Fin k) (edge : V → V → Prop) {x y : V}
    (h : forward color edge x y) : ¬ demand color edge y x := by
  intro h'
  have h₁ := h.2
  have h₂ := h'.2.1
  omega

theorem roundEdge_delete_wrap (color : V → Fin k) (edge : V → V → Prop) (x y : V) :
    (roundEdge color edge x y ∧ ¬ demand color edge y x) ↔ forward color edge x y := by
  constructor
  · rintro ⟨h | h, hn⟩
    · exact h
    · exact False.elim (hn h)
  · intro h
    exact ⟨Or.inl h, forward_not_wrap color edge h⟩

/-- Ordering the vertices by their layer produces a topological order. -/
theorem forward_rank_lt
    (color : V → Fin k) (edge : V → V → Prop) (rank : V → Nat)
    (ordered : ∀ x y, (color x).val < (color y).val → rank x < rank y)
    {x y : V} (h : forward color edge x y) : rank x < rank y := by
  apply ordered
  have hh := h.2
  omega

/-- A path has a trace starting at x; its length is the layer difference.
The trace is total for convenience, but no conditions are imposed past its endpoint. -/
theorem reach_trace (color : V → Fin k) (edge : V → V → Prop) {x y : V}
    (p : Reach (forward color edge) x y) :
    (color x).val ≤ (color y).val ∧ ∃ f : Nat → V,
      f 0 = x ∧ f ((color y).val - (color x).val) = y ∧
      ∀ i, i < (color y).val - (color x).val → forward color edge (f i) (f (i+1)) := by
  induction p with
  | refl x =>
    exact ⟨Nat.le_refl _, fun _ => x, rfl, rfl, fun i hi => by omega⟩
  | @head x z y h _ ih =>
    obtain ⟨hz, f, f₀, fLast, fStep⟩ := ih
    have hcz := h.2
    refine ⟨by omega, (fun i => if i = 0 then x else f (i-1)), by simp, ?_, ?_⟩
    · have hd : (color y).val - (color x).val ≠ 0 := by omega
      have hq : (color y).val - (color x).val - 1 =
          (color y).val - (color z).val := by omega
      simpa [hd, hq] using fLast
    · intro i hi
      by_cases h0 : i = 0
      · subst i
        simpa [f₀] using h
      · have h1 : i+1 ≠ 0 := by omega
        have hs : i-1 < (color y).val - (color z).val := by omega
        have hq : i-1+1 = i := by omega
        simpa [h0, h1, hq] using fStep (i-1) hs

/-- Concatenation of a finite trace is a reachable path. -/
theorem trace_reach {e : V → V → Prop} (f : Nat → V) (l : Nat)
    (h : ∀ i, i<l → e (f i) (f (i+1))) : Reach e (f 0) (f l) := by
  induction l with
  | zero => exact .refl _
  | succ l ih => exact (ih (fun i hi => h i (by omega))).snoc (h l (by omega))

/-- An aligned directed k-cycle is a simple cycle in the original graph:
the trace uses exactly one vertex from each layer, in order. -/
def AlignedSimpleCycle (color : V → Fin k) (edge : V → V → Prop) (hk : 0 < k) : Prop :=
  ∃ f : Fin k → V,
    (∀ i, color (f i) = i) ∧
    (∀ i j, f i = f j → i = j) ∧
    (∀ i : Nat, ∀ hi : i+1 < k, edge (f ⟨i, by omega⟩) (f ⟨i+1, hi⟩)) ∧
    edge (f ⟨k-1, by omega⟩) (f ⟨0, hk⟩)

/-- One colorful directed k-cycle exists iff a demand in the forward DAG is satisfied. -/
theorem cycle_iff_demanded_reach (color : V → Fin k) (edge : V → V → Prop)
    (hk : 0 < k) :
    AlignedSimpleCycle color edge hk ↔
      ∃ x y, demand color edge x y ∧ Reach (forward color edge) x y := by
  constructor
  · rintro ⟨f, hl, _, hs, hw⟩
    let x := f ⟨0, hk⟩
    let y := f ⟨k-1, by omega⟩
    let g : Nat → V := fun i => if hi : i < k then f ⟨i, hi⟩ else y
    have hx : g 0 = x := by simp [g, x, hk]
    have hky : k-1 < k := by omega
    have hy : g (k-1) = y := by simp [g, y, hky]
    refine ⟨x,y, ⟨hw, ?_, ?_⟩, ?_⟩
    · have h := congrArg Fin.val (hl ⟨0, hk⟩)
      exact h
    · have h := congrArg Fin.val (hl ⟨k-1, hky⟩)
      change (color y).val = k-1 at h
      omega
    · rw [← hx, ← hy]
      apply trace_reach g (k-1)
      intro i hi
      have hi' : i+1 < k := by omega
      have hi'' : i < k := by omega
      simp only [g, dite_eq_left hi', dite_eq_left hi'']
      exact ⟨hs i hi', by simp [hl]⟩
  · rintro ⟨x,y,⟨hw,hx,hy⟩,hp⟩
    obtain ⟨_,g,g₀,gLast,gStep⟩ := reach_trace color edge hp
    have hLen : (color y).val - (color x).val = k-1 := by omega
    rw [hLen] at gLast gStep
    have hLay (i : Nat) (hi : i < k) : (color (g i)).val = i := by
      induction i with
      | zero => simpa [g₀] using hx
      | succ i ih =>
        have h₁ : i < k := by omega
        have h₂ : i < k-1 := by omega
        rw [(gStep i h₂).2, ih h₁]
    refine ⟨fun i => g i.val, ?_, ?_, ?_, ?_⟩
    · intro i
      apply Fin.ext
      exact hLay i.val i.isLt
    · intro i j he
      change g i.val = g j.val at he
      apply Fin.ext
      rw [← hLay i.val i.isLt, ← hLay j.val j.isLt, he]
    · intro i hi
      exact (gStep i (by omega)).1
    · change edge (g (k-1)) (g 0)
      simpa [gLast, g₀] using hw

#print axioms cycle_iff_demanded_reach

end CF1399F.Layered


namespace CF1399F.Layered.Ports

/-- An incoming/outgoing port per original edge and per demand, plus one center per vertex. -/
inductive Port (n r : Nat) where
  | arrival (i : Fin r)
  | center (v : Fin n)
  | departure (i : Fin r)
  deriving DecidableEq

variable {n m q : Nat}
variable (arcs : Fin m → Fin n × Fin n) (wants : Fin q → Fin n × Fin n)

def oldId (i : Fin m) : Fin (m+q) := ⟨i.val, by have := i.isLt; omega⟩
def wantId (j : Fin q) : Fin (m+q) := ⟨m+j.val, by have := j.isLt; omega⟩

def home : Port n (m+q) → Fin n
  | .center v => v
  | .arrival i =>
    if h : i.val < m then (arcs ⟨i.val,h⟩).2
    else (wants ⟨i.val-m, by have := i.isLt; omega⟩).1
  | .departure i =>
    if h : i.val < m then (arcs ⟨i.val,h⟩).1
    else (wants ⟨i.val-m, by have := i.isLt; omega⟩).2

@[simp] theorem home_center (v : Fin n) :
    home arcs wants (.center v) = v := rfl

@[simp] theorem home_old_arrival (i : Fin m) :
    home arcs wants (.arrival (oldId (q := q) i)) = (arcs i).2 := by
  simp [home,oldId,i.isLt]

@[simp] theorem home_old_departure (i : Fin m) :
    home arcs wants (.departure (oldId (q := q) i)) = (arcs i).1 := by
  simp [home,oldId,i.isLt]

@[simp] theorem home_want_arrival (j : Fin q) :
    home arcs wants (.arrival (wantId (m := m) j)) = (wants j).1 := by
  have hm : ¬ m+j.val < m := by omega
  simp [home,wantId,hm]

@[simp] theorem home_want_departure (j : Fin q) :
    home arcs wants (.departure (wantId (m := m) j)) = (wants j).2 := by
  have hm : ¬ m+j.val < m := by omega
  simp [home,wantId,hm]

/-- In-order positions in the comb; lexicographic order starts with the home vertex. -/
def slot : Port n (m+q) → Nat
  | .arrival i => i.val
  | .center _ => m+q
  | .departure i => m+q+1+i.val

theorem slot_inj_same_home {a b : Port n (m+q)}
    (hh : home arcs wants a = home arcs wants b) (hs : slot a = slot b) : a = b := by
  cases a with
  | arrival i =>
    have hi := i.isLt
    cases b with
    | arrival j => exact congrArg Port.arrival (Fin.ext hs)
    | center w => simp only [slot] at hs; omega
    | departure j => simp only [slot] at hs; omega
  | center v =>
    cases b with
    | arrival j => have := j.isLt; simp only [slot] at hs; omega
    | center w => exact congrArg Port.center hh
    | departure j => simp only [slot] at hs; omega
  | departure i =>
    cases b with
    | arrival j => have := j.isLt; simp only [slot] at hs; omega
    | center w => simp only [slot] at hs; omega
    | departure j =>
      apply congrArg Port.departure
      apply Fin.ext
      simp only [slot] at hs
      omega

/-- A concrete numbering using exactly n+2(m+q) positions. -/
def index : Port n (m+q) → Fin (n+2*(m+q))
  | .arrival i => ⟨i.val, by have := i.isLt; omega⟩
  | .center v => ⟨m+q+v.val, by have := v.isLt; omega⟩
  | .departure i => ⟨m+q+n+i.val, by have := i.isLt; omega⟩

def fromIndex (i : Fin (n+2*(m+q))) : Port n (m+q) :=
  if h₁ : i.val < m+q then .arrival ⟨i.val,h₁⟩
  else if h₂ : i.val < m+q+n then .center ⟨i.val-(m+q), by omega⟩
  else .departure ⟨i.val-(m+q+n), by have := i.isLt; omega⟩

theorem fromIndex_index (p : Port n (m+q)) : fromIndex (index p) = p := by
  cases p with
  | arrival i =>
    have h := i.isLt
    simp [index,fromIndex,h]
  | center v =>
    have h₁ : ¬ (m+q+v.val < m+q) := by omega
    have h₂ : m+q+v.val < m+q+n := by have := v.isLt; omega
    simp [index,fromIndex,h₁,h₂]
  | departure i =>
    have h₁ : ¬ (m+q+n+i.val < m+q) := by omega
    have h₂ : ¬ (m+q+n+i.val < m+q+n) := by omega
    simp [index,fromIndex,h₁,h₂]

theorem index_fromIndex (i : Fin (n+2*(m+q))) : index (fromIndex i) = i := by
  apply Fin.ext
  unfold fromIndex
  split
  · rfl
  · split
    · simp only [index]; omega
    · simp only [index]; omega

def internal (a b : Port n (m+q)) : Prop :=
  home arcs wants a = home arcs wants b ∧
  slot a < slot b ∧ ¬ ∃ c, home arcs wants c = home arcs wants a ∧ slot a < slot c ∧ slot c < slot b

def external (a b : Port n (m+q)) : Prop :=
  ∃ i : Fin m, a = Port.departure (oldId (q:=q) i) ∧ b = Port.arrival (oldId (q:=q) i)

def splitEdge (a b : Port n (m+q)) : Prop :=
  internal arcs wants a b ∨ external (m:=m) (q:=q) a b

def origEdge (a b : Fin n) : Prop :=
  ∃ i : Fin m, a = (arcs i).1 ∧ b = (arcs i).2

theorem internal_right_unique {a b c : Port n (m+q)}
    (h : internal arcs wants a b) (g : internal arcs wants a c) : b = c := by
  obtain ⟨hab, h₁, hgap⟩ := h
  obtain ⟨hac, g₁, ggap⟩ := g
  rcases Nat.lt_trichotomy (slot b) (slot c) with hlt | he | hgt
  · exact False.elim (ggap ⟨b, hab.symm, h₁, hlt⟩)
  · exact slot_inj_same_home arcs wants (hab.symm.trans hac) he
  · exact False.elim (hgap ⟨c, hac.symm, g₁, hgt⟩)

theorem internal_left_unique {a b c : Port n (m+q)}
    (h : internal arcs wants b a) (g : internal arcs wants c a) : b = c := by
  obtain ⟨hba, h₁, hgap⟩ := h
  obtain ⟨hca, g₁, ggap⟩ := g
  rcases Nat.lt_trichotomy (slot b) (slot c) with hlt | he | hgt
  · exact False.elim (hgap ⟨c, hca.trans hba.symm, hlt, g₁⟩)
  · exact slot_inj_same_home arcs wants (hba.trans hca.symm) he
  · exact False.elim (ggap ⟨b, hba.trans hca.symm, hgt, h₁⟩)

theorem split_edge_ordered
    (hord : ∀ i : Fin m, (arcs i).1.val < (arcs i).2.val)
    {a b : Port n (m+q)} (h : splitEdge arcs wants a b) :
    (home arcs wants a).val < (home arcs wants b).val ∨
      (home arcs wants a = home arcs wants b ∧ slot a < slot b) := by
  rcases h with ⟨hh, hs, _⟩ | ⟨i, ra, rb⟩
  · exact Or.inr ⟨hh, hs⟩
  · exact Or.inl (by simpa [ra,rb] using hord i)

/-- Glue paths, preserving each exact endpoint. -/
theorem reach_trans {V : Type} {r : V → V → Prop} {a b c : V}
    (ab : Reach r a b) (bc : Reach r b c) : Reach r a c := by
  induction ab with
  | refl => exact bc
  | head h _ ih => exact .head h (ih bc)

/-- Directed subpath in the comb between any two ordered ports of one home. -/
theorem reach_of_slots {a b : Port n (m+q)}
    (hh : home arcs wants a = home arcs wants b) (hs : slot a ≤ slot b) :
    Reach (splitEdge arcs wants) a b := by
  classical
  by_cases he : slot a = slot b
  · rw [slot_inj_same_home arcs wants hh he]
    exact .refl _
  · have hlt : slot a < slot b := by omega
    by_cases hm : ∃ c, home arcs wants c = home arcs wants a ∧ slot a < slot c ∧ slot c < slot b
    · obtain ⟨c,hc,h₁,h₂⟩ := hm
      have hac := reach_of_slots hc.symm (Nat.le_of_lt h₁)
      have hcb := reach_of_slots (hc.trans hh) (Nat.le_of_lt h₂)
      exact reach_trans hac hcb
    · exact .head (Or.inl ⟨hh, hlt, hm⟩) (.refl _)
termination_by slot b - slot a
decreasing_by all_goals omega

theorem project_reach {a b : Port n (m+q)}
    (h : Reach (splitEdge arcs wants) a b) :
    Reach (origEdge arcs) (home arcs wants a) (home arcs wants b) := by
  induction h with
  | refl => exact .refl _
  | @head a c b e _ ih =>
    rcases e with ⟨he, _, _⟩ | ⟨i,ha,hc⟩
    · rw [he]
      exact ih
    · exact .head ⟨i, by simp [ha], by simp [hc]⟩ ih

theorem lift_centers {a b : Fin n} (p : Reach (origEdge arcs) a b) :
    Reach (splitEdge arcs wants) (.center a) (.center b) := by
  induction p with
  | refl => exact .refl _
  | @head a c b e _ ih =>
    obtain ⟨i,hi,hc⟩ := e
    subst a
    subst c
    have p₁ : Reach (splitEdge arcs wants) (.center (arcs i).1) (.departure (oldId (q:=q) i)) :=
      reach_of_slots arcs wants (by simp) (by simp [slot] <;> omega)
    have p₂ : Reach (splitEdge arcs wants) (.arrival (oldId (q:=q) i)) (.center (arcs i).2) :=
      reach_of_slots arcs wants (by simp) (by simpa [slot,oldId] using Nat.le_trans (Nat.le_of_lt i.isLt) (Nat.le_add_right m q))
    exact reach_trans p₁ (.head (Or.inr ⟨i,rfl,rfl⟩) (reach_trans p₂ ih))

theorem demand_port_reach_iff (j : Fin q) :
    Reach (splitEdge arcs wants) (.arrival (wantId (m:=m) j)) (.departure (wantId (m:=m) j)) ↔
      Reach (origEdge arcs) (wants j).1 (wants j).2 := by
  constructor
  · intro h
    simpa using project_reach arcs wants h
  · intro h
    have p₁ : Reach (splitEdge arcs wants) (.arrival (wantId (m:=m) j)) (.center (wants j).1) :=
      reach_of_slots arcs wants (by simp) (by simp [slot,wantId] <;> omega)
    have p₂ : Reach (splitEdge arcs wants) (.center (wants j).2) (.departure (wantId (m:=m) j)) :=
      reach_of_slots arcs wants (by simp) (by simp [slot] <;> omega)
    exact reach_trans p₁ (reach_trans (lift_centers arcs wants h) p₂)

#print axioms demand_port_reach_iff

end CF1399F.Layered.Ports


namespace CF1399F.Layered.Ports
variable {n m q : Nat}
variable (arcs : Fin m → Fin n × Fin n) (wants : Fin q → Fin n × Fin n)

inductive AugPort (n r q : Nat) where
  | source (j : Fin q)
  | middle (p : Port n r)
  | target (j : Fin q)

inductive Tag (m q : Nat) where
  | original (i : Fin m)
  | source (j : Fin q)
  | target (j : Fin q)

def externalSource : Tag m q → AugPort n (m+q) q
  | .original i => .middle (.departure (oldId i))
  | .source j => .source j
  | .target j => .middle (.departure (wantId j))

def externalTarget : Tag m q → AugPort n (m+q) q
  | .original i => .middle (.arrival (oldId i))
  | .source j => .middle (.arrival (wantId j))
  | .target j => .target j

private theorem old_want_disjoint (i : Fin m) (j : Fin q) :
    oldId (q:=q) i ≠ wantId (m:=m) j := by
  intro h
  have h := congrArg Fin.val h
  change i.val = m+j.val at h
  have := i.isLt
  omega

private theorem old_inj {a b : Fin m} (h : oldId (q:=q) a = oldId b) : a=b :=
  by
  apply Fin.ext
  simpa [oldId] using congrArg (fun z : Fin (m+q) => z.val) h

private theorem want_inj {a b : Fin q} (h : wantId (m:=m) a = wantId b) : a=b := by
  apply Fin.ext
  have h := congrArg Fin.val h
  change m+a.val = m+b.val at h
  omega

theorem externalSource_inj {a b : Tag m q}
    (h : externalSource (n:=n) a = externalSource b) : a=b := by
  cases a <;> cases b <;>
    simp only [externalSource, AugPort.source.injEq,
      AugPort.middle.injEq, Port.departure.injEq,
      reduceCtorEq, Tag.original.injEq, Tag.source.injEq, Tag.target.injEq] at *
  all_goals first
    | exact h
    | exact old_inj h
    | exact want_inj h
    | exact False.elim (old_want_disjoint _ _ h)
    | exact False.elim (old_want_disjoint _ _ h.symm)

theorem externalTarget_inj {a b : Tag m q}
    (h : externalTarget (n:=n) a = externalTarget b) : a=b := by
  cases a <;> cases b <;>
    simp only [externalTarget, AugPort.target.injEq,
      AugPort.middle.injEq, Port.arrival.injEq,
      reduceCtorEq, Tag.original.injEq, Tag.source.injEq, Tag.target.injEq] at *
  all_goals first
    | exact h
    | exact old_inj h
    | exact want_inj h
    | exact False.elim (old_want_disjoint _ _ h)
    | exact False.elim (old_want_disjoint _ _ h.symm)

def augInternal : AugPort n (m+q) q → AugPort n (m+q) q → Prop
  | .middle a, .middle b => internal arcs wants a b
  | _,_ => False

def augExternal (a b : AugPort n (m+q) q) : Prop :=
  ∃ t : Tag m q, a = externalSource t ∧ b = externalTarget t

def augSplitEdge (a b : AugPort n (m+q) q) : Prop :=
  augInternal arcs wants a b ∨ augExternal a b

def AtMostTwo {V : Type} (P : V → Prop) : Prop :=
  ∀ a b c, P a → P b → P c → a=b ∨ a=c ∨ b=c

private theorem union_two {V : Type} {P Q : V → Prop}
    (p : ∀ a b, P a → P b → a=b)
    (q : ∀ a b, Q a → Q b → a=b) : AtMostTwo (fun x => P x ∨ Q x) := by
  rintro a b c (ha | ha) (hb | hb) (hc | hc) <;>
    first
    | exact Or.inl (p _ _ ha hb)
    | exact Or.inl (q _ _ ha hb)
    | exact Or.inr <| Or.inl (p _ _ ha hc)
    | exact Or.inr <| Or.inl (q _ _ ha hc)
    | exact Or.inr <| Or.inr (p _ _ hb hc)
    | exact Or.inr <| Or.inr (q _ _ hb hc)

/-- The comb including the reserved source/target attachments has out- and in-degree ≤2. -/
theorem aug_degree_two (a : AugPort n (m+q) q) :
    AtMostTwo (augSplitEdge arcs wants a) ∧
    AtMostTwo (fun b => augSplitEdge arcs wants b a) := by
  constructor
  · apply union_two
    · intro b c h g
      cases a <;> cases b <;> cases c
      all_goals simp only [augInternal] at h g
      congr
      exact internal_right_unique arcs wants h g
    · rintro b c ⟨t,ht,hb⟩ ⟨s,hs,hc⟩
      have h := externalSource_inj (ht.symm.trans hs)
      rw [hb,hc,h]
  · apply union_two
    · intro b c h g
      cases a <;> cases b <;> cases c
      all_goals simp only [augInternal] at h g
      congr
      exact internal_left_unique arcs wants h g
    · rintro b c ⟨t,hb,ht⟩ ⟨s,hc,hs⟩
      have h := externalTarget_inj (ht.symm.trans hs)
      rw [hb,hc,h]

#print axioms aug_degree_two

end CF1399F.Layered.Ports


namespace CF1399F.Layered.Ports
variable {n m q : Nat}
variable (arcs : Fin m → Fin n × Fin n) (wants : Fin q → Fin n × Fin n)
local notation "P" => Port n (m+q)
local notation "N" => n+2*(m+q)

def keyLT (a b : P) : Prop :=
  (home arcs wants a).val < (home arcs wants b).val ∨
    (home arcs wants a = home arcs wants b ∧ slot a < slot b)

def keyLE (a b : P) : Bool := decide (
  (home arcs wants a).val < (home arcs wants b).val ∨
    ((home arcs wants a).val = (home arcs wants b).val ∧ slot a ≤ slot b))

theorem keyLE_trans (a b c : P) :
    keyLE arcs wants a b → keyLE arcs wants b c → keyLE arcs wants a c := by
  simp only [keyLE,decide_eq_true_eq]
  omega

theorem keyLE_total (a b : P) : keyLE arcs wants a b || keyLE arcs wants b a := by
  simp only [keyLE,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem keyLT_not_LE {a b : P} (h : keyLT arcs wants a b) :
    ¬ keyLE arcs wants b a := by
  simp only [keyLE,decide_eq_true_eq]
  unfold keyLT at h
  have h' : home arcs wants a = home arcs wants b →
      (home arcs wants a).val = (home arcs wants b).val := congrArg Fin.val
  omega

def unsorted (n m q : Nat) : List (Port n (m+q)) :=
  (List.finRange (n+2*(m+q))).map fromIndex

def sorted : List P := (unsorted n m q).mergeSort (keyLE arcs wants)

@[simp] theorem length_sorted : (sorted arcs wants).length = N := by
  simp [sorted,unsorted]

theorem mem_sorted (a : P) : a ∈ sorted arcs wants := by
  simp only [sorted,List.mem_mergeSort,unsorted,List.mem_map]
  exact ⟨index a, by simp, fromIndex_index a⟩

theorem sorted_nodup : (sorted arcs wants).Nodup := by
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  change ((List.finRange N).map fromIndex).Pairwise (· ≠ ·)
  rw [List.pairwise_map]
  have h : (List.finRange N).Nodup := List.nodup_finRange _
  exact h.imp (fun hab hf => hab (by simpa only [index_fromIndex] using congrArg index hf))

def rank (a : P) : Fin N :=
  ⟨(sorted arcs wants).idxOf a, by
    rw [← length_sorted arcs wants]
    exact List.idxOf_lt_length_of_mem (mem_sorted arcs wants a)⟩

def atRank (i : Fin N) : P :=
  (sorted arcs wants)[i.val]'(by rw [length_sorted]; exact i.isLt)

@[simp] theorem atRank_rank (a : P) : atRank arcs wants (rank arcs wants a) = a := by
  apply List.getElem_idxOf

@[simp] theorem rank_atRank (i : Fin N) : rank arcs wants (atRank arcs wants i) = i := by
  apply Fin.ext
  exact (sorted_nodup arcs wants).idxOf_getElem i.val (by rw [length_sorted]; exact i.isLt)

theorem keyLE_of_rank_lt {a b : P}
    (h : (rank arcs wants a).val < (rank arcs wants b).val) : keyLE arcs wants a b := by
  have hpair : (sorted arcs wants).Pairwise (fun a b => keyLE arcs wants a b) :=
    List.pairwise_mergeSort (keyLE_trans arcs wants) (keyLE_total arcs wants) _
  have ha : (rank arcs wants a).val < (sorted arcs wants).length := by rw [length_sorted]; exact (rank arcs wants a).isLt
  have hb : (rank arcs wants b).val < (sorted arcs wants).length := by rw [length_sorted]; exact (rank arcs wants b).isLt
  have hs := List.pairwise_iff_getElem.mp hpair (rank arcs wants a).val (rank arcs wants b).val ha hb h
  change keyLE arcs wants (atRank arcs wants (rank arcs wants a)) (atRank arcs wants (rank arcs wants b)) at hs
  simpa using hs

theorem rank_lt_of_keyLT {a b : P} (h : keyLT arcs wants a b) :
    (rank arcs wants a).val < (rank arcs wants b).val := by
  rcases Nat.lt_trichotomy (rank arcs wants a).val (rank arcs wants b).val with h₁ | h₂ | h₃
  · exact h₁
  · have h₁ : rank arcs wants a = rank arcs wants b := Fin.ext h₂
    have h₄ : a=b := by simpa using congrArg (atRank arcs wants) h₁
    subst b
    unfold keyLT at h
    omega
  · exact False.elim ((keyLT_not_LE arcs wants h) (keyLE_of_rank_lt arcs wants h₃))

theorem keyLT_of_rank_lt {a b : P} (h : (rank arcs wants a).val < (rank arcs wants b).val) :
    keyLT arcs wants a b := by
  have hl := keyLE_of_rank_lt arcs wants h
  simp only [keyLE,decide_eq_true_eq] at hl
  rcases hl with h₁ | ⟨h₁,h₂⟩
  · exact Or.inl h₁
  · have h₃ : home arcs wants a = home arcs wants b := Fin.ext h₁
    rcases Nat.lt_or_eq_of_le h₂ with h₄ | h₄
    · exact Or.inr ⟨h₃,h₄⟩
    · have hab := slot_inj_same_home arcs wants h₃ h₄
      subst b
      omega

theorem internal_iff_rank_next {a b : P} :
    internal arcs wants a b ↔
      home arcs wants a = home arcs wants b ∧ (rank arcs wants a).val+1 = (rank arcs wants b).val := by
  constructor
  · rintro ⟨hh,hs,hm⟩
    have h := rank_lt_of_keyLT arcs wants (Or.inr ⟨hh,hs⟩)
    refine ⟨hh,?_⟩
    by_cases hn : (rank arcs wants a).val+1 = (rank arcs wants b).val
    · exact hn
    exfalso
    have hi : (rank arcs wants a).val+1 < N := by have := (rank arcs wants b).isLt; omega
    let middle : Fin N := ⟨(rank arcs wants a).val+1, hi⟩
    let c := atRank arcs wants middle
    have e : rank arcs wants c = middle := rank_atRank arcs wants middle
    have el := congrArg Fin.val e
    change (rank arcs wants c).val = (rank arcs wants a).val+1 at el
    have ht₁ : (rank arcs wants a).val < (rank arcs wants c).val := by omega
    have ht₂ : (rank arcs wants c).val < (rank arcs wants b).val := by omega
    have h₁ := keyLT_of_rank_lt arcs wants ht₁
    have h₂ := keyLT_of_rank_lt arcs wants ht₂
    unfold keyLT at h₁ h₂
    rw [← hh] at h₂
    rcases h₁ with hc₁ | ⟨hc₁,hs₁⟩ <;> rcases h₂ with hc₂ | ⟨hc₂,hs₂⟩
    · omega
    · rw [hc₂] at hc₁; omega
    · rw [hc₁] at hc₂; omega
    · exact hm ⟨c,hc₂,hs₁,hs₂⟩
  · rintro ⟨hh,hr⟩
    have h : (rank arcs wants a).val < (rank arcs wants b).val := by omega
    have x := keyLT_of_rank_lt arcs wants h
    unfold keyLT at x
    rw [← hh] at x
    have hx : slot a < slot b := by
      rcases x with h₁ | h₂
      · omega
      · exact h₂.2
    refine ⟨hh,hx,?_⟩
    rintro ⟨c,hc,hs₁,hs₂⟩
    have h₁ := rank_lt_of_keyLT arcs wants (Or.inr ⟨hc.symm,hs₁⟩)
    have h₂ := rank_lt_of_keyLT arcs wants (Or.inr ⟨hc.trans hh,hs₂⟩)
    omega

theorem split_dense_rank_is_topological
    (hord : ∀ i : Fin m, (arcs i).1.val < (arcs i).2.val)
    {a b : P} (h : splitEdge arcs wants a b) :
    (rank arcs wants a).val < (rank arcs wants b).val :=
  rank_lt_of_keyLT arcs wants (split_edge_ordered arcs wants hord h)

/-- One enumerated possible internal edge per consecutive ordered port pair, filtered by home. -/
def localPairs : List (Fin N × Fin N) :=
  (List.finRange (N-1)).filterMap fun i =>
    let a : Fin N := ⟨i.val, by have := i.isLt; omega⟩
    let b : Fin N := ⟨i.val+1, by have := i.isLt; omega⟩
    if home arcs wants (atRank arcs wants a) = home arcs wants (atRank arcs wants b)
      then some (a,b) else none

def splitPairs : List (Fin N × Fin N) :=
  localPairs arcs wants ++ (List.finRange m).map fun i =>
    (rank arcs wants (.departure (oldId i)), rank arcs wants (.arrival (oldId i)))

theorem splitPairs_size : (splitPairs arcs wants).length ≤ N+m := by
  have hl : (localPairs arcs wants).length ≤ N-1 := by
    unfold localPairs
    exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  simp only [splitPairs,List.length_append,List.length_map,List.length_finRange]
  omega

theorem localPairs_mem_iff {a b : P} :
    (rank arcs wants a,rank arcs wants b) ∈ localPairs arcs wants ↔ internal arcs wants a b := by
  rw [internal_iff_rank_next arcs wants]
  simp only [localPairs,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,h⟩
    split at h
    next hc =>
      injection h with hh
      have h₁ := congrArg Prod.fst hh
      have h₂ := congrArg Prod.snd hh
      simp only at h₁ h₂
      rw [h₁,h₂,atRank_rank,atRank_rank] at hc
      exact ⟨hc,by simp [← h₁, ← h₂]⟩
    next => contradiction
  · rintro ⟨hh,hr⟩
    have hi : (rank arcs wants a).val < N-1 := by have := (rank arcs wants b).isLt; omega
    let i : Fin (N-1) := ⟨(rank arcs wants a).val,hi⟩
    refine ⟨i,?_⟩
    have h₁ : (⟨i.val, by have := i.isLt; omega⟩ : Fin N) = rank arcs wants a := rfl
    have h₂ : (⟨i.val+1, by have := i.isLt; omega⟩ : Fin N) = rank arcs wants b := Fin.ext hr
    simp [h₁,h₂,hh]

theorem splitPairs_mem_iff {a b : P} :
    (rank arcs wants a,rank arcs wants b) ∈ splitPairs arcs wants ↔ splitEdge arcs wants a b := by
  simp only [splitPairs,List.mem_append,localPairs_mem_iff,splitEdge,List.mem_map,List.mem_finRange,true_and]
  apply or_congr_right
  constructor
  · rintro ⟨i,h⟩
    have hi := congrArg Prod.fst h
    have hj := congrArg Prod.snd h
    exact ⟨i, by simpa using (congrArg (atRank arcs wants) hi).symm,
      by simpa using (congrArg (atRank arcs wants) hj).symm⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨i,rfl⟩

#print axioms splitPairs_mem_iff
#print axioms splitPairs_size

end CF1399F.Layered.Ports


namespace CF1399F.Layered.Ports
variable {n m q : Nat}
variable (arcs : Fin m → Fin n × Fin n) (wants : Fin q → Fin n × Fin n)
local notation "P" => Port n (m+q)
local notation "N" => n+2*(m+q)

theorem localPairs_nodup : (localPairs arcs wants).Nodup := by
  unfold localPairs
  change List.Pairwise (· ≠ ·) _
  rw [List.pairwise_filterMap]
  refine (List.nodup_finRange (N-1)).imp ?_
  intro a b h ab h₁ ab' h₂ he
  subst ab'
  dsimp only at h₁ h₂
  split at h₁ <;> split at h₂
  all_goals try contradiction
  injection h₁ with e₁
  injection h₂ with e₂
  have g := congrArg (fun x : Fin N × Fin N => x.1.val) (e₁.trans e₂.symm)
  exact h (Fin.ext g)

theorem splitPairs_nodup
    (hord : ∀ i : Fin m, (arcs i).1.val < (arcs i).2.val) :
    (splitPairs arcs wants).Nodup := by
  rw [splitPairs,List.nodup_append]
  refine ⟨localPairs_nodup arcs wants, ?_, ?_⟩
  · change List.Pairwise (· ≠ ·) _
    rw [List.pairwise_map]
    refine (List.nodup_finRange m).imp ?_
    intro a b h h₁
    have e := congrArg Prod.fst h₁
    have e₁ := congrArg (atRank arcs wants) e
    simp only [atRank_rank,Port.departure.injEq] at e₁
    exact h (Fin.ext (by
      simpa only [oldId] using congrArg (fun x : Fin (m+q) => x.val) e₁))
  · intro a ha b hb hex
    subst a
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    have hh := ((localPairs_mem_iff arcs wants).mp ha).1
    simp only [home_old_departure,home_old_arrival] at hh
    exact (Nat.ne_of_lt (hord i)) (congrArg Fin.val hh)

#print axioms splitPairs_nodup

end CF1399F.Layered.Ports
