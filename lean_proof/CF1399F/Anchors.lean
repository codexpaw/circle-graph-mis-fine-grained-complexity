import CF1399F.Geometry
import CF1399F.Quota

namespace CF1399F
variable {n m q : Nat} (I : Input n m q)

def ArcId.IsAnchor : ArcId m q → Prop
  | .anchor _ => True
  | _ => False

theorem Input.real_anchor_incidence (c : Bool) (e : EdgeId m q) (v : Nat)
    (h : I.cross c (.real e) (.anchor v)) :
    v = I.src e ∨ v = I.dst e := by
  by_cases hs : v = I.src e
  · exact Or.inl hs
  by_cases ht : v = I.dst e
  · exact Or.inr ht
  exact False.elim (I.real_other_anchor_safe c e hs ht h)

theorem Input.selector_anchor_incidence (c b : Bool) (j : Fin q) (v : Nat)
    (h : I.cross c (.selector j b) (.anchor v)) :
    v = source j ∨ v = terminal n j := by
  by_cases hs : v = source j
  · exact Or.inl hs
  by_cases ht : v = terminal n j
  · exact Or.inr ht
  exact False.elim (I.gate_other_anchor_safe c b j hs ht h)

theorem Input.dummy_anchor_incidence (c : Bool) (v w : Nat) (hw : w < blocks n q)
    (h : I.cross c (.dummy v) (.anchor w)) : v = w := by
  by_cases he : v = w
  · exact he
  exact False.elim (I.dummy_other_anchor_safe c hw he h)

/-- Every compact non-anchor chord crosses at most two main anchors. -/
theorem Input.compact_nonanchor_degree (a : ArcId m q) (ha : Valid n true a)
    (xs : List Nat) (hn : xs.Nodup)
    (hvalid : ∀ v ∈ xs, v < blocks n q)
    (hc : ∀ v ∈ xs, I.cross true a (.anchor v)) : xs.length ≤ 2 := by
  let L := (I.left true a).block
  let R := (I.right a).block
  have incidence : ∀ v ∈ xs, v = L ∨ v = R := by
    intro v hv
    have hv' := hvalid v hv
    have h := hc v hv
    cases a with
    | anchor w => exact False.elim (I.anchor_pair_safe true w v h)
    | dummy w => exact Or.inl (I.dummy_anchor_incidence true w v hv' h).symm
    | real e => exact I.real_anchor_incidence true e v h
    | selector j b => exact I.selector_anchor_incidence true b j v h
    | privateAnchor j => simp [Valid] at ha
  let tag (v : Nat) := if v = L then 0 else 1
  apply quota_length xs tag 2 hn
  · intro a ha b hb he
    rcases incidence a ha with h₁ | h₁ <;> rcases incidence b hb with h₂ | h₂
    all_goals simp_all [tag]
  · intro a ha
    dsimp [tag]
    split <;> omega

private theorem Input.dst_not_source (e : EdgeId m q) : q ≤ I.dst e := by
  cases e <;> simp [Input.dst, terminal] <;> omega

private theorem selector_same_block {j k : Fin q} {v : Nat}
    (hj : v = source j ∨ v = terminal n j)
    (hk : v = source k ∨ v = terminal n k) : j = k := by
  apply Fin.ext
  unfold source terminal at *
  omega

/-- Anchor incidence uses only the literal end blocks. The supplied degree-two
tags are local to this block, with no restrictions on non-anchor intersections. -/
theorem Input.compact_anchor_degree (x : Nat) (hx : x < blocks n q)
    (xs : List (ArcId m q)) (hn : xs.Nodup)
    (hvalid : ∀ a ∈ xs, Valid n true a)
    (hnonanchor : ∀ a ∈ xs, ¬ a.IsAnchor)
    (hcross : ∀ a ∈ xs, I.cross true a (.anchor x))
    (outTag inTag : EdgeId m q → Fin 2)
    (hout : ∀ e f, I.src e = x → I.src f = x → outTag e = outTag f → e = f)
    (hin : ∀ e f, I.dst e = x → I.dst f = x → inTag e = inTag f → e = f) :
    xs.length ≤ 5 := by
  let tag (a : ArcId m q) : Nat :=
    match a with
    | .real e => if I.src e = x then (outTag e).val else 2 + (inTag e).val
    | .selector _ b => (if x < q then 2 else 0) + (if b then 1 else 0)
    | .dummy _ => 4
    | _ => 5
  have hreal : ∀ e, ArcId.real e ∈ xs → x = I.src e ∨ x = I.dst e :=
    fun e he => I.real_anchor_incidence true e x (hcross _ he)
  have hdummy : ∀ v, ArcId.dummy v ∈ xs → v = x :=
    fun v hv => I.dummy_anchor_incidence true v x hx (hcross _ hv)
  have hgate : ∀ j b, ArcId.selector j b ∈ xs → x = source j ∨ x = terminal n j :=
    fun j b h => I.selector_anchor_incidence true b j x (hcross _ h)
  have realRange : ∀ e, (outTag e).val < 2 ∧ (inTag e).val < 2 ∧
      q ≤ I.dst e ∧ I.src e < q+n :=
    fun e => ⟨(outTag e).isLt, (inTag e).isLt, I.dst_not_source e, I.src_original_region e⟩
  apply quota_length xs tag 5 hn
  · intro a ha b hb he
    have hna := hnonanchor a ha
    have hnb := hnonanchor b hb
    have hva := hvalid a ha
    have hvb := hvalid b hb
    cases a <;> cases b
    all_goals simp [ArcId.IsAnchor, Valid, tag] at hna hnb hva hvb he ⊢
    all_goals try (first | contradiction | omega)
    case selector.dummy =>
      rename_i j b v
      cases b <;> by_cases ht : x < q <;> simp [ht] at he
    all_goals
      first
      | (rename_i v w
         exact (hdummy v ha).trans (hdummy w hb).symm)
      | (rename_i e f
         obtain ⟨he₁,he₂,_,_⟩ := realRange e
         obtain ⟨hf₁,hf₂,_,_⟩ := realRange f
         rcases hreal e ha with hs | hd <;> rcases hreal f hb with hs' | hd'
         all_goals by_cases h₁ : I.src e = x <;> by_cases h₂ : I.src f = x
         all_goals simp [h₁,h₂] at he
         all_goals try omega
         all_goals first
           | exact hout e f h₁ h₂ (Fin.ext (by omega))
           | exact hin e f hd.symm hd'.symm (Fin.ext (by omega)))
      | (rename_i j u k v
         have hh := selector_same_block (n := n) (hgate j u ha) (hgate k v hb)
         cases u <;> cases v <;> simp_all)
      | (rename_i e j b
         have h₃ := hreal e ha
         have h₄ := hgate j b hb
         obtain ⟨he₁,he₂,he₃,he₄⟩ := realRange e
         unfold source terminal at h₄
         have hj := j.isLt
         cases b <;> by_cases hs : I.src e = x <;> by_cases ht : x < q <;> simp [hs,ht] at he <;> omega)
      | (rename_i j b e
         have h₃ := hreal e hb
         have h₄ := hgate j b ha
         obtain ⟨he₁,he₂,he₃,he₄⟩ := realRange e
         unfold source terminal at h₄
         have hj := j.isLt
         cases b <;> by_cases hs : I.src e = x <;> by_cases ht : x < q <;> simp [hs,ht] at he <;> omega)
      | (rename_i e; obtain ⟨he₁,he₂,_,_⟩ := realRange e
         by_cases h : I.src e = x <;> simp [h] at he <;> omega)
      | (rename_i e v; obtain ⟨he₁,he₂,_,_⟩ := realRange e
         by_cases h : I.src e = x <;> simp [h] at he <;> omega)
      | (rename_i j b; cases b <;> by_cases ht : x < q <;> simp [ht] at he)
      | (rename_i j b v; cases b <;> by_cases ht : x < q <;> simp [ht] at he)
  · intro a ha
    have hn := hnonanchor a ha
    have hv := hvalid a ha
    cases a
    all_goals simp [ArcId.IsAnchor, Valid, tag] at hn hv ⊢
    all_goals try contradiction
    all_goals first | omega | (split <;> omega) | (split <;> split <;> omega)

theorem Input.compact_nonanchor_meets_anchor (a : ArcId m q)
    (hv : Valid n true a) (hna : ¬ a.IsAnchor) :
    ∃ x < blocks n q, I.cross true a (.anchor x) := by
  cases a with
  | anchor x => exact False.elim (hna True.intro)
  | privateAnchor j => simp [Valid] at hv
  | dummy x => exact ⟨x,hv,I.dummy_anchor_cross true hv⟩
  | real e => exact ⟨I.src e, I.src_bound e, I.real_exits_anchor true e⟩
  | selector j b => exact ⟨source j,source_bound j,I.gate_source_anchor_cross true b j⟩

#print axioms Input.compact_nonanchor_degree
#print axioms Input.compact_anchor_degree
#print axioms Input.compact_nonanchor_meets_anchor

end CF1399F

