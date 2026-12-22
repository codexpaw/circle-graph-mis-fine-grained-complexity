import CF1399F.Types

namespace CF1399F

variable {n m q : Nat} (I : Input n m q)
open ArcId

theorem Input.src_original_region (e : EdgeId m q) :
    I.src e < q+n := by
  cases e <;> simp [Input.src, source] <;> omega

theorem Input.anchor_pair_safe (c : Bool) (v w : Nat) :
    ¬ I.cross c (.anchor v) (.anchor w) := by
  simp [Input.cross, Input.left, Input.right, Before] <;> omega

theorem Input.real_enters_anchor (c : Bool) (e : EdgeId m q) :
    I.cross c (.real e) (.anchor (I.dst e)) := by
  have hu := I.edge_up e
  simp [Input.cross, Input.left, Input.right, Before, hu]

theorem Input.real_exits_anchor (c : Bool) (e : EdgeId m q) :
    I.cross c (.real e) (.anchor (I.src e)) := by
  have hu := I.edge_up e
  simp [Input.cross, Input.left, Input.right, Before, hu]

theorem Input.real_other_anchor_safe (c : Bool) (e : EdgeId m q) {v : Nat}
    (hs : v ≠ I.src e) (ht : v ≠ I.dst e) :
    ¬ I.cross c (.real e) (.anchor v) := by
  simp [Input.cross, Input.left, Input.right, Before]
  omega

theorem Input.real_chain_safe (c : Bool) (e f : EdgeId m q)
    (h : I.dst e ≤ I.src f) :
    ¬ I.cross c (.real e) (.real f) := by
  have he := I.edge_up e
  have hf := I.edge_up f
  simp [Input.cross, Input.left, Input.right, Before]
  omega

theorem Input.real_same_source_cross (c : Bool) {e f : EdgeId m q}
    (h : I.src e = I.src f) (hneq : e ≠ f) : I.cross c (.real e) (.real f) := by
  have he := I.edge_up e
  have hf := I.edge_up f
  have hi : e.index ≠ f.index := fun z => hneq (EdgeId.index_inj z)
  simp [Input.cross, Input.left, Input.right, Before, h]
  omega

theorem Input.dummy_anchor_cross (c : Bool) {v : Nat} (h : v < blocks n q) :
    I.cross c (.dummy v) (.anchor v) := by
  cases c <;> by_cases ht : q+n ≤ v
  all_goals simp [Input.cross, Input.left, Input.right, Before, tailStartBand, ht, h]

theorem Input.dummy_other_anchor_safe (c : Bool) {v w : Nat}
    (hw : w < blocks n q) (hne : v ≠ w) :
    ¬ I.cross c (.dummy v) (.anchor w) := by
  cases c <;> by_cases ht : q+n ≤ v
  all_goals simp [Input.cross, Input.left, Input.right, Before, tailStartBand, ht]
  all_goals omega

theorem Input.real_dummy_cross (c : Bool) (e : EdgeId m q) :
    I.cross c (.real e) (.dummy (I.src e)) := by
  have hs := I.src_original_region e
  have hu := I.edge_up e
  have hd := I.dst_bound e
  have hnot : ¬ q+n ≤ I.src e := by omega
  cases c <;> simp [Input.cross, Input.left, Input.right, Before, tailStartBand,
                    hu, hd, hnot]

theorem Input.real_then_terminal_dummy_safe (e : EdgeId m q) {v : Nat}
    (h : I.dst e ≤ v) (_hv : v < blocks n q) :
    ¬ I.cross false (.real e) (.dummy v) := by
  have hu := I.edge_up e
  have hd := I.dst_bound e
  simp [Input.cross, Input.left, Input.right, Before, tailStartBand, hd]
  omega

theorem Input.gate_families_cross (c : Bool) {j k : Fin q} (hj : j ≠ k)
    (b b' : Bool) : I.cross c (.selector j b) (.selector k b') := by
  have hne : j.val ≠ k.val := fun hh => hj (Fin.ext hh)
  have h0 := source_lt_terminal (n := n) j k
  have h1 := source_lt_terminal (n := n) k j
  cases b <;> cases b' <;>
    simp [Input.cross, Input.left, Input.right, Before, source, terminal] at *
  all_goals omega

theorem Input.gates_nested (c : Bool) (j : Fin q) :
    ¬ I.cross c (.selector j false) (.selector j true) := by
  simp [Input.cross, Input.left, Input.right, Before]

theorem Input.gate_source_anchor_cross (c b : Bool) (j : Fin q) :
    I.cross c (.selector j b) (.anchor (source j)) := by
  have h := source_lt_terminal (n := n) j j
  cases b <;> simp [Input.cross, Input.left, Input.right, Before, h]

theorem Input.gate_target_anchor_cross (c b : Bool) (j : Fin q) :
    I.cross c (.selector j b) (.anchor (terminal n j)) := by
  have h := source_lt_terminal (n := n) j j
  cases b <;> simp [Input.cross, Input.left, Input.right, Before, h]

theorem Input.gate_other_anchor_safe (c b : Bool) (j : Fin q) {v : Nat}
    (h0 : v ≠ source j) (h1 : v ≠ terminal n j) :
    ¬ I.cross c (.selector j b) (.anchor v) := by
  cases b <;> simp [Input.cross, Input.left, Input.right, Before] <;> omega

theorem Input.gate_inner_dummy_cross (c b : Bool) (j : Fin q) {x : Nat}
    (h0 : source j ≤ x) (h1 : x < terminal n j) :
    I.cross c (.selector j b) (.dummy x) := by
  have ht := terminal_bound (n := n) j
  cases c <;> cases b <;> by_cases hx : q+n ≤ x
  all_goals simp [Input.cross, Input.left, Input.right, Before, tailStartBand, hx, h1, ht]
  all_goals omega

theorem Input.gate_compact_target_dummy_cross (b : Bool) (j : Fin q) :
    I.cross true (.selector j b) (.dummy (terminal n j)) := by
  have h := source_lt_terminal (n := n) j j
  have ht := terminal_bound (n := n) j
  have hge : q+n ≤ terminal n j := by simp [terminal]
  cases b <;> simp [Input.cross, Input.left, Input.right, Before, tailStartBand, hge, h, ht]

theorem Input.gate_old_target_dummy_safe (b : Bool) (j : Fin q) :
    ¬ I.cross false (.selector j b) (.dummy (terminal n j)) := by
  have h := source_lt_terminal (n := n) j j
  have ht := terminal_bound (n := n) j
  cases b <;> simp [Input.cross, Input.left, Input.right, Before, tailStartBand, h, ht] <;> omega
theorem Input.gate_true_inside_safe (c b : Bool) (j : Fin q) (e : EdgeId m q)
    (h0 : source j ≤ I.src e) (h1 : I.dst e ≤ terminal n j) :
    ¬ I.cross c (.selector j b) (.real e) := by
  cases b <;> simp [Input.cross, Input.left, Input.right, Before] <;> omega

theorem Input.gate_true_exits_cross (c b : Bool) (j : Fin q) (e : EdgeId m q)
    (h0 : source j ≤ I.src e) (h1 : I.src e < terminal n j)
    (h2 : terminal n j < I.dst e) :
    I.cross c (.selector j b) (.real e) := by
  cases b <;> simp [Input.cross, Input.left, Input.right, Before, h1, h2] <;> omega

theorem Input.gate_private_own_cross (c b : Bool) (j : Fin q) :
    I.cross c (.selector j b) (.privateAnchor j) := by
  have h := source_lt_terminal (n := n) j j
  cases b <;> simp [Input.cross, Input.left, Input.right, Before, h]

theorem Input.gate_private_other_safe (c b : Bool) {j k : Fin q} (hk : j ≠ k) :
    ¬ I.cross c (.selector j b) (.privateAnchor k) := by
  have hne : j.val ≠ k.val := fun hh => hk (Fin.ext hh)
  have h := source_lt_terminal (n := n) k j
  cases b <;> simp [Input.cross, Input.left, Input.right, Before, h]
  all_goals unfold source at *
  all_goals omega

theorem Input.anchor_private_safe (c : Bool) (v : Nat) (j : Fin q) :
    ¬ I.cross c (.anchor v) (.privateAnchor j) := by
  simp [Input.cross, Input.left, Input.right, Before] <;> omega

theorem Input.private_pair_safe (c : Bool) (j k : Fin q) :
    ¬ I.cross c (.privateAnchor j) (.privateAnchor k) := by
  simp [Input.cross, Input.left, Input.right, Before] <;> omega

theorem Input.real_private_safe (c : Bool) (e : EdgeId m q) (j : Fin q) :
    ¬ I.cross c (.real e) (.privateAnchor j) := by
  simp [Input.cross, Input.left, Input.right, Before] <;> omega

theorem Input.dummy_private_safe (c : Bool) (v : Nat) (j : Fin q) :
    ¬ I.cross c (.dummy v) (.privateAnchor j) := by
  have hs := source_bound (n := n) j
  cases c <;> by_cases ht : q+n ≤ v
  all_goals simp [Input.cross, Input.left, Input.right, Before, tailStartBand, ht]
  all_goals omega

theorem Input.self_safe (c : Bool) (a : ArcId m q) : ¬ I.cross c a a := by
  unfold Input.cross
  intro h
  rcases h with h | h
  all_goals
    have hx := h.1
    unfold Before at hx
    omega

end CF1399F
