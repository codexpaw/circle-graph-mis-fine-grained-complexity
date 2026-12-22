import CF1399F.Charge
import CF1399F.Trace

namespace CF1399F

variable {n m q : Nat} (I : Input n m q)

theorem Input.selected_path (c : Bool) {xs : List (ArcId m q)} (hx : Independent I c xs)
    (hn : baseline n q c+1 ≤ xs.length) :
    ∃ j : Fin q, ∃ es : List (EdgeId m q),
      Trace I.src I.dst (source j) (terminal n j) es ∧
      (∀ e ∈ es, .real e ∈ xs) := by
  obtain ⟨j,hg,_⟩ := ((I.quota c hx).2 hn).1
  have walk :
      ∀ fuel v, terminal n j-v ≤ fuel →
        source j ≤ v → v ≤ terminal n j → (¬ (ArcId.anchor (m:=m) (q:=q) v) ∈ xs) →
        ∃ es : List (EdgeId m q), Trace I.src I.dst v (terminal n j) es ∧
          (∀ e ∈ es, .real e ∈ xs) := by
    intro fuel
    induction fuel with
    | zero =>
      intro v he _ hv _
      refine ⟨[],?_,by simp⟩
      change v=terminal n j
      omega
    | succ f ih =>
      intro v hSize hv0 hv1 hanchor
      by_cases hEq : v=terminal n j
      · exact ⟨[],hEq,by simp⟩
      · have hlt : v < terminal n j := by omega
        obtain ⟨e,he,hs⟩ := I.packed_main_route_choice c hx j hg hv0 hlt hn hanchor
        have hsrc := I.edge_up e
        have hdst : I.dst e ≤ terminal n j := by
          apply Nat.le_of_not_lt
          intro h
          exact hx.2.2 _ hg _ he (I.gate_true_exits_cross c false j e
            (by simpa [hs] using hv0) (by simpa [hs] using hlt) h)
        have hv2 : source j ≤ I.dst e := by omega
        have hf : terminal n j-I.dst e ≤ f := by omega
        have hnext : ¬ ArcId.anchor (I.dst e) ∈ xs := fun h =>
          hx.2.2 _ he _ h (I.real_enters_anchor c e)
        obtain ⟨es,ht,hm⟩ := ih _ hf hv2 hdst hnext
        refine ⟨e::es,⟨hs,ht⟩,?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl|hk
        · exact he
        · exact hm k hk
  have hanchor : ¬ ArcId.anchor (source j) ∈ xs := fun h =>
    hx.2.2 _ hg _ h (I.gate_source_anchor_cross c false j)
  obtain ⟨es,ht,hm⟩ := walk (terminal n j) _ (Nat.sub_le ..) (Nat.le_refl _)
    (Nat.le_of_lt (source_lt_terminal (n:=n) j j)) hanchor
  exact ⟨j,es,ht,hm⟩

theorem Input.decode_selected (c : Bool) {xs : List (ArcId m q)}
    (hx : Independent I c xs) (hn : baseline n q c+1 ≤ xs.length) :
    ∃ j : Fin q, ∃ es : List (Fin m),
      OrigTrace I (I.demands j).1 (I.demands j).2 es ∧
      (∀ e ∈ es, .real (.original e) ∈ xs) := by
  obtain ⟨j,es,ht,hm⟩ := I.selected_path c hx hn
  refine ⟨j,es.filterMap EdgeId.eraseAux,trace_project I j ht,?_⟩
  intro i hi
  obtain ⟨e,he,hh⟩ := List.mem_filterMap.mp hi
  cases e with
  | original k =>
    simp [EdgeId.eraseAux] at hh
    subst k
    exact hm _ he
  | enter k | exit k => simp [EdgeId.eraseAux] at hh

end CF1399F
