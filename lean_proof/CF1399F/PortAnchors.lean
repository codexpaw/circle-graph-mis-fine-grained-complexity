import CF1399F.LayeredBridge
import CF1399F.Anchors


namespace CF1399F.Layered.Ports
variable {n m q : Nat} (I : Input n m q)
local notation "N" => n+2*(m+q)
def portEdgeCount : Nat := (splitPairs I.edges I.demands).length
local notation "A" => AugPort n (m+q) q

def aCode : A → Nat
  | .source j => source j
  | .middle p => q+(rank I.edges I.demands p).val
  | .target j => terminal N j

theorem aCode_inj {a b : A} (h : aCode I a = aCode I b) : a=b := by
  cases a <;> cases b <;>
    simp only [aCode,source,terminal,AugPort.source.injEq,AugPort.middle.injEq,AugPort.target.injEq] at *
  all_goals first
    | exact Fin.ext h
    | apply Fin.ext; omega
    | rename_i a b
      have h₁ : rank I.edges I.demands a = rank I.edges I.demands b := Fin.ext (by omega)
      simpa using congrArg (atRank I.edges I.demands) h₁
    | rename_i a b; have := a.isLt; have := b.isLt; omega
    | rename_i a b; have := a.isLt; have := (rank I.edges I.demands b).isLt; omega
    | rename_i a b; have := b.isLt; have := (rank I.edges I.demands a).isLt; omega

def aSrc : EdgeId (portEdgeCount I) q → A
  | .original i => .middle (atRank I.edges I.demands ((splitInput I).edges i).1)
  | .enter j => .source j
  | .exit j => .middle (.departure (wantId j))

def aDst : EdgeId (portEdgeCount I) q → A
  | .original i => .middle (atRank I.edges I.demands ((splitInput I).edges i).2)
  | .enter j => .middle (.arrival (wantId j))
  | .exit j => .target j

@[simp] theorem aCode_src (e : EdgeId (portEdgeCount I) q) : aCode I (aSrc I e) = (splitInput I).src e := by
  cases e <;> simp [aSrc,aCode,Input.src,splitInput]

@[simp] theorem aCode_dst (e : EdgeId (portEdgeCount I) q) : aCode I (aDst I e) = (splitInput I).dst e := by
  cases e <;> simp [aDst,aCode,Input.dst,splitInput]

theorem augEdge_actual (e : EdgeId (portEdgeCount I) q) :
    augSplitEdge I.edges I.demands (aSrc I e) (aDst I e) := by
  cases e with
  | original i =>
    let a := atRank I.edges I.demands ((splitInput I).edges i).1
    let b := atRank I.edges I.demands ((splitInput I).edges i).2
    have h : splitEdge I.edges I.demands a b :=
      (splitInput_edges_iff I a b).mp (by
        simp only [a,b,rank_atRank]; exact ⟨i,rfl,rfl⟩)
    rcases h with h | ⟨j,h₁,h₂⟩
    · exact Or.inl h
    · exact Or.inr ⟨Tag.original j,congrArg AugPort.middle h₁,congrArg AugPort.middle h₂⟩
  | enter j => exact Or.inr ⟨Tag.source j,rfl,rfl⟩
  | exit j => exact Or.inr ⟨Tag.target j,rfl,rfl⟩

theorem augEdge_pair_inj {e f : EdgeId (portEdgeCount I) q}
    (hs : aSrc I e = aSrc I f) (ht : aDst I e = aDst I f) : e=f := by
  cases e <;> cases f <;>
    simp only [aSrc,aDst,AugPort.source.injEq,AugPort.target.injEq,AugPort.middle.injEq,
      reduceCtorEq,EdgeId.enter.injEq,EdgeId.exit.injEq, EdgeId.original.injEq] at *
  · have h₁ := congrArg (rank I.edges I.demands) hs
    have h₂ := congrArg (rank I.edges I.demands) ht
    simp only [rank_atRank] at h₁ h₂
    apply Fin.ext
    let lst := splitPairs I.edges I.demands
    rename_i i j
    have hh : lst[i.val]'(i.isLt) = lst[j.val]'(j.isLt) := Prod.ext h₁ h₂
    have he := congrArg (fun a => lst.idxOf a) hh
    have hn : lst.Nodup := splitPairs_nodup I.edges I.demands I.ordered
    rw [hn.idxOf_getElem i.val i.isLt, hn.idxOf_getElem j.val j.isLt] at he
    exact he
  · exact hs
  · exact ht

theorem enumerated_out_two (v : Nat) :
    AtMostTwo (fun e : EdgeId (portEdgeCount I) q => (splitInput I).src e = v) := by
  intro a b c ha hb hc
  have h₁ : aSrc I b = aSrc I a := aCode_inj I (by simp [ha,hb])
  have h₂ : aSrc I c = aSrc I a := aCode_inj I (by simp [ha,hc])
  have e₂ := augEdge_actual I b
  have e₃ := augEdge_actual I c
  rw [h₁] at e₂
  rw [h₂] at e₃
  rcases (aug_degree_two I.edges I.demands (aSrc I a)).1 _ _ _
    (augEdge_actual I a) e₂ e₃ with h | h | h
  · exact Or.inl (augEdge_pair_inj I h₁.symm h)
  · exact Or.inr (Or.inl (augEdge_pair_inj I h₂.symm h))
  · exact Or.inr (Or.inr (augEdge_pair_inj I (h₁.trans h₂.symm) h))

theorem enumerated_in_two (v : Nat) :
    AtMostTwo (fun e : EdgeId (portEdgeCount I) q => (splitInput I).dst e = v) := by
  intro a b c ha hb hc
  have h₁ : aDst I b = aDst I a := aCode_inj I (by simp [ha,hb])
  have h₂ : aDst I c = aDst I a := aCode_inj I (by simp [ha,hc])
  have e₂ := augEdge_actual I b
  have e₃ := augEdge_actual I c
  rw [h₁] at e₂
  rw [h₂] at e₃
  rcases (aug_degree_two I.edges I.demands (aDst I a)).2 _ _ _
    (augEdge_actual I a) e₂ e₃ with h | h | h
  · exact Or.inl (augEdge_pair_inj I h h₁.symm)
  · exact Or.inr (Or.inl (augEdge_pair_inj I h h₂.symm))
  · exact Or.inr (Or.inr (augEdge_pair_inj I h (h₁.trans h₂.symm)))

#print axioms enumerated_out_two
#print axioms enumerated_in_two

end CF1399F.Layered.Ports


namespace CF1399F.Layered.Ports

/-- An at-most-two predicate admits a two-color injection on its true elements. -/
theorem exists_two_tags {E : Type} (P : E → Prop) (h : AtMostTwo P) :
    ∃ tag : E → Fin 2, ∀ a b, P a → P b → tag a = tag b → a=b := by
  classical
  by_cases he : ∃ a, P a
  · obtain ⟨e,he⟩ := he
    let tag : E → Fin 2 := fun a => if a=e then 0 else 1
    refine ⟨tag,?_⟩
    intro a b ha hb hab
    by_cases h₁ : a=e <;> by_cases h₂ : b=e
    · exact h₁.trans h₂.symm
    · simp [tag,h₁,h₂] at hab
    · simp [tag,h₁,h₂] at hab
    · rcases h e a b he ha hb with he₁ | he₂ | he₃
      · exact False.elim (h₁ he₁.symm)
      · exact False.elim (h₂ he₂.symm)
      · exact he₃
  · exact ⟨fun _ => 0,fun a _ ha _ _ => False.elim (he ⟨a,ha⟩)⟩

variable {n m q : Nat} (I : Input n m q)

/-- Applying the actual port splitter to the compact input bounds the number of
distinct non-anchor chord IDs intersecting each main anchor by five. -/
theorem split_compact_anchor_degree (x : Nat) (hx : x < blocks (n+2*(m+q)) q)
    (xs : List (ArcId (portEdgeCount I) q)) (hn : xs.Nodup)
    (hvalid : ∀ a ∈ xs, Valid (n+2*(m+q)) true a)
    (hnonanchor : ∀ a ∈ xs, ¬ a.IsAnchor)
    (hcross : ∀ a ∈ xs, (splitInput I).cross true a (.anchor x)) : xs.length ≤ 5 := by
  obtain ⟨outTag,hout⟩ := exists_two_tags _ (enumerated_out_two I x)
  obtain ⟨inTag,hin⟩ := exists_two_tags _ (enumerated_in_two I x)
  exact (splitInput I).compact_anchor_degree x hx xs hn hvalid hnonanchor hcross outTag inTag hout hin

#print axioms split_compact_anchor_degree

end CF1399F.Layered.Ports
