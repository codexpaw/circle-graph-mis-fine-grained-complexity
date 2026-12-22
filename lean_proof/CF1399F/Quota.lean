import Std

namespace CF1399F

private theorem quota_map_nodup {α β : Type} (f : α → β) (xs : List α)
    (hn : xs.Nodup)
    (hi : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := List.nodup_cons.mp hn
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
      have hax := hi a (by simp [ha]) x (by simp) he
      exact hh.1 (hax ▸ ha)
    · exact ih hh.2 (by
        intro a ha b hb he
        exact hi a (by simp [ha]) b (by simp [hb]) he)

theorem quota_length {α : Type} (xs : List α) (f : α → Nat)
    (L : Nat) (hn : xs.Nodup)
    (hi : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b)
    (hb : ∀ a ∈ xs, f a < L) :
    xs.length ≤ L := by
  have h : (xs.map f).length ≤ (List.range L).length :=
    (quota_map_nodup f xs hn hi).length_le_of_subset (by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      exact List.mem_range.mpr (hb a ha))
  simpa using h

/-- At most one gate family can occupy the extra place. At the upper
threshold all base slots are occupied and the gate pair is unique. -/
theorem quota_saturation {α ι : Type} (xs : List α) (slot : α → Nat)
    (gate : ι → Bool → α) (B : Nat)
    (hn : xs.Nodup)
    (bound : ∀ a ∈ xs, slot a < B)
    (collision : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → slot a = slot b →
      ∃ j, (a = gate j false ∧ b = gate j true) ∨
        (a = gate j true ∧ b = gate j false))
    (family : ∀ j k u v, gate j u ∈ xs → gate k v ∈ xs → j = k) :
    xs.length ≤ B + 1 ∧
      (B + 1 ≤ xs.length →
        (∃ j, gate j false ∈ xs ∧ gate j true ∈ xs ∧
          ∀ k, gate k false ∈ xs → gate k true ∈ xs → k = j) ∧
        ∀ s < B, ∃ a ∈ xs, slot a = s) := by
  classical
  let paired (a : α) := ∃ j, gate j false ∈ xs ∧ gate j true ∈ xs ∧ a = gate j true
  let charge (a : α) := if paired a then B else slot a
  have hc : ∀ a ∈ xs, charge a < B + 1 := by
    intro a ha
    have h := bound a ha
    dsimp [charge]
    split <;> omega
  have injectiveOn : ∀ a ∈ xs, ∀ b ∈ xs, charge a = charge b → a = b := by
    intro a ha b hb he
    by_cases hpa : paired a <;> by_cases hpb : paired b
    · obtain ⟨j, _, hja, haj⟩ := hpa
      obtain ⟨k, _, hkb, hbk⟩ := hpb
      have hjk := family j k true true hja hkb
      subst k
      exact haj.trans hbk.symm
    · have hs := bound b hb
      simp [charge, hpa, hpb] at he
      omega
    · have hs := bound a ha
      simp [charge, hpa, hpb] at he
      omega
    · have hs : slot a = slot b := by simpa [charge, hpa, hpb] using he
      apply Classical.byContradiction
      intro hne
      obtain ⟨j, hj⟩ := collision a ha b hb hne hs
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpb ⟨j, ha, hb, rfl⟩
      · exact hpa ⟨j, hb, ha, rfl⟩
  refine ⟨quota_length xs charge (B+1) hn injectiveOn hc, ?_⟩
  intro hfull
  have allCharges : ∀ s < B+1, ∃ a ∈ xs, charge a = s := by
    intro s hs
    apply Classical.byContradiction
    intro no
    have avoid : ∀ a ∈ xs, charge a ≠ s := by
      intro a ha he
      exact no ⟨a, ha, he⟩
    let compress (k : Nat) := if k < s then k else k - 1
    have hsmall := quota_length xs (fun a => compress (charge a)) B hn (by
      intro a ha b hb he
      apply injectiveOn a ha b hb
      have hna := avoid a ha
      have hnb := avoid b hb
      dsimp [compress] at he
      split at he <;> split at he <;> omega) (by
      intro a ha
      have hca := hc a ha
      have hna := avoid a ha
      dsimp [compress]; split <;> omega)
    omega
  obtain ⟨a, ha, hca⟩ := allCharges B (by omega)
  have p : paired a := by
    apply Classical.byContradiction
    intro h
    have hlt := bound a ha
    simp [charge, h] at hca
    omega
  obtain ⟨j, hjf, hjt, _⟩ := p
  constructor
  · exact ⟨j, hjf, hjt, fun k hk _ => family k j false false hk hjf⟩
  · intro s hs
    obtain ⟨a, ha, he⟩ := allCharges s (by omega)
    have np : ¬ paired a := by
      intro hp
      simp [charge, hp] at he
      omega
    exact ⟨a, ha, by simpa [charge, np] using he⟩


private theorem quota_filter_parts {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter fun a => !(p a)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> simp [hp] <;> omega

/-- If the removed vertices are a nodup subset of all vertices, filtering out
exactly those vertices decreases the size by their number. -/
theorem quota_filter_complement {α : Type} [DecidableEq α] (all removed : List α)
    (ha : all.Nodup) (hr : removed.Nodup) (hs : ∀ a ∈ removed, a ∈ all) :
    (all.filter fun a => !decide (a ∈ removed)).length + removed.length = all.length := by
  let p (a : α) := decide (a ∈ removed)
  have h1 : (all.filter p).length ≤ removed.length :=
    (ha.sublist List.filter_sublist).length_le_of_subset (by
      intro a h
      have hp := (List.mem_filter.mp h).2
      simpa [p] using hp)
  have h2 : removed.length ≤ (all.filter p).length :=
    hr.length_le_of_subset (by
      intro a he
      exact List.mem_filter.mpr ⟨hs a he, by simpa [p] using he⟩)
  have hp := quota_filter_parts p all
  change (all.filter fun a => !(p a)).length + removed.length = all.length
  omega

#print axioms quota_saturation
#print axioms quota_length
#print axioms quota_filter_complement

end CF1399F

