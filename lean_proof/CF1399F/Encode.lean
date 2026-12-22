import CF1399F.Geometry
import CF1399F.Trace
import CF1399F.Quota

namespace CF1399F

variable {n m q : Nat} (I : Input n m q)

def Separated (c : Bool) (as bs : List (ArcId m q)) : Prop :=
  ∀ a ∈ as, ∀ b ∈ bs, a ≠ b ∧ ¬ I.cross c a b

theorem indep_append {c : Bool} {as bs : List (ArcId m q)}
    (ha : Independent I c as) (hb : Independent I c bs) (hab : Separated I c as bs) :
    Independent I c (as++bs) := by
  refine ⟨List.nodup_append.mpr ⟨ha.1,hb.1,fun a ah b bh => (hab a ah b bh).1⟩,?_⟩
  refine ⟨?_,?_⟩
  · intro a ah
    rcases List.mem_append.mp ah with h|h
    · exact ha.2.1 _ h
    · exact hb.2.1 _ h
  · intro a ah b bh h
    rcases List.mem_append.mp ah with ha'|ha'
    all_goals rcases List.mem_append.mp bh with hb'|hb'
    · exact ha.2.2 a ha' b hb' h
    · exact (hab a ha' b hb').2 h
    · exact (hab b hb' a ha').2 (Input.cross_symm h)
    · exact hb.2.2 a ha' b hb' h

theorem sep_append {c : Bool} {a b d : List (ArcId m q)}
    (ha : Separated I c a d) (hb : Separated I c b d) :
    Separated I c (a++b) d := by
  intro x hx y hy
  rcases List.mem_append.mp hx with h|h
  · exact ha x h y hy
  · exact hb x h y hy

theorem pairwise_members {T : Type} {R : T → T → Prop}
    (hs : ∀ a b, R a b → R b a) (hr : ∀ a, R a a) {xs : List T}
    (h : xs.Pairwise R) : ∀ a ∈ xs, ∀ b ∈ xs, R a b := by
  induction xs with
  | nil => simp
  | cons e es ih =>
    intro a ha b hb
    have h' := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl|h0
    all_goals rcases List.mem_cons.mp hb with rfl|h1
    · exact hr _
    · exact h'.1 _ h1
    · exact hs _ a (h'.1 a h0)
    · exact ih h'.2 a h0 b h1

def keptMain (n m q : Nat) (removed : List Nat) : List (ArcId m q) :=
  ((List.range (blocks n q)).filter (fun v => !decide (v ∈ removed))).map .anchor

def keptPrivate (m q : Nat) (c : Bool) (removed : Option (Fin q)) : List (ArcId m q) :=
  if c then [] else
    ((List.finRange q).filter (fun j => !decide (some j=removed))).map .privateAnchor

def chosenGates (m : Nat) (j : Fin q) : List (ArcId m q) :=
  [.selector j false,.selector j true]

def lastTail (n m : Nat) (c : Bool) (j : Fin q) : List (ArcId m q) :=
  if c then [] else [.dummy (terminal n j)]

theorem main_members {removed : List Nat} {a : ArcId m q}
    (h : a ∈ keptMain n m q removed) :
    ∃ v, v < blocks n q ∧ v ∉ removed ∧ a=.anchor v := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  have hf := List.mem_filter.mp hv
  exact ⟨v,List.mem_range.mp hf.1,by simpa using hf.2,rfl⟩

theorem private_members {a : ArcId m q} {c : Bool} {r : Option (Fin q)}
    (h : a ∈ keptPrivate m q c r) :
    ∃ k : Fin q, c=false ∧ some k≠r ∧ a=.privateAnchor k := by
  cases c with
  | true => simp [keptPrivate] at h
  | false =>
    change a ∈ ((List.finRange q).filter (fun j => !decide (some j=r))).map ArcId.privateAnchor at h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hf := List.mem_filter.mp hk
    exact ⟨k,rfl,by simpa using hf.2,rfl⟩

theorem gate_members {a : ArcId m q} {j : Fin q}
    (h : a ∈ chosenGates m j) : ∃ b : Bool, a=.selector j b := by
  simp [chosenGates] at h
  rcases h with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem tail_members {a : ArcId m q} {c : Bool} {j : Fin q}
    (h : a ∈ lastTail n m c j) :
    c=false ∧ a=.dummy (terminal n j) := by
  cases c <;> simp_all [lastTail]

theorem main_independent (c : Bool) (removed : List Nat) :
    Independent I c (keptMain n m q removed) := by
  refine ⟨?_,?_,?_⟩
  · apply List.Pairwise.map (R := (· ≠ ·))
    · intro a b hin he
      cases he
      exact hin rfl
    · exact List.Pairwise.filter _ List.nodup_range
  · intro a h
    obtain ⟨v,hv,_,rfl⟩ := main_members h
    exact hv
  · intro a ha b hb
    obtain ⟨v,_,_,rfl⟩ := main_members ha
    obtain ⟨w,_,_,rfl⟩ := main_members hb
    exact I.anchor_pair_safe c v w

theorem private_independent (c : Bool) (r : Option (Fin q)) :
    Independent I c (keptPrivate m q c r) := by
  refine ⟨?_,?_,?_⟩
  · cases c with
    | true => simp [keptPrivate]
    | false =>
      change (((List.finRange q).filter (fun j => !decide (some j=r))).map (ArcId.privateAnchor (m:=m))).Nodup
      apply List.Pairwise.map (R := (· ≠ ·))
      · intro a b hin he
        cases he
        exact hin rfl
      · exact (List.nodup_finRange q).filter _
  · intro a h
    obtain ⟨k,hc,_,rfl⟩ := private_members h
    exact hc
  · intro a ha b hb
    obtain ⟨x,_,_,rfl⟩ := private_members ha
    obtain ⟨y,_,_,rfl⟩ := private_members hb
    exact I.private_pair_safe c x y

theorem gates_independent (c : Bool) (j : Fin q) :
    Independent I c (chosenGates m j) := by
  refine ⟨by simp [chosenGates],?_,?_⟩
  · intro a h
    obtain ⟨b,rfl⟩ := gate_members h
    trivial
  · intro a ha b hb
    obtain ⟨x,rfl⟩ := gate_members ha
    obtain ⟨y,rfl⟩ := gate_members hb
    cases x <;> cases y
    · exact I.self_safe c _
    · exact I.gates_nested c j
    · exact fun h => I.gates_nested c j (Input.cross_symm h)
    · exact I.self_safe c _

theorem tail_independent (c : Bool) (j : Fin q) :
    Independent I c (lastTail n m c j) := by
  refine ⟨by cases c <;> simp [lastTail],?_,?_⟩
  · intro a ha
    obtain ⟨_,rfl⟩ := tail_members ha
    exact terminal_bound j
  · intro a ha b hb
    obtain ⟨_,rfl⟩ := tail_members ha
    obtain ⟨_,rfl⟩ := tail_members hb
    exact I.self_safe c _

theorem chain_independent (c : Bool) {u v : Nat} {es : List (EdgeId m q)}
    (h : Trace I.src I.dst u v es) :
    Independent I c (es.map ArcId.real) := by
  have hp := trace_disjoint I.edge_up h
  refine ⟨?_,?_,?_⟩
  · apply List.Pairwise.map (R := fun a b => I.dst a ≤ I.src b)
    · intro a b h₁ h₂
      have he : a=b := ArcId.real.inj h₂
      subst b
      have ht := I.edge_up a
      omega
    · exact hp
  · intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    trivial
  · intro a ha b hb
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
    have hw := hp.imp (fun hab => I.real_chain_safe c _ _ hab)
    exact pairwise_members (fun x y hxy hyx => hxy (Input.cross_symm hyx))
      (fun _ => I.self_safe c _) hw e he f hf

def anchors (n m q : Nat) (c : Bool) : List (ArcId m q) :=
  keptMain n m q [] ++ keptPrivate m q c none

theorem anchors_independent (c : Bool) :
    Independent I c (anchors n m q c) := by
  apply indep_append I (main_independent I c []) (private_independent I c none)
  intro a ha b hb
  obtain ⟨v,_,_,rfl⟩ := main_members ha
  obtain ⟨k,_,_,rfl⟩ := private_members hb
  exact ⟨by simp,I.anchor_private_safe c v k⟩

@[simp] theorem filter_all_true {α : Type} (xs : List α) :
    xs.filter (fun _ => true) = xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem anchors_length (c : Bool) :
    (anchors n m q c).length=baseline n q c := by
  cases c <;> simp [anchors,keptMain,keptPrivate,baseline]

theorem trace_origin_visited {E : Type} {s t : E→Nat} {u v : Nat} {es : List E}
    (h : Trace s t u v es) : u ∈ es.map s ++ [v] := by
  cases es with
  | nil =>
    change u=v at h
    simp [h]
  | cons e es =>
    have he := h.1
    simp [he]

def witness (c : Bool) (j : Fin q) (es : List (EdgeId m q)) : List (ArcId m q) :=
  (((keptMain n m q (es.map I.src ++ [terminal n j]) ++ es.map ArcId.real) ++
    chosenGates m j) ++ lastTail n m c j) ++ keptPrivate m q c (some j)

theorem witness_length (c : Bool) (j : Fin q) {es : List (EdgeId m q)}
    (h : Trace I.src I.dst (source j) (terminal n j) es) :
    (witness I c j es).length=baseline n q c+1 := by
  let visited := es.map I.src ++ [terminal n j]
  have hn : visited.Nodup := strict_list_nodup (trace_vertices_strict I.edge_up h)
  have hs : visited ⊆ List.range (blocks n q) := by
    intro v hv
    apply List.mem_range.mpr
    rcases List.mem_append.mp hv with hm|ht
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hm
      exact I.src_bound e
    · simp only [List.mem_singleton] at ht
      subst v
      exact terminal_bound j
  have hcount := quota_filter_complement (List.range (blocks n q)) visited List.nodup_range hn hs
  have hc : (keptMain n m q visited).length + es.length + 1 = blocks n q := by
    simpa [keptMain,visited,Nat.add_assoc] using hcount
  have hp := quota_filter_complement (List.finRange q) [j] (List.nodup_finRange q)
    (by simp) (fun _ _ => List.mem_finRange _)
  have hk : (keptPrivate m q false (some j)).length + 1 = q := by
    simpa [keptPrivate] using hp
  change ((((keptMain n m q visited ++ es.map ArcId.real) ++ chosenGates m j) ++
      lastTail n m c j) ++ keptPrivate m q c (some j)).length = baseline n q c+1
  have hk0 : (keptPrivate m q true (some j)).length = 0 := rfl
  cases c <;> simp [baseline,chosenGates,lastTail,hk0] <;> omega

theorem witness_independent (c : Bool) (j : Fin q) {es : List (EdgeId m q)}
    (h : Trace I.src I.dst (source j) (terminal n j) es) :
    Independent I c (witness I c j es) := by
  let vis := es.map I.src ++ [terminal n j]
  let A := keptMain n m q vis
  let P := es.map ArcId.real
  let G := chosenGates m j
  let T := lastTail n m c j
  let K := keptPrivate m q c (some j)
  have hA : Independent I c A := main_independent I c vis
  have hP : Independent I c P := chain_independent I c h
  have hG : Independent I c G := gates_independent I c j
  have hT : Independent I c T := tail_independent I c j
  have hK : Independent I c K := private_independent I c (some j)
  have sr : source j ∈ vis := trace_origin_visited h
  have tg : terminal n j ∈ vis := List.mem_append_right _ (by simp)
  have sAP : Separated I c A P := by
    intro a ha b hb
    obtain ⟨v,_,hv,rfl⟩ := main_members ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
    have he1 : I.src e ∈ vis := List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩)
    have he2 : I.dst e ∈ vis := trace_dst_visited h e he
    have hv1 : v≠I.src e := fun hz => hv (hz.symm ▸ he1)
    have hv2 : v≠I.dst e := fun hz => hv (hz.symm ▸ he2)
    exact ⟨by simp,fun hz => I.real_other_anchor_safe c e hv1 hv2 (Input.cross_symm hz)⟩
  have sAG : Separated I c A G := by
    intro a ha b hb
    obtain ⟨v,_,hv,rfl⟩ := main_members ha
    obtain ⟨d,rfl⟩ := gate_members hb
    have hs : v≠source j := fun hh=>hv (hh.symm ▸ sr)
    have ht : v≠terminal n j := fun hh=>hv (hh.symm ▸ tg)
    exact ⟨by simp,fun hh => I.gate_other_anchor_safe c d j hs ht (Input.cross_symm hh)⟩
  have sAT : Separated I c A T := by
    intro a ha b hb
    obtain ⟨v,hb0,hv,rfl⟩ := main_members ha
    obtain ⟨_,rfl⟩ := tail_members hb
    have ht : terminal n j≠v := fun hh=>hv (hh ▸ tg)
    exact ⟨by simp,fun hh => I.dummy_other_anchor_safe c hb0 ht (Input.cross_symm hh)⟩
  have sAK : Separated I c A K := by
    intro a ha b hb
    obtain ⟨v,_,_,rfl⟩ := main_members ha
    obtain ⟨k,_,_,rfl⟩ := private_members hb
    exact ⟨by simp,I.anchor_private_safe c v k⟩
  have sPG : Separated I c P G := by
    intro a ha b hb
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨d,rfl⟩ := gate_members hb
    obtain ⟨e0,e1⟩ := trace_between I.edge_up h e he
    exact ⟨by simp,fun hh=>I.gate_true_inside_safe c d j e e0 e1 (Input.cross_symm hh)⟩
  have sPT : Separated I c P T := by
    intro a ha b hb
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hc,rfl⟩ := tail_members hb
    obtain ⟨_,e1⟩ := trace_between I.edge_up h e he
    exact ⟨by simp,hc.symm ▸ I.real_then_terminal_dummy_safe e e1 (terminal_bound j)⟩
  have sPK : Separated I c P K := by
    intro a ha b hb
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨k,_,_,rfl⟩ := private_members hb
    exact ⟨by simp,I.real_private_safe c e k⟩
  have sGT : Separated I c G T := by
    intro a ha b hb
    obtain ⟨d,rfl⟩ := gate_members ha
    obtain ⟨hc,rfl⟩ := tail_members hb
    exact ⟨by simp,hc.symm ▸ I.gate_old_target_dummy_safe d j⟩
  have sGK : Separated I c G K := by
    intro a ha b hb
    obtain ⟨d,rfl⟩ := gate_members ha
    obtain ⟨k,_,hk,rfl⟩ := private_members hb
    have hn : j≠k := fun h' => hk (congrArg some h'.symm)
    exact ⟨by simp,I.gate_private_other_safe c d hn⟩
  have sTK : Separated I c T K := by
    intro a ha b hb
    obtain ⟨_,rfl⟩ := tail_members ha
    obtain ⟨k,_,_,rfl⟩ := private_members hb
    exact ⟨by simp,I.dummy_private_safe c (terminal n j) k⟩
  exact indep_append I
    (indep_append I (indep_append I (indep_append I hA hP sAP) hG (sep_append I sAG sPG))
      hT (sep_append I (sep_append I sAT sPT) sGT))
    hK (sep_append I (sep_append I (sep_append I sAK sPK) sGK) sTK)

end CF1399F
