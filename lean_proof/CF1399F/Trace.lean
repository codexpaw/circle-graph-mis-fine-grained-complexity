import CF1399F.Types

namespace CF1399F

/-- A genuine ordered edge list, rather than a length or adjacency-count abstraction. -/
def Trace {V E : Type} (s t : E → V) (u v : V) : List E → Prop
  | [] => u = v
  | e::es => s e = u ∧ Trace s t (t e) v es

theorem trace_append {V E : Type} {s t : E → V} {u v w : V} {a b : List E}
    (ha : Trace s t u v a) (hb : Trace s t v w b) :
    Trace s t u w (a++b) := by
  induction a generalizing u with
  | nil =>
    simp only [Trace] at ha
    subst v
    simpa using hb
  | cons e es ih =>
    exact ⟨ha.1, ih ha.2⟩

theorem trace_map {V W E F : Type} {s t : E → V} {s' t' : F → W}
    (mapV : V → W) (mapE : E → F)
    (hs : ∀ e, s' (mapE e) = mapV (s e)) (ht : ∀ e, t' (mapE e) = mapV (t e))
    {u v : V} {es : List E} (h : Trace s t u v es) :
    Trace s' t' (mapV u) (mapV v) (es.map mapE) := by
  induction es generalizing u with
  | nil =>
    simpa [Trace] using congrArg mapV h
  | cons e es ih =>
    simp only [List.map_cons, Trace]
    exact ⟨(hs e).trans (congrArg mapV h.1), by rw [ht e]; exact ih h.2⟩

theorem trace_nondec {E : Type} {s t : E → Nat} (hu : ∀ e, s e < t e)
    {u v : Nat} {es : List E} (h : Trace s t u v es) : u ≤ v := by
  induction es generalizing u with
  | nil => exact Nat.le_of_eq h
  | cons e es ih =>
    have h1 := hu e
    have h2 := ih h.2
    have h3 := h.1
    omega

theorem trace_between {E : Type} {s t : E → Nat} (hu : ∀ e, s e < t e)
    {u v : Nat} {es : List E} (h : Trace s t u v es) :
    ∀ e ∈ es, u ≤ s e ∧ t e ≤ v := by
  induction es generalizing u with
  | nil => simp
  | cons e es ih =>
    intro f hf
    rcases List.mem_cons.mp hf with he | hm
    · subst f
      exact ⟨Nat.le_of_eq h.1.symm, trace_nondec hu h.2⟩
    · have h1 := hu e
      have h2 := h.1
      obtain ⟨h3,h4⟩ := ih h.2 f hm
      exact ⟨by omega,h4⟩

theorem trace_disjoint {E : Type} {s t : E → Nat} (hu : ∀ e, s e < t e)
    {u v : Nat} {es : List E} (h : Trace s t u v es) :
    es.Pairwise (fun e f => t e ≤ s f) := by
  induction es generalizing u with
  | nil => simp
  | cons e es ih =>
    exact List.pairwise_cons.mpr
      ⟨fun f hf => (trace_between hu h.2 f hf).1, ih h.2⟩

theorem trace_vertices_strict {E : Type} {s t : E → Nat} (hu : ∀ e, s e < t e)
    {u v : Nat} {es : List E} (h : Trace s t u v es) :
    (es.map s ++ [v]).Pairwise (· < ·) := by
  induction es generalizing u with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.cons_append, List.pairwise_cons]
    refine ⟨?_,ih h.2⟩
    intro a ha
    rcases List.mem_append.mp ha with hm | hn
    · rcases List.mem_map.mp hm with ⟨f,hf,rfl⟩
      exact Nat.lt_of_lt_of_le (hu e) (trace_between hu h.2 f hf).1
    · simp only [List.mem_singleton] at hn
      subst a
      exact Nat.lt_of_lt_of_le (hu e) (trace_nondec hu h.2)

theorem trace_dst_visited {V E : Type} {s t : E → V} {u v : V} {es : List E}
    (h : Trace s t u v es) : ∀ e ∈ es, t e ∈ es.map s ++ [v] := by
  induction es generalizing u with
  | nil => simp
  | cons e es ih =>
    intro f hf
    rcases List.mem_cons.mp hf with he | hm
    · subst f
      cases es with
      | nil =>
        have hz : t e = v := h.2
        simp [hz]
      | cons g rest =>
        have hz : s g = t e := h.2.1
        simp [← hz]
    · have hx := ih h.2 f hm
      exact List.mem_cons_of_mem _ hx

theorem strict_list_nodup {xs : List Nat} (h : xs.Pairwise (· < ·)) :
    xs.Nodup := h.imp (fun hlt => Nat.ne_of_lt hlt)

variable {n m q : Nat} (I : Input n m q)

def EdgeId.eraseAux : EdgeId m q → Option (Fin m)
  | .original e => some e
  | .enter _ | .exit _ => none

def OrigTrace (u v : Fin n) (es : List (Fin m)) : Prop :=
  Trace (fun e => (I.edges e).1) (fun e => (I.edges e).2) u v es

theorem trace_from_terminal_empty {v : Nat} (j : Fin q) {es : List (EdgeId m q)}
    (h : Trace I.src I.dst (terminal n j) v es) : es = [] := by
  cases es with
  | nil => rfl
  | cons e es =>
    have h1 := h.1
    have h0 : I.src e < q+n := by cases e <;> simp [Input.src, source] <;> omega
    unfold terminal at h1
    omega

theorem trace_project_middle (j : Fin q) (u : Fin n) {es : List (EdgeId m q)}
    (h : Trace I.src I.dst (q+u.val) (terminal n j) es) :
    OrigTrace I u (I.demands j).2 (es.filterMap EdgeId.eraseAux) := by
  induction es generalizing u with
  | nil =>
    have he : q+u.val = terminal n j := h
    unfold terminal at he
    omega
  | cons e es ih =>
    have he := h.1
    have hr := h.2
    cases e with
    | original k =>
      have hu : (I.edges k).1 = u := Fin.ext (by simpa [Input.src] using he)
      have ht : Trace I.src I.dst (q+(I.edges k).2.val) (terminal n j) es := hr
      exact ⟨hu,ih _ ht⟩
    | enter k =>
      simp [Input.src, source] at he
      omega
    | exit k =>
      have ht : Trace I.src I.dst (terminal n k) (terminal n j) es := hr
      have hz := trace_from_terminal_empty I k ht
      subst es
      have hj : k = j := Fin.ext (by simpa [Trace, terminal] using ht)
      subst k
      exact (Fin.ext (by simpa [Input.src] using he)).symm

theorem trace_project (j : Fin q) {es : List (EdgeId m q)}
    (h : Trace I.src I.dst (source j) (terminal n j) es) :
    OrigTrace I (I.demands j).1 (I.demands j).2 (es.filterMap EdgeId.eraseAux) := by
  cases es with
  | nil =>
    have hx : source j = terminal n j := h
    have hn := source_lt_terminal (n := n) j j
    omega
  | cons e es =>
    have he := h.1
    have hr := h.2
    cases e with
    | original k =>
      simp [Input.src, source] at he
      omega
    | exit k =>
      simp [Input.src, source] at he
      omega
    | enter k =>
      have hk : k = j := Fin.ext (by simpa [Input.src, source] using he)
      subst k
      exact trace_project_middle I j _ (es := es) hr

def augment (j : Fin q) (es : List (Fin m)) : List (EdgeId m q) :=
  .enter j :: (es.map .original ++ [.exit j])

theorem trace_lift (j : Fin q) {es : List (Fin m)}
    (h : OrigTrace I (I.demands j).1 (I.demands j).2 es) :
    Trace I.src I.dst (source j) (terminal n j) (augment j es) := by
  have hm := trace_map (fun (v : Fin n) => q+v.val) (EdgeId.original (q := q))
    (s' := I.src) (t' := I.dst) (fun _ => rfl) (fun _ => rfl) h
  have ht : Trace I.src I.dst (q+(I.demands j).2.val) (terminal n j)
      [EdgeId.exit j] := ⟨rfl,rfl⟩
  exact ⟨rfl,trace_append hm ht⟩

end CF1399F
