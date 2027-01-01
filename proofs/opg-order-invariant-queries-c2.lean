import OMAStatements.S_opg_order_invariant_queries_c2

open OMA.S_opg_order_invariant_queries_c2

variable {n c : Nat}

private def lit (b : Bool) : Matrix c false := if b then .top else .neg .top

private def substOrder (l g : Bool) : Matrix c true → Matrix c false
  | .top => .top
  | .eq => .eq
  | .edge i j => .edge i j
  | .color k i => .color k i
  | .lt _ => lit l
  | .gt _ => lit g
  | .neg f => .neg (substOrder l g f)
  | .conj f h => .conj (substOrder l g f) (substOrder l g h)

private theorem subst_spec (G : Graph n c) (x y : Fin n) (l g : Bool) (f : Matrix c true) :
    eval G x y False False (substOrder l g f) ↔ eval G x y (l = true) (g = true) f := by
  induction f with
  | lt _ => cases l <;> simp [substOrder, eval, lit]
  | gt _ => cases g <;> simp [substOrder, eval, lit]
  | neg f ih => simp [substOrder, eval, ih]
  | conj f h ih jh => simp [substOrder, eval, ih, jh]
  | _ => rfl

private def disj (f h : Matrix c false) : Matrix c false := .neg (.conj (.neg f) (.neg h))

private def eraseOrder (f : Matrix c true) : Matrix c false :=
  disj (.conj .eq (substOrder false false f))
    (.conj (.neg .eq) (disj (substOrder true false f) (substOrder false true f)))

private theorem erase_spec (G : Graph n c) (x y : Fin n) (f : Matrix c true) :
    eval G x y False False (eraseOrder f) ↔
      (x = y ∧ eval G x y False False f) ∨
      (x ≠ y ∧ (eval G x y True False f ∨ eval G x y False True f)) := by
  have or_spec (u v : Matrix c false) :
      eval G x y False False (disj u v) ↔
        eval G x y False False u ∨ eval G x y False False v := by
    simp only [disj, eval]
    by_cases hu : eval G x y False False u <;> simp [hu]
  simp only [eraseOrder, or_spec, eval, subst_spec]
  simp

private theorem sound (G : Graph n c) (x y : Fin n) (r : Order n) (f : Matrix c true)
    (h : eval G x y (r.rel x y) (r.rel y x) f) :
    eval G x y False False (eraseOrder f) := by
  apply (erase_spec G x y f).2
  by_cases e : x = y
  · subst y
    exact Or.inl ⟨rfl, by simpa only [r.irr] using h⟩
  refine Or.inr ⟨e, ?_⟩
  rcases r.total x y e with hxy | hyx
  · have h' : ¬ r.rel y x := fun h' => r.irr x (r.trans x y x hxy h')
    exact Or.inl (by simpa only [hxy, h'] using h)
  · have h' : ¬ r.rel x y := fun h' => r.irr y (r.trans y x y hyx h')
    exact Or.inr (by simpa only [hyx, h'] using h)

private def sortByKey (k : Fin n → Nat) : Order n where
  rel i j := k i < k j ∨ (k i = k j ∧ i.val < j.val)
  irr i := by omega
  trans i j z := by omega
  total i j := by omega

private theorem realize (G : Graph n c) (x : Fin n) (f : Matrix c true) :
    ∃ r : Order n, ∀ y, eval G x y False False (eraseOrder f) →
      eval G x y (r.rel x y) (r.rel y x) f := by
  classical
  let k (y : Fin n) := if y = x then 1 else if eval G x y False True f then 0 else 2
  refine ⟨sortByKey k, fun y hy => ?_⟩
  rcases (erase_spec G x y f).1 hy with ⟨rfl, h⟩ | ⟨e, h⟩
  · simpa only [Order.irr] using h
  · by_cases t : eval G x y False True f
    · simpa [sortByKey, k, Ne.symm e, t] using t
    · simpa [sortByKey, k, Ne.symm e, t] using h.resolve_right t

private def body (a : Bool) (G : Graph n c) (f : Matrix c true) (r : Order n) :=
  ∃ x, if a then ∀ y, eval G x y (r.rel x y) (r.rel y x) f
            else ∃ y, eval G x y (r.rel x y) (r.rel y x) f

theorem OMA.solution : type_of% @OMA.S_opg_order_invariant_queries_c2.main := by
  intro c b a f hi
  refine ⟨eraseOrder f, fun n G r => ?_⟩
  have inv (s : Order n) : body a G f s ↔ body a G f r := by
    have h := hi n G s r
    cases b
    · exact h
    · change (¬ body a G f s) ↔ (¬ body a G f r) at h
      constructor
      · intro p
        exact Classical.byContradiction (fun q => h.mpr q p)
      · intro p
        exact Classical.byContradiction (fun q => h.mp q p)
  have aux : body a G f r ↔
      ∃ x, if a then ∀ y, eval G x y False False (eraseOrder f)
                else ∃ y, eval G x y False False (eraseOrder f) := by
    constructor
    · rintro ⟨x, h⟩
      refine ⟨x, ?_⟩
      split at h <;> split
      · exact fun y => sound G x y r f (h y)
      · contradiction
      · contradiction
      · obtain ⟨y, hy⟩ := h
        exact ⟨y, sound G x y r f hy⟩
    · rintro ⟨x, h⟩
      obtain ⟨s, hs⟩ := realize G x f
      apply (inv s).1
      refine ⟨x, ?_⟩
      split at h <;> split
      · exact fun y => hs y (h y)
      · contradiction
      · contradiction
      · obtain ⟨y, hy⟩ := h
        exact ⟨y, hs y hy⟩
  cases b
  · exact aux
  · exact not_congr aux
