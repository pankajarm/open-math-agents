import OMAStatements.S_mo_345991_c2

open OMA.S_mo_345991_c2 MvPolynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_345991_c2.main := by
  intro p _ _ T unitT compT natT
  let x : G p := fun i => X (Sum.inl i)
  let z : Y p := fun i => X (Sum.inr i)
  have universal (f : A p) : ev x z f = f := by
    have e : Sum.elim x z = (X : Vars p → A p) := by funext i; cases i <;> rfl
    rw [ev,e,aeval_X_left_apply]
  have ex (g : G p) (y : Y p) : (ev g y) ∘ x = g := by
    funext i
    simp [ev,x]
  have ez (g : G p) (y : Y p) : (ev g y) ∘ z = y := by
    funext i
    simp [ev,z]
  have e0 (g : G p) (y : Y p) : (ev g y) ∘ (0 : G p) = (0 : G p) := by
    funext i
    simp
  have subst (g : G p) (y b : Y p) (f : A p) :
      ev g y (ev x b f) = ev g ((ev g y) ∘ b) f := by
    change ev g y (aeval (Sum.elim x b) f) = _
    rw [comp_aeval_apply]
    unfold ev
    congr 2
    funext i
    cases i with
    | inl i => exact congrFun (ex g y) i
    | inr i => rfl
  let E := ev x (T x 0 z)
  let D := ev x (T 0 x z)
  have Eeval (g y f) : ev g y (E f) = ev g (T g 0 y) f := by
    unfold E
    rw [subst,natT,ex,e0,ez]
  have Deval (g y f) : ev g y (D f) = ev g (T 0 g y) f := by
    unfold D
    rw [subst,natT,e0,ex,ez]
  have ED : E.comp D = AlgHom.id (ZMod p) (A p) := by
    apply AlgHom.ext
    intro f
    change ev x (T x 0 z) (D f) = f
    rw [Deval,compT,unitT,universal]
  have DE : D.comp E = AlgHom.id (ZMod p) (A p) := by
    apply AlgHom.ext
    intro f
    change ev x (T 0 x z) (E f) = f
    rw [Eeval,compT,unitT,universal]
  let e := AlgEquiv.ofAlgHom E D ED DE
  have mu (h : G p) : milnor h 0 = h := by
    funext n
    unfold milnor
    rw [sum_eq_single 0]
    · simp [coeffM]
    · rintro (_|i) _ hi
      · exact (hi rfl).elim
      · simp [coeffM]
    · simp
  have evaluate (g y) (b : MvPolynomial (Other p) (ZMod p)) :
      ev g y (e (rename Sum.inr b)) = aeval (T g 0 y) b := by
    change ev g y (E _) = _
    rw [Eeval,ev,aeval_rename]
    rfl
  refine ⟨e, ?_, Eeval, ?_⟩
  · intro i
    exact congrFun (ex x (T x 0 z)) i
  · intro f
    constructor
    · intro inv
      let b : MvPolynomial (Other p) (ZMod p) := aeval (Sum.elim 0 X) f
      have eq : e (rename Sum.inr b) = f := by
        rw [← universal (e _), evaluate]
        have h := inv x 0 (T x 0 z)
        rw [mu,compT,unitT,universal] at h
        rw [h]
        unfold b
        rw [comp_aeval_apply]
        unfold ev
        congr 2
        funext i
        cases i <;> simp
      refine ⟨b,eq,?_⟩
      intro a ha
      exact rename_injective Sum.inr Sum.inr_injective (e.injective (ha.trans eq.symm))
    · rintro ⟨b,rfl,_⟩
      intro h g y
      rw [evaluate,evaluate,compT]
