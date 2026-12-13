import OMAStatements.S_mo_57888

/-! A unitary matrix preserves the Hermitian inner product: `star (U x) ⬝ᵥ U y = star x ⬝ᵥ (Uᴴ U y)`. -/

theorem OMA.solution : type_of% @OMA.S_mo_57888.main := by
  intro n k U v i j
  have hU : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have key : ∀ x y : Fin n → ℂ,
      ∑ m, star (U.1.mulVec x m) * U.1.mulVec y m = ∑ m, star (x m) * y m := by
    intro x y
    have h1 : (∑ m, star (U.1.mulVec x m) * U.1.mulVec y m) =
        dotProduct (star (U.1.mulVec x)) (U.1.mulVec y) := rfl
    have h2 : (∑ m, star (x m) * y m) = dotProduct (star x) y := rfl
    rw [h1, h2, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.star_eq_conjTranspose, hU, Matrix.one_mulVec]
  exact key (v i) (v j)
