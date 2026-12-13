import OMAStatements.S_mo_466157
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_466157.main := by
  refine ⟨?_, ?_⟩
  · intro R _ n A
    exact Matrix.isUnit_iff_isUnit_det A
  · intro R _ I n
    let φ : Matrix (Fin n) (Fin n) R →* Matrix (Fin n) (Fin n) (R ⧸ I) :=
      ((Ideal.Quotient.mk I).mapMatrix : Matrix (Fin n) (Fin n) R →+* _).toMonoidHom
    refine ⟨(Units.map φ).ker, MonoidHom.normal_ker _, ?_⟩
    intro X
    rw [MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]
    constructor
    · intro h i j
      have := congrFun (congrFun h i) j
      rw [← Ideal.Quotient.eq]
      simpa [φ, Matrix.one_apply] using this
    · intro h
      ext i j
      have := h i j
      rw [← Ideal.Quotient.eq] at this
      simpa [φ, Matrix.one_apply] using this
