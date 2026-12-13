import OMAStatements.S_mo_487643
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_487643.main := by
  intro p _
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Nat.card_units, GaloisField.card p 2 (by norm_num)]
  · have hr : Module.finrank (ZMod p) (GaloisField p 2) = 2 := GaloisField.finrank p (by norm_num)
    let b : Module.Basis (Fin 2) (ZMod p) (GaloisField p 2) :=
      (Module.finBasis (ZMod p) (GaloisField p 2)).reindex (finCongr hr)
    let f := Algebra.leftMulMatrix b
    refine ⟨Units.map f.toMonoidHom, ?_⟩
    intro x y h
    have h2 := congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) => (u : Matrix (Fin 2) (Fin 2) (ZMod p))) h
    simp only [Units.coe_map] at h2
    exact Units.ext (Algebra.leftMulMatrix_injective b h2)
