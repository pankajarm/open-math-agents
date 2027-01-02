import OMAStatements.S_mo_199621_c2
import Mathlib.LinearAlgebra.TensorProduct.Pi

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_199621_c2.main := by
  intro R A B _ _ _ _ _ d pull I J inj desc ideal n
  have zero (x : R) : pull x ∈ LinearMap.ker d :=
    (desc _).mpr ⟨x,rfl⟩
  let f := pull.codRestrict (LinearMap.ker d) zero
  let g := (pull.comp I.subtype).codRestrict (LinearMap.ker d ⊓ J)
    (fun a => ⟨zero a, (ideal a).mpr a.property⟩)
  have bf : Function.Bijective f := by
    constructor
    · intro x y eq
      exact inj (congrArg Subtype.val eq)
    · intro z
      obtain ⟨a,h⟩ := (desc z.val).mp z.property
      exact ⟨a,Subtype.ext h⟩
  have bg : Function.Bijective g := by
    constructor
    · intro x y eq
      exact Subtype.ext (inj (congrArg Subtype.val eq))
    · intro z
      obtain ⟨a,h⟩ := (desc z.val).mp z.property.1
      have ha : a ∈ I := (ideal a).mp (h.symm ▸ z.property.2)
      exact ⟨⟨a,ha⟩,Subtype.ext h⟩
  let F := LinearEquiv.ofBijective f bf
  let G := LinearEquiv.ofBijective g bg
  let P := LinearEquiv.piCongrRight (fun _ : Fin n => F.symm)
  let Q := LinearEquiv.piCongrRight (fun _ : Fin n => G)
  let T := TensorProduct.congr P (LinearEquiv.refl R ↥I)
  let C := TensorProduct.comm R (Fin n → R) ↥I
  let U := TensorProduct.piScalarRight R R ↥I (Fin n)
  refine ⟨((T.trans C).trans U).trans Q, ?_⟩
  intro s a i
  simp only [T,C,U,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
    TensorProduct.comm_tmul, LinearEquiv.refl_apply, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  change pull (F.symm (s i) * (a : R)) = (a : R) • (s i).val
  have h : pull (F.symm (s i)) = (s i).val :=
    congrArg Subtype.val (F.apply_symm_apply (s i))
  rw [mul_comm, ← smul_eq_mul, map_smul, h]
