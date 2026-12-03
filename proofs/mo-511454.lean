import OMAStatements.S_mo_511454
import Mathlib

namespace OMA.W207

abbrev G := ZMod 2 × ZMod 2
abbrev H := AddMonoidAlgebra ℂ G

noncomputable def sw : G →+ G := (AddEquiv.prodComm (M := ZMod 2) (N := ZMod 2)).toAddMonoidHom

noncomputable def phi : H →+* H :=
  (AddMonoidAlgebra.mapDomainRingHom ℂ sw).comp (AddMonoidAlgebra.mapRingHom G (starRingEnd ℂ))

lemma phi_single (g : G) (c : ℂ) :
    phi (AddMonoidAlgebra.single g c) = AddMonoidAlgebra.single (sw g) (starRingEnd ℂ c) := by
  simp [phi]

lemma phi_phi (x : H) : phi (phi x) = x := by
  have : phi.comp phi = RingHom.id H := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro r; simp [phi_single, sw]
    · intro m; simp [phi_single, sw]
  exact congrArg (fun f : H →+* H => f x) this

noncomputable instance starH : StarRing H where
  star := phi
  star_involutive := phi_phi
  star_mul a b := by rw [map_mul, mul_comm]
  star_add a b := map_add phi a b

instance starModH : StarModule ℂ H := by
  refine ⟨fun r x => ?_⟩
  show phi (r • x) = starRingEnd ℂ r • phi x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | single m c => simp [phi_single, AddMonoidAlgebra.smul_single]


lemma comul_single' (g : G) (c : ℂ) :
    Bialgebra.comulAlgHom ℂ H (AddMonoidAlgebra.single g c) =
      AddMonoidAlgebra.single g 1 ⊗ₜ[ℂ] AddMonoidAlgebra.single g c := by
  simp [Bialgebra.comulAlgHom_apply]

lemma kac : OMA.S_mo_511454.IsKacAlgebra H := by
  refine ⟨?_, fun a => ?_⟩
  · exact Module.Finite.equiv (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm
  · induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [star_add, map_add, map_add, hx, hy, star_add]
    | single m c =>
      show Bialgebra.comulAlgHom ℂ H (phi _) = _
      rw [phi_single, comul_single', comul_single', TensorProduct.star_tmul]
      show _ = phi _ ⊗ₜ[ℂ] phi _
      rw [phi_single, phi_single, map_one]

noncomputable def dl : H := AddMonoidAlgebra.single ((0 : ZMod 2), (1 : ZMod 2)) 1

noncomputable def K : Subalgebra ℂ H := Algebra.adjoin ℂ {dl}

lemma coideal : OMA.S_mo_511454.IsLeftCoidealSubalgebra K := by
  intro k hk
  have : K ≤ (Algebra.TensorProduct.map (AlgHom.id ℂ H) K.val).range.comap
      (Bialgebra.comulAlgHom ℂ H) := by
    apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨dl ⊗ₜ[ℂ] ⟨dl, Algebra.subset_adjoin (Set.mem_singleton dl)⟩, ?_⟩
    show Algebra.TensorProduct.map (AlgHom.id ℂ H) K.val (_ ⊗ₜ[ℂ] _) = _
    rw [Algebra.TensorProduct.map_tmul]
    simp [dl, comul_single']
  exact this hk

noncomputable def f1 : H →ₐ[ℂ] AddMonoidAlgebra ℂ (ZMod 2) :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.fst (ZMod 2) (ZMod 2))

noncomputable def f2 : H →ₐ[ℂ] AddMonoidAlgebra ℂ (ZMod 2) :=
  (Algebra.ofId ℂ _).comp (Bialgebra.counitAlgHom ℂ H)

lemma K_le : K ≤ AlgHom.equalizer f1 f2 := by
  apply Algebra.adjoin_le
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  show f1 dl = f2 dl
  simp [f1, f2, dl]

lemma not_mem : star dl ∉ K := by
  intro h
  have := K_le h
  change f1 (phi dl) = f2 (phi dl) at this
  rw [dl, phi_single] at this
  simp [f1, f2, sw] at this
  have h2 := congrArg (fun x : AddMonoidAlgebra ℂ (ZMod 2) => x.coeff 1) this
  simp at h2

end OMA.W207

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511454.main) := by
  intro h
  exact OMA.W207.not_mem (h OMA.W207.H OMA.W207.kac OMA.W207.K OMA.W207.coideal OMA.W207.dl
    (Algebra.subset_adjoin (Set.mem_singleton _)))

