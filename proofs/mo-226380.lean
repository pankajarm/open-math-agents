import OMAStatements.S_mo_226380
import Mathlib
-- Credit: @pankajarm

namespace OMA.X274w2B
open OMA.S_mo_226380

variable (X : Type) [TopologicalSpace X] (p : ℕ)

omit [TopologicalSpace X] in
noncomputable def aug : (X →₀ ZMod p) →ₗ[ZMod p] ZMod p :=
  Finsupp.linearCombination (ZMod p) fun _ => 1

omit [TopologicalSpace X] in
theorem aug_single (x : X) : aug X p (Finsupp.single x 1) = 1 := by
  simp [aug]

theorem boundary_single (γ : C(unitInterval, X)) :
    boundary X p (Finsupp.single γ 1) = Finsupp.single (γ 1) 1 - Finsupp.single (γ 0) 1 := by
  simp [boundary]

theorem aug_boundary (γ : Chains X p) : aug X p (boundary X p γ) = 0 := by
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single g r =>
    have : Finsupp.single g r = r • Finsupp.single g (1 : ZMod p) := by simp
    rw [this, map_smul, map_smul, boundary_single, map_sub, aug_single, aug_single]
    simp

theorem faces_bd (s : C(Triangle, X)) : boundary X p (faces X p s) = 0 := by
  simp only [faces, map_add, map_sub, boundary_single]
  have e1 : (s.comp edge12) 1 = (s.comp edge02) 1 := rfl
  have e2 : (s.comp edge12) 0 = (s.comp edge01) 1 := rfl
  have e3 : (s.comp edge02) 0 = (s.comp edge01) 0 := rfl
  rw [e1, e2, e3]
  abel

theorem bnd_le : boundaries X p ≤ LinearMap.ker (boundary X p) := by
  unfold boundaries
  rw [Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  exact faces_bd X p s

theorem aug_euler {ι : Type} [Fintype ι] (dim : ι → ℕ) (point : ι → X) :
    aug X p (eulerCycle X p dim point) = ∑ i, (-1 : ZMod p) ^ dim i := by
  simp only [eulerCycle, map_sum, map_smul, aug_single, smul_eq_mul, mul_one]

theorem solve (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
    (p : ℕ) (ι : Type) [Fintype ι] (dim : ι → ℕ) (point : ι → X) :
    boundaries X p ≤ LinearMap.ker (boundary X p) ∧
    ((∃ c, represents X p (eulerCycle X p dim point) c) ↔
      (∑ i, (-1 : ZMod p) ^ dim i) = 0) ∧
    (∀ c, represents X p (eulerCycle X p dim point) c →
      ∀ d, represents X p (eulerCycle X p dim point) d ↔
        ∃! h, represents X p 0 h ∧ h + c = d) := by
  refine ⟨bnd_le X p, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨c, γ, -, hγ⟩
    rw [← aug_euler X p dim point, ← hγ, aug_boundary]
  · intro hsum
    obtain ⟨x0⟩ := (inferInstance : Nonempty X)
    let path : ι → C(unitInterval, X) := fun i =>
      (PathConnectedSpace.somePath x0 (point i)).toContinuousMap
    let γ : Chains X p := ∑ i, (-1 : ZMod p) ^ dim i • Finsupp.single (path i) 1
    refine ⟨(boundaries X p).mkQ γ, γ, rfl, ?_⟩
    have hp : ∀ i, boundary X p (Finsupp.single (path i) 1) =
        Finsupp.single (point i) 1 - Finsupp.single x0 1 := by
      intro i
      rw [boundary_single]
      simp [path]
    simp only [γ, map_sum, map_smul, hp, smul_sub, Finset.sum_sub_distrib, eulerCycle]
    rw [← Finset.sum_smul, hsum, zero_smul, sub_zero]
  · rintro c ⟨γc, hγc, hbc⟩ d
    constructor
    · rintro ⟨γd, hγd, hbd⟩
      refine ⟨d - c, ⟨⟨γd - γc, by rw [map_sub, hγd, hγc], by rw [map_sub, hbd, hbc, sub_self]⟩,
        sub_add_cancel d c⟩, ?_⟩
      rintro h ⟨-, hh⟩
      rw [← hh, add_sub_cancel_right]
    · rintro ⟨h, ⟨⟨η, hη, hbη⟩, rfl⟩, -⟩
      exact ⟨η + γc, by rw [map_add, hη, hγc], by rw [map_add, hbη, hbc, zero_add]⟩

end OMA.X274w2B

theorem OMA.solution : type_of% @OMA.S_mo_226380.main := by
  intro X _ _ p ι _ dim point
  exact OMA.X274w2B.solve X p ι dim point
