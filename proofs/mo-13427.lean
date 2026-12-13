import OMAStatements.S_mo_13427
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

namespace OMAW4C13427

open OMA.S_mo_13427

variable {A : Type} (L : FreeMonoid A → ℝ)

noncomputable def lop (x : FreeMonoid A) : Module.End ℝ (FreeMonoid A × FreeMonoid A → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun p : FreeMonoid A × FreeMonoid A => (p.1 * x, p.2))

noncomputable def rop (y : FreeMonoid A) : Module.End ℝ (FreeMonoid A × FreeMonoid A → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun p : FreeMonoid A × FreeMonoid A => (p.1, y * p.2))

lemma lop_cv (x y : FreeMonoid A) : lop x (contextVec L y) = contextVec L (x * y) := by
  funext p
  simp only [lop, LinearMap.funLeft_apply, contextVec, mul_assoc]

lemma rop_cv (x y : FreeMonoid A) : rop y (contextVec L x) = contextVec L (x * y) := by
  funext p
  simp only [rop, LinearMap.funLeft_apply, contextVec, mul_assoc]

lemma lop_mem (x : FreeMonoid A) : ∀ f ∈ contextSpace L, lop x f ∈ contextSpace L := by
  intro f hf
  have hf' : f ∈ Submodule.span ℝ (Set.range (contextVec L)) := hf
  clear hf
  show lop x f ∈ Submodule.span ℝ (Set.range (contextVec L))
  induction hf' using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨y, rfl⟩ := hg
    rw [lop_cv]
    exact Submodule.subset_span ⟨x * y, rfl⟩
  | zero => simp
  | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul a f _ hf => rw [map_smul]; exact Submodule.smul_mem _ a hf

noncomputable def lopR (x : FreeMonoid A) : contextSpace L →ₗ[ℝ] contextSpace L :=
  (lop x).restrict (lop_mem L x)

noncomputable def Bop : (FreeMonoid A →₀ ℝ) →ₗ[ℝ] (contextSpace L →ₗ[ℝ] contextSpace L) :=
  Finsupp.linearCombination ℝ (lopR L)

noncomputable def Phi : (FreeMonoid A →₀ ℝ) →ₗ[ℝ] (FreeMonoid A × FreeMonoid A → ℝ) :=
  Finsupp.linearCombination ℝ (contextVec L)

lemma Phi_range : LinearMap.range (Phi L) = contextSpace L :=
  Finsupp.range_linearCombination ..

lemma ext_gen {M : Type*} [AddCommMonoid M] [Module ℝ M] (f g : contextSpace L →ₗ[ℝ] M)
    (h : ∀ x, f (contextVecMem L x) = g (contextVecMem L x)) : f = g := by
  ext ⟨v, hv⟩
  have hv' : v ∈ Submodule.span ℝ (Set.range (contextVec L)) := hv
  show f ⟨v, hv'⟩ = g ⟨v, hv'⟩
  clear hv
  induction hv' using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, rfl⟩ := hw
    exact h x
  | zero =>
    show f 0 = g 0
    rw [map_zero, map_zero]
  | add a b ha hb iha ihb =>
    show f (⟨a, ha⟩ + ⟨b, hb⟩) = g (⟨a, ha⟩ + ⟨b, hb⟩)
    rw [map_add, map_add, iha, ihb]
  | smul c a ha iha =>
    show f (c • ⟨a, ha⟩) = g (c • ⟨a, ha⟩)
    rw [map_smul, map_smul, iha]

lemma key (y : FreeMonoid A) :
    (contextSpace L).subtype ∘ₗ (Bop L).flip (contextVecMem L y) = rop y ∘ₗ Phi L := by
  apply Finsupp.lhom_ext
  intro x b
  simp [Bop, Phi, lopR, contextVecMem, rop_cv, lop_cv]

lemma ker_le : LinearMap.ker (Phi L) ≤ LinearMap.ker (Bop L) := by
  intro c hc
  rw [LinearMap.mem_ker] at hc ⊢
  apply ext_gen L
  intro y
  apply Subtype.ext
  have := congrArg (fun F => F c) (key L y)
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, Submodule.subtype_apply, hc,
    map_zero] at this
  simpa using this

noncomputable def PhiR : (FreeMonoid A →₀ ℝ) →ₗ[ℝ] contextSpace L :=
  LinearMap.codRestrict (contextSpace L) (Phi L)
    (fun c => by rw [← Phi_range L]; exact LinearMap.mem_range_self _ c)

lemma PhiR_surj : Function.Surjective (PhiR L) := by
  rintro ⟨v, hv⟩
  rw [← Phi_range L] at hv
  obtain ⟨c, rfl⟩ := hv
  exact ⟨c, rfl⟩

lemma sec_ex : ∃ g : contextSpace L →ₗ[ℝ] (FreeMonoid A →₀ ℝ), PhiR L ∘ₗ g = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective (PhiR L) (LinearMap.range_eq_top.2 (PhiR_surj L))

noncomputable def sec : contextSpace L →ₗ[ℝ] (FreeMonoid A →₀ ℝ) := Classical.choose (sec_ex L)

lemma sec_spec : PhiR L ∘ₗ sec L = LinearMap.id := Classical.choose_spec (sec_ex L)

noncomputable def mulC : contextSpace L →ₗ[ℝ] contextSpace L →ₗ[ℝ] contextSpace L :=
  Bop L ∘ₗ sec L

lemma mulC_gen (x : FreeMonoid A) : mulC L (contextVecMem L x) = lopR L x := by
  have h1 : PhiR L (sec L (contextVecMem L x)) = PhiR L (Finsupp.single x 1) := by
    rw [← LinearMap.comp_apply, sec_spec]
    apply Subtype.ext
    simp [PhiR, Phi, contextVecMem]
  have h2 : sec L (contextVecMem L x) - Finsupp.single x 1 ∈ LinearMap.ker (Phi L) := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    have := congrArg Subtype.val h1
    simpa [PhiR] using this
  have h3 := ker_le L h2
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h3
  rw [mulC, LinearMap.comp_apply, h3]
  simp [Bop]

lemma mulC_gen2 (x y : FreeMonoid A) :
    mulC L (contextVecMem L x) (contextVecMem L y) = contextVecMem L (x * y) := by
  rw [mulC_gen]
  apply Subtype.ext
  simp [lopR, contextVecMem, lop_cv]

end OMAW4C13427

theorem OMA.solution : type_of% @OMA.S_mo_13427.main := by
  intro A L
  have g2 := OMAW4C13427.mulC_gen2 L
  have eg := @OMAW4C13427.ext_gen A L
  set M := OMAW4C13427.mulC L with hM
  refine ⟨M, ⟨g2, ?_, ?_, ?_⟩, ?_⟩
  · have h3 : ∀ x y z, M (M (OMA.S_mo_13427.contextVecMem L x) (OMA.S_mo_13427.contextVecMem L y))
        (OMA.S_mo_13427.contextVecMem L z) = M (OMA.S_mo_13427.contextVecMem L x)
          (M (OMA.S_mo_13427.contextVecMem L y) (OMA.S_mo_13427.contextVecMem L z)) := by
      intro x y z
      rw [g2, g2, g2, g2, mul_assoc]
    have h2 : ∀ x y w, M (M (OMA.S_mo_13427.contextVecMem L x) (OMA.S_mo_13427.contextVecMem L y))
        w = M (OMA.S_mo_13427.contextVecMem L x) (M (OMA.S_mo_13427.contextVecMem L y) w) := by
      intro x y w
      have := eg (M (M (OMA.S_mo_13427.contextVecMem L x) (OMA.S_mo_13427.contextVecMem L y)))
        ((M (OMA.S_mo_13427.contextVecMem L x)) ∘ₗ (M (OMA.S_mo_13427.contextVecMem L y)))
        (fun z => h3 x y z)
      exact LinearMap.congr_fun this w
    have h1 : ∀ x v w, M (M (OMA.S_mo_13427.contextVecMem L x) v) w =
        M (OMA.S_mo_13427.contextVecMem L x) (M v w) := by
      intro x v w
      have := eg ((M.flip w) ∘ₗ (M (OMA.S_mo_13427.contextVecMem L x)))
        ((M (OMA.S_mo_13427.contextVecMem L x)) ∘ₗ (M.flip w))
        (fun y => by simp only [LinearMap.comp_apply, LinearMap.flip_apply]; exact h2 x y w)
      exact LinearMap.congr_fun this v
    intro u v w
    have := eg ((M.flip w) ∘ₗ (M.flip v)) (M.flip (M v w))
      (fun x => by simp only [LinearMap.comp_apply, LinearMap.flip_apply]; exact h1 x v w)
    simpa only [LinearMap.comp_apply, LinearMap.flip_apply] using LinearMap.congr_fun this u
  · intro u
    have := eg (M (OMA.S_mo_13427.contextVecMem L 1)) LinearMap.id
      (fun y => by rw [g2, one_mul]; rfl)
    exact LinearMap.congr_fun this u
  · intro u
    have := eg (M.flip (OMA.S_mo_13427.contextVecMem L 1)) LinearMap.id
      (fun x => by rw [LinearMap.flip_apply, g2, mul_one]; rfl)
    exact LinearMap.congr_fun this u
  · rintro mul' ⟨hgen, -, -, -⟩
    apply eg
    intro x
    apply eg
    intro y
    rw [hgen, g2]
