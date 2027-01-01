import OMAStatements.S_arxiv_2104_10766_c2
import Mathlib

namespace RankZero
open OMA.S_arxiv_2104_10766_c2 Polynomial
open scoped ComplexStarModule

/-- A self-adjoint element of finite spectrum is integral over `ℂ`. -/
lemma integral_of_finite {A : Type} [CStarAlgebra A] (b : A) (hb : IsSelfAdjoint b)
    (hf : (spectrum ℂ b).Finite) : IsIntegral ℂ b := by
  have hn : IsStarNormal b := hb.isStarNormal
  refine ⟨∏ z ∈ hf.toFinset, (X - C z), monic_prod_of_monic _ _ fun z _ => monic_X_sub_C z, ?_⟩
  rw [← aeval_def, ← cfc_polynomial _ b hn]
  have : Set.EqOn (∏ z ∈ hf.toFinset, (X - C z)).eval (fun _ => (0 : ℂ)) (spectrum ℂ b) := by
    intro z hz
    simp only [eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 hz) (sub_self z)
  rw [cfc_congr this]
  exact cfc_const_zero ℂ b

/-- An integral element has finite spectrum. -/
lemma finite_of_integral {A : Type} [CStarAlgebra A] (b : A) (hb : IsIntegral ℂ b) :
    (spectrum ℂ b).Finite := by
  obtain ⟨p, hp, h0⟩ := hb
  rw [← aeval_def] at h0
  refine (p.roots.toFinset.finite_toSet).subset fun z hz => ?_
  have h1 : p.eval z ∈ spectrum ℂ (aeval b p) :=
    spectrum.subset_polynomial_aeval b p ⟨z, hz, rfl⟩
  have h2 : p.eval z = 0 := by
    by_contra hne
    rw [h0, spectrum.mem_iff, sub_zero] at h1
    exact h1 ((isUnit_iff_ne_zero.2 hne).map (algebraMap ℂ A))
  simp [hp.ne_zero, h2]

/-- Finitely many self-adjoint elements of finite spectrum in a commutative algebra generate a
finite-dimensional star subalgebra. -/
lemma adjoin_finite {A : Type} [CommCStarAlgebra A] (S : Set A) (hS : S.Finite)
    (h : ∀ b ∈ S, IsSelfAdjoint b ∧ (spectrum ℂ b).Finite) :
    FiniteDimensional ℂ (StarAlgebra.adjoin ℂ S) := by
  have hs : star S = S := by
    ext b
    constructor
    · intro hb
      have := (h _ hb).1.star_eq
      rw [star_star] at this
      rw [this]; exact hb
    · intro hb
      change star b ∈ S
      rwa [(h b hb).1.star_eq]
  have h1 : (Algebra.adjoin ℂ S).toSubmodule.FG :=
    fg_adjoin_of_finite hS fun b hb => integral_of_finite b (h b hb).1 (h b hb).2
  have h2 : (StarAlgebra.adjoin ℂ S).toSubalgebra = Algebra.adjoin ℂ S := by
    rw [StarAlgebra.adjoin_toSubalgebra, hs, Set.union_self]
  have h3 : ((StarAlgebra.adjoin ℂ S).toSubalgebra).toSubmodule.FG := by rw [h2]; exact h1
  exact Module.Finite.iff_fg.2 h3

lemma locally_of_rrz {A : Type} [CommCStarAlgebra A] (hA : RealRankZero A) :
    LocallyFiniteDim (⊤ : StarSubalgebra ℂ A) := by
  intro X _ ε hε
  choose f hf1 hf2 hf3 using fun a : selfAdjoint A => hA a a.2 (ε / 2) (by positivity)
  let S : Set A := (fun x : A => f (ℜ x)) '' X ∪ (fun x : A => f (ℑ x)) '' X
  refine ⟨StarAlgebra.adjoin ℂ S, le_top, adjoin_finite S ?_ ?_, fun x hx => ?_⟩
  · exact (X.finite_toSet.image _).union (X.finite_toSet.image _)
  · rintro b (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩)
    · exact ⟨hf1 _, hf2 _⟩
    · exact ⟨hf1 _, hf2 _⟩
  · refine ⟨f (ℜ x) + Complex.I • f (ℑ x), ?_, ?_⟩
    · refine add_mem (StarAlgebra.subset_adjoin ℂ S (Or.inl ⟨x, hx, rfl⟩)) ?_
      exact (StarAlgebra.adjoin ℂ S).smul_mem
        (StarAlgebra.subset_adjoin ℂ S (Or.inr ⟨x, hx, rfl⟩)) _
    · have e : x - (f (ℜ x) + Complex.I • f (ℑ x))
          = ((ℜ x : A) - f (ℜ x)) + Complex.I • ((ℑ x : A) - f (ℑ x)) := by
        calc _ = ((ℜ x : A) + Complex.I • (ℑ x : A)) - (f (ℜ x) + Complex.I • f (ℑ x)) := by
              rw [realPart_add_I_smul_imaginaryPart]
          _ = _ := by rw [smul_sub]; abel
      rw [e]
      calc _ ≤ ‖(ℜ x : A) - f (ℜ x)‖ + ‖Complex.I • ((ℑ x : A) - f (ℑ x))‖ := norm_add_le _ _
        _ = ‖(ℜ x : A) - f (ℜ x)‖ + ‖(ℑ x : A) - f (ℑ x)‖ := by rw [norm_smul]; simp
        _ < ε := by linarith [hf3 (ℜ x), hf3 (ℑ x)]

lemma rrz_of_locally {A : Type} [CStarAlgebra A]
    (hA : LocallyFiniteDim (⊤ : StarSubalgebra ℂ A)) : RealRankZero A := by
  intro a ha ε hε
  obtain ⟨C, -, hC, hX⟩ := hA {a} (fun _ _ => trivial) ε hε
  obtain ⟨c, hc, hac⟩ := hX a (Finset.mem_singleton_self a)
  have hm : (ℜ c : A) ∈ C := by
    rw [realPart_apply_coe]
    have : ((2 : ℝ)⁻¹ • (c + star c) : A) = ((2 : ℂ)⁻¹) • (c + star c) := by
      rw [← Complex.coe_smul]; norm_num
    rw [this]
    exact C.smul_mem (add_mem hc (star_mem hc)) _
  refine ⟨(ℜ c : A), (ℜ c).2, finite_of_integral _ ?_, ?_⟩
  · have : IsIntegral ℂ (⟨(ℜ c : A), hm⟩ : C) := IsIntegral.of_finite ℂ _
    exact this.map C.subtype
  · have e : a - (ℜ c : A) = (ℜ (a - c) : A) := by
      rw [map_sub]; simp [ha.coe_realPart]
    rw [e]
    have h1 : ‖(ℜ (a - c) : A)‖ ≤ ‖a - c‖ := realPart.norm_le (a - c)
    exact lt_of_le_of_lt h1 hac

end RankZero

open OMA.S_arxiv_2104_10766_c2 RankZero in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_10766_c2.main := by
  refine ⟨fun A _ hA => ⟨locally_of_rrz hA, fun P h0 _ => ?_⟩, fun A _ hA => rrz_of_locally hA⟩
  exact h0 _ (by simp) (locally_of_rrz hA)
