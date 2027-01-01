import OMAStatements.S_mo_325883_c2
import Mathlib

namespace P325883
open UpperHalfPlane ModularForm MatrixGroups EisensteinSeries
open scoped Manifold
open OMA.S_mo_325883_c2

lemma const_of_inv (g : ℍ → ℂ) (hg : MDiff g) (h : ∀ (x : ℝ) (z : ℍ), g (x +ᵥ z) = g z) :
    ∀ z w, g z = g w := by
  have hd := UpperHalfPlane.mdifferentiable_iff.1 hg
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hconn : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hder : ∀ z ∈ {z : ℂ | 0 < z.im}, deriv (g ∘ ofComplex) z = 0 := by
    intro z hz
    have h1 : HasDerivAt (g ∘ ofComplex) (deriv (g ∘ ofComplex) z) (z + ((0 : ℝ) : ℂ)) := by
      simpa using ((hd z hz).differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => z + (x : ℂ)) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
    have h3 := h1.scomp (0 : ℝ) h2
    have h4 : (g ∘ ofComplex) ∘ (fun x : ℝ => z + (x : ℂ)) = fun _ => g ⟨z, hz⟩ := by
      funext x
      have hx : 0 < (z + (x : ℂ)).im := by simpa using hz
      have : ofComplex (z + (x : ℂ)) = x +ᵥ (⟨z, hz⟩ : ℍ) := by
        rw [ofComplex_apply_of_im_pos hx]
        ext
        simp [UpperHalfPlane.coe_vadd, add_comm]
      simp only [Function.comp, this, h]
    rw [h4] at h3
    have := h3.unique (hasDerivAt_const _ _)
    simpa using this
  intro z w
  have := hopen.is_const_of_deriv_eq_zero hconn hd hder z.im_pos w.im_pos
  simpa using this

lemma constTerm_eq {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    constTerm f z = (qExpansion 1 f).coeff 0 := by
  rw [ModularFormClass.qExpansion_coeff_eq_intervalIntegral f one_pos one_mem_strictPeriods_SL 0 z.im_pos]
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_SL)
  have hF : Function.Periodic (fun u : ℝ => (f ∘ ofComplex) ((u : ℂ) + z.im * Complex.I)) 1 := by
    intro u
    have := hper ((u : ℂ) + z.im * Complex.I)
    simp only at this ⊢
    rw [← this]; push_cast; congr 1; ring
  have h1 := hF.intervalIntegral_add_eq z.re 0
  have h2 : ∀ u : ℝ, f (u +ᵥ z) = (fun u : ℝ => (f ∘ ofComplex) ((u : ℂ) + z.im * Complex.I)) (u + z.re) := by
    intro u
    simp only [Function.comp]
    congr 1
    have hx : 0 < (((u + z.re : ℝ) : ℂ) + z.im * Complex.I).im := by simpa using z.im_pos
    rw [ofComplex_apply_of_im_pos hx]
    ext
    rw [UpperHalfPlane.coe_vadd]
    apply Complex.ext <;> simp
  unfold constTerm
  simp_rw [h2]
  rw [intervalIntegral.integral_comp_add_right (fun u : ℝ => (f ∘ ofComplex) ((u : ℂ) + z.im * Complex.I)), zero_add,
    add_comm 1 z.re, h1, zero_add]
  simp only [pow_zero, div_one, one_mul, Complex.ofReal_one]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hx : 0 < (((u : ℝ) : ℂ) + z.im * Complex.I).im := by simpa using z.im_pos
  simp only [Function.comp, ofComplex_apply_of_im_pos hx]

lemma coeff_zero {k : ℤ} (hk : k = 2 ∨ k < 0 ∨ Odd k) (f : ModularForm 𝒮ℒ k) : f = 0 := by
  rcases hk with rfl | hk | hk
  · exact rank_zero_iff_forall_zero.1 ModularForm.levelOne_weight_two_rank_zero f
  · exact rank_zero_iff_forall_zero.1 (ModularForm.levelOne_neg_weight_rank_zero hk) f
  · exact ModularForm.levelOne_odd_weight_eq_zero hk f

end P325883

open P325883 UpperHalfPlane ModularForm MatrixGroups EisensteinSeries OMA.S_mo_325883_c2 in
open scoped Manifold in
theorem OMA.solution : type_of% @OMA.S_mo_325883_c2.main := by
  intro k
  refine ⟨fun f => ⟨?_, ?_, ?_⟩, ?_⟩
  · have : constTerm f = fun _ => (qExpansion 1 f).coeff 0 := funext (constTerm_eq f)
    rw [this]; exact mdifferentiable_const
  · intro x z; rw [constTerm_eq, constTerm_eq]
  · intro z
    rcases Int.even_or_odd k with h | h
    · rw [h.neg_one_zpow, one_mul]
    · rw [coeff_zero (Or.inr (Or.inr h)) f]; simp [constTerm]
  constructor
  · intro H
    by_contra hc
    have hk : Even k ∧ (k = 2 ∨ k < 0 ∨ Odd k) := by
      by_cases h2 : k = 2
      · subst h2; exact ⟨⟨1, rfl⟩, Or.inl rfl⟩
      · have : k < 0 ∧ Even k := by by_contra h; exact hc ⟨h2, h⟩
        exact ⟨this.2, Or.inr (Or.inl this.1)⟩
    obtain ⟨f, hf⟩ := H (fun _ => 1) ⟨mdifferentiable_const, fun _ _ => rfl, fun _ => by
      rw [hk.1.neg_one_zpow, one_mul]⟩
    have := congrFun hf I
    rw [coeff_zero hk.2 f] at this
    simp [constTerm] at this
  · rintro ⟨h2, hn⟩ g ⟨hg, hinv, hpar⟩
    rcases Int.even_or_odd k with h | h
    · have hk0 : 0 ≤ k := by by_contra h'; exact hn ⟨by omega, h⟩
      have hc := const_of_inv g hg hinv
      obtain ⟨f, hf⟩ : ∃ f : ModularForm 𝒮ℒ k, (qExpansion 1 f).coeff 0 = 1 := by
        lift k to ℕ using hk0
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · refine ⟨(1 : ModularForm 𝒮ℒ 0), ?_⟩
          rw [← constTerm_eq _ I]; simp [constTerm]
        · have h3 : 3 ≤ k := by
            have : Even k := by exact_mod_cast h
            obtain ⟨m, rfl⟩ := this
            have : ((m + m : ℕ) : ℤ) ≠ 2 := h2
            omega
          exact ⟨E h3, E_qExpansion_coeff_zero h3 (by exact_mod_cast h)⟩
      refine ⟨g I • f, funext fun z => ?_⟩
      have h1 := constTerm_eq f z
      rw [hf] at h1
      rw [hc z I]
      unfold constTerm at h1 ⊢
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
      rw [h1, mul_one]
    · refine ⟨0, funext fun z => ?_⟩
      have := hpar z
      rw [h.neg_one_zpow] at this
      have : g z = 0 := by linear_combination this / 2
      rw [this]; simp [constTerm]
