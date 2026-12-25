import OMAStatements.S_mo_296788
import Mathlib

namespace OMA_H_S

open Complex OMA.S_mo_296788

lemma const0 (G : ℂ → ℂ) (h : ∀ w, HasDerivAt G 0 w) (x y : ℂ) : G x = G y :=
  is_const_of_deriv_eq_zero (fun w => (h w).differentiableAt) (fun w => (h w).deriv) x y

lemma uniq (d : ℂ) (h : HolExact (fun z => d / z)) : d = 0 := by
  obtain ⟨F, hF⟩ := h
  have hG : ∀ w, HasDerivAt (fun w => F (exp w) - d * w) 0 w := by
    intro w
    have h1 := (hF (exp w) (exp_ne_zero w)).comp w (hasDerivAt_exp w)
    have h2 := h1.sub ((hasDerivAt_id w).const_mul d)
    refine h2.congr_deriv ?_
    field_simp [exp_ne_zero w]
    ring
  have := const0 _ hG (2 * Real.pi * I) 0
  simp [exp_two_pi_mul_I] at this
  simpa [Real.pi_ne_zero, I_ne_zero] using this

lemma exis (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f {0}ᶜ) : ∃ c : ℂ, HolExact (fun z => f z - c / z) := by
  have hg : Differentiable ℂ (fun w => f (exp w) * exp w) := by
    intro w
    have : DifferentiableAt ℂ f (exp w) :=
      hf.differentiableAt (isOpen_compl_singleton.mem_nhds (exp_ne_zero w))
    exact (this.comp w differentiableAt_exp).mul differentiableAt_exp
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, ∀ w, HasDerivAt G (f (exp w) * exp w) w := by
    obtain ⟨G, hG⟩ := hg.isExactOn_univ
    exact ⟨G, fun w => hG w (Set.mem_univ _)⟩
  set p : ℂ := 2 * Real.pi * I with hp
  have hp0 : p ≠ 0 := by simp [hp, Real.pi_ne_zero, I_ne_zero]
  have hep : ∀ w, exp (w + p) = exp w := fun w => by
    rw [exp_add, hp, exp_two_pi_mul_I, mul_one]
  have hT : ∀ w, G (w + p) - G w = G p - G 0 := by
    intro w
    have h : ∀ w, HasDerivAt (fun w => G (w + p) - G w) 0 w := by
      intro w
      have := ((hG (w + p)).comp_add_const w p).sub (hG w)
      rw [hep, sub_self] at this
      exact this
    simpa using const0 _ h w 0
  set c := (G p - G 0) / p with hc
  set H := fun w => G w - c * w with hH
  have hper : Function.Periodic H p := by
    intro w
    have h1 := hT w
    have h2 : c * p = G p - G 0 := by rw [hc]; field_simp
    simp only [hH]
    linear_combination h1 - h2
  have hHd : ∀ w, HasDerivAt H (f (exp w) * exp w - c) w := by
    intro w
    have := (hG w).sub ((hasDerivAt_id w).const_mul c)
    simp at this
    exact this
  refine ⟨c, fun z => H (log z), fun z hz => ?_⟩
  have hev : (fun y => H (log y)) =ᶠ[nhds z] (fun y => H (log z + log (y / z))) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
    have hy0 : y ≠ 0 := hy
    have : exp (log y) = exp (log z + log (y / z)) := by
      rw [exp_add, exp_log hy0, exp_log hz, exp_log (div_ne_zero hy0 hz)]
      field_simp
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 this
    rw [hn, ← hp]
    exact hper.int_mul n _
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun y => log z + log (y / z)) (1 / z) z := by
    have h2 := ((hasDerivAt_id z).div_const z).clog (by simp [hz])
    simpa [hz] using h2.const_add (log z)
  have h3 := hHd (log z + log (z / z))
  have h4 := h3.comp z h1
  refine h4.congr_deriv ?_
  simp [hz, exp_log hz]
  field_simp

lemma four (a : ℤ →₀ ℂ) : HolExact (fun z => ev a z - a (-1) / z) := by
  refine ⟨fun z => ∑ n ∈ a.support, a n / ((n : ℂ) + 1) * z ^ (n + 1), fun z hz => ?_⟩
  have h : ∀ n ∈ a.support, HasDerivAt (fun z : ℂ => a n / ((n : ℂ) + 1) * z ^ (n + 1))
      (a n * z ^ n - if n = -1 then a (-1) / z else 0) z := by
    intro n _
    have := (hasDerivAt_zpow (n + 1) z (Or.inl hz)).const_mul (a n / ((n : ℂ) + 1))
    refine this.congr_deriv ?_
    split_ifs with h
    · subst h; simp [div_eq_mul_inv]
    · have : ((n : ℂ) + 1) ≠ 0 := by
        intro h0
        apply h
        have : ((n + 1 : ℤ) : ℂ) = 0 := by push_cast; exact h0
        have := Int.cast_eq_zero.1 this
        omega
      rw [add_sub_cancel_right]
      push_cast
      field_simp
      ring
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  unfold ev Finsupp.sum
  congr 1
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_div]

end OMA_H_S

open OMA.S_mo_296788 in
theorem OMA.solution : type_of% @OMA.S_mo_296788.main := by
  have un : ∀ (f : ℂ → ℂ) (c d : ℂ), HolExact (fun z => f z - c / z) →
      HolExact (fun z => f z - d / z) → c = d := by
    rintro f c d ⟨F, hF⟩ ⟨G, hG⟩
    have : c - d = 0 := by
      refine OMA_H_S.uniq _ ⟨fun z => G z - F z, fun z hz => ?_⟩
      refine ((hG z hz).sub (hF z hz)).congr_deriv ?_
      ring
    exact sub_eq_zero.1 this
  refine ⟨?_, ?_, ?_, OMA_H_S.four⟩
  · intro f hf
    obtain ⟨c, hc⟩ := OMA_H_S.exis f hf
    exact ⟨c, hc, fun d hd => un f d c hd hc⟩
  · intro F hF z w hz hw
    have h : ∀ w, HasDerivAt (fun w => F (Complex.exp w)) 0 w := by
      intro w
      have := (hF _ (Complex.exp_ne_zero w)).comp w (Complex.hasDerivAt_exp w)
      simpa [Function.comp_def] using this
    have := OMA_H_S.const0 _ h (Complex.log z) (Complex.log w)
    simpa [Complex.exp_log hz, Complex.exp_log hw] using this
  · intro a
    constructor
    · constructor
      · rintro ⟨b, hb⟩
        simpa using hb (-1)
      · intro h
        have hfin : (Function.support fun m : ℤ => a (m - 1) / (m : ℂ)).Finite := by
          refine (a.support.finite_toSet.image (· + 1)).subset fun m hm => ?_
          refine ⟨m - 1, ?_, by simp⟩
          rw [Finset.mem_coe, Finsupp.mem_support_iff]
          intro h0
          exact hm (by simp [h0])
        refine ⟨Finsupp.ofSupportFinite _ hfin, fun n => ?_⟩
        rw [Finsupp.ofSupportFinite_coe]
        simp only [add_sub_cancel_right]
        by_cases hn : n = -1
        · subst hn; simp [h]
        · have : ((n : ℂ) + 1) ≠ 0 := by
            intro h0
            apply hn
            have : ((n + 1 : ℤ) : ℂ) = 0 := by push_cast; exact h0
            have := Int.cast_eq_zero.1 this
            omega
          push_cast
          field_simp
    · constructor
      · intro h
        refine un (ev a) (a (-1)) 0 (OMA_H_S.four a) ?_
        simpa using h
      · intro h
        have := OMA_H_S.four a
        simpa [h] using this
