import OMAStatements.S_mo_112295
import Mathlib
-- Credit: @pankajarm
open Complex

namespace X121w7P
noncomputable abbrev e1 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
noncomputable abbrev f1 : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, Real.sqrt 3 / 2]

lemma i11 : inner ℝ e1 e1 = 1 := by
  simp only [e1, PiLp.inner_apply, Fin.sum_univ_two]; simp
lemma i12 : inner ℝ e1 f1 = 1/2 := by
  simp only [e1, f1, PiLp.inner_apply, Fin.sum_univ_two]; simp
lemma i21 : inner ℝ f1 e1 = 1/2 := by
  simp only [e1, f1, PiLp.inner_apply, Fin.sum_univ_two]; simp
lemma i22 : inner ℝ f1 f1 = 1 := by
  simp only [f1, PiLp.inner_apply, Fin.sum_univ_two]; simp
  rw [abs_of_nonneg (Real.sqrt_nonneg 3), div_pow, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  norm_num

lemma inner_comb (a b c d : ℝ) :
    inner ℝ (a • e1 + b • f1) (c • e1 + d • f1) = a*c + (a*d+b*c)/2 + b*d := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    i11, i12, i21, i22]
  ring

lemma exp_shift (x y : ℂ) (k : ℤ) (h : x = y + k * (2 * Real.pi * I)) : cexp x = cexp y := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma sn (z τ : ℂ) (hτ : 0 < τ.im) : Summable fun n : ℤ => ‖jacobiTheta₂_term n z τ‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_jacobiTheta₂_term_le hτ le_rfl le_rfl n)
    (by simpa using summable_pow_mul_jacobiTheta₂_term_bound |z.im| hτ 0)

noncomputable def par : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ :=
  Sum.elim (fun p => (p.1 - p.2, 2 * p.2)) (fun p => (p.1 - p.2, 2 * p.2 + 1))

lemma par_bij : Function.Bijective par := by
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;> simp [par, Prod.ext_iff] at h ⊢ <;> omega
  · rintro ⟨a, b⟩
    obtain ⟨c, rfl | rfl⟩ := Int.even_or_odd' b
    · exact ⟨Sum.inl (a + c, c), by simp [par]⟩
    · exact ⟨Sum.inr (a + c, c), by simp [par]⟩

section
variable (t s : ℝ) (ht : 0 < t) (hs : (s : ℂ) = 3 * t) (hts : (t : ℂ) * s = 1)

noncomputable def G (p : ℤ × ℤ) : ℂ :=
  cexp (Real.pi * I * (1 + I * t) * (((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ) : ℂ))

include hs in
lemma hev (m c : ℤ) : G t (m - c, 2 * c) =
    jacobiTheta₂_term m (1/2) (I * t) * jacobiTheta₂_term c (1/2) (I * s) := by
  obtain ⟨k1, hk1⟩ := Int.even_mul_pred_self m
  obtain ⟨k2, hk2⟩ := Int.even_mul_pred_self c
  have hkz : (m ^ 2 + 3 * c ^ 2 - m - c : ℤ) = 2 * (k1 + 3 * k2 + c) := by
    linear_combination hk1 + 3 * hk2
  have hk : ((m ^ 2 + 3 * c ^ 2 - m - c : ℤ) : ℂ) = ((2 * (k1 + 3 * k2 + c) : ℤ) : ℂ) := by
    rw [hkz]
  push_cast at hk
  simp only [G, jacobiTheta₂_term, ← Complex.exp_add]
  apply exp_shift _ _ (k1 + 3 * k2 + c)
  push_cast
  linear_combination (Real.pi * I) * hk - (Real.pi * I ^ 2 * c ^ 2) * hs

include hs in
lemma hod (m c : ℤ) : G t (m - c, 2 * c + 1) =
    -(cexp (-(Real.pi * t))) * (jacobiTheta₂_term m (I * t / 2) (I * t) *
      jacobiTheta₂_term c (I * s / 2) (I * s)) := by
  obtain ⟨k1, hk1⟩ := Int.even_mul_succ_self m
  obtain ⟨k2, hk2⟩ := Int.even_mul_succ_self c
  have hkz : (m ^ 2 + m + 3 * c ^ 2 + 3 * c + 1 : ℤ) = 2 * (k1 + 3 * k2) + 1 := by
    linear_combination hk1 + 3 * hk2
  have hk : ((m ^ 2 + m + 3 * c ^ 2 + 3 * c + 1 : ℤ) : ℂ) = ((2 * (k1 + 3 * k2) + 1 : ℤ) : ℂ) := by
    rw [hkz]
  push_cast at hk
  rw [show -(cexp (-(Real.pi * t))) = cexp (Real.pi * I) * cexp (-(Real.pi * t)) by
    rw [Complex.exp_pi_mul_I]; ring]
  simp only [G, jacobiTheta₂_term, ← Complex.exp_add]
  apply exp_shift _ _ (k1 + 3 * k2)
  push_cast
  linear_combination (Real.pi * I) * hk - (Real.pi * I ^ 2 * (c + c ^ 2)) * hs +
    (Real.pi * t) * Complex.I_sq

lemma feq (a b : ℝ) (ha : 0 < a) (hab : (a : ℂ) * b = 1) :
    jacobiTheta₂ (1/2) (I * a) = 1 / (a : ℂ) ^ (1/2 : ℂ) * cexp (-(Real.pi * b / 4)) *
      jacobiTheta₂ (I * b / 2) (I * b) := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [jacobiTheta₂_functional_equation]
  have a1 : -I * (I * a) = (a : ℂ) := by linear_combination (-(a : ℂ)) * Complex.I_sq
  have a2 : (1/2 : ℂ) / (I * a) = -(I * b / 2) := by
    field_simp
    linear_combination (-(1:ℂ)) * hab + ((a:ℂ) * b) * Complex.I_sq
  have a3 : -1 / (I * a) = I * b := by
    field_simp
    linear_combination hab + (- (a:ℂ) * b) * Complex.I_sq
  have a4 : -Real.pi * I * (1/2 : ℂ) ^ 2 / (I * a) = -(Real.pi * b / 4) := by
    field_simp
    linear_combination 4 * hab
  rw [a1, a2, a3, a4, jacobiTheta₂_neg_left]
end
lemma coord (a b : ℝ) : (a • e1 + b • f1) 1 = b * (Real.sqrt 3 / 2) ∧ (a • e1 + b • f1) 0 = a + b/2 := by
  simp [e1, f1]
  ring

lemma hL (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ OMA.S_mo_112295.hexLattice ↔ ∃ a b : ℤ, a • e1 + b • f1 = x := by
  show x ∈ Submodule.span ℤ {e1, f1} ↔ _
  exact Submodule.mem_span_pair

lemma part1 : ¬ ∃ v w : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ w ≠ 0 ∧ inner ℝ v w = 0 ∧
        OMA.S_mo_112295.hexLattice = (Submodule.span ℤ {v, w}).toAddSubgroup := by
  rintro ⟨v, w, -, -, hvw, heq⟩
  have hM : ∀ x, x ∈ OMA.S_mo_112295.hexLattice ↔ ∃ a b : ℤ, a • v + b • w = x := fun x => by
    rw [heq, Submodule.mem_toAddSubgroup]; exact Submodule.mem_span_pair
  obtain ⟨p, q, hpq⟩ := (hL v).1 ((hM v).2 ⟨1, 0, by simp⟩)
  obtain ⟨p', q', hpq'⟩ := (hL w).1 ((hM w).2 ⟨0, 1, by simp⟩)
  obtain ⟨a, b, hab⟩ := (hM e1).1 ((hL e1).2 ⟨1, 0, by simp⟩)
  obtain ⟨c, d, hcd⟩ := (hM f1).1 ((hL f1).2 ⟨0, 1, by simp⟩)
  have hwv : inner ℝ w v = 0 := by rw [real_inner_comm]; exact hvw
  have hvv : inner ℝ v v = ((p ^ 2 + p * q + q ^ 2 : ℤ) : ℝ) := by
    rw [← hpq]; simp only [← Int.cast_smul_eq_zsmul ℝ]; rw [inner_comb]; push_cast; ring
  have hww : inner ℝ w w = ((p' ^ 2 + p' * q' + q' ^ 2 : ℤ) : ℝ) := by
    rw [← hpq']; simp only [← Int.cast_smul_eq_zsmul ℝ]; rw [inner_comb]; push_cast; ring
  have key : inner ℝ e1 f1 = ((a * c * (p ^ 2 + p * q + q ^ 2) +
      b * d * (p' ^ 2 + p' * q' + q' ^ 2) : ℤ) : ℝ) := by
    rw [← hab, ← hcd]
    simp only [← Int.cast_smul_eq_zsmul ℝ, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hvw, hwv, hvv, hww]
    push_cast; ring
  rw [i12] at key
  have h2 : ((2 * (a * c * (p ^ 2 + p * q + q ^ 2) +
      b * d * (p' ^ 2 + p' * q' + q' ^ 2)) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast at key ⊢; linarith
  have h3 := Int.cast_injective h2
  omega

noncomputable def gL (p : ℤ × ℤ) : OMA.S_mo_112295.hexLattice :=
  ⟨(p.1 : ℝ) • e1 + (p.2 : ℝ) • f1, (hL _).2 ⟨p.1, p.2, by simp [← Int.cast_smul_eq_zsmul ℝ]⟩⟩

lemma gL_bij : Function.Bijective gL := by
  constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h' := congrArg (fun x : OMA.S_mo_112295.hexLattice => (x : EuclideanSpace ℝ (Fin 2))) h
    simp only [gL] at h'
    have c1 := congrArg (· 1) h'
    have c0 := congrArg (· 0) h'
    simp only [(coord _ _).1, (coord _ _).2] at c1 c0
    have hs3 : Real.sqrt 3 / 2 ≠ 0 := by positivity
    have hbd : (b : ℝ) = d := mul_right_cancel₀ hs3 c1
    have hac : (a : ℝ) = c := by linarith
    simp only [Prod.mk.injEq]
    exact ⟨by exact_mod_cast hac, by exact_mod_cast hbd⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a, b, rfl⟩ := (hL x).1 hx
    exact ⟨(a, b), Subtype.ext (by simp [gL, ← Int.cast_smul_eq_zsmul ℝ])⟩

lemma gL_norm (p : ℤ × ℤ) :
    ‖((gL p : OMA.S_mo_112295.hexLattice) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ) := by
  simp only [gL]
  rw [← real_inner_self_eq_norm_sq, inner_comb]; push_cast; ring

lemma theta_zero (t s : ℝ) (ht : 0 < t) (hs0 : 0 < s) (hs : (s : ℂ) = 3 * t)
    (hts : (t : ℂ) * s = 1) :
    OMA.S_mo_112295.theta OMA.S_mo_112295.hexLattice (1 + I * t) = 0 := by
  unfold OMA.S_mo_112295.theta
  rw [← (Equiv.ofBijective gL gL_bij).tsum_eq]
  simp only [Equiv.ofBijective_apply, gL_norm]
  change ∑' p, G t p = 0
  rw [← (Equiv.ofBijective par par_bij).tsum_eq]
  have hτt : 0 < (I * (t : ℂ)).im := by simpa using ht
  have hτs : 0 < (I * (s : ℂ)).im := by simpa using hs0
  have e1f : (G t ∘ (Equiv.ofBijective par par_bij)) ∘ Sum.inl =
      fun p : ℤ × ℤ => jacobiTheta₂_term p.1 (1/2) (I * t) * jacobiTheta₂_term p.2 (1/2) (I * s) := by
    funext p; exact hev t s hs p.1 p.2
  have o1f : (G t ∘ (Equiv.ofBijective par par_bij)) ∘ Sum.inr =
      fun p : ℤ × ℤ => -(cexp (-(Real.pi * t))) * (jacobiTheta₂_term p.1 (I * t / 2) (I * t) *
        jacobiTheta₂_term p.2 (I * s / 2) (I * s)) := by
    funext p; exact hod t s hs p.1 p.2
  have S1 := summable_mul_of_summable_norm (sn (1/2) _ hτt) (sn (1/2) _ hτs)
  have S2 := (summable_mul_of_summable_norm (sn (I * t / 2) _ hτt) (sn (I * s / 2) _ hτs)).mul_left
    (-(cexp (-(Real.pi * t))))
  have S1' : Summable ((G t ∘ ⇑(Equiv.ofBijective par par_bij)) ∘ Sum.inl) := by
    rw [e1f]; exact S1
  have S2' : Summable ((G t ∘ ⇑(Equiv.ofBijective par par_bij)) ∘ Sum.inr) := by
    rw [o1f]; exact S2
  have hsplit := Summable.tsum_sum S1' S2'
  simp only [Function.comp_apply] at hsplit
  rw [hsplit]
  have E1 := congrFun e1f
  have O1 := congrFun o1f
  simp only [Function.comp_apply] at E1 O1
  simp only [E1, O1]
  rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm (sn (1/2) _ hτt) (sn (1/2) _ hτs),
    ← tsum_mul_tsum_of_summable_norm (sn (I * t / 2) _ hτt) (sn (I * s / 2) _ hτs)]
  change jacobiTheta₂ (1/2) (I * t) * jacobiTheta₂ (1/2) (I * s) +
    -cexp (-(Real.pi * t)) * (jacobiTheta₂ (I * t / 2) (I * t) * jacobiTheta₂ (I * s / 2) (I * s)) = 0
  rw [feq t s ht hts, feq s t hs0 (by rw [mul_comm]; exact hts)]
  have hp : (t : ℂ) ^ (1/2 : ℂ) * (s : ℂ) ^ (1/2 : ℂ) = 1 := by
    rw [← Complex.mul_cpow_ofReal_nonneg ht.le hs0.le, hts]; simp
  have he : cexp (-(Real.pi * s / 4)) * cexp (-(Real.pi * t / 4)) = cexp (-(Real.pi * t)) := by
    rw [← Complex.exp_add]; congr 1; linear_combination (-(Real.pi : ℂ) / 4) * hs
  have hp' : 1 / (t : ℂ) ^ (1/2 : ℂ) * (1 / (s : ℂ) ^ (1/2 : ℂ)) = 1 := by
    rw [one_div_mul_one_div, hp, div_one]
  linear_combination (cexp (-(Real.pi * s / 4)) * cexp (-(Real.pi * t / 4)) *
    jacobiTheta₂ (I * s / 2) (I * s) * jacobiTheta₂ (I * t / 2) (I * t)) * hp' +
    (jacobiTheta₂ (I * t / 2) (I * t) * jacobiTheta₂ (I * s / 2) (I * s)) * he
end X121w7P

theorem OMA.solution : type_of% @OMA.S_mo_112295.main := by
  refine ⟨X121w7P.part1, 1 + I * ((Real.sqrt 3 / 3 : ℝ) : ℂ), ?_, ?_⟩
  · simp
  · have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h0 : 0 < Real.sqrt 3 := by positivity
    apply X121w7P.theta_zero _ (Real.sqrt 3) (by positivity) h0
    · push_cast; ring
    · have : (Real.sqrt 3 / 3) * Real.sqrt 3 = 1 := by rw [div_mul_eq_mul_div, h3]; norm_num
      exact_mod_cast this
