import OMAStatements.S_mo_71184
import Mathlib

namespace OMA_H_O
open OMA.S_mo_71184

lemma ext_mul {A B : Matrix (Fin 2) (Fin 2) ℤ} (hA : Extends A) (hB : Extends B) :
    Extends (A * B) := by
  obtain ⟨F, G, h1, h2, h3, h4, h5, h6⟩ := hA
  obtain ⟨F', G', k1, k2, k3, k4, k5, k6⟩ := hB
  refine ⟨F ∘ F', G' ∘ G, h1.comp k1, k2.comp h2, h3.comp k3, h4.comp k4, ?_, ?_⟩
  · intro p
    simp only [Function.comp, h5, k5]
  · intro x y
    simp only [Function.comp, k6, h6, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    congr 1 <;> ring

lemma ext_swap : Extends !![0, 1; 1, 0] := by
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : R5 => ((p.2.1, p.1, p.2.2) : R5)) := by
    fun_prop
  refine ⟨_, _, hc, hc, fun p => rfl, fun p => rfl, ?_, ?_⟩
  · intro p
    simp only [rho]; ring
  · intro x y
    simp [torus]

lemma ext_neg : Extends !![-1, 0; 0, 1] := by
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : R5 => ((Complex.conjCLE p.1, p.2.1, p.2.2) : R5)) :=
    (Complex.conjCLE.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨_, _, hc, hc, fun p => by simp, fun p => by simp, ?_, ?_⟩
  · intro p
    simp [rho]
  · intro x y
    simp [torus, ← Complex.exp_conj]

noncomputable def nn (c d s : ℝ) : ℝ := c^2 + d^2 + s^2
noncomputable def kx (a b t c d s : ℝ) : ℝ :=
  ((c^2 - d^2) * a - 2*c*d*b + s^2*a + 2*s*t*d) / nn c d s
noncomputable def ky (a b t c d s : ℝ) : ℝ :=
  ((c^2 - d^2) * b + 2*c*d*a - s^2*b - 2*s*t*c) / nn c d s
noncomputable def kz (a b t c d s : ℝ) : ℝ :=
  (t * (c^2 + d^2 - s^2) + 2*s*(c*b + d*a)) / nn c d s

noncomputable def R (e : ℝ) (p : R5) : R5 :=
  (((kx p.1.re p.1.im p.2.2 p.2.1.re (e*p.2.1.im) (e*(1 - p.2.1.re^2 - p.2.1.im^2)) : ℝ) : ℂ)
    + ((ky p.1.re p.1.im p.2.2 p.2.1.re (e*p.2.1.im) (e*(1 - p.2.1.re^2 - p.2.1.im^2)) : ℝ) : ℂ)
      * Complex.I,
   p.2.1,
   kz p.1.re p.1.im p.2.2 p.2.1.re (e*p.2.1.im) (e*(1 - p.2.1.re^2 - p.2.1.im^2)))

lemma nn_ne (e c d : ℝ) (he : e^2 = 1) : nn c (e*d) (e*(1 - c^2 - d^2)) ≠ 0 := by
  have : nn c (e*d) (e*(1 - c^2 - d^2)) = c^2 + d^2 + (1 - c^2 - d^2)^2 := by
    unfold nn
    linear_combination (d^2 + (1 - c^2 - d^2)^2) * he
  rw [this]
  nlinarith [sq_nonneg (c^2 + d^2 - 1/2), sq_nonneg c, sq_nonneg d]

lemma kinv (a b t c d s : ℝ) (h : nn c d s ≠ 0) :
    kx (kx a b t c d s) (ky a b t c d s) (kz a b t c d s) c (-d) (-s) = a ∧
    ky (kx a b t c d s) (ky a b t c d s) (kz a b t c d s) c (-d) (-s) = b ∧
    kz (kx a b t c d s) (ky a b t c d s) (kz a b t c d s) c (-d) (-s) = t := by
  have h' : nn c (-d) (-s) = nn c d s := by unfold nn; ring
  unfold kx ky kz
  rw [h']
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> unfold nn <;> ring

lemma knorm (a b t c d s : ℝ) (h : nn c d s ≠ 0) :
    kx a b t c d s ^2 + ky a b t c d s ^2 + kz a b t c d s ^2 = a^2 + b^2 + t^2 := by
  unfold kx ky kz
  field_simp
  unfold nn
  ring

lemma R_inv (e : ℝ) (he : e^2 = 1) (p : R5) : R (-e) (R e p) = p := by
  obtain ⟨u, w, t⟩ := p
  obtain ⟨h1, h2, h3⟩ := kinv u.re u.im t w.re (e*w.im) (e*(1 - w.re^2 - w.im^2))
    (nn_ne e _ _ he)
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · apply Complex.ext
    · simpa [R] using h1
    · simpa [R] using h2
  · simpa [R] using h3

lemma smooth_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : ℝ) (he : e^2 = 1)
    (a b t c d : E → ℝ)
    (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b)
    (ht : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) t) (hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c)
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p => kx (a p) (b p) (t p) (c p) (e * d p) (e*(1 - c p^2 - d p^2))) ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p => ky (a p) (b p) (t p) (c p) (e * d p) (e*(1 - c p^2 - d p^2))) ∧
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p => kz (a p) (b p) (t p) (c p) (e * d p) (e*(1 - c p^2 - d p^2))) := by
  have hn : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p => nn (c p) (e * d p) (e*(1 - c p^2 - d p^2))) := by
    unfold nn; fun_prop
  have h0 := fun p => nn_ne e (c p) (d p) he
  unfold kx ky kz
  refine ⟨ContDiff.div ?_ hn h0, ContDiff.div ?_ hn h0, ContDiff.div ?_ hn h0⟩ <;> fun_prop

lemma R_smooth (e : ℝ) (he : e^2 = 1) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (R e) := by
  obtain ⟨h1, h2, h3⟩ := smooth_aux (E := R5) e he (fun p => p.1.re) (fun p => p.1.im)
    (fun p => p.2.2) (fun p => p.2.1.re) (fun p => p.2.1.im)
    (Complex.reCLM.contDiff.comp contDiff_fst) (Complex.imCLM.contDiff.comp contDiff_fst)
    (contDiff_snd.comp contDiff_snd)
    (Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd))
    (Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd))
  exact ((Complex.ofRealCLM.contDiff.comp h1).add
    ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const)).prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk h3)

lemma ext_U : Extends !![1, 2; 0, 1] := by
  refine ⟨R 1, R (-1), R_smooth 1 (by norm_num), R_smooth (-1) (by norm_num),
    R_inv 1 (by norm_num), ?_, ?_, ?_⟩
  · intro p
    have := R_inv (-1) (by norm_num) p
    rwa [neg_neg] at this
  · rintro ⟨u, w, t⟩
    have := knorm u.re u.im t w.re (1*w.im) (1*(1 - w.re^2 - w.im^2)) (nn_ne 1 _ _ (by norm_num))
    simp only [rho, R, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination this
  · intro x y
    have hs : 1 - Real.cos y ^2 - Real.sin y ^2 = 0 := by
      linear_combination - Real.sin_sq_add_cos_sq y
    have hn : nn (Real.cos y) (Real.sin y) 0 = 1 := by
      unfold nn; linear_combination Real.sin_sq_add_cos_sq y
    have e1 : ((!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) * x
      + ((!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) * y = x + 2*y := by simp
    have e2 : ((!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * x
      + ((!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) * y = y := by simp
    rw [e1, e2]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · apply Complex.ext
      · simp only [R, torus, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, hs, one_mul, mul_zero, kx, ky, hn, Real.cos_add, Real.cos_two_mul',
          Real.sin_two_mul]
        ring
      · simp only [R, torus, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, hs, one_mul, mul_zero, kx, ky, hn, Real.sin_add, Real.cos_two_mul',
          Real.sin_two_mul]
        ring
    · simp only [R, torus, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hs, one_mul,
        mul_zero, kz, hn]
      ring

lemma cg {a b c d a' b' c' d' : ℤ} (h : Extends !![a, b; c, d]) (h1 : a = a') (h2 : b = b')
    (h3 : c = c') (h4 : d = d') : Extends !![a', b'; c', d'] := by
  subst h1 h2 h3 h4; exact h

lemma mul' {a b c d a' b' c' d' : ℤ} (h : Extends !![a, b; c, d])
    (h' : Extends !![a', b'; c', d']) :
    Extends !![a*a'+b*c', a*b'+b*d'; c*a'+d*c', c*b'+d*d'] := by
  have := ext_mul h h'
  rwa [Matrix.mul_fin_two] at this

lemma ext_one : Extends !![1, 0; 0, 1] :=
  cg (mul' ext_neg ext_neg) (by ring) (by ring) (by ring) (by ring)

lemma ext_U' : Extends !![1, -2; 0, 1] :=
  cg (mul' (mul' ext_neg ext_U) ext_neg) (by ring) (by ring) (by ring) (by ring)

lemma ext_Uk (k : ℤ) : Extends !![1, 2*k; 0, 1] := by
  induction k using Int.induction_on with
  | zero => exact cg ext_one rfl (by ring) rfl rfl
  | succ i ih => exact cg (mul' ih ext_U) (by ring) (by ring) (by ring) (by ring)
  | pred i ih => exact cg (mul' ih ext_U') (by ring) (by ring) (by ring) (by ring)

lemma sw {a b c d : ℤ} (h : Extends !![c, d; a, b]) : Extends !![a, b; c, d] :=
  cg (mul' ext_swap h) (by ring) (by ring) (by ring) (by ring)

lemma up (k : ℤ) {a b c d : ℤ} (h : Extends !![a + 2*k*c, b + 2*k*d; c, d]) :
    Extends !![a, b; c, d] :=
  cg (mul' (ext_Uk (-k)) h) (by ring) (by ring) (by ring) (by ring)

lemma ext_neg2 : Extends !![1, 0; 0, -1] :=
  cg (mul' (mul' ext_swap ext_neg) ext_swap) (by ring) (by ring) (by ring) (by ring)

lemma base (a b d : ℤ) (h : a*d = 1 ∨ a*d = -1) (hb : 2 ∣ b*d) : Extends !![a, b; 0, d] := by
  have hd : d = 1 ∨ d = -1 := by
    apply Int.isUnit_iff.mp
    rcases h with h | h
    · exact IsUnit.of_mul_eq_one a (by linarith [mul_comm a d])
    · exact IsUnit.of_mul_eq_one (-a) (by linear_combination -h)
  have ha : a = 1 ∨ a = -1 := by
    rcases hd with rfl | rfl <;> omega
  obtain ⟨k, hk⟩ := hb
  have hdiag : Extends !![a, 0; 0, d] := by
    rcases ha with rfl | rfl <;> rcases hd with rfl | rfl
    · exact ext_one
    · exact ext_neg2
    · exact ext_neg
    · exact cg (mul' ext_neg ext_neg2) (by ring) (by ring) (by ring) (by ring)
  have hdd : d*d = 1 := by rcases hd with rfl | rfl <;> norm_num
  exact cg (mul' (ext_Uk k) hdiag) (by ring) (by linear_combination b*hdd - d*hk) (by ring) (by ring)

lemma key : ∀ n : ℕ, ∀ a b c d : ℤ, a.natAbs + c.natAbs ≤ n →
    (a*d - b*c = 1 ∨ a*d - b*c = -1) → 2 ∣ a*c → 2 ∣ b*d → Extends !![a, b; c, d] := by
  intro n
  induction n with
  | zero =>
    intro a b c d hn h _ _
    have h1 : a = 0 := by omega
    have h2 : c = 0 := by omega
    subst h1 h2
    simp at h
  | succ n ih =>
    intro a b c d hn h h1 h2
    by_cases hc : c = 0
    · subst hc
      exact base a b d (by simpa using h) h2
    by_cases ha : a = 0
    · subst ha
      apply sw
      refine base c d b ?_ (by rwa [mul_comm])
      rcases h with h | h
      · right; linear_combination -h
      · left; linear_combination -h
    obtain ⟨m, hm⟩ := h1
    obtain ⟨l, hl⟩ := h2
    have stepA : ∀ k : ℤ, (a + 2*k*c).natAbs < a.natAbs → Extends !![a, b; c, d] := by
      intro k hk
      apply up k
      refine ih _ _ _ _ (by omega) ?_ ⟨m + k*c*c, by linear_combination hm⟩
        ⟨l + k*d*d, by linear_combination hl⟩
      rcases h with h | h
      · left; linear_combination h
      · right; linear_combination h
    have stepC : ∀ k : ℤ, (c + 2*k*a).natAbs < c.natAbs → Extends !![a, b; c, d] := by
      intro k hk
      apply sw
      apply up k
      apply sw
      refine ih _ _ _ _ (by omega) ?_ ⟨m + k*a*a, by linear_combination hm⟩
        ⟨l + k*b*b, by linear_combination hl⟩
      rcases h with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases lt_trichotomy a.natAbs c.natAbs with hlt | heq | hlt
    · have : (c + 2*1*a).natAbs < c.natAbs ∨ (c + 2*(-1)*a).natAbs < c.natAbs := by omega
      exact this.elim (stepC _) (stepC _)
    · exfalso
      have h2c : (2:ℤ) ∣ c := by
        rcases Int.prime_two.dvd_or_dvd (Dvd.intro m hm.symm) with h' | h' <;> omega
      have h2a : (2:ℤ) ∣ a := by omega
      have h3 : (2:ℤ) ∣ a*d - b*c := dvd_sub (h2a.mul_right d) (h2c.mul_left b)
      omega
    · have : (a + 2*1*c).natAbs < a.natAbs ∨ (a + 2*(-1)*c).natAbs < a.natAbs := by omega
      exact this.elim (stepA _) (stepA _)

lemma all (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det = 1 ∨ A.det = -1) (hq : PreservesQ A) :
    Extends A := by
  rw [Matrix.eta_fin_two A]
  rw [Matrix.det_fin_two] at h
  refine key _ _ _ _ _ le_rfl h ?_ ?_
  · have := hq 1 0
    simp only [mul_one, mul_zero, add_zero] at this
    exact Int.modEq_zero_iff_dvd.mp this
  · have := hq 0 1
    simp only [mul_one, mul_zero, zero_add] at this
    exact Int.modEq_zero_iff_dvd.mp this

lemma conj_eq : T4 * T3 * T4⁻¹ = !![2, 1; -1, 0] := by
  have : T4⁻¹ = !![1, 0; 1, 1] := Matrix.inv_eq_right_inv (by unfold T4; decide)
  rw [this]; unfold T4 T3; decide

lemma conj_q : PreservesQ (T4 * T3 * T4⁻¹) := by
  rw [conj_eq]
  intro x y
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  refine ⟨-(x*x) - x*y, ?_⟩
  simp
  ring

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_71184.main := by
  refine ⟨?_, OMA_H_O.all _ ?_ OMA_H_O.conj_q, OMA_H_O.all, OMA_H_O.conj_q, ?_, ?_⟩
  · intro x y
    simp only [OMA.S_mo_71184.rho, OMA.S_mo_71184.torus, Complex.normSq_apply,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.sin_sq_add_cos_sq x + Real.sin_sq_add_cos_sq y
  · left
    rw [OMA_H_O.conj_eq, Matrix.det_fin_two_of]; norm_num
  · intro h
    have := h 0 1
    simp [OMA.S_mo_71184.T3, Int.ModEq] at this
  · intro h
    have := h 1 0
    simp [OMA.S_mo_71184.T4, Int.ModEq] at this
