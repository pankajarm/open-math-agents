import OMAStatements.S_mo_427994_c2
import Mathlib

namespace P3d
open MvPolynomial OMA.S_mo_427994_c2

abbrev P := MvPolynomial (Fin 2) ℂ

theorem act_add (a b c : ℂ) (p q : P) : act a b c (p + q) = act a b c p + act a b c q := by
  simp only [act, map_add, mul_add, smul_eq_C_mul]; ring

theorem act_mul (a b c : ℂ) (p q : P) : act a b c (p * q) = act a b c p * q + p * act a b c q := by
  simp only [act, Derivation.leibniz, smul_eq_mul, smul_eq_C_mul]; ring

theorem act_C (a b c r : ℂ) : act a b c (C r) = 0 := by simp [act]

theorem act_X0 (a b c : ℂ) : act a b c (X 0) = C a * X 0 + C c * X 1 := by
  simp [act, smul_eq_C_mul, pderiv_X]

theorem act_X1 (a b c : ℂ) : act a b c (X 1) = C b * X 0 - C a * X 1 := by
  simp [act, smul_eq_C_mul, pderiv_X]; ring

theorem act_pow (a b c : ℂ) (p : P) (n : ℕ) :
    act a b c (p ^ n) = C (n : ℂ) * p ^ (n - 1) * act a b c p := by
  induction n with
  | zero => simpa using act_C a b c 1
  | succ n ih =>
    rw [pow_succ, act_mul, ih]
    rcases n with _ | n
    · simp
    · simp [pow_succ]; ring

theorem act_sum (a b c : ℂ) {k : ℕ} (v : Fin k → P) : act a b c (∑ i, v i) = ∑ i, act a b c (v i) := by
  simp only [act, map_sum, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]

/-- the substitution -/
noncomputable def sub (p q r s : ℂ) : P →ₐ[ℂ] P := aeval ![C p * X 0 + C q * X 1, C r * X 0 + C s * X 1]

theorem sub0 (p q r s : ℂ) : sub p q r s (X 0) = C p * X 0 + C q * X 1 := by simp [sub]
theorem sub1 (p q r s : ℂ) : sub p q r s (X 1) = C r * X 0 + C s * X 1 := by simp [sub]
theorem subC (p q r s t : ℂ) : sub p q r s (C t) = C t := by
  rw [← algebraMap_eq, AlgHom.commutes]

theorem twine (p q r s a b c a' b' c' : ℂ)
    (h1 : p * a + q * b = a' * p + c' * r) (h2 : p * c - q * a = a' * q + c' * s)
    (h3 : r * a + s * b = -a' * r + b' * p) (h4 : r * c - s * a = -a' * s + b' * q) (f : P) :
    act a b c (sub p q r s f) = sub p q r s (act a' b' c' f) := by
  have g1 := congrArg (C (σ := Fin 2)) h1
  have g2 := congrArg (C (σ := Fin 2)) h2
  have g3 := congrArg (C (σ := Fin 2)) h3
  have g4 := congrArg (C (σ := Fin 2)) h4
  simp only [C_add, C_sub, C_mul, C_neg] at g1 g2 g3 g4
  induction f using MvPolynomial.induction_on with
  | C t => rw [subC, act_C, act_C, map_zero]
  | add f g hf hg => rw [map_add, act_add, act_add, map_add, hf, hg]
  | mul_X f i hf =>
    have hX : act a b c (sub p q r s (X i)) = sub p q r s (act a' b' c' (X i)) := by
     fin_cases i
     · simp only [Fin.zero_eta, sub0, act_X0, act_add, act_mul, act_C, act_X1, map_add, map_mul, subC, sub1]
       linear_combination X 0 * g1 + X 1 * g2
     · simp only [Fin.mk_one, sub0, act_X0, act_add, act_mul, act_C, act_X1, map_sub, map_mul, subC, sub1]
       linear_combination X 0 * g3 + X 1 * g4
    rw [map_mul, act_mul, act_mul, map_add, map_mul, map_mul, hf, hX]

theorem inv1 (p q r s p' q' r' s' : ℂ) (e1 : p' * p + q' * r = 1) (e2 : p' * q + q' * s = 0)
    (e3 : r' * p + s' * r = 0) (e4 : r' * q + s' * s = 1) (f : P) :
    sub p q r s (sub p' q' r' s' f) = f := by
  have g1 := congrArg (C (σ := Fin 2)) e1
  have g2 := congrArg (C (σ := Fin 2)) e2
  have g3 := congrArg (C (σ := Fin 2)) e3
  have g4 := congrArg (C (σ := Fin 2)) e4
  simp only [C_add, C_mul, C_1, C_0] at g1 g2 g3 g4
  have : (sub p q r s).comp (sub p' q' r' s') = AlgHom.id ℂ P := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, AlgHom.comp_apply, sub0, sub1, map_add, map_mul, subC, AlgHom.id_apply]
      linear_combination X 0 * g1 + X 1 * g2
    · simp only [Fin.mk_one, AlgHom.comp_apply, sub0, sub1, map_add, map_mul, subC, AlgHom.id_apply]
      linear_combination X 0 * g3 + X 1 * g4
  exact DFunLike.congr_fun this f

theorem exinv (p q r s : ℂ) (h : p * s - q * r ≠ 0) : ∃ p' q' r' s' : ℂ,
    (∀ f, sub p q r s (sub p' q' r' s' f) = f) ∧ (∀ f, sub p' q' r' s' (sub p q r s f) = f) := by
  have ht := inv_mul_cancel₀ h
  generalize (p * s - q * r)⁻¹ = t at ht
  refine ⟨s * t, -q * t, -r * t, p * t, inv1 _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_, inv1 _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_⟩
  · linear_combination ht
  · ring
  · ring
  · linear_combination ht
  · linear_combination ht
  · ring
  · ring
  · linear_combination ht

theorem sub_hom (p q r s : ℂ) (f : P) (d : ℕ) (h : f.IsHomogeneous d) : (sub p q r s f).IsHomogeneous d := by
  have := h.aeval (g := (![C p * X 0 + C q * X 1, C r * X 0 + C s * X 1] : Fin 2 → P)) (n := 1) (by
    intro i
    fin_cases i
    · change (C p * X 0 + C q * X 1 : P).IsHomogeneous 1; exact ((isHomogeneous_X ℂ (0 : Fin 2)).C_mul p).add ((isHomogeneous_X ℂ (1 : Fin 2)).C_mul q)
    · change (C r * X 0 + C s * X 1 : P).IsHomogeneous 1; exact ((isHomogeneous_X ℂ (0 : Fin 2)).C_mul r).add ((isHomogeneous_X ℂ (1 : Fin 2)).C_mul s))
  rw [one_mul] at this; exact this

theorem coeff_act (μ : ℂ) (f : P) (m : Fin 2 →₀ ℕ) :
    coeff m (act μ 0 0 f) = μ * ((m 0 : ℂ) - m 1) * coeff m f := by
  induction f using MvPolynomial.induction_on' with
  | monomial u t =>
    simp only [act, X_mul_pderiv_monomial, zero_smul, add_zero, coeff_smul, coeff_sub, coeff_monomial]
    split_ifs with h
    · subst h; simp; ring
    · simp
  | add f g hf hg => rw [act_add, coeff_add, hf, hg, coeff_add]; ring

/-- diagonalization -/
theorem diag0 (a b c : ℂ) (h : a ^ 2 + b * c ≠ 0) : ∃ μ p q r s : ℂ, p * s - q * r ≠ 0 ∧
    p * a + q * b = μ * p ∧ p * c - q * a = μ * q ∧ r * a + s * b = -μ * r ∧ r * c - s * a = -μ * s := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 + b * c) (n := 2) (by norm_num)
  have h0 : μ ≠ 0 := by rintro rfl; apply h; rw [← hμ]; ring
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · exact ⟨a, 1, 0, 0, 1, by simp, by simp, by simp [hc], by simp [hb], by simp⟩
    · refine ⟨μ, μ + a, c, -μ + a, c, ?_, ?_, ?_, ?_, ?_⟩
      · have : (μ + a) * c - c * (-μ + a) = 2 * μ * c := by ring
        rw [this]; simp [h0, hc]
      · linear_combination -hμ
      · ring
      · linear_combination -hμ
      · ring
  · refine ⟨μ, b, μ - a, b, -μ - a, ?_, ?_, ?_, ?_, ?_⟩
    · have : b * (-μ - a) - (μ - a) * b = -(2 * μ * b) := by ring
      rw [this]; simp [h0, hb]
    · ring
    · linear_combination -hμ
    · ring
    · linear_combination -hμ

theorem diag (a b c : ℂ) (h : a ^ 2 + b * c ≠ 0) : ∃ μ p q r s : ℂ, 0 ≤ μ.re ∧ p * s - q * r ≠ 0 ∧
    p * a + q * b = μ * p ∧ p * c - q * a = μ * q ∧ r * a + s * b = -μ * r ∧ r * c - s * a = -μ * s := by
  obtain ⟨μ, p, q, r, s, h0, h1, h2, h3, h4⟩ := diag0 a b c h
  by_cases hr : 0 ≤ μ.re
  · exact ⟨μ, p, q, r, s, hr, h0, h1, h2, h3, h4⟩
  · refine ⟨-μ, r, s, p, q, by simp; linarith, ?_, h3, h4, by simpa using h1, by simpa using h2⟩
    intro e; apply h0; linear_combination -e

theorem back (p q r s : ℂ) (h : p * s - q * r ≠ 0) (f : P) (b' l : ℂ) (hl : act 1 b' 0 f = l • f) :
    ∃ a b c : ℂ, Semisimple a b c ∧ act a b c (sub p q r s f) = l • sub p q r s f := by
  have ht := inv_mul_cancel₀ h
  generalize (p * s - q * r)⁻¹ = t at ht
  refine ⟨(s * p - q * (-r + b' * p)) * t, (p * (-r + b' * p) - r * p) * t,
    (s * q - q * (-s + b' * q)) * t, Or.inr ?_, ?_⟩
  · have : ((s * p - q * (-r + b' * p)) * t) ^ 2 + (p * (-r + b' * p) - r * p) * t *
      ((s * q - q * (-s + b' * q)) * t) = 1 := by
      linear_combination (t * (p * s - q * r) + 1) * ht
    rw [this]; exact one_ne_zero
  · rw [twine p q r s _ _ _ 1 b' 0 ?_ ?_ ?_ ?_ f, hl, map_smul]
    · linear_combination p * ht
    · linear_combination q * ht
    · linear_combination (-r + b' * p) * ht
    · linear_combination (-s + b' * q) * ht

theorem fin2 (m : Fin 2 →₀ ℕ) (i j : ℕ) (h0 : m 0 = i) (h1 : m 1 = j) :
    m = Finsupp.single 0 i + Finsupp.single 1 j := by
  ext k; fin_cases k <;> simp [h0, h1]

theorem small (d : ℕ) (hd : d ≤ 4) (f : P) (hf : f.IsHomogeneous d)
    (h : ∀ m : Fin 2 →₀ ℕ, coeff m f ≠ 0 → m 1 < m 0) :
    ∃ b l : ℂ, l ≠ 0 ∧ act 1 b 0 f = l • f := by
  have hdeg : ∀ m : Fin 2 →₀ ℕ, coeff m f ≠ 0 → m 0 + m 1 = d := by
    intro m hm
    by_contra hne
    exact hm (hf.coeff_eq_zero (by rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two]))
  by_cases h0 : f = 0
  · exact ⟨0, 1, one_ne_zero, by subst h0; simp [act]⟩
  by_cases hβ : ∀ m : Fin 2 →₀ ℕ, coeff m f ≠ 0 → m 1 = 0
  · refine ⟨0, d, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := ne_zero_iff.1 h0
      have := hdeg m hm
      have := h m hm
      exact_mod_cast (by omega : d ≠ 0)
    · ext m
      rw [coeff_act, coeff_smul]
      by_cases hm : coeff m f = 0
      · simp [hm]
      · have h1 := hβ m hm
        have h2 := hdeg m hm
        rw [h1, ← h2, h1]; simp
  · push Not at hβ
    obtain ⟨m, hm, hm1⟩ := hβ
    have a1 := hdeg m hm
    have a2 := h m hm
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have hme : m = Finsupp.single 0 e + Finsupp.single 1 1 := fin2 m _ _ (by omega) (by omega)
    set β := coeff m f with hβd
    set α := coeff (Finsupp.single 0 (e + 1) + Finsupp.single 1 0) f with hα
    have hfe : f = X 0 ^ e * (C α * X 0 + C β * X 1) := by
      have : X 0 ^ e * (C α * X 0 + C β * X 1) = monomial (Finsupp.single 0 (e + 1) + Finsupp.single 1 0) α
          + monomial (Finsupp.single (0 : Fin 2) e + Finsupp.single 1 1) β := by
        rw [monomial_eq, monomial_eq]
        simp [Finsupp.prod_add_index', pow_add]; ring
      rw [this]
      ext n
      rw [coeff_add, coeff_monomial, coeff_monomial]
      by_cases hn : coeff n f = 0
      · rw [hn]
        have n1 : Finsupp.single (0 : Fin 2) (e + 1) + Finsupp.single 1 0 = n → α = 0 := by
          intro h; rw [hα, h, hn]
        have n2 : Finsupp.single (0 : Fin 2) e + Finsupp.single 1 1 ≠ n := by
          intro h; apply hm; rw [hβd, hme, h, hn]
        rw [if_neg n2, add_zero]
        split_ifs with h
        · rw [n1 h]
        · rfl
      · have b1 := hdeg n hn
        have b2 := h n hn
        have hc : n 1 = 0 ∨ n 1 = 1 := by omega
        rcases hc with hc | hc
        · have hne := fin2 n (e + 1) 0 (by omega) hc
          rw [if_pos hne.symm, if_neg, add_zero, hα, ← hne]
          intro h'; rw [← h'] at hc; simp at hc
        · have hne := fin2 n e 1 (by omega) hc
          rw [if_neg, if_pos hne.symm, zero_add, hβd, hme, ← hne]
          intro h'; rw [← h'] at hc; simp at hc
    refine ⟨-2 * α / β, (e : ℂ) - 1, ?_, ?_⟩
    · intro h'
      have : (e : ℂ) = (1 : ℕ) := by rw [Nat.cast_one]; linear_combination h'
      have : e = 1 := by exact_mod_cast this
      omega
    · have hg : β * (-2 * α / β) = -2 * α := by field_simp
      have hg' := congrArg (C (σ := Fin 2)) hg
      generalize -2 * α / β = b at *
      simp only [C_mul, C_neg] at hg'
      have h2 : (C (2 : ℂ) : P) = 2 := map_ofNat C 2
      rw [h2] at hg'
      have hp : C (e : ℂ) * X 0 ^ (e - 1) * X 0 = (C (e : ℂ) * X 0 ^ e : P) := by
        rcases e with _ | e
        · simp
        · simp [pow_succ]; ring
      rw [hfe]
      simp only [act_mul, act_add, act_pow, act_C, act_X0, act_X1, smul_eq_C_mul, C_sub, C_1, C_0]
      linear_combination (C α * X 0 + C β * X 1) * hp + X 0 ^ e * X 0 * hg'

theorem pos (d : ℕ) (hd : d ≤ 4) (f : P) (hf : NullCone d f) :
    ∃ a b c l : ℂ, Semisimple a b c ∧ l ≠ 0 ∧ act a b c f = l • f := by
  obtain ⟨a, b, c, hss, k, v, l, hv, rfl⟩ := hf
  rcases hss with ⟨rfl, rfl, rfl⟩ | hss
  · refine ⟨1, 0, 0, 1, Or.inr (by simp), one_ne_zero, ?_⟩
    have : ∀ i, v i = 0 := by
      intro i
      obtain ⟨-, h1, h2⟩ := hv i
      have h3 : (l i : ℂ) • v i = 0 := by rw [← h2]; simp [act]
      rcases smul_eq_zero.1 h3 with h | h
      · exact absurd (Complex.ofReal_eq_zero.1 h) h1.ne'
      · exact h
    simp [this, act]
  · obtain ⟨μ, p, q, r, s, hμ, h0, h1, h2, h3, h4⟩ := diag a b c hss
    have htw := twine p q r s a b c μ 0 0 (by rw [h1]; ring) (by rw [h2]; ring) (by rw [h3]; ring) (by rw [h4]; ring)
    obtain ⟨p', q', r', s', hinv, hinv'⟩ := exinv p q r s h0
    have hhom := sub_hom p' q' r' s'
    generalize sub p' q' r' s' = ψ at *
    have key := small d hd (∑ i, ψ (v i)) (IsHomogeneous.sum _ _ _ (fun i _ => hhom _ _ (hv i).1)) (by
      intro m hm
      rw [coeff_sum] at hm
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have e1 : act μ 0 0 (ψ (v i)) = (l i : ℂ) • ψ (v i) := by
        apply Function.LeftInverse.injective hinv'
        rw [← htw, hinv, (hv i).2.2, map_smul, hinv]
      have e2 := congrArg (coeff m) e1
      rw [coeff_act, coeff_smul, smul_eq_mul] at e2
      have e3 := mul_right_cancel₀ hi e2
      have e4 := congrArg Complex.re e3
      have e5 : μ * ((m 0 : ℂ) - m 1) = μ * (((m 0 : ℝ) - m 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [e5, Complex.re_mul_ofReal, Complex.ofReal_re] at e4
      have e6 : 0 < μ.re * ((m 0 : ℝ) - m 1) := by rw [e4]; exact (hv i).2.1
      have e7 : 0 < (m 0 : ℝ) - m 1 := by
        by_contra hc; push Not at hc; nlinarith [mul_nonneg hμ (sub_nonneg.2 hc)]
      have : (m 1 : ℝ) < m 0 := by linarith
      exact_mod_cast this)
    obtain ⟨b', l', hl, hact⟩ := key
    obtain ⟨a₁, b₁, c₁, hs, hh⟩ := back p q r s h0 _ b' l' hact
    have : sub p q r s (∑ i, ψ (v i)) = ∑ i, v i := by rw [map_sum]; simp [hinv]
    rw [this] at hh
    exact ⟨a₁, b₁, c₁, l', hs, hl, hh⟩

theorem neg (d : ℕ) (a b c l : ℂ)
    (h : act a b c (X 0 ^ (d + 5) + X 0 ^ (d + 3) * X 1 ^ 2) = l • (X 0 ^ (d + 5) + X 0 ^ (d + 3) * X 1 ^ 2)) : l = 0 := by
  have hh : ∀ t : ℂ, a * ((d + 5) + (d + 1) * t ^ 2) + 2 * b * t + c * ((d + 5) * t + (d + 3) * t ^ 3)
      = l * (1 + t ^ 2) := by
    intro t
    have := congrArg (eval ![1, t]) h
    simp only [act_mul, act_add, act_pow, act_X0, act_X1, smul_eq_C_mul] at this
    simp at this
    linear_combination this
  have t0 := hh 0
  have t1 := hh 1
  have t2 := hh (-1)
  have ha : a = 0 := by linear_combination (1 / 2 : ℂ) * (t0 - (t1 + t2) / 4)
  rw [ha] at t0
  linear_combination -t0

end P3d

open OMA.S_mo_427994_c2 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_427994_c2.main := by
  intro d
  refine ⟨fun h => ?_, fun hd f hf => P3d.pos d hd f hf⟩
  by_contra hd
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 5 := ⟨d - 5, by omega⟩
  obtain ⟨a, b, c, l, -, hl, hact⟩ := h (X 0 ^ (e + 5) + X 0 ^ (e + 3) * X 1 ^ 2) (by
    refine ⟨1, 0, 0, Or.inr (by simp), 2, ![X 0 ^ (e + 5), X 0 ^ (e + 3) * X 1 ^ 2], ![e + 5, e + 1], ?_, ?_⟩
    · intro i
      fin_cases i
      · refine ⟨isHomogeneous_X_pow _ _, by simp; positivity, ?_⟩
        simp [P3d.act_pow, P3d.act_X0, smul_eq_C_mul]; ring
      · refine ⟨(isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _), by simp; positivity, ?_⟩
        simp [P3d.act_mul, P3d.act_pow, P3d.act_X0, P3d.act_X1, smul_eq_C_mul]
        have h2 : (C (2 : ℂ) : P3d.P) = 2 := map_ofNat C 2
        have h3 : (C (3 : ℂ) : P3d.P) = 3 := map_ofNat C 3
        rw [h2, h3]; ring
    · simp [Fin.sum_univ_two])
  exact hl (P3d.neg e a b c l hact)
