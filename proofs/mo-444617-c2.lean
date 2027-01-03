import OMAStatements.S_mo_444617_c2

/-!
Proof of `OMA.S_mo_444617_c2.main`.

Source: https://mathoverflow.net/questions/444617 (asked by Gutiérrez).
Live review status: `mo-444617` is absent from both live `open_review.json` and live
`community_review.json` (not ruled faithful).

Credit: @pankajarm; extending `mo-444617` by @dogaozden (parent statement PR #117190, blob
`114e449e4c3f`), @faddat (first proof PR #207267, blob `a5baa2bdfeac`), and @mrmario2202
(PR #206820 and current shortest proof on `main` PR #229234, blob `a84d4def5bd4`, adapted
in Part 1).

Structure of the proof:
1. Part 1 preserves @mrmario2202's proof of the univariate polynomial counterexample
   `f = g = X + X^2` verbatim.
2. Part 2 proves the multivariate rational counterexample in every dimension `n ≥ 1` using
   `f_i(x) = g_i(x) = x_i / (1 + x_i)` and exact reduced composition `h_i(x) = x_i / (1 + 2 x_i)`:
   at `x = 0`, `G(0) = 0` and `F(G(0)) = 0`, while `Trop(h)(0) = w(1) - w(2) ≠ 0` for both
   `Complex.re` and `fun c => Real.log ‖c‖`.
3. Part 3 proves the positive monomial rational theorem in every dimension `n ≥ 1`: for
   nonzero monomial rational maps `f_i = (c_i x^{α_i}) / (d_i x^{β_i})` and
   `g_j = (a_j x^{γ_j}) / (b_j x^{δ_j})`, the explicit monomial composition `(h₁, h₂)`
   represents `f ∘ g` in `FractionRing (MvPolynomial (Fin n) ℂ)` and satisfies
   `MvRatHeight (fun r => Real.log ‖r‖) h₁ h₂ x z` whenever `G(x) = y` and `F(y) = z`.
-/

open Polynomial OMA.S_mo_444617_c2

namespace MO444617C2Proof

private lemma part1 :
    ∃ f g : ℂ[X], f.coeff 0 = 0 ∧ g.coeff 0 = 0 ∧
      (∀ p ∈ ({f, g} : Set ℂ[X]), ∀ n, p.coeff n ≠ 0 →
        0 < (p.coeff n).re ∧ (p.coeff n).im = 0) ∧
      Failure Complex.re f g ∧ Failure (fun c => Real.log ‖c‖) f g := by
  have cf : ∀ n, (X + X ^ 2 : ℂ[X]).coeff n = if n = 1 ∨ n = 2 then 1 else 0 := by
    intro n
    simp only [coeff_add, coeff_X, coeff_X_pow]
    split_ifs <;> simp_all
  have cc : ∀ n, ((X + X ^ 2 : ℂ[X]).comp (X + X ^ 2)).coeff n =
      if n = 1 ∨ n = 4 then 1 else if n = 2 ∨ n = 3 then 2 else 0 := by
    have : (X + X ^ 2 : ℂ[X]).comp (X + X ^ 2) = X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 := by
      simp only [add_comp, X_comp, pow_comp]; ring
    intro n
    rw [this]
    simp only [coeff_add, coeff_X, coeff_ofNat_mul, coeff_X_pow]
    split_ifs <;> simp_all
  have L : ∀ w : ℂ → ℝ, 0 ≤ w 1 → w 1 ≤ w 2 → 3 * w 1 ≠ w 2 →
      Failure w (X + X ^ 2) (X + X ^ 2) := by
    intro w h1 h2 hne
    refine ⟨w 1, 3 * w 1, w 2, ⟨⟨1, ?_, ?_⟩, ?_⟩, ⟨⟨2, ?_, ?_⟩, ?_⟩, ⟨⟨2, ?_, ?_⟩, ?_⟩, hne⟩
    · simp [cf]
    · simp [cf]
    · rintro a ⟨n, hn, rfl⟩
      rw [cf] at hn ⊢
      split_ifs at hn ⊢ <;> simp_all
    · simp [cf]
    · simp [cf]; ring
    · rintro a ⟨n, hn, rfl⟩
      rw [cf] at hn ⊢
      split_ifs at hn ⊢ with hh
      · rcases hh with rfl | rfl <;> push_cast <;> linarith
      · simp at hn
    · rw [cc]; simp
    · rw [cc]; simp
    · rintro a ⟨n, hn, rfl⟩
      rw [cc] at hn ⊢
      split_ifs at hn ⊢ <;> simp_all
  refine ⟨X + X ^ 2, X + X ^ 2, by simp [cf], by simp [cf], ?_,
    L _ (by simp) (by simp) (by simp),
    L _ (by simp) (by simp; positivity) (by simp; positivity)⟩
  intro p hp n hn
  obtain rfl : p = X + X ^ 2 := by simpa using hp
  rw [cf] at hn ⊢
  split_ifs at hn ⊢ <;> simp_all

private lemma mvHeight_monomial {n : ℕ} (w : ℂ → ℝ) (d : Fin n →₀ ℕ) {c : ℂ} (hc : c ≠ 0)
    (x : Fin n → ℝ) :
    MvHeight w (MvPolynomial.monomial d c) x (w c + ∑ i : Fin n, (d i : ℝ) * x i) := by
  constructor
  · refine ⟨d, ?_, ?_⟩
    · simp [MvPolynomial.support_monomial, hc]
    · simp
  · rintro a ⟨e, he, rfl⟩
    have hed : e = d := by
      simpa [MvPolynomial.support_monomial, hc] using he
    subst hed
    simp

private lemma mvHeight_unique {n : ℕ} {w : ℂ → ℝ} {p : MvPolynomial (Fin n) ℂ}
    {x : Fin n → ℝ} {y₁ y₂ : ℝ} (h1 : MvHeight w p x y₁) (h2 : MvHeight w p x y₂) :
    y₁ = y₂ :=
  h1.unique h2

private lemma mvHeight_one_add_cX_zero {n : ℕ} (w : ℂ → ℝ) (i : Fin n) (c : ℂ) (hc : c ≠ 0)
    (hle : w 1 ≤ w c) :
    MvHeight w (1 + MvPolynomial.C c * MvPolynomial.X i) 0 (w c) := by
  have h1c : (1 : MvPolynomial (Fin n) ℂ) + MvPolynomial.C c * MvPolynomial.X i =
      MvPolynomial.monomial 0 1 + MvPolynomial.monomial (Finsupp.single i 1) c := by
    rw [MvPolynomial.monomial_zero', MvPolynomial.C_mul_X_eq_monomial]
    simp
  have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := by
    intro h
    have := DFunLike.congr_fun h i
    simp at this
  have hcoeff : ∀ d : Fin n →₀ ℕ,
      (1 + MvPolynomial.C c * MvPolynomial.X i).coeff d =
        if d = 0 then 1 else if d = Finsupp.single i 1 then c else 0 := by
    intro d
    rw [h1c, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h0 : d = 0
    · subst h0
      simp [hne.symm]
    · by_cases h1 : d = Finsupp.single i 1
      · subst h1
        simp [hne]
      · simp [h0, h1, Ne.symm h0, Ne.symm h1]
  constructor
  · refine ⟨Finsupp.single i 1, ?_, ?_⟩
    · rw [MvPolynomial.mem_support_iff, hcoeff]
      simp [hne.symm, hc]
    · rw [hcoeff]
      simp [hne.symm]
  · rintro a ⟨d, hd, rfl⟩
    rw [MvPolynomial.mem_support_iff, hcoeff] at hd
    rw [hcoeff]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    by_cases h0 : d = 0
    · simpa [h0] using hle
    · by_cases h1 : d = Finsupp.single i 1
      · simp [h1]
      · simp [h0, h1] at hd

private lemma part2 (n : ℕ) (hn : 1 ≤ n) :
    ∃ f₁ f₂ g₁ g₂ h₁ h₂ : Fin n → MvPolynomial (Fin n) ℂ,
      IsRatComp f₁ f₂ g₁ g₂ h₁ h₂ ∧
      (∀ i d, d ∈ (f₁ i).support → 0 < ((f₁ i).coeff d).re ∧ ((f₁ i).coeff d).im = 0) ∧
      (∀ i d, d ∈ (f₂ i).support → 0 < ((f₂ i).coeff d).re ∧ ((f₂ i).coeff d).im = 0) ∧
      (∀ i d, d ∈ (g₁ i).support → 0 < ((g₁ i).coeff d).re ∧ ((g₁ i).coeff d).im = 0) ∧
      (∀ i d, d ∈ (g₂ i).support → 0 < ((g₂ i).coeff d).re ∧ ((g₂ i).coeff d).im = 0) ∧
      MvRatFailure Complex.re f₁ f₂ g₁ g₂ h₁ h₂ ∧
      MvRatFailure (fun c => Real.log ‖c‖) f₁ f₂ g₁ g₂ h₁ h₂ := by
  let f₁ : Fin n → MvPolynomial (Fin n) ℂ := fun i => MvPolynomial.X i
  let f₂ : Fin n → MvPolynomial (Fin n) ℂ := fun i => 1 + MvPolynomial.X i
  let h₁ : Fin n → MvPolynomial (Fin n) ℂ := fun i => MvPolynomial.X i
  let h₂ : Fin n → MvPolynomial (Fin n) ℂ := fun i => 1 + MvPolynomial.C 2 * MvPolynomial.X i
  have hf₂_ne : ∀ i : Fin n, f₂ i ≠ 0 := by
    intro i h
    have := congrArg (MvPolynomial.coeff 0) h
    simp [f₂, MvPolynomial.coeff_X] at this
  have hh₂_ne : ∀ i : Fin n, h₂ i ≠ 0 := by
    intro i h
    have := congrArg (MvPolynomial.coeff 0) h
    simp [h₂, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at this
  have hcomp : IsRatComp f₁ f₂ f₁ f₂ h₁ h₂ := by
    dsimp only [IsRatComp]
    set K := FractionRing (MvPolynomial (Fin n) ℂ)
    set ι := algebraMap (MvPolynomial (Fin n) ℂ) K
    have hι_inj : Function.Injective ι :=
      IsFractionRing.injective (MvPolynomial (Fin n) ℂ) K
    have hι_ne : ∀ p : MvPolynomial (Fin n) ℂ, p ≠ 0 → ι p ≠ 0 := by
      intro p hp h0
      exact hp (hι_inj (h0.trans (map_zero ι).symm))
    refine ⟨hf₂_ne, hf₂_ne, hh₂_ne, ?_, ?_⟩
    · intro i
      have h1 : ι (f₂ i) ≠ 0 := hι_ne _ (hf₂_ne i)
      have h2 : ι (h₂ i) ≠ 0 := hι_ne _ (hh₂_ne i)
      have h1' : 1 + ι (MvPolynomial.X i) ≠ 0 := by simpa [f₂] using h1
      have hC2 : ι (MvPolynomial.C (2 : ℂ)) = 2 := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one, map_add, map_one]; ring
      have heq : MvPolynomial.aeval (fun j => ι (f₁ j) / ι (f₂ j)) (f₂ i) =
          ι (h₂ i) / ι (f₂ i) := by
        simp only [f₂, f₁, h₂, map_add, map_one, map_mul, MvPolynomial.aeval_X, hC2]
        rw [one_add_div h1']
        ring
      rw [heq]
      exact div_ne_zero h2 h1
    · intro i
      have h1 : ι (f₂ i) ≠ 0 := hι_ne _ (hf₂_ne i)
      have h2 : ι (h₂ i) ≠ 0 := hι_ne _ (hh₂_ne i)
      have hC2 : ι (MvPolynomial.C (2 : ℂ)) = 2 := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one, map_add, map_one]; ring
      have h1' : 1 + ι (MvPolynomial.X i) ≠ 0 := by simpa [f₂] using h1
      have h2' : 1 + 2 * ι (MvPolynomial.X i) ≠ 0 := by
        have := h2
        simpa [h₂, hC2] using this
      simp only [f₂, f₁, h₁, h₂, map_add, map_one, map_mul, MvPolynomial.aeval_X, hC2]
      field_simp
      ring
  have hpos_f₁ : ∀ i d, d ∈ (f₁ i).support →
      0 < ((f₁ i).coeff d).re ∧ ((f₁ i).coeff d).im = 0 := by
    intro i d hd
    have heq : f₁ i = MvPolynomial.monomial (Finsupp.single i 1) (1 : ℂ) := by
      simp [f₁, MvPolynomial.X]
    rw [heq] at hd ⊢
    have hdd : d = Finsupp.single i 1 := by
      simpa [MvPolynomial.support_monomial] using hd
    subst hdd
    simp
  have hpos_f₂ : ∀ i d, d ∈ (f₂ i).support →
      0 < ((f₂ i).coeff d).re ∧ ((f₂ i).coeff d).im = 0 := by
    intro i d hd
    have h1x : f₂ i = MvPolynomial.monomial 0 1 + MvPolynomial.monomial (Finsupp.single i 1) 1 := by
      simp [f₂, MvPolynomial.X, MvPolynomial.monomial_zero']
    have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro h
      have := DFunLike.congr_fun h i
      simp at this
    rw [MvPolynomial.mem_support_iff, h1x, MvPolynomial.coeff_add,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hd
    rw [h1x, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h0 : d = 0
    · subst h0; simp [hne.symm]
    · by_cases h1 : d = Finsupp.single i 1
      · subst h1; simp [hne]
      · simp [Ne.symm h0, Ne.symm h1] at hd
  have hfail : ∀ w : ℂ → ℝ, w 1 < w 2 → MvRatFailure w f₁ f₂ f₁ f₂ h₁ h₂ := by
    intro w hlt
    refine ⟨0, 0, fun _ => w 1 - w 2, ?_, ?_, ?_, ?_⟩
    · intro i
      refine ⟨w 1, w 1, ?_, ?_, by simp⟩
      · have hX : f₁ i = MvPolynomial.monomial (Finsupp.single i 1) (1 : ℂ) := by
          simp [f₁, MvPolynomial.X]
        rw [hX]
        simpa using mvHeight_monomial w (Finsupp.single i 1) (one_ne_zero : (1 : ℂ) ≠ 0) 0
      · have hf2' : f₂ i = 1 + MvPolynomial.C (1 : ℂ) * MvPolynomial.X i := by simp [f₂]
        rw [hf2']
        exact mvHeight_one_add_cX_zero w i 1 one_ne_zero le_rfl
    · intro i
      refine ⟨w 1, w 1, ?_, ?_, by simp⟩
      · have hX : f₁ i = MvPolynomial.monomial (Finsupp.single i 1) (1 : ℂ) := by
          simp [f₁, MvPolynomial.X]
        rw [hX]
        simpa using mvHeight_monomial w (Finsupp.single i 1) (one_ne_zero : (1 : ℂ) ≠ 0) 0
      · have hf2' : f₂ i = 1 + MvPolynomial.C (1 : ℂ) * MvPolynomial.X i := by simp [f₂]
        rw [hf2']
        exact mvHeight_one_add_cX_zero w i 1 one_ne_zero le_rfl
    · intro i
      refine ⟨w 1, w 2, ?_, ?_, rfl⟩
      · have hX : h₁ i = MvPolynomial.monomial (Finsupp.single i 1) (1 : ℂ) := by
          simp [h₁, MvPolynomial.X]
        rw [hX]
        simpa using mvHeight_monomial w (Finsupp.single i 1) (one_ne_zero : (1 : ℂ) ≠ 0) 0
      · exact mvHeight_one_add_cX_zero w i 2 (by norm_num) hlt.le
    · intro heq
      have h0 := congrFun heq ⟨0, hn⟩
      simp at h0
      linarith
  refine ⟨f₁, f₂, f₁, f₂, h₁, h₂, hcomp, hpos_f₁, hpos_f₂, hpos_f₁, hpos_f₂, ?_, ?_⟩
  · exact hfail Complex.re (by norm_num)
  · exact hfail (fun c => Real.log ‖c‖) (by
      simp only [norm_one, Real.log_one]
      have h2 : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
      exact Real.log_pos h2)

private lemma aeval_monomial_div {n : ℕ}
    (a b : Fin n → ℂ) (γ δ : Fin n → (Fin n →₀ ℕ))
    (_ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (e : Fin n →₀ ℕ) (c : ℂ) :
    let K := FractionRing (MvPolynomial (Fin n) ℂ)
    let ι := algebraMap (MvPolynomial (Fin n) ℂ) K
    let gVal : Fin n → K := fun j =>
      ι (MvPolynomial.monomial (γ j) (a j)) / ι (MvPolynomial.monomial (δ j) (b j))
    MvPolynomial.aeval gVal (MvPolynomial.monomial e c) =
      ι (MvPolynomial.monomial (∑ j : Fin n, e j • γ j) (c * ∏ j : Fin n, a j ^ e j)) /
      ι (MvPolynomial.monomial (∑ j : Fin n, e j • δ j) (∏ j : Fin n, b j ^ e j)) := by
  intro K ι gVal
  have hι_mon : ∀ (m : Fin n →₀ ℕ) (r : ℂ),
      ι (MvPolynomial.monomial m r) =
        ι (MvPolynomial.C r) * ∏ k : Fin n, (ι (MvPolynomial.X k)) ^ m k := by
    intro m r
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      map_prod]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_pow]
  have hι_C_mul : ∀ r s : ℂ, ι (MvPolynomial.C (r * s)) = ι (MvPolynomial.C r) * ι (MvPolynomial.C s) := by
    intro r s; rw [map_mul, map_mul]
  have hι_C_prod : ∀ (f : Fin n → ℂ),
      ι (MvPolynomial.C (∏ j : Fin n, f j)) = ∏ j : Fin n, ι (MvPolynomial.C (f j)) := by
    intro f; rw [map_prod, map_prod]
  have hι_C_pow : ∀ (r : ℂ) (k : ℕ), ι (MvPolynomial.C (r ^ k)) = (ι (MvPolynomial.C r)) ^ k := by
    intro r k; rw [map_pow, map_pow]
  have hprod_b_ne : ∀ j : Fin n, ι (MvPolynomial.monomial (δ j) (b j)) ≠ 0 := by
    intro j h0
    have hne : MvPolynomial.monomial (δ j) (b j) ≠ 0 := by
      intro hm
      have := congrArg (MvPolynomial.coeff (δ j)) hm
      simp [hb j] at this
    exact hne (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) K (h0.trans (map_zero ι).symm))
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [gVal, div_pow, Finset.prod_div_distrib]
  rw [mul_div_assoc']
  have hnum : (algebraMap ℂ K c) * ∏ j : Fin n, (ι (MvPolynomial.monomial (γ j) (a j))) ^ e j =
      ι (MvPolynomial.monomial (∑ j : Fin n, e j • γ j) (c * ∏ j : Fin n, a j ^ e j)) := by
    have hc : algebraMap ℂ K c = ι (MvPolynomial.C c) := rfl
    rw [hc, hι_mon, hι_C_mul, hι_C_prod, mul_assoc]
    congr 1
    simp_rw [hι_mon, mul_pow, Finset.prod_mul_distrib, ← hι_C_pow]
    congr 1
    simp_rw [← Finset.prod_pow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, mul_comm (e _)]
  have hden : ∏ j : Fin n, (ι (MvPolynomial.monomial (δ j) (b j))) ^ e j =
      ι (MvPolynomial.monomial (∑ j : Fin n, e j • δ j) (∏ j : Fin n, b j ^ e j)) := by
    rw [hι_mon, hι_C_prod]
    simp_rw [hι_mon, mul_pow, Finset.prod_mul_distrib, ← hι_C_pow]
    congr 1
    simp_rw [← Finset.prod_pow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, mul_comm (e _)]
  rw [hnum, hden]

private lemma part3 (n : ℕ) (c d a b : Fin n → ℂ) (α β γ δ : Fin n → (Fin n →₀ ℕ))
    (hc : ∀ i, c i ≠ 0) (hd : ∀ i, d i ≠ 0) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    let f₁ : Fin n → MvPolynomial (Fin n) ℂ := fun i => MvPolynomial.monomial (α i) (c i)
    let f₂ : Fin n → MvPolynomial (Fin n) ℂ := fun i => MvPolynomial.monomial (β i) (d i)
    let g₁ : Fin n → MvPolynomial (Fin n) ℂ := fun i => MvPolynomial.monomial (γ i) (a i)
    let g₂ : Fin n → MvPolynomial (Fin n) ℂ := fun i => MvPolynomial.monomial (δ i) (b i)
    ∃ h₁ h₂ : Fin n → MvPolynomial (Fin n) ℂ,
      IsRatComp f₁ f₂ g₁ g₂ h₁ h₂ ∧
      ∀ (x y z : Fin n → ℝ),
        MvRatHeight (fun r => Real.log ‖r‖) g₁ g₂ x y →
        MvRatHeight (fun r => Real.log ‖r‖) f₁ f₂ y z →
        MvRatHeight (fun r => Real.log ‖r‖) h₁ h₂ x z := by
  intro f₁ f₂ g₁ g₂
  let cNum : Fin n → ℂ := fun i =>
    c i * (∏ j : Fin n, a j ^ (α i j)) * (∏ j : Fin n, b j ^ (β i j))
  let cDen : Fin n → ℂ := fun i =>
    d i * (∏ j : Fin n, b j ^ (α i j)) * (∏ j : Fin n, a j ^ (β i j))
  let eNum : Fin n → (Fin n →₀ ℕ) := fun i =>
    (∑ j : Fin n, (α i j) • γ j) + (∑ j : Fin n, (β i j) • δ j)
  let eDen : Fin n → (Fin n →₀ ℕ) := fun i =>
    (∑ j : Fin n, (α i j) • δ j) + (∑ j : Fin n, (β i j) • γ j)
  let h₁ : Fin n → MvPolynomial (Fin n) ℂ := fun i => MvPolynomial.monomial (eNum i) (cNum i)
  let h₂ : Fin n → MvPolynomial (Fin n) ℂ := fun i => MvPolynomial.monomial (eDen i) (cDen i)
  have hcNum_ne : ∀ i, cNum i ≠ 0 := fun i =>
    mul_ne_zero (mul_ne_zero (hc i) (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j)))
      (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hb j))
  have hcDen_ne : ∀ i, cDen i ≠ 0 := fun i =>
    mul_ne_zero (mul_ne_zero (hd i) (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hb j)))
      (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j))
  have hmon_ne : ∀ (m : Fin n →₀ ℕ) (r : ℂ), r ≠ 0 → MvPolynomial.monomial m r ≠ 0 := by
    intro m r hr hm
    have := congrArg (MvPolynomial.coeff m) hm
    simp [hr] at this
  refine ⟨h₁, h₂, ?_, ?_⟩
  · dsimp only [IsRatComp]
    set K := FractionRing (MvPolynomial (Fin n) ℂ)
    set ι := algebraMap (MvPolynomial (Fin n) ℂ) K
    have hι_ne : ∀ p : MvPolynomial (Fin n) ℂ, p ≠ 0 → ι p ≠ 0 := fun p hp h0 =>
      hp (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) K (h0.trans (map_zero ι).symm))
    refine ⟨fun i => hmon_ne _ _ (hd i), fun i => hmon_ne _ _ (hb i),
      fun i => hmon_ne _ _ (hcDen_ne i), ?_, ?_⟩
    · intro i
      rw [aeval_monomial_div a b γ δ ha hb (β i) (d i)]
      refine div_ne_zero (hι_ne _ (hmon_ne _ _ ?_)) (hι_ne _ (hmon_ne _ _ ?_))
      · exact mul_ne_zero (hd i) (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j))
      · exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hb j)
    · intro i
      rw [aeval_monomial_div a b γ δ ha hb (α i) (c i),
        aeval_monomial_div a b γ δ ha hb (β i) (d i), div_div_div_eq]
      have hmul1 :
          ι (MvPolynomial.monomial (∑ j : Fin n, α i j • γ j) (c i * ∏ j : Fin n, a j ^ α i j)) *
          ι (MvPolynomial.monomial (∑ j : Fin n, β i j • δ j) (∏ j : Fin n, b j ^ β i j)) =
          ι (h₁ i) := by
        rw [← map_mul, MvPolynomial.monomial_mul]
      have hmul2 :
          ι (MvPolynomial.monomial (∑ j : Fin n, α i j • δ j) (∏ j : Fin n, b j ^ α i j)) *
          ι (MvPolynomial.monomial (∑ j : Fin n, β i j • γ j) (d i * ∏ j : Fin n, a j ^ β i j)) =
          ι (h₂ i) := by
        rw [← map_mul, MvPolynomial.monomial_mul]
        congr 1
        dsimp only [h₂, eDen, cDen]
        congr 1
        ring
      rw [hmul1, hmul2]
  · intro x y z hy hz i
    have hlog_prod_pow : ∀ (u : Fin n → ℂ) (hu : ∀ j, u j ≠ 0) (e : Fin n →₀ ℕ),
        Real.log ‖∏ j : Fin n, u j ^ e j‖ = ∑ j : Fin n, (e j : ℝ) * Real.log ‖u j‖ := by
      intro u hu e
      rw [norm_prod, Real.log_prod (fun j _ => norm_ne_zero_iff.mpr (pow_ne_zero _ (hu j)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_pow, Real.log_pow]
    have hy_eq : ∀ j : Fin n,
        y j = (Real.log ‖a j‖ + ∑ k : Fin n, (γ j k : ℝ) * x k) -
              (Real.log ‖b j‖ + ∑ k : Fin n, (δ j k : ℝ) * x k) := by
      intro j
      obtain ⟨y₁, y₂, hy₁, hy₂, hyeq⟩ := hy j
      have e1 := mvHeight_unique hy₁ (mvHeight_monomial (fun r => Real.log ‖r‖) (γ j) (ha j) x)
      have e2 := mvHeight_unique hy₂ (mvHeight_monomial (fun r => Real.log ‖r‖) (δ j) (hb j) x)
      rw [hyeq, e1, e2]
    obtain ⟨z₁, z₂, hz₁, hz₂, hzeq⟩ := hz i
    have ez1 := mvHeight_unique hz₁ (mvHeight_monomial (fun r => Real.log ‖r‖) (α i) (hc i) y)
    have ez2 := mvHeight_unique hz₂ (mvHeight_monomial (fun r => Real.log ‖r‖) (β i) (hd i) y)
    refine ⟨Real.log ‖cNum i‖ + ∑ k : Fin n, (eNum i k : ℝ) * x k,
      Real.log ‖cDen i‖ + ∑ k : Fin n, (eDen i k : ℝ) * x k,
      mvHeight_monomial (fun r => Real.log ‖r‖) (eNum i) (hcNum_ne i) x,
      mvHeight_monomial (fun r => Real.log ‖r‖) (eDen i) (hcDen_ne i) x, ?_⟩
    rw [hzeq, ez1, ez2]
    have hlogN : Real.log ‖cNum i‖ =
        Real.log ‖c i‖ + (∑ j : Fin n, (α i j : ℝ) * Real.log ‖a j‖) +
          (∑ j : Fin n, (β i j : ℝ) * Real.log ‖b j‖) := by
      dsimp only [cNum]
      have hpa : ‖∏ j : Fin n, a j ^ α i j‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j))
      have hpb : ‖∏ j : Fin n, b j ^ β i j‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hb j))
      rw [norm_mul, norm_mul, Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr (hc i)) hpa) hpb,
        Real.log_mul (norm_ne_zero_iff.mpr (hc i)) hpa,
        hlog_prod_pow a ha (α i), hlog_prod_pow b hb (β i)]
    have hlogD : Real.log ‖cDen i‖ =
        Real.log ‖d i‖ + (∑ j : Fin n, (α i j : ℝ) * Real.log ‖b j‖) +
          (∑ j : Fin n, (β i j : ℝ) * Real.log ‖a j‖) := by
      dsimp only [cDen]
      have hpb : ‖∏ j : Fin n, b j ^ α i j‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hb j))
      have hpa : ‖∏ j : Fin n, a j ^ β i j‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j))
      rw [norm_mul, norm_mul, Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr (hd i)) hpb) hpa,
        Real.log_mul (norm_ne_zero_iff.mpr (hd i)) hpb,
        hlog_prod_pow b hb (α i), hlog_prod_pow a ha (β i)]
    have hsum_e : ∀ (e : Fin n →₀ ℕ) (m : Fin n → (Fin n →₀ ℕ)),
        ∑ k : Fin n, (((∑ j : Fin n, e j • m j) k : ℕ) : ℝ) * x k =
          ∑ j : Fin n, (e j : ℝ) * ∑ k : Fin n, (m j k : ℝ) * x k := by
      intro e m
      have h1 : ∀ k : Fin n,
          (((∑ j : Fin n, e j • m j) k : ℕ) : ℝ) * x k =
            ∑ j : Fin n, (e j : ℝ) * ((m j k : ℝ) * x k) := by
        intro k
        simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_sum,
          Nat.cast_mul, Finset.sum_mul, mul_assoc]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    have hsumN : ∑ k : Fin n, (eNum i k : ℝ) * x k =
        (∑ j : Fin n, (α i j : ℝ) * ∑ k : Fin n, (γ j k : ℝ) * x k) +
        (∑ j : Fin n, (β i j : ℝ) * ∑ k : Fin n, (δ j k : ℝ) * x k) := by
      dsimp only [eNum]
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      rw [hsum_e (α i) γ, hsum_e (β i) δ]
    have hsumD : ∑ k : Fin n, (eDen i k : ℝ) * x k =
        (∑ j : Fin n, (α i j : ℝ) * ∑ k : Fin n, (δ j k : ℝ) * x k) +
        (∑ j : Fin n, (β i j : ℝ) * ∑ k : Fin n, (γ j k : ℝ) * x k) := by
      dsimp only [eDen]
      simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      rw [hsum_e (α i) δ, hsum_e (β i) γ]
    have hαy : ∑ j : Fin n, (α i j : ℝ) * y j =
        (∑ j : Fin n, (α i j : ℝ) * Real.log ‖a j‖) +
        (∑ j : Fin n, (α i j : ℝ) * ∑ k : Fin n, (γ j k : ℝ) * x k) -
        ((∑ j : Fin n, (α i j : ℝ) * Real.log ‖b j‖) +
         (∑ j : Fin n, (α i j : ℝ) * ∑ k : Fin n, (δ j k : ℝ) * x k)) := by
      simp_rw [hy_eq, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hβy : ∑ j : Fin n, (β i j : ℝ) * y j =
        (∑ j : Fin n, (β i j : ℝ) * Real.log ‖a j‖) +
        (∑ j : Fin n, (β i j : ℝ) * ∑ k : Fin n, (γ j k : ℝ) * x k) -
        ((∑ j : Fin n, (β i j : ℝ) * Real.log ‖b j‖) +
         (∑ j : Fin n, (β i j : ℝ) * ∑ k : Fin n, (δ j k : ℝ) * x k)) := by
      simp_rw [hy_eq, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hlogN, hlogD, hsumN, hsumD, hαy, hβy]
    ring

end MO444617C2Proof

theorem OMA.solution : type_of% @OMA.S_mo_444617_c2.main :=
  ⟨MO444617C2Proof.part1, MO444617C2Proof.part2, MO444617C2Proof.part3⟩
