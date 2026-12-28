import OMAStatements.S_mo_16303_c2
import Mathlib

namespace W16303

open Real OMA.S_mo_16303_c2

theorem pi_fact : ∀ (n : ℕ) (f : Fin n → ℤ → ℝ), (∀ i k, 0 ≤ f i k) → (∀ i, Summable (f i)) →
    Summable (fun k : Fin n → ℤ => ∏ i, f i (k i)) ∧
      ∑' k : Fin n → ℤ, ∏ i, f i (k i) = ∏ i, ∑' k, f i k := by
  intro n
  induction n with
  | zero =>
    intro f _ _
    have hu : ∀ b : Fin 0 → ℤ, b = 0 := fun b => Subsingleton.elim _ _
    refine ⟨summable_of_ne_finset_zero (s := {0}) (fun b hb => absurd (hu b) (by simpa using hb)), ?_⟩
    rw [tsum_eq_single 0 (fun b hb => absurd (hu b) hb)]; simp
  | succ n ih =>
    intro f hf hs
    obtain ⟨h1, h2⟩ := ih (fun i => f i.succ) (fun i k => hf _ k) (fun i => hs _)
    have hprod : Summable (fun x : ℤ × (Fin n → ℤ) => f 0 x.1 * ∏ i, f (Fin.succ i) (x.2 i)) :=
      Summable.mul_of_nonneg (f := f 0) (g := fun b : Fin n → ℤ => ∏ i, f (Fin.succ i) (b i))
        (hs 0) h1 (fun k => hf 0 k) (fun b => Finset.prod_nonneg fun i _ => hf _ _)
    let e : ℤ × (Fin n → ℤ) ≃ (Fin (n+1) → ℤ) := Fin.consEquiv (fun _ : Fin (n+1) => ℤ)
    have key : ∀ x : ℤ × (Fin n → ℤ), (∏ i, f i (e x i))
        = f 0 x.1 * ∏ i, f (Fin.succ i) (x.2 i) := by
      intro x
      rw [Fin.prod_univ_succ]
      simp [e, Fin.consEquiv]
    have hsum : Summable (fun k : Fin (n+1) → ℤ => ∏ i, f i (k i)) := by
      rw [← e.summable_iff]
      exact hprod.congr (fun x => (key x).symm)
    refine ⟨hsum, ?_⟩
    calc ∑' k : Fin (n+1) → ℤ, ∏ i, f i (k i)
        = ∑' x : ℤ × (Fin n → ℤ), f 0 x.1 * ∏ i, f (Fin.succ i) (x.2 i) := by
          rw [← e.tsum_eq]; exact tsum_congr key
      _ = ∑' a : ℤ, ∑' b : Fin n → ℤ, f 0 a * ∏ i, f (Fin.succ i) (b i) := hprod.tsum_prod
      _ = ∑' a : ℤ, f 0 a * ∏ i : Fin n, ∑' k, f (Fin.succ i) k := by
          simp_rw [tsum_mul_left, h2]
      _ = (∑' a : ℤ, f 0 a) * ∏ i : Fin n, ∑' k, f (Fin.succ i) k := tsum_mul_right
      _ = ∏ i, ∑' k, f i k := (Fin.prod_univ_succ (fun i => ∑' k, f i k)).symm

theorem poisson1 (T : ℝ) (hT : 0 < T) (a : ℤ) :
    ∑' k : ℤ, Real.exp (-(((k:ℝ))^2 + ((k:ℝ) + a)^2) / (2*T)) =
      (π * T) ^ ((1:ℝ)/2) * Real.exp (-(a:ℝ)^2/(4*T)) *
        ∑' m : ℤ, (-1 : ℝ) ^ (m * a) * Real.exp (-π^2 * (m:ℝ)^2 * T) := by
  have hpT : 0 < π * T := by positivity
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hA : 0 < (((π*T)⁻¹ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have h := Complex.tsum_exp_neg_quadratic hA ((-(a:ℝ)/(2*π*T) : ℝ) : ℂ)
  have hL : ∀ k : ℤ, Complex.exp (-π * (((π*T)⁻¹ : ℝ) : ℂ) * k ^ 2 + 2 * π * ((-(a:ℝ)/(2*π*T) : ℝ) : ℂ) * k)
      = ((Real.exp (-(((k:ℝ))^2 + ((k:ℝ) + a)^2) / (2*T)) * Real.exp ((a:ℝ)^2/(2*T)) : ℝ) : ℂ) := by
    intro k
    rw [← Real.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp
    ring
  have hR : ∀ m : ℤ, Complex.exp (-π / (((π*T)⁻¹ : ℝ) : ℂ) * (m + Complex.I * ((-(a:ℝ)/(2*π*T) : ℝ) : ℂ)) ^ 2)
      = (((-1 : ℝ) ^ (m * a) * Real.exp (-π^2 * (m:ℝ)^2 * T) * Real.exp ((a:ℝ)^2/(4*T)) : ℝ) : ℂ) := by
    intro m
    have e0 : ((m:ℂ) + Complex.I * ((-(a:ℝ)/(2*π*T) : ℝ) : ℂ)) ^ 2
        = (m:ℂ)^2 - (((-(a:ℝ)/(2*π*T) : ℝ) : ℂ))^2 + 2 * m * ((-(a:ℝ)/(2*π*T) : ℝ) : ℂ) * Complex.I := by
      linear_combination ((((-(a:ℝ)/(2*π*T) : ℝ) : ℂ))^2) * Complex.I_sq
    have e1 : (-π / (((π*T)⁻¹ : ℝ) : ℂ) * (m + Complex.I * ((-(a:ℝ)/(2*π*T) : ℝ) : ℂ)) ^ 2 : ℂ)
        = ((m * a : ℤ) : ℂ) * (π * Complex.I) + ((-π^2 * (m:ℝ)^2 * T + (a:ℝ)^2/(4*T) : ℝ) : ℂ) := by
      rw [e0]
      push_cast
      field_simp
      ring
    rw [e1, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_add]
    push_cast
    ring
  have hA2 : (((π*T)⁻¹ : ℝ) : ℂ) ^ (1/2 : ℂ) = ((((π*T)⁻¹) ^ ((1:ℝ)/2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    norm_num
  simp_rw [hL, hR] at h
  rw [hA2, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum] at h
  have h' : (∑' k : ℤ, Real.exp (-(((k:ℝ))^2 + ((k:ℝ) + a)^2) / (2*T)) * Real.exp ((a:ℝ)^2/(2*T)))
      = 1 / ((π*T)⁻¹) ^ ((1:ℝ)/2) *
        ∑' m : ℤ, (-1 : ℝ) ^ (m * a) * Real.exp (-π^2 * (m:ℝ)^2 * T) * Real.exp ((a:ℝ)^2/(4*T)) := by
    exact_mod_cast h
  rw [tsum_mul_right, tsum_mul_right, Real.inv_rpow hpT.le, one_div, inv_inv] at h'
  have hE : Real.exp ((a:ℝ)^2/(4*T)) = Real.exp (-(a:ℝ)^2/(4*T)) * Real.exp ((a:ℝ)^2/(2*T)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [hE] at h'
  apply mul_right_cancel₀ (Real.exp_pos ((a:ℝ)^2/(2*T))).ne'
  rw [h']; ring

theorem gsum (c : ℝ) (hc : 0 < c) : Summable (fun m : ℤ => Real.exp (-π * (c * (m:ℝ)^2))) := by
  have := summable_pow_mul_jacobiTheta₂_term_bound 0 hc 0
  simpa using this

theorem g_summable (T : ℝ) (hT : 0 < T) (a : ℤ) :
    Summable (fun k : ℤ => Real.exp (-(((k:ℝ))^2 + ((k:ℝ) + a)^2) / (2*T))) := by
  refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_)
    (gsum (1/(2*π*T)) (by positivity))
  apply Real.exp_le_exp.2
  have h1 : -π * (1 / (2 * π * T) * (k:ℝ) ^ 2) = -((k:ℝ)^2) / (2*T) := by field_simp
  rw [h1]
  have : -(((k:ℝ))^2 + ((k:ℝ) + a)^2) ≤ -((k:ℝ)^2) := by nlinarith [sq_nonneg ((k:ℝ) + a)]
  exact div_le_div_of_nonneg_right this (by positivity)

theorem neg_one_zpow_abs (z : ℤ) : |(-1 : ℝ) ^ z| = 1 := by
  rcases Int.even_or_odd z with h | h
  · rw [h.neg_one_zpow]; simp
  · rw [h.neg_one_zpow]; simp

theorem theta_est (T : ℝ) (hT : 1 ≤ T) (a : ℤ) :
    |(∑' m : ℤ, (-1 : ℝ) ^ (m * a) * Real.exp (-π^2 * (m:ℝ)^2 * T)) - 1
        - 2 * (-1 : ℝ) ^ a * Real.exp (-π^2 * T)|
      ≤ (∑' m : ℤ, Real.exp (-π * (π/2 * (m:ℝ)^2))) * Real.exp (-π^2 * T) ^ 2 := by
  set t : ℤ → ℝ := fun m => (-1 : ℝ) ^ (m * a) * Real.exp (-π^2 * (m:ℝ)^2 * T) with ht
  have hK := gsum (π/2) (by positivity)
  have ht_abs : ∀ m, |t m| = Real.exp (-π^2 * (m:ℝ)^2 * T) := by
    intro m; simp only [ht, abs_mul, neg_one_zpow_abs, one_mul, abs_of_pos (Real.exp_pos _)]
  have hts : Summable t := by
    refine Summable.of_norm_bounded (g := fun m : ℤ => Real.exp (-π * (π * (m:ℝ)^2)))
      (gsum π Real.pi_pos) (fun m => ?_)
    rw [Real.norm_eq_abs, ht_abs]
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg π) (sq_nonneg (m:ℝ))) (sub_nonneg.2 hT)]
  let s : Finset ℤ := {0, 1, -1}
  have hsplit : ∀ m, t m = (if m ∈ s then t m else 0) + (if m ∈ s then 0 else t m) := by
    intro m; split_ifs <;> simp
  have hs1 : Summable (fun m => if m ∈ s then t m else 0) :=
    summable_of_ne_finset_zero (s := s) (fun m hm => if_neg hm)
  have hs2 : Summable (fun m => if m ∈ s then 0 else t m) := by
    refine (hts.sub hs1).congr (fun m => ?_)
    by_cases hm : m ∈ s <;> simp [hm]
  have h1 : ∑' m, t m = (∑ m ∈ s, t m) + ∑' m, (if m ∈ s then 0 else t m) := by
    rw [tsum_congr hsplit, hs1.tsum_add hs2, tsum_eq_sum (s := s) (fun m hm => if_neg hm)]
    congr 1 <;> first | rfl | exact Finset.sum_congr rfl (fun m hm => if_pos hm)
  have hneg : (-1 : ℝ) ^ (-a) = (-1 : ℝ) ^ a := by
    rcases Int.even_or_odd a with h | h
    · rw [h.neg_one_zpow, h.neg.neg_one_zpow]
    · rw [h.neg_one_zpow, h.neg.neg_one_zpow]
  have h2 : ∑ m ∈ s, t m = 1 + 2 * (-1 : ℝ) ^ a * Real.exp (-π^2 * T) := by
    have e0 : t 0 = 1 := by simp [ht]
    have e1 : t 1 = (-1 : ℝ) ^ a * Real.exp (-π^2 * T) := by simp [ht]
    have e2 : t (-1) = (-1 : ℝ) ^ a * Real.exp (-π^2 * T) := by
      have : (-1 : ℤ) * a = -a := by ring
      simp only [ht, this, hneg]; simp
    change ∑ m ∈ ({0, 1, -1} : Finset ℤ), t m = _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, e0, e1, e2]
    ring
  have h3 : ∀ m : ℤ, |if m ∈ s then 0 else t m| ≤
      Real.exp (-π^2 * T) ^ 2 * Real.exp (-π * (π/2 * (m:ℝ)^2)) := by
    intro m
    by_cases hm : m ∈ s
    · simp only [if_pos hm, abs_zero]; positivity
    · have hee : Real.exp (-π^2 * T) ^ 2 * Real.exp (-π * (π/2 * (m:ℝ)^2))
          = Real.exp ((-π^2 * T) + (-π^2 * T) + (-π * (π/2 * (m:ℝ)^2))) := by
        rw [Real.exp_add, Real.exp_add]; ring
      rw [if_neg hm, ht_abs, hee]
      apply Real.exp_le_exp.2
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      obtain ⟨m0, m1, m2⟩ := hm
      have hm4 : (4:ℝ) ≤ (m:ℝ)^2 := by
        have h' : m ≤ -2 ∨ 2 ≤ m := by omega
        rcases h' with h' | h'
        · have : (m:ℝ) ≤ -2 := by exact_mod_cast h'
          nlinarith
        · have : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast h'
          nlinarith
      nlinarith [mul_nonneg (sq_nonneg π) (mul_nonneg (sub_nonneg.2 hT) (by linarith : (0:ℝ) ≤ (m:ℝ)^2 - 2)),
        mul_nonneg (sq_nonneg π) (by linarith : (0:ℝ) ≤ (m:ℝ)^2/2 - 2)]
  have hbd : Summable (fun m : ℤ => Real.exp (-π^2 * T) ^ 2 * Real.exp (-π * (π/2 * (m:ℝ)^2))) :=
    hK.mul_left _
  have hn : Summable (fun m => ‖if m ∈ s then 0 else t m‖) :=
    Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => h3 m) hbd
  have h4 : |∑' m, (if m ∈ s then 0 else t m)| ≤
      Real.exp (-π^2 * T) ^ 2 * ∑' m : ℤ, Real.exp (-π * (π/2 * (m:ℝ)^2)) := by
    rw [← tsum_mul_left]
    calc |∑' m, (if m ∈ s then 0 else t m)| = ‖∑' m, (if m ∈ s then 0 else t m)‖ := rfl
      _ ≤ ∑' m, ‖if m ∈ s then 0 else t m‖ := norm_tsum_le_tsum_norm hn
      _ ≤ _ := hasSum_le (fun m => h3 m) hn.hasSum hbd.hasSum
  have h5 : (∑' m, t m) - 1 - 2 * (-1 : ℝ) ^ a * Real.exp (-π^2 * T)
      = ∑' m, (if m ∈ s then 0 else t m) := by rw [h1, h2]; ring
  rw [h5, mul_comm]; exact h4

theorem prod_est : ∀ (n : ℕ) (x : Fin n → ℝ) (δ : ℝ), 0 ≤ δ → (∀ i, |x i| ≤ δ) →
    |∏ i, (1 + x i) - 1| ≤ n * δ * (1 + δ) ^ n ∧
    |∏ i, (1 + x i) - 1 - ∑ i, x i| ≤ n ^ 2 * δ ^ 2 * (1 + δ) ^ n := by
  intro n
  induction n with
  | zero => intro x δ hδ hx; simp
  | succ n ih =>
    intro x δ hδ hx
    obtain ⟨h1, h2⟩ := ih (fun i => x i.succ) δ hδ (fun i => hx _)
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    set P := ∏ i : Fin n, (1 + x i.succ) with hP
    set S := ∑ i : Fin n, x i.succ with hS
    have hx0 := hx 0
    have h1δ : (0:ℝ) ≤ 1 + δ := by linarith
    have hpow : (1:ℝ) ≤ (1 + δ) ^ n := one_le_pow₀ (by linarith)
    have hpow' : (1 + δ) ^ (n+1) = (1 + δ) ^ n * (1 + δ) := pow_succ _ _
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hW : 0 ≤ δ^2 * (1+δ)^n := by positivity
    constructor
    · have e : (1 + x 0) * P - 1 = (1 + x 0) * (P - 1) + x 0 := by ring
      rw [e]
      calc |(1 + x 0) * (P - 1) + x 0| ≤ |(1 + x 0) * (P - 1)| + |x 0| := abs_add_le _ _
        _ ≤ (1 + δ) * (n * δ * (1 + δ) ^ n) + δ := by
            rw [abs_mul]
            have h10 : |1 + x 0| ≤ 1 + δ := by
              calc |1 + x 0| ≤ |(1:ℝ)| + |x 0| := abs_add_le _ _
                _ ≤ 1 + δ := by rw [abs_one]; linarith
            have := mul_le_mul h10 h1 (abs_nonneg _) h1δ
            linarith
        _ ≤ ((n+1 : ℕ) : ℝ) * δ * (1 + δ) ^ (n+1) := by
            push_cast; rw [hpow']
            nlinarith [mul_nonneg hδ (sub_nonneg.2 hpow), hW]
    · have e : (1 + x 0) * P - 1 - (x 0 + S) = (P - 1 - S) + x 0 * (P - 1) := by ring
      rw [e]
      calc |(P - 1 - S) + x 0 * (P - 1)| ≤ |P - 1 - S| + |x 0 * (P - 1)| := abs_add_le _ _
        _ ≤ n ^ 2 * δ ^ 2 * (1 + δ) ^ n + δ * (n * δ * (1 + δ) ^ n) := by
            rw [abs_mul]
            have := mul_le_mul hx0 h1 (abs_nonneg _) hδ
            linarith
        _ ≤ ((n+1 : ℕ) : ℝ) ^ 2 * δ ^ 2 * (1 + δ) ^ (n+1) := by
            push_cast; rw [hpow']
            nlinarith [mul_nonneg hW (by positivity : (0:ℝ) ≤ (n:ℝ) + 1),
              mul_nonneg (mul_nonneg hW (by positivity : (0:ℝ) ≤ ((n:ℝ)+1)^2)) hδ]

end W16303

open Real OMA.S_mo_16303_c2 W16303 in
theorem OMA.solution : type_of% @OMA.S_mo_16303_c2.main := by
  intro n
  have part1 : ∀ T : ℝ, 0 < T → ∀ a : Fin n → ℤ, Summable (gaussTerm a T) ∧
      latticeSum a T = mainTerm a T *
        ∏ i, ∑' m : ℤ, (-1 : ℝ) ^ (m * a i) * Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2 * T) := by
    intro T hT a
    have hg : gaussTerm a T = fun k : Fin n → ℤ =>
        ∏ i, Real.exp (-(((k i:ℝ))^2 + ((k i:ℝ) + a i)^2) / (2*T)) := by
      funext k
      rw [gaussTerm, ← Real.exp_sum]
      congr 1
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
    obtain ⟨hs, ht⟩ := pi_fact n (fun i k => Real.exp (-(((k:ℝ))^2 + ((k:ℝ) + a i)^2) / (2*T)))
      (fun i k => (Real.exp_pos _).le) (fun i => g_summable T hT (a i))
    refine ⟨by rw [hg]; exact hs, ?_⟩
    rw [latticeSum, hg, ht]
    simp_rw [poisson1 T hT]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mainTerm]
    congr 1
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    congr 1
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
    · congr 1; rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine ⟨part1, ?_⟩
  have hK0 : 0 ≤ ∑' m : ℤ, Real.exp (-π * (π/2 * (m:ℝ)^2)) := tsum_nonneg (fun m => (Real.exp_pos _).le)
  have hρ0 : ∀ (T : ℝ), 1 ≤ T → ∀ z : ℤ,
      |(∑' m : ℤ, (-1 : ℝ) ^ (m * z) * Real.exp (-π ^ 2 * (m : ℝ) ^ 2 * T)) - 1
        - 2 * (-1 : ℝ) ^ z * Real.exp (-π^2 * T)|
      ≤ (∑' m : ℤ, Real.exp (-π * (π/2 * (m:ℝ)^2))) * Real.exp (-π^2 * T)^2 := theta_est
  generalize (∑' m : ℤ, Real.exp (-π * (π/2 * (m:ℝ)^2))) = K at hK0 hρ0
  have hM0 : 0 ≤ 2 + K := by linarith
  refine ⟨n * (2+K) * (1 + (2+K))^n + (n^2 * (2+K)^2 * (1+(2+K))^n + n * K), ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 2 + K = M := ⟨_, rfl⟩
  rw [hM] at hM0 ⊢
  intro T hT a
  obtain ⟨-, hL⟩ := part1 T (by linarith) a
  have hε2 : Real.exp (-2 * π^2 * T) = Real.exp (-π^2 * T)^2 := by
    rw [show (-2 * π^2 * T) = (-π^2 * T) + (-π^2 * T) by ring, Real.exp_add]; ring
  have hε0 : 0 < Real.exp (-π^2 * T) := Real.exp_pos _
  have hε1 : Real.exp (-π^2 * T) ≤ 1 := by
    apply Real.exp_le_one_iff.2; nlinarith [mul_nonneg (sq_nonneg π) (by linarith : (0:ℝ) ≤ T)]
  have hmt : 0 ≤ mainTerm a T := by rw [mainTerm]; positivity
  have hρ : ∀ i, |(∑' m : ℤ, (-1 : ℝ) ^ (m * a i) * Real.exp (-π ^ 2 * (m : ℝ) ^ 2 * T)) - 1
      - 2 * (-1 : ℝ) ^ (a i) * Real.exp (-π^2 * T)| ≤ K * Real.exp (-π^2 * T)^2 :=
    fun i => hρ0 T hT (a i)
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin n → ℝ, ∀ i,
      (∑' m : ℤ, (-1 : ℝ) ^ (m * a i) * Real.exp (-π ^ 2 * (m : ℝ) ^ 2 * T)) = θ i := ⟨_, fun i => rfl⟩
  simp_rw [hθ] at hL hρ
  rw [hL, hε2]
  generalize Real.exp (-π^2 * T) = ε at hε0 hε1 hρ ⊢
  generalize mainTerm a T = mt at hmt ⊢
  have hx : ∀ i, |θ i - 1| ≤ M * ε := by
    intro i
    have e : θ i - 1 = (θ i - 1 - 2 * (-1 : ℝ) ^ (a i) * ε) + 2 * (-1 : ℝ) ^ (a i) * ε := by ring
    rw [e]
    calc _ ≤ |θ i - 1 - 2 * (-1 : ℝ) ^ (a i) * ε| + |2 * (-1 : ℝ) ^ (a i) * ε| := abs_add_le _ _
      _ ≤ K * ε^2 + 2 * ε := by
          have : |2 * (-1 : ℝ) ^ (a i) * ε| = 2 * ε := by
            rw [abs_mul, abs_mul, neg_one_zpow_abs, abs_of_pos hε0]; norm_num
          rw [this]; linarith [hρ i]
      _ ≤ M * ε := by rw [← hM]; nlinarith [mul_nonneg hK0 (mul_nonneg hε0.le (sub_nonneg.2 hε1))]
  obtain ⟨hp1, hp2⟩ := prod_est n (fun i => θ i - 1) (M * ε) (by positivity) hx
  have hprod : ∏ i, θ i = ∏ i, (1 + (θ i - 1)) := Finset.prod_congr rfl (fun i _ => by ring)
  have hMε : (1 + M * ε)^n ≤ (1 + M)^n := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg hM0 (sub_nonneg.2 hε1)]
  constructor
  · have e : mt * ∏ i, θ i - mt = mt * (∏ i, (1 + (θ i - 1)) - 1) := by rw [hprod]; ring
    rw [e, abs_mul, abs_of_nonneg hmt]
    calc mt * |∏ i, (1 + (θ i - 1)) - 1| ≤ mt * (n * (M * ε) * (1 + M * ε)^n) :=
          mul_le_mul_of_nonneg_left hp1 hmt
      _ ≤ mt * ((n * M * (1 + M)^n + (n^2 * M^2 * (1+M)^n + n * K)) * ε) := by
          apply mul_le_mul_of_nonneg_left _ hmt
          have h1 := mul_le_mul_of_nonneg_left hMε (by positivity : 0 ≤ (n:ℝ) * (M * ε))
          have h2 : 0 ≤ ((n:ℝ)^2 * M^2 * (1+M)^n + n * K) * ε := by positivity
          nlinarith
      _ = _ := by ring
  · have e2 : ∑ i, (θ i - 1 - 2 * (-1 : ℝ) ^ (a i) * ε)
        = ∑ i, (θ i - 1) - 2 * ε * ∑ i, (-1 : ℝ) ^ (a i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
    have e : mt * ∏ i, θ i - mt - 2 * ε * (∑ i, (-1 : ℝ) ^ (a i)) * mt
        = mt * ((∏ i, (1 + (θ i - 1)) - 1 - ∑ i, (θ i - 1))
          + ∑ i, (θ i - 1 - 2 * (-1 : ℝ) ^ (a i) * ε)) := by
      rw [e2, hprod]; ring
    rw [e, abs_mul, abs_of_nonneg hmt]
    have hsumρ : |∑ i, (θ i - 1 - 2 * (-1 : ℝ) ^ (a i) * ε)| ≤ n * (K * ε^2) := by
      calc _ ≤ ∑ i, |θ i - 1 - 2 * (-1 : ℝ) ^ (a i) * ε| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, K * ε^2 := Finset.sum_le_sum (fun i _ => hρ i)
        _ = n * (K * ε^2) := by simp
    calc _ ≤ mt * (n^2 * (M*ε)^2 * (1 + M*ε)^n + n * (K * ε^2)) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hp2 hsumρ)) hmt
      _ ≤ mt * ((n * M * (1 + M)^n + (n^2 * M^2 * (1+M)^n + n * K)) * ε^2) := by
          apply mul_le_mul_of_nonneg_left _ hmt
          have h1 := mul_le_mul_of_nonneg_left hMε (by positivity : 0 ≤ (n:ℝ)^2 * (M * ε)^2)
          have h2 : 0 ≤ (n:ℝ) * M * (1+M)^n * ε^2 := by positivity
          nlinarith
      _ = _ := by ring
