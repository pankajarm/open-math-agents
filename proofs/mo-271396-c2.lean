import OMAStatements.S_mo_271396_c2
import Mathlib

namespace P271396
open OMA.S_mo_271396_c2 Filter Topology

variable {k : Type} [NormedField k] {q c : k} {d : ℤ}

def e (m : ℤ) : ℤ := m * (m - 1) / 2

lemma e_succ (m : ℤ) : e (m + 1) = e m + m := by
  unfold e
  rw [show (m + 1) * (m + 1 - 1) = m * (m - 1) + m * 2 by ring, Int.add_mul_ediv_right _ _ two_ne_zero]

lemma e_real (m : ℤ) : (e m : ℝ) = m * (m - 1) / 2 := by
  have h : (2 : ℤ) ∣ m * (m - 1) := by
    have := Int.even_mul_pred_self m
    exact this.two_dvd
  have h2 : e m * 2 = m * (m - 1) := Int.ediv_mul_cancel h
  have h3 : (e m : ℝ) * 2 = m * (m - 1) := by exact_mod_cast h2
  linarith

/-- The multiplier between a_n and a_(n+dm). -/
def E (q c : k) (d n m : ℤ) : k := c⁻¹ ^ m * q ^ (n * m + d * e m)

lemma E_zero (n : ℤ) : E q c d n 0 = 1 := by simp [E, e]

lemma E_succ (hq : q ≠ 0) (hc : c ≠ 0) (n m : ℤ) :
    E q c d n (m + 1) = c⁻¹ * q ^ (n + d * m) * E q c d n m := by
  unfold E
  rw [zpow_add_one₀ (inv_ne_zero hc), e_succ,
    show n * (m + 1) + d * (e m + m) = (n + d * m) + (n * m + d * e m) by ring, zpow_add₀ hq]
  ring

lemma closed (hq : q ≠ 0) (hc : c ≠ 0) {a : ℤ → k} (h : ∀ n : ℤ, q ^ n * a n = c * a (n + d)) (n m : ℤ) :
    a (n + d * m) = E q c d n m * a n := by
  have step : ∀ n, a (n + d) = c⁻¹ * q ^ n * a n := by
    intro n; rw [mul_assoc, h, inv_mul_cancel_left₀ hc]
  induction m using Int.induction_on with
  | zero => simp [E_zero]
  | succ i ih =>
    rw [show n + d * ((i : ℤ) + 1) = (n + d * i) + d by ring, step, ih, E_succ hq hc]
    ring
  | pred i ih =>
    have h1 := step (n + d * (-(i : ℤ) - 1))
    rw [show n + d * (-(i : ℤ) - 1) + d = n + d * (-(i : ℤ)) by ring, ih] at h1
    have h2 := E_succ (d := d) hq hc n (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h2
    rw [h2, mul_assoc] at h1
    exact (mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hc) (zpow_ne_zero _ hq)) h1).symm

lemma zexp {x : ℝ} (hx : 0 < x) (n : ℤ) : x ^ n = Real.exp (n * Real.log x) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos hx, mul_comm]

lemma size (hq : q ≠ 0) (hc : c ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (n m : ℤ) :
    ‖E q c d n m‖ * ρ ^ (n + d * m) = ρ ^ n * Real.exp (m * ((-Real.log ‖c‖ + n * Real.log ‖q‖ + d * Real.log ρ
      - d * Real.log ‖q‖ / 2) + (d * Real.log ‖q‖ / 2) * m)) := by
  have hq' := norm_pos_iff.2 hq
  have hc' := norm_pos_iff.2 hc
  unfold E
  rw [norm_mul, norm_zpow, norm_zpow, norm_inv, zexp (inv_pos.2 hc'), zexp hq', zexp hρ, zexp hρ, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, Real.log_inv]
  congr 1
  push_cast
  rw [e_real]
  ring

lemma castBot : Tendsto (fun m : ℤ => (m : ℝ)) atBot atBot := tendsto_intCast_atBot_iff.2 tendsto_id

lemma quad {α β : ℝ} (hα : α < 0) :
    Tendsto (fun m : ℤ => Real.exp (m * (β + α * m))) cofinite (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  rw [Int.cofinite_eq, tendsto_sup]
  constructor
  · refine castBot.atBot_mul_atTop₀ ?_
    exact tendsto_atTop_add_const_left _ _ (castBot.const_mul_atBot_of_neg hα)
  · refine tendsto_intCast_atTop_atTop.atTop_mul_atBot₀ ?_
    exact tendsto_atBot_add_const_left _ _ (tendsto_intCast_atTop_atTop.const_mul_atTop_of_neg hα)

lemma conv (hq : q ≠ 0) (hq1 : ‖q‖ < 1) (hc : c ≠ 0) (hd : 0 < d) {ρ : ℝ} (hρ : 0 < ρ) (n : ℤ) :
    Tendsto (fun m : ℤ => ‖E q c d n m‖ * ρ ^ (n + d * m)) cofinite (𝓝 0) := by
  simp_rw [size hq hc hρ]
  have hl : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 hq) hq1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have := (quad (β := -Real.log ‖c‖ + n * Real.log ‖q‖ + d * Real.log ρ - d * Real.log ‖q‖ / 2)
    (show d * Real.log ‖q‖ / 2 < 0 by nlinarith)).const_mul (ρ ^ n)
  rwa [mul_zero] at this

/-- The solution with prescribed coefficients a_0, ..., a_(d-1). -/
def sol (q c : k) (d : ℤ) (x : ℤ → k) (n : ℤ) : k := E q c d (n % d) (n / d) * x (n % d)

lemma sol_rec (hq : q ≠ 0) (hc : c ≠ 0) (hd : 0 < d) (x : ℤ → k) (n : ℤ) :
    q ^ n * sol q c d x n = c * sol q c d x (n + d) := by
  unfold sol
  rw [Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl d), Int.ediv_self hd.ne', E_succ hq hc,
    Int.emod_add_mul_ediv]
  field_simp

lemma sol_conv (hq : q ≠ 0) (hq1 : ‖q‖ < 1) (hc : c ≠ 0) (hd : 0 < d) (x : ℤ → k) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℤ => ‖sol q c d x n‖ * ρ ^ n) cofinite (𝓝 0) := by
  have h1 : ∀ r : ℤ, Tendsto (fun m : ℤ => ‖E q c d r m * x r‖ * ρ ^ (r + d * m)) cofinite (𝓝 0) := by
    intro r
    have := (conv hq hq1 hc hd hρ r).const_mul ‖x r‖
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    rw [norm_mul]; ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2 : ∀ r : ℤ, {m : ℤ | ¬ dist (‖E q c d r m * x r‖ * ρ ^ (r + d * m)) 0 < ε}.Finite := fun r =>
    (Metric.tendsto_nhds.1 (h1 r) ε hε)
  have h3 : (⋃ r ∈ Finset.Ico (0 : ℤ) d, (fun m : ℤ => r + d * m) ''
      {m : ℤ | ¬ dist (‖E q c d r m * x r‖ * ρ ^ (r + d * m)) 0 < ε}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun r _ => (h2 r).image _
  refine h3.subset ?_
  intro n hn
  simp only [Set.mem_iUnion]
  refine ⟨n % d, Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩, n / d, ?_,
    Int.emod_add_mul_ediv n d⟩
  change ¬ dist (‖E q c d (n % d) (n / d) * x (n % d)‖ * ρ ^ (n % d + d * (n / d))) 0 < ε
  rw [Int.emod_add_mul_ediv]
  exact hn

lemma dim_pos (hq : q ≠ 0) (hq1 : ‖q‖ < 1) (hc : c ≠ 0) (D : ℕ) (hD : 0 < D) :
    Module.finrank k (Theta q c (D : ℤ)) = D := by
  have hd : (0 : ℤ) < D := by exact_mod_cast hD
  let R : Theta q c (D : ℤ) →ₗ[k] (Fin D → k) :=
    { toFun := fun a i => a.1 (i.1 : ℤ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hb : Function.Bijective R := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      apply Subtype.ext
      funext n
      have h0 := Int.emod_nonneg n hd.ne'
      have h1 := Int.emod_lt_of_pos n hd
      have h2 := closed hq hc a.2.2 (n % D) (n / D)
      rw [Int.emod_add_mul_ediv] at h2
      have h3 := congrFun ha ⟨(n % D).toNat, by omega⟩
      have h4 : a.1 (((n % D).toNat : ℕ) : ℤ) = 0 := h3
      rw [Int.toNat_of_nonneg h0] at h4
      rw [h2, h4, mul_zero]; rfl
    · intro x
      let y : ℤ → k := fun n => if h : n.toNat < D then x ⟨n.toNat, h⟩ else 0
      refine ⟨⟨sol q c D y, fun ρ hρ => sol_conv hq hq1 hc hd y hρ, sol_rec hq hc hd y⟩, ?_⟩
      funext i
      change sol q c D y (i.1 : ℤ) = x i
      have h1 : ((i.1 : ℤ)) % (D : ℤ) = i.1 := Int.emod_eq_of_lt (by omega) (by have := i.2; omega)
      have h2 : ((i.1 : ℤ)) / (D : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by have := i.2; omega)
      unfold sol
      rw [h1, h2, E_zero, one_mul]
      simp [y]
  rw [(LinearEquiv.ofBijective R hb).finrank_eq, Module.finrank_fin_fun]

lemma dim_neg (hq : q ≠ 0) (hq1 : ‖q‖ < 1) (hc : c ≠ 0) (hd : d < 0) : Theta q c d = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro a ⟨ha, ha'⟩
  funext n
  by_contra hne
  have hpos : 0 < ‖a n‖ := norm_pos_iff.2 hne
  have hl : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 hq) hq1
  have hd' : (d : ℝ) < 0 := by exact_mod_cast hd
  have hα : 0 < d * Real.log ‖q‖ / 2 := by nlinarith [mul_pos_of_neg_of_neg hd' hl]
  have hinj : Function.Injective fun m : ℕ => n + d * (m : ℤ) := by
    intro a b hab
    have : d * (a : ℤ) = d * b := add_left_cancel hab
    exact_mod_cast mul_left_cancel₀ hd.ne this
  have h1 := (ha 1 one_pos).comp hinj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at h1
  have h2 : Tendsto (fun m : ℕ => (-Real.log ‖c‖ + n * Real.log ‖q‖ + d * Real.log 1 - d * Real.log ‖q‖ / 2) +
      (d * Real.log ‖q‖ / 2) * (m : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hα)
  obtain ⟨m, hm1, hm2⟩ := ((h1.eventually (gt_mem_nhds hpos)).and (h2.eventually_ge_atTop 0)).exists
  have h3 := size (d := d) hq hc one_pos n m
  simp only [Function.comp] at hm1
  rw [closed hq hc ha', norm_mul, mul_right_comm, h3, one_zpow, one_mul] at hm1
  have h4 : (1 : ℝ) ≤ Real.exp (((m : ℤ) : ℝ) * ((-Real.log ‖c‖ + n * Real.log ‖q‖ + d * Real.log 1
      - d * Real.log ‖q‖ / 2) + (d * Real.log ‖q‖ / 2) * ((m : ℤ) : ℝ))) := by
    apply Real.one_le_exp
    push_cast
    exact mul_nonneg (Nat.cast_nonneg _) hm2
  nlinarith

lemma zpow_inj (hq : q ≠ 0) (hq1 : ‖q‖ < 1) {a b : ℤ} (h : q ^ a = q ^ b) : a = b := by
  have := congrArg norm h
  rw [norm_zpow, norm_zpow] at this
  exact zpow_right_injective₀ (norm_pos_iff.2 hq) hq1.ne this

lemma dim_zero (hq : q ≠ 0) (hq1 : ‖q‖ < 1) (N : ℤ) : Module.finrank k (Theta q (q ^ N) 0) = 1 := by
  have hmem : Pi.single N (1 : k) ∈ Theta q (q ^ N) 0 := by
    refine ⟨fun ρ hρ => ?_, fun n => ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      have : ∀ᶠ n : ℤ in cofinite, n ≠ N := (Set.finite_singleton N).compl_mem_cofinite
      filter_upwards [this] with n hn
      rw [Pi.single_eq_of_ne hn, norm_zero, zero_mul]
    · rw [add_zero]
      by_cases h : n = N
      · rw [h]
      · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]
  have hne : (⟨_, hmem⟩ : Theta q (q ^ N) 0) ≠ 0 := by
    intro h
    have := congrFun (congrArg Subtype.val h) N
    simp at this
  rw [finrank_eq_one_iff_of_nonzero' _ hne]
  rintro ⟨a, ha, ha'⟩
  refine ⟨a N, Subtype.ext (funext fun n => ?_)⟩
  change a N * (Pi.single N (1 : k) : ℤ → k) n = a n
  by_cases h : n = N
  · rw [h, Pi.single_eq_same, mul_one]
  · rw [Pi.single_eq_of_ne h, mul_zero]
    have h1 := ha' n
    rw [add_zero] at h1
    by_contra h0
    exact h (zpow_inj hq hq1 (mul_right_cancel₀ (Ne.symm h0) h1))

lemma dim_zero' (h : ¬ ∃ N : ℤ, c = q ^ N) : Theta q c 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro a ⟨_, ha'⟩
  funext n
  by_contra h0
  have h1 := ha' n
  rw [add_zero] at h1
  exact h ⟨n, (mul_right_cancel₀ h0 h1).symm⟩

lemma pos_iff (hq : q ≠ 0) (hq1 : ‖q‖ < 1) : 0 < -Real.log ‖q ^ d‖ ↔ 0 < d := by
  have hl : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 hq) hq1
  rw [norm_zpow, Real.log_zpow, ← mul_neg, mul_pos_iff_of_pos_right (neg_pos.2 hl)]
  exact_mod_cast Iff.rfl

end P271396

open P271396 OMA.S_mo_271396_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_271396_c2.main := by
  intro k _ q c d hq hq1 hc
  refine ⟨pos_iff hq hq1, ?_, dim_neg hq hq1 hc, ?_, ?_, ?_⟩
  · intro hd
    obtain ⟨D, rfl⟩ := Int.eq_ofNat_of_zero_le hd.le
    rw [dim_pos hq hq1 hc D (by exact_mod_cast hd)]
  · rintro rfl ⟨N, rfl⟩
    exact dim_zero hq hq1 N
  · rintro rfl h
    exact dim_zero' h
  · rw [pos_iff hq hq1]
    constructor
    · intro hd
      obtain ⟨D, rfl⟩ := Int.eq_ofNat_of_zero_le hd.le
      have hD : 0 < D := by exact_mod_cast hd
      refine ⟨2, one_le_two, ?_⟩
      have := dim_pos hq hq1 (pow_ne_zero 2 hc) (2 * D) (by omega)
      push_cast at this ⊢
      omega
    · rintro ⟨m, hm, h2⟩
      by_contra hd
      rcases (not_lt.1 hd).lt_or_eq with h | h
      · have hmd : (m : ℤ) * d < 0 := mul_neg_of_pos_of_neg (by omega) h
        rw [dim_neg hq hq1 (pow_ne_zero m hc) hmd, finrank_bot] at h2
        omega
      · rw [h, mul_zero] at h2
        by_cases hN : ∃ N : ℤ, c ^ m = q ^ N
        · obtain ⟨N, hN⟩ := hN
          rw [hN, dim_zero hq hq1 N] at h2
          omega
        · rw [dim_zero' hN, finrank_bot] at h2
          omega
