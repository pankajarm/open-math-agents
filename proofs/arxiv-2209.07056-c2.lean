import OMAStatements.S_arxiv_2209_07056_c2
import Mathlib

namespace BrokenDiamond
open PowerSeries OMA.S_arxiv_2209_07056_c2

/-! ### Finite differences of a sublinear sequence -/

lemma drop (g : ℕ → ℝ) (e : ℝ) (N : ℕ) (h : ∀ n, N ≤ n → D g n ≤ -e) :
    ∀ j : ℕ, g (N + j) ≤ g N - e * j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have := h (N + j) (by omega)
    simp only [D] at this
    rw [← add_assoc]; push_cast; linarith

lemma no_drop (f : ℕ → ℝ) (hf : ∀ δ : ℝ, 0 < δ → ∃ C, ∀ n : ℕ, |f n| ≤ C + δ * n) :
    ∀ r : ℕ, ∀ e : ℝ, 0 < e → ¬ ∃ N, ∀ n, N ≤ n → D^[r + 1] f n ≤ -e := by
  intro r
  induction r with
  | zero =>
    rintro e he ⟨N, h⟩
    have h1 := drop f e N (by simpa using h)
    obtain ⟨C, hC⟩ := hf (e / 2) (by linarith)
    obtain ⟨j, hj⟩ := exists_nat_gt ((C + e / 2 * N + f N) / (e / 2))
    rw [div_lt_iff₀ (by linarith)] at hj
    have h2 := h1 j
    have h3 := (abs_le.1 (hC (N + j))).1
    push_cast at h3
    linarith
  | succ r ih =>
    rintro e he ⟨N, h⟩
    have h1 := drop (D^[r + 1] f) e N (by
      intro n hn; have := h n hn; rwa [Function.iterate_succ_apply'] at this)
    obtain ⟨J, hJ⟩ := exists_nat_gt ((D^[r + 1] f N + 1) / e)
    rw [div_lt_iff₀ he] at hJ
    refine ih 1 one_pos ⟨N + J, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
    have h2 := h1 j
    have h3 : (J : ℝ) ≤ j := by exact_mod_cast (by omega : J ≤ j)
    nlinarith

lemma D_smul (c : ℝ) (f : ℕ → ℝ) : ∀ r, D^[r] (fun n => c * f n) = fun n => c * D^[r] f n := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext n; simp only [D]; ring

lemma sign_io (f : ℕ → ℝ) (hf : ∀ δ : ℝ, 0 < δ → ∃ C, ∀ n : ℕ, |f n| ≤ C + δ * n)
    (h1 : ∀ n, 0 < D f n) : ∀ r : ℕ, ∀ N, ∃ n, N ≤ n ∧ 0 < (-1 : ℝ) ^ r * D^[r + 1] f n := by
  intro r
  induction r with
  | zero => intro N; exact ⟨N, le_rfl, by simpa using h1 N⟩
  | succ r ih =>
    intro N
    by_contra hcon
    push Not at hcon
    obtain ⟨n₀, hn₀, hpos⟩ := ih N
    set g : ℕ → ℝ := fun n => (-1 : ℝ) ^ r * D^[r + 1] f n with hg
    have inc : ∀ n, N ≤ n → g n ≤ g (n + 1) := by
      intro n hn
      have := hcon n hn
      rw [Function.iterate_succ_apply', pow_succ] at this
      simp only [D] at this
      simp only [hg]
      linarith
    have low : ∀ n, n₀ ≤ n → g n₀ ≤ g n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih2 => exact ih2.trans (inc n (by omega))
    have hs : |-(-1 : ℝ) ^ r| = 1 := by simp
    refine no_drop (fun n => (-(-1 : ℝ) ^ r) * f n) (fun δ hδ => ?_) r (g n₀) hpos
      ⟨n₀, fun n hn => ?_⟩
    · obtain ⟨C, hC⟩ := hf δ hδ
      exact ⟨C, fun n => by rw [abs_mul, hs, one_mul]; exact hC n⟩
    · rw [D_smul]
      have := low n hn
      simp only [hg] at this ⊢
      linarith

/-! ### Power series with nonnegative coefficients -/

abbrev PS := PowerSeries ℝ

def T (A : PS) : Prop := (∀ i, 0 ≤ coeff i A) ∧ coeff 0 A = 1

lemma T_one : T 1 := ⟨fun i => by rw [coeff_one]; split_ifs <;> norm_num, by simp⟩

lemma T_mul {A B : PS} (hA : T A) (hB : T B) : T (A * B) :=
  ⟨fun i => by
    rw [coeff_mul]; exact Finset.sum_nonneg fun p _ => mul_nonneg (hA.1 _) (hB.1 _),
   by rw [coeff_mul]; simp [hA.2, hB.2]⟩

lemma T_prod {ι : Type} (s : Finset ι) (F : ι → PS) (h : ∀ i ∈ s, T (F i)) : T (∏ i ∈ s, F i) :=
  Finset.prod_induction F T (fun _ _ => T_mul) T_one h

noncomputable def gg (m : ℕ) : PS := PowerSeries.mk fun i => if m ∣ i then 1 else 0

lemma gg_mul (m : ℕ) (hm : 1 ≤ m) : gg m * (1 - X ^ m) = 1 := by
  ext i
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_one, gg, coeff_mk]
  by_cases h : m ≤ i
  · have h1 : m ∣ i - m ↔ m ∣ i := by rw [Nat.dvd_sub_iff_left h dvd_rfl]
    rw [if_pos h, coeff_mk, if_neg (by omega : i ≠ 0)]
    simp [h1]
  · rw [if_neg h, sub_zero]
    by_cases h0 : i = 0
    · simp [h0]
    · rw [if_neg h0, if_neg]
      exact fun hd => h (Nat.le_of_dvd (by omega) hd)

lemma T_gg (m : ℕ) : T (gg m) :=
  ⟨fun i => by rw [gg, coeff_mk]; split_ifs <;> norm_num, by simp [gg]⟩

lemma T_bin (m : ℕ) (hm : 1 ≤ m) : T (1 + X ^ m) :=
  ⟨fun i => by rw [map_add, coeff_one, coeff_X_pow]; split_ifs <;> norm_num, by
    rw [map_add, coeff_one, coeff_X_pow, if_pos rfl, if_neg (by omega)]; norm_num⟩

noncomputable def SS (s m : ℕ) : PS := ∑ j ∈ Finset.range s, (X ^ m) ^ j

lemma SS_mul (s m : ℕ) : SS s m * (1 - X ^ m) = 1 - X ^ (s * m) := by
  rw [SS, geom_sum_mul_neg, ← pow_mul, mul_comm]

lemma T_SS (s m : ℕ) (hs : 1 ≤ s) (hm : 1 ≤ m) : T (SS s m) := by
  constructor
  · intro i
    rw [SS, map_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [← pow_mul, coeff_X_pow]; split_ifs <;> norm_num
  · have h := congrArg (coeff 0) (SS_mul s m)
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul] at h ⊢
    have h1 : m ≠ 0 := by omega
    have h2 : s * m ≠ 0 := by positivity
    simpa [h1, h2] using h

/-- the `m`-th factor -/
noncomputable def F (k m : ℕ) : PS :=
  (1 - (X : PowerSeries ℝ) ^ (2 * m)) * (1 - X ^ ((2 * k + 1) * m)) *
      ((1 - X ^ m) ^ 3 * (1 - X ^ ((4 * k + 2) * m)))⁻¹

lemma F_eq (k m : ℕ) (hm : 1 ≤ m) :
    F k m = (1 + X ^ m) * gg m * SS (2 * k + 1) m * gg ((4 * k + 2) * m) := by
  have h0 : m ≠ 0 := by omega
  symm
  rw [F, PowerSeries.eq_mul_inv_iff_mul_eq (by simp [h0])]
  have a := gg_mul m hm
  have b := gg_mul ((4 * k + 2) * m) (Nat.mul_pos (by omega) hm)
  have c := SS_mul (2 * k + 1) m
  have d : (X : PS) ^ (2 * m) = (X ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [d, ← c]
  calc _ = (1 + X ^ m) * SS (2 * k + 1) m * (1 - X ^ m) ^ 2 * (gg m * (1 - X ^ m)) *
        (gg ((4 * k + 2) * m) * (1 - X ^ ((4 * k + 2) * m))) := by ring
    _ = _ := by rw [a, b]; ring

lemma T_F (k m : ℕ) (hm : 1 ≤ m) : T (F k m) := by
  rw [F_eq k m hm]
  exact T_mul (T_mul (T_mul (T_bin m hm) (T_gg m)) (T_SS _ m (by omega) hm)) (T_gg _)

noncomputable def P (k N : ℕ) : PS := ∏ m ∈ Finset.Icc 1 N, F k m

lemma dvd_bin (m e : ℕ) (h : m ≤ e) : (X : PS) ^ m ∣ (1 - X ^ e) - 1 := by
  have : (1 - (X : PS) ^ e) - 1 = X ^ m * (- X ^ (e - m)) := by
    rw [mul_neg, ← pow_add, Nat.add_sub_cancel' h]; ring
  exact ⟨_, this⟩

lemma F_sub (k m : ℕ) (hm : 1 ≤ m) : (X : PS) ^ m ∣ F k m - 1 := by
  have h0 : m ≠ 0 := by omega
  set d : PS := (1 - X ^ m) ^ 3 * (1 - X ^ ((4 * k + 2) * m)) with hd
  have hdi : d * d⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hd, h0])
  obtain ⟨a, ha⟩ := dvd_bin m (2 * m) (by omega)
  obtain ⟨b, hb⟩ := dvd_bin m ((2 * k + 1) * m) (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨c, hc⟩ := dvd_bin m ((4 * k + 2) * m) (Nat.le_mul_of_pos_left _ (by omega))
  have ha' : 1 - (X : PS) ^ (2 * m) = 1 + X ^ m * a := by linear_combination ha
  have hb' : 1 - (X : PS) ^ ((2 * k + 1) * m) = 1 + X ^ m * b := by linear_combination hb
  have hc' : 1 - (X : PS) ^ ((4 * k + 2) * m) = 1 + X ^ m * c := by linear_combination hc
  have e : F k m - 1 = ((1 - (X : PS) ^ (2 * m)) * (1 - X ^ ((2 * k + 1) * m)) - d) * d⁻¹ := by
    rw [sub_mul, hdi, F]
  rw [e, hd, ha', hb', hc']
  refine Dvd.dvd.mul_right ?_ _
  generalize (X : PS) ^ m = y
  exact ⟨a + b + y * a * b - c - (-3 + 3 * y - y ^ 2) * (1 + y * c), by ring⟩

lemma stab (k n : ℕ) : ∀ j, coeff n (P k (n + j)) = coeff n (P k n) := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih, ← add_assoc, P, Finset.prod_Icc_succ_top (by omega), ← P]
    obtain ⟨G, hG⟩ := F_sub k (n + j + 1) (by omega)
    have : F k (n + j + 1) = 1 + X ^ (n + j + 1) * G := by rw [← hG]; ring
    rw [this, mul_add, mul_one, map_add, mul_left_comm, coeff_X_pow_mul', if_neg (by omega),
      add_zero]

lemma Delta_eq (k n j : ℕ) : Delta k n = coeff n (P k (n + j)) := by rw [stab]; rfl

/-! ### Strict growth -/

lemma Delta_lt (k n : ℕ) : Delta k n < Delta k (n + 1) := by
  rw [Delta_eq k n 2, Delta_eq k (n + 1) 1]
  rw [show n + 1 + 1 = n + 2 by ring]
  set R : PS := ∏ m ∈ Finset.Icc 3 (n + 2), F k m with hR
  have TR : T R := T_prod _ _ fun m hm => T_F k m (by have := (Finset.mem_Icc.1 hm).1; omega)
  have hP : P k (n + 2) = F k 1 * (F k 2 * R) := by
    rw [P, ← Finset.mul_prod_Ioc_eq_prod_Icc (by omega), ← Finset.Icc_succ_left_eq_Ioc,
      ← Finset.mul_prod_Ioc_eq_prod_Icc (by simp), ← Finset.Icc_succ_left_eq_Ioc]
    rfl
  set U : PS := (SS (2 * k + 1) 1 * gg ((4 * k + 2) * 1)) *
    ((1 + X ^ 2) * SS (2 * k + 1) 2 * gg ((4 * k + 2) * 2)) * R with hU
  have TU : T U := T_mul (T_mul (T_mul (T_SS _ _ (by omega) le_rfl) (T_gg _))
    (T_mul (T_mul (T_bin 2 (by omega)) (T_SS _ _ (by omega) (by omega))) (T_gg _))) TR
  have g1 : gg 1 * (1 - X) = 1 := by simpa using gg_mul 1 le_rfl
  have g2 : (1 + X) * gg 2 = gg 1 := by
    have h2 := gg_mul 2 (by omega)
    calc (1 + X) * gg 2 = (1 + X) * gg 2 * (gg 1 * (1 - X)) := by rw [g1, mul_one]
      _ = gg 1 * (gg 2 * (1 - X ^ 2)) := by ring
      _ = gg 1 := by rw [h2, mul_one]
  have key : P k (n + 2) * (1 - X) = gg 1 * U := by
    rw [hP, F_eq k 1 le_rfl, F_eq k 2 (by omega), hU, pow_one]
    calc _ = (1 + X) * gg 2 * ((SS (2 * k + 1) 1 * gg ((4 * k + 2) * 1)) *
          ((1 + X ^ 2) * SS (2 * k + 1) 2 * gg ((4 * k + 2) * 2)) * R) * (gg 1 * (1 - X)) := by ring
      _ = _ := by rw [g1, mul_one, g2]
  have h := congrArg (coeff (n + 1)) key
  rw [mul_sub, mul_one, map_sub, coeff_succ_mul_X] at h
  have pos : 1 ≤ coeff (n + 1) (gg 1 * U) := by
    rw [coeff_mul]
    have := Finset.single_le_sum (f := fun p : ℕ × ℕ => coeff p.1 (gg 1) * coeff p.2 U)
      (fun p _ => mul_nonneg ((T_gg 1).1 _) (TU.1 _))
      (Finset.HasAntidiagonal.mem_antidiagonal.2 (show ((n + 1, 0) : ℕ × ℕ).1 + ((n + 1, 0) : ℕ × ℕ).2 = n + 1 from rfl))
    simpa [TU.2, gg] using this
  linarith

lemma Delta_pos (k : ℕ) : ∀ n, 1 ≤ Delta k n := by
  intro n
  induction n with
  | zero => simp [Delta]
  | succ n ih => exact ih.trans (Delta_lt k n).le

/-! ### Subexponential growth -/

def V (x : ℝ) (A : PS) (B : ℝ) : Prop := ∀ N, ∑ i ∈ Finset.range N, coeff i A * x ^ i ≤ B

lemma V_mul {x : ℝ} (hx : 0 ≤ x) {A B : PS} {a b : ℝ} (hA : T A) (hB : T B) (va : V x A a)
    (vb : V x B b) : V x (A * B) (a * b) := by
  intro N
  have nA : ∀ i, 0 ≤ coeff i A * x ^ i := fun i => mul_nonneg (hA.1 i) (by positivity)
  have nB : ∀ i, 0 ≤ coeff i B * x ^ i := fun i => mul_nonneg (hB.1 i) (by positivity)
  calc ∑ i ∈ Finset.range N, coeff i (A * B) * x ^ i
      = ∑ i ∈ Finset.range N, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
          (coeff p.1 A * x ^ p.1) * (coeff p.2 B * x ^ p.2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [coeff_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]; ring
    _ = ∑ p ∈ (Finset.range N).biUnion (fun i => Finset.HasAntidiagonal.antidiagonal i),
          (coeff p.1 A * x ^ p.1) * (coeff p.2 B * x ^ p.2) := by
        rw [Finset.sum_biUnion]
        intro i _ j _ hij
        refine Finset.disjoint_left.2 fun p hp hq => hij ?_
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
    _ ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          (coeff p.1 A * x ^ p.1) * (coeff p.2 B * x ^ p.2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => mul_nonneg (nA _) (nB _)
        intro p hp
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.mem_product] at hp ⊢
        omega
    _ = (∑ i ∈ Finset.range N, coeff i A * x ^ i) * ∑ i ∈ Finset.range N, coeff i B * x ^ i := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
    _ ≤ a * b := mul_le_mul (va N) (vb N) (Finset.sum_nonneg fun i _ => nB i)
        (le_trans (by simp) (va 0))

lemma V_gg {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (m : ℕ) (hm : 1 ≤ m) :
    V x (gg m) (1 / (1 - x ^ m)) := by
  intro N
  have y1 : x ^ m < 1 := pow_lt_one₀ hx.le hx1 (by omega)
  have y0 : 0 < x ^ m := by positivity
  calc ∑ i ∈ Finset.range N, coeff i (gg m) * x ^ i
      = ∑ i ∈ (Finset.range N).filter (m ∣ ·), x ^ i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [gg, coeff_mk]; split_ifs <;> simp
    _ ≤ ∑ i ∈ (Finset.range N).image (m * ·), x ^ i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => by positivity
        intro i hi
        obtain ⟨h1, j, rfl⟩ := Finset.mem_filter.1 hi
        refine Finset.mem_image.2 ⟨j, Finset.mem_range.2 ?_, rfl⟩
        have := Finset.mem_range.1 h1
        nlinarith
    _ = ∑ j ∈ Finset.range N, (x ^ m) ^ j := by
        rw [Finset.sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h]
        simp only [pow_mul]
    _ ≤ 1 / (1 - x ^ m) := by
        rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
        have : 0 ≤ (x ^ m) ^ N := by positivity
        linarith

lemma V_mono {x : ℝ} (hx : 0 ≤ x) {A B : PS} {b : ℝ} (h : ∀ i, coeff i A ≤ coeff i B)
    (vb : V x B b) : V x A b := fun N =>
  (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (by positivity)).trans (vb N)

lemma V_SS {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (s m : ℕ) (hm : 1 ≤ m) :
    V x (SS s m) (1 / (1 - x ^ m)) := by
  refine V_mono hx.le (fun i => ?_) (V_gg hx hx1 m hm)
  have e : gg m = SS s m + gg m * X ^ (s * m) := by
    have h := SS_mul s m
    have h2 := gg_mul m hm
    linear_combination (SS s m) * h2 - gg m * h
  have h3 := congrArg (coeff i) e
  rw [map_add, coeff_mul_X_pow'] at h3
  have : 0 ≤ (if s * m ≤ i then coeff (i - s * m) (gg m) else 0) := by
    split_ifs
    · exact (T_gg m).1 _
    · exact le_rfl
  linarith

lemma V_bin {x : ℝ} (hx : 0 < x) (m : ℕ) : V x (1 + X ^ m) (1 + x ^ m) := by
  intro N
  have e : ∀ i, coeff i (1 + X ^ m : PS) * x ^ i =
      (if i = 0 then 1 else 0) + (if i = m then x ^ m else 0) := by
    intro i
    rw [map_add, coeff_one, coeff_X_pow, add_mul]
    congr 1
    · split_ifs with h <;> simp [h]
    · split_ifs with h <;> simp [h]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have : 0 < x ^ m := by positivity
  split_ifs <;> linarith

lemma V_F {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (k m : ℕ) (hm : 1 ≤ m) :
    V x (F k m) (Real.exp ((1 + 3 / (1 - x)) * x ^ m)) := by
  have y0 : 0 < x ^ m := by positivity
  have yx : x ^ m ≤ x := pow_le_of_le_one hx.le hx1.le (by omega)
  have inv : 1 / (1 - x ^ m) ≤ Real.exp (x ^ m / (1 - x)) := by
    have h1 : 1 / (1 - x ^ m) = x ^ m / (1 - x ^ m) + 1 := by
      have : 1 - x ^ m ≠ 0 := by linarith
      field_simp; ring
    have h2 : x ^ m / (1 - x ^ m) ≤ x ^ m / (1 - x) :=
      div_le_div_of_nonneg_left y0.le (by linarith) (by linarith)
    rw [h1]
    exact (by linarith : _ ≤ x ^ m / (1 - x) + 1).trans (Real.add_one_le_exp _)
  have g' : V x (gg ((4 * k + 2) * m)) (1 / (1 - x ^ m)) := by
    intro N
    refine (V_gg hx hx1 ((4 * k + 2) * m) (Nat.mul_pos (by omega) hm) N).trans ?_
    have : x ^ ((4 * k + 2) * m) ≤ x ^ m :=
      pow_le_pow_of_le_one hx.le hx1.le (Nat.le_mul_of_pos_left _ (by omega))
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have t1 := T_bin m hm
  have t2 := T_gg m
  have t3 := T_SS (2 * k + 1) m (by omega) hm
  have v := V_mul hx.le (T_mul (T_mul t1 t2) t3) (T_gg _) (V_mul hx.le (T_mul t1 t2) t3
    (V_mul hx.le t1 t2 (V_bin hx m) (V_gg hx hx1 m hm)) (V_SS hx hx1 _ m hm)) g'
  rw [F_eq k m hm]
  intro N
  refine (v N).trans ?_
  have p0 : 0 ≤ 1 / (1 - x ^ m) := by
    have : 0 < 1 - x ^ m := by linarith
    positivity
  have e : Real.exp ((1 + 3 / (1 - x)) * x ^ m) = Real.exp (x ^ m) * Real.exp (x ^ m / (1 - x)) *
      Real.exp (x ^ m / (1 - x)) * Real.exp (x ^ m / (1 - x)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e]
  have b1 : 1 + x ^ m ≤ Real.exp (x ^ m) := by linarith [Real.add_one_le_exp (x ^ m)]
  gcongr

lemma V_P {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (k : ℕ) : ∀ N,
    V x (P k N) (Real.exp ((1 + 3 / (1 - x)) * ∑ m ∈ Finset.range (N + 1), x ^ m)) := by
  intro N
  induction N with
  | zero =>
    intro M
    have h1 : V x (P k 0) 1 := by
      intro M
      simp only [P, coeff_one, ite_mul, one_mul, zero_mul, Finset.Icc_eq_empty_of_lt one_pos,
        Finset.prod_empty, Finset.sum_ite_eq', pow_zero]
      split_ifs <;> norm_num
    refine (h1 M).trans (Real.one_le_exp ?_)
    have : 0 < 1 - x := by linarith
    positivity
  | succ N ih =>
    rw [P, Finset.prod_Icc_succ_top (by omega), ← P, Finset.sum_range_succ, mul_add, Real.exp_add]
    exact V_mul hx.le (T_prod _ _ fun m hm => T_F k m (Finset.mem_Icc.1 hm).1)
      (T_F k _ (by omega)) ih (V_F hx hx1 k _ (by omega))

lemma sublin (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C, ∀ n : ℕ, |Real.log (Delta k n)| ≤ C + δ * n := by
  set x := Real.exp (-δ) with hxd
  have hx : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := by rw [hxd, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hx2 : 0 < 1 - x := by linarith
  refine ⟨(1 + 3 / (1 - x)) * (1 / (1 - x)), fun n => ?_⟩
  have d1 := Delta_pos k n
  rw [abs_of_nonneg (Real.log_nonneg d1)]
  have h1 : Delta k n * x ^ n ≤ Real.exp ((1 + 3 / (1 - x)) * (1 / (1 - x))) := by
    have h2 := V_P hx hx1 k n (n + 1)
    have tp : T (P k n) := T_prod _ _ fun m hm => T_F k m (Finset.mem_Icc.1 hm).1
    have h3 := Finset.single_le_sum (f := fun i => coeff i (P k n) * x ^ i)
      (fun i _ => mul_nonneg (tp.1 i) (by positivity)) (Finset.self_mem_range_succ n)
    have h4 : ∑ m ∈ Finset.range (n + 1), x ^ m ≤ 1 / (1 - x) := by
      rw [le_div_iff₀ hx2, geom_sum_mul_neg]
      have : 0 ≤ x ^ (n + 1) := by positivity
      linarith
    have h5 : Delta k n = coeff n (P k n) := rfl
    rw [h5]
    refine (h3.trans h2).trans (Real.exp_le_exp.2 ?_)
    gcongr
  have h6 := Real.log_le_log (by positivity) h1
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_pow, hxd,
    Real.log_exp] at h6
  linarith

end BrokenDiamond

open OMA.S_arxiv_2209_07056_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2209_07056_c2.main := by
  intro k
  have h1 : ∀ n, 0 < D (fun m => Real.log (Delta k m)) n := fun n => by
    have a := BrokenDiamond.Delta_pos k n
    exact sub_pos.2 (Real.log_lt_log (by linarith) (BrokenDiamond.Delta_lt k n))
  have h2 : ∀ r, 1 ≤ r → ∀ N, ∃ n, N ≤ n ∧ 0 < (-1 : ℝ) ^ (r - 1) * DL k r n := by
    intro r hr N
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    exact BrokenDiamond.sign_io _ (BrokenDiamond.sublin k) h1 s N
  refine ⟨h1, h2, fun r hr => ?_⟩
  have h3 := h2 r hr
  rcases neg_one_pow_eq_or ℝ (r - 1) with e | e
  · simp only [e, one_mul] at h3 ⊢
    refine ⟨Or.inl, ?_⟩
    rintro (h | ⟨N, h⟩)
    · exact h
    · obtain ⟨n, hn, hp⟩ := h3 N
      exact absurd (h n hn) (not_lt.2 hp.le)
  · simp only [e, neg_mul, one_mul, neg_pos] at h3 ⊢
    refine ⟨Or.inr, ?_⟩
    rintro (⟨N, h⟩ | h)
    · obtain ⟨n, hn, hp⟩ := h3 N
      exact absurd (h n hn) (not_lt.2 hp.le)
    · exact h
