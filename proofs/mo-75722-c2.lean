import OMAStatements.S_mo_75722_c2

/- Kerner and Némethi, arXiv:1111.1411, give the signed telescoping
   identity and the factorial weights. We prove the weight comparison
   by averaging a pair, and pay the signed correction from a single
   coefficient estimate for falling factorials. -/

namespace OMA.S_mo_75722_c2
open Finset
open scoped BigOperators
noncomputable section

private def S {r : ℕ} (f : Fin r → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ finAntidiagonal r n, ∏ i, f i (k i)

private def U {r : ℕ} (x : Fin r → ℝ) := S (fun i k => x i ^ k)
private def W {r : ℕ} (x : Fin r → ℝ) := S (fun i k => x i ^ k / (k+1).factorial)
private def B (x k : ℕ) : ℝ := (x.choose k : ℝ) / (k+1 : ℝ)
private def M (k : ℕ) : ℝ := 1 / (k+1).factorial

private theorem split {r : ℕ} (f : Fin (r+1) → ℕ → ℝ) (n : ℕ) :
    S f n = ∑ z ∈ antidiagonal n, f 0 z.1 * S (fun i => f i.succ) z.2 := by
  unfold S
  simp_rw [mul_sum]
  rw [sum_sigma']
  refine sum_bij (fun k _ => ⟨(k 0, ∑ i : Fin r, k i.succ), Fin.tail k⟩) ?_ ?_ ?_ ?_
  · intro k hk
    simp [mem_finAntidiagonal, Fin.sum_univ_succ] at hk
    exact mem_sigma.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr hk, mem_finAntidiagonal.mpr rfl⟩
  · intro k _ l _ h
    have ha := congrArg (fun z : (Σ _ : ℕ × ℕ, Fin r → ℕ) => z.1.1) h
    have hb := congrArg (fun z : (Σ _ : ℕ × ℕ, Fin r → ℕ) => z.2) h
    exact Fin.cons_self_tail k |>.symm.trans ((congrArg₂ Fin.cons ha hb).trans (Fin.cons_self_tail l))
  · rintro ⟨⟨a,b⟩,k⟩ hk
    obtain ⟨ha,hb⟩ := mem_sigma.mp hk
    simp only [HasAntidiagonal.mem_antidiagonal] at ha
    rw [mem_finAntidiagonal] at hb
    exact ⟨Fin.cons a k, by simp [Fin.sum_univ_succ,hb,ha], by simp [hb]⟩
  · intro k _
    exact Fin.prod_univ_succ _

private theorem two {r : ℕ} (f : Fin (r+2) → ℕ → ℝ) (n : ℕ) :
    S f n = ∑ z ∈ antidiagonal n,
      (∑ t ∈ antidiagonal z.1, f 0 t.1 * f 1 t.2) *
        S (fun i => f i.succ.succ) z.2 := by
  rw [split]
  simp_rw [split (fun i => f i.succ), mul_sum, sum_mul]
  simp_rw [← mul_assoc]
  rw [sum_sigma',sum_sigma']
  refine sum_bij (fun z _ => ⟨(z.1.1+z.2.1,z.2.2),(z.1.1,z.2.1)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a,b⟩,c,d⟩ hz
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at hz ⊢
    exact ⟨by omega,trivial⟩
  · rintro ⟨⟨a,b⟩,c,d⟩ h1 ⟨⟨e,g⟩,h,i⟩ h2 he
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h1 h2
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at he
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq]
    omega
  · rintro ⟨⟨a,b⟩,c,d⟩ hz
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at hz
    exact ⟨⟨(c,d+b),(d,b)⟩, mem_sigma.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr (show c+(d+b)=n by omega),HasAntidiagonal.mem_antidiagonal.mpr rfl⟩, by simp [hz.2]⟩
  · intro z hz
    rfl

private theorem perm {r : ℕ} (f : Fin r → ℕ → ℝ) (e : Equiv.Perm (Fin r)) (n : ℕ) :
    S (fun i => f (e i)) n = S f n := by
  unfold S
  refine sum_bij' (fun k _ => k ∘ e.symm) (fun k _ => k ∘ e) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_finAntidiagonal] at hk ⊢
    exact (Equiv.sum_comp e.symm k).trans hk
  · intro k hk
    rw [mem_finAntidiagonal] at hk ⊢
    exact (Equiv.sum_comp e k).trans hk
  · intro k _
    ext i
    simp
  · intro k _
    ext i
    simp
  · intro k _
    simpa using (Equiv.prod_comp e (fun i => f i (k (e.symm i))))

private theorem scale {r : ℕ} (f : Fin r → ℕ → ℝ) (c : ℝ) (n : ℕ) :
    S (fun i k => c^k * f i k) n = c^n * S f n := by
  unfold S
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mem_finAntidiagonal.mp hk]

private theorem posS {r : ℕ} {f : Fin r → ℕ → ℝ} (hf : ∀ i k, 0 ≤ f i k) (n : ℕ) :
    0 ≤ S f n := sum_nonneg fun k _ => prod_nonneg fun i _ => hf i (k i)

private theorem Szero {r : ℕ} (f : Fin r → ℕ → ℝ) :
    S f 0 = ∏ i, f i 0 := by
  have he : finAntidiagonal r 0 = {0} := by
    ext k
    simp [funext_iff]
  simp [S,he]

private theorem emptyS (f : Fin 0 → ℕ → ℝ) (n : ℕ) :
    S f n = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · simp [h,Szero]
  · have he : finAntidiagonal 0 n = ∅ := by ext k; simp [Ne.symm h]
    simp [S,he,h]

private theorem monoS {r : ℕ} {f g : Fin r → ℕ → ℝ}
    (hf : ∀ i k, 0 ≤ f i k) (h : ∀ i k, f i k ≤ g i k) (n : ℕ) :
    S f n ≤ S g n :=
  sum_le_sum fun k _ => prod_le_prod (fun i _ => hf i (k i)) (fun i _ => h i (k i))

private theorem Upos {r : ℕ} {x : Fin r → ℝ} (hx : ∀ i, 0 ≤ x i)
    (i : Fin r) (hi : 0 < x i) (n : ℕ) : 0 < U x n := by
  let k : Fin r → ℕ := fun j => if j = i then n else 0
  have hk : k ∈ finAntidiagonal r n := by simp [k]
  apply sum_pos' (fun a _ => prod_nonneg fun j _ => pow_nonneg (hx j) _) ⟨k,hk,?_⟩
  simp [k,hi]

private theorem pairOrder (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y)
    (m i j : ℕ) (hij : i ≤ j) (h : i+j ≤ m) :
    let f := fun a => x^a * y^(m-a) + x^(m-a) * y^a
    let g := fun a => M a * M (m-a)
    0 ≤ (f i - f j) * (g j - g i) ∧
      (i = 0 → j = 1 → 2 ≤ m → 0 < (f i - f j) * (g j - g i)) := by
  dsimp only
  have hy := hx.trans hxy.le
  have hf : x^i * y^(m-i) + x^(m-i) * y^i - (x^j * y^(m-j) + x^(m-j) * y^j) =
      (x*y)^i * (y^(j-i) - x^(j-i)) * (y^(m-i-j) - x^(m-i-j)) := by
    have h1 : ∀ a : ℝ, a^(m-i) = a^(i+(j-i)+(m-i-j)) := fun a => congrArg (a^·) (by omega)
    have h2 : ∀ a : ℝ, a^(m-j) = a^(i+(m-i-j)) := fun a => congrArg (a^·) (by omega)
    have h3 : ∀ a : ℝ, a^j = a^(i+(j-i)) := fun a => congrArg (a^·) (by omega)
    rw [h1 x, h1 y, h2 x, h2 y, h3 x, h3 y]
    simp only [pow_add,mul_pow]
    ring
  have hg : M i * M (m-i) ≤ M j * M (m-j) := by
    suffices (j+1).factorial * (m-j+1).factorial ≤ (i+1).factorial * (m-i+1).factorial by
      simp only [M, one_div, ← mul_inv, ← Nat.cast_mul]
      exact inv_anti₀ (by positivity) (by exact_mod_cast this)
    clear hf
    have half : ∀ a, i ≤ a → a+a ≤ m →
        (a+1).factorial * (m-a+1).factorial ≤ (i+1).factorial * (m-i+1).factorial := by
      intro a ha hh
      induction a, ha using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        have hm : m-j+1 = (m-(j+1)+1)+1 := by omega
        apply le_trans _ (ih (by omega))
        rw [hm, Nat.factorial_succ (j+1), Nat.factorial_succ (m-(j+1)+1)]
        nlinarith [Nat.mul_le_mul_right ((j+1).factorial * (m-(j+1)+1).factorial)
          (show j+1+1 ≤ m-(j+1)+1+1 by omega)]
    by_cases hj : j+j ≤ m
    · exact half j hij hj
    · simpa [Nat.sub_sub_self (show j ≤ m by omega), mul_comm] using half (m-j) (by omega) (by omega)
  rw [hf]
  refine ⟨mul_nonneg (by exact mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hx hy) _)
    (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy.le _))) (sub_nonneg.mpr
      (pow_le_pow_left₀ hx hxy.le _))) (sub_nonneg.mpr hg), ?_⟩
  rintro rfl rfl hm
  apply mul_pos
  · simp only [pow_zero, one_mul, Nat.sub_zero, pow_one]
    exact mul_pos (sub_pos.mpr hxy) (sub_pos.mpr (pow_lt_pow_left₀ hxy hx (by omega)))
  · apply sub_pos.mpr
    simp only [M, one_div, ← mul_inv, ← Nat.cast_mul, Nat.sub_zero]
    apply inv_strictAnti₀ (by positivity)
    rw [show m+1 = (m-1+1)+1 by omega, Nat.factorial_succ (m-1+1)]
    exact_mod_cast (show (1+1).factorial * (m-1+1).factorial <
      (0+1).factorial * ((m-1+1+1)*(m-1+1).factorial) by
        change 2 * _ < 1 * _
        rw [one_mul]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _))

private theorem cheby (m : ℕ) (hm : 2 ≤ m) (f g : ℕ → ℝ)
    (h : ∀ i ≤ m, ∀ j ≤ m, 0 ≤ (f i - f j) * (g j - g i))
    (hs : 0 < (f 0 - f 1) * (g 1 - g 0)) :
    (m+1 : ℝ) * (∑ i ∈ range (m+1), f i * g i) <
      (∑ i ∈ range (m+1), f i) * (∑ i ∈ range (m+1), g i) := by
  have hsum : 0 < ∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
      (f i - f j) * (g j - g i) := by
    refine sum_pos' (fun i hi => sum_nonneg fun j hj => h i (by simpa using hi) j
      (by simpa using hj)) ⟨0,by simp,?_⟩
    exact sum_pos' (fun j hj => h 0 (by omega) j (by simpa using hj))
      ⟨1,mem_range.mpr (by omega),hs⟩
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const,
    card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  have he : (∑ x ∈ range (m+1), f x * ((m+1 : ℝ)*g x)) =
      (m+1 : ℝ) * ∑ x ∈ range (m+1), f x * g x := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [he] at hsum
  linarith

private theorem pairBound (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (m : ℕ) :
    let F := fun a => x^a * y^(m-a)
    let g := fun a => M a * M (m-a)
    let diff := (∑ i ∈ range (m+1), F i) * (∑ i ∈ range (m+1), g i) -
      (m+1 : ℝ) * (∑ i ∈ range (m+1), F i * g i)
    0 ≤ diff ∧ (2 ≤ m → 0 < diff) := by
  dsimp only
  let f := fun a => x^a * y^(m-a) + x^(m-a) * y^a
  let g := fun a => M a * M (m-a)
  let F := fun a => x^a * y^(m-a)
  have sym : ∀ i ≤ m, f (m-i) = f i ∧ g (m-i) = g i := by
    intro i hi
    simp [f,g, Nat.sub_sub_self hi, add_comm, mul_comm]
  have order : ∀ i ≤ m, ∀ j ≤ m, 0 ≤ (f i - f j) * (g j - g i) := by
    intro i hi j hj
    have aux : ∀ a b : ℕ, a + b ≤ m → 0 ≤ (f a - f b) * (g b - g a) := by
      intro a b hab
      rcases le_total a b with h|h
      · exact (pairOrder x y hx hxy m a b h hab).1
      · rw [← neg_sub (f b), ← neg_sub (g a), neg_mul_neg]
        exact (pairOrder x y hx hxy m b a h (by omega)).1
    by_cases h : i+j ≤ m
    · exact aux i j h
    · rw [← (sym i hi).1, ← (sym j hj).1, ← (sym i hi).2, ← (sym j hj).2]
      exact aux _ _ (by omega)
  have h1 : (∑ i ∈ range (m+1), f i) = 2 * ∑ i ∈ range (m+1), F i := by
    unfold f F
    rw [sum_add_distrib, two_mul]
    conv_rhs => rhs; rw [← sum_range_reflect]
    apply congrArg (_ + ·)
    exact sum_congr rfl fun i hi => by rw [Nat.add_sub_cancel, Nat.sub_sub_self (by simpa using hi)]
  have h2 : (∑ i ∈ range (m+1), f i * g i) = 2 * ∑ i ∈ range (m+1), F i * g i := by
    unfold f F
    simp_rw [add_mul, sum_add_distrib, two_mul]
    conv_rhs => rhs; rw [← sum_range_reflect]
    apply congrArg (_ + ·)
    exact sum_congr rfl fun i hi => by
      have h : i ≤ m := by simpa using hi
      rw [Nat.add_sub_cancel, Nat.sub_sub_self h, (sym i h).2]
  by_cases h : 2 ≤ m
  · have hh := cheby m h f g order ((pairOrder x y hx hxy m 0 1 (by omega) (by omega)).2 rfl rfl h)
    rw [h1,h2] at hh
    unfold F g at hh
    constructor <;> intros <;> linarith
  · interval_cases m <;> simp [M, sum_range_succ] <;> ring_nf <;> exact le_rfl

private theorem moment (x y : ℝ) (_hxy : x < y) (m : ℕ) :
    (∫ z in x..y, z^m) = (y-x) / (m+1 : ℝ) *
      ∑ i ∈ range (m+1), x^i * y^(m-i) := by
  rw [integral_pow]
  have h := geom_sum₂_mul x y (m+1)
  simp only [Nat.add_sub_cancel] at h
  field_simp
  linarith

private theorem mean {r : ℕ} (x : Fin (r+2) → ℝ) (h0 : 0 ≤ x 0) (h : x 0 < x 1)
    (hx : ∀ i, 0 ≤ x i) (n : ℕ) (hn : 2 ≤ n) :
    let v : ℝ → Fin (r+2) → ℝ := fun z : ℝ => Fin.cons z (Fin.cons z (fun i : Fin r => x i.succ.succ))
    (∫ z in x 0..x 1, U (v z) n) = (x 1 - x 0) * U x n ∧
    (x 1 - x 0) * W x n < ∫ z in x 0..x 1, W (v z) n := by
  intro v
  let t := fun i : Fin r => x i.succ.succ
  let F := fun m => ∑ i ∈ range (m+1), x 0^i * x 1^(m-i)
  let G := fun m => ∑ i ∈ range (m+1), M i * M (m-i)
  let J := fun m => ∑ i ∈ range (m+1), x 0^i * x 1^(m-i) * (M i * M (m-i))
  have ui : ∀ z, U (v z) n = ∑ a ∈ antidiagonal n,
      z^a.1 * (a.1+1 : ℝ) * U t a.2 := by
    intro z
    rw [U, two]
    apply sum_congr rfl
    intro a _
    congr 1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [v, Fin.cons_zero, Fin.cons_one, ← pow_add]
    rw [sum_congr rfl (g := fun _ => z^a.1) (fun i hi => by
      rw [Nat.add_sub_of_le (by simpa using hi)])]
    simp [mul_comm]
  have wi : ∀ z, W (v z) n = ∑ a ∈ antidiagonal n, z^a.1 * G a.1 * W t a.2 := by
    intro z
    rw [W,two]
    apply sum_congr rfl
    intro a _
    congr 1
    unfold G
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    apply sum_congr rfl
    intro i hi
    simp only [v, Fin.cons_zero, Fin.cons_one, M, div_eq_mul_inv, one_mul]
    rw [show z^a.1 = z^i*z^(a.1-i) by rw [← pow_add, Nat.add_sub_of_le (by simpa using hi)]]
    ring
  have u : U x n = ∑ a ∈ antidiagonal n, F a.1 * U t a.2 := by
    rw [U,two]
    simp only [F,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rfl
  have w : W x n = ∑ a ∈ antidiagonal n, J a.1 * W t a.2 := by
    rw [W,two]
    apply sum_congr rfl
    intro a _
    congr 1
    unfold J
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact sum_congr rfl fun i _ => by simp only [M]; ring
  constructor
  · simp_rw [ui]
    rw [intervalIntegral.integral_finsetSum, u, mul_sum]
    · apply sum_congr rfl
      intro a _
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, moment _ _ h]
      unfold F
      field_simp
    · intro a _
      exact (by fun_prop : Continuous (fun z : ℝ => z^a.1 * (a.1+1 : ℝ) * U t a.2)).intervalIntegrable _ _
  · simp_rw [wi]
    rw [intervalIntegral.integral_finsetSum, w, mul_sum]
    · apply sum_lt_sum
      · intro a _
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, moment _ _ h]
        have hw : 0 ≤ W t a.2 := posS (fun i k => div_nonneg (pow_nonneg (hx _) _) (by positivity)) _
        rw [← mul_assoc (x 1 - x 0)]
        apply mul_le_mul_of_nonneg_right _ hw
        have hb : (a.1+1 : ℝ) * J a.1 ≤ F a.1 * G a.1 := sub_nonneg.mp (pairBound _ _ h0 h a.1).1
        field_simp
        unfold F at hb
        nlinarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h.le)]
      · refine ⟨(n,0), by simp, ?_⟩
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, moment _ _ h]
        have hw : W t 0 = 1 := by simp [W,Szero]
        simp only [hw, mul_one]
        have hb : (n+1 : ℝ) * J n < F n * G n := sub_pos.mp ((pairBound _ _ h0 h n).2 hn)
        field_simp
        unfold F at hb
        nlinarith [mul_lt_mul_of_pos_left hb (sub_pos.mpr h)]
    · intro a _
      exact (by fun_prop : Continuous (fun z : ℝ => z^a.1 * G a.1 * W t a.2)).intervalIntegrable _ _

private theorem atPair {r : ℕ} (x : Fin (r+2) → ℝ) (hx : ∀ i, 0 ≤ x i)
    (n : ℕ) (hn : 2 ≤ n) (c : ℝ) (upper : ∀ y : Fin (r+2) → ℝ, (∀ i, 0 ≤ y i) →
      W y n ≤ c * U y n) (eq : W x n = c * U x n) : ¬ x 0 < x 1 := by
  intro h
  let v : ℝ → Fin (r+2) → ℝ := fun z : ℝ => Fin.cons z (Fin.cons z (fun i : Fin r => x i.succ.succ))
  obtain ⟨hu,hw⟩ := mean x (hx 0) h hx n hn
  have h1 : Continuous fun z => W (v z) n := by
    unfold W S
    apply continuous_finsetSum
    intro k _
    apply continuous_finsetProd
    intro i _
    have hv : Continuous fun z => v z i := by
      cases i using Fin.cases with
      | zero => simp [v]; exact continuous_id
      | succ i =>
        cases i using Fin.cases with
        | zero => simp [v]; exact continuous_id
        | succ i => simp [v]; exact continuous_const
    exact (hv.pow _).div_const _
  have h2 : Continuous fun z => c * U (v z) n := by
    unfold U S
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro k _
    apply continuous_finsetProd
    intro i _
    apply Continuous.pow
    cases i using Fin.cases with
    | zero => simp [v]; exact continuous_id
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [v]; exact continuous_id
      | succ i => simp [v]; exact continuous_const
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h.le (h1.intervalIntegrable _ _)
    (h2.intervalIntegrable _ _) (fun z hz => upper (v z) (by
      intro i
      cases i using Fin.cases with
      | zero => exact (hx 0).trans hz.1
      | succ i =>
        cases i using Fin.cases with
        | zero => exact (hx 0).trans hz.1
        | succ i => exact hx _))
  rw [intervalIntegral.integral_const_mul, hu] at hi
  rw [eq, mul_left_comm] at hw
  exact (not_lt_of_ge hi) hw

private theorem uniform {r : ℕ} (hr : 0 < r) (n : ℕ) (hn : 2 ≤ n)
    (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) :
    W x n * U (fun _ : Fin r => 1) n ≤ W (fun _ : Fin r => 1) n * U x n := by
  let K := {z : Fin r → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1}
  have hk : IsCompact K := by
    have hc : IsClosed K := by
      change IsClosed {z : Fin r → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1}
      have h1 : IsClosed {z : Fin r → ℝ | ∀ i, 0 ≤ z i} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      exact h1.inter (isClosed_eq (continuous_finsetSum univ fun i _ => continuous_apply i) continuous_const)
    apply (isCompact_Icc (a := (0 : Fin r → ℝ)) (b := 1)).of_isClosed_subset hc
    intro z hz
    exact ⟨hz.1, fun i => (single_le_sum (f := z) (fun j _ => hz.1 j) (mem_univ i)).trans_eq hz.2⟩
  have existsPos : ∀ z ∈ K, ∃ i, 0 < z i := by
    intro z hz
    by_contra! h
    have hi := sum_nonpos (s := univ) (fun i _ => h i)
    rw [hz.2] at hi
    norm_num at hi
  have hp : ∀ z ∈ K, 0 < U z n := by
    intro z hz
    obtain ⟨i,hi⟩ := existsPos z hz
    exact Upos hz.1 i hi n
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hne : K.Nonempty := ⟨fun _ => 1 / (r : ℝ), fun _ => by positivity, by
    simp [hr'.ne']⟩
  have hU : Continuous fun z : Fin r → ℝ => U z n := by unfold U S; fun_prop
  have hW : Continuous fun z : Fin r → ℝ => W z n := by unfold W S; fun_prop
  obtain ⟨z,hz,hmax⟩ := hk.exists_isMaxOn hne (hW.continuousOn.div hU.continuousOn
    (fun t ht => (hp t ht).ne'))
  let c := W z n / U z n
  have eq : W z n = c * U z n := (div_mul_cancel₀ _ (hp z hz).ne').symm
  have upper : ∀ y : Fin r → ℝ, (∀ i, 0 ≤ y i) → W y n ≤ c * U y n := by
    intro y hy
    let b := ∑ i, y i
    have b0 : 0 ≤ b := sum_nonneg fun i _ => hy i
    rcases b0.eq_or_lt with hb|hb
    · have hy0 : ∀ i, y i = 0 := fun i => (sum_eq_zero_iff_of_nonneg (fun i _ => hy i)).mp hb.symm i (mem_univ i)
      have hz0 : ∀ k ∈ finAntidiagonal r n, ∃ i, k i ≠ 0 := by
        intro k hk
        by_contra! h
        simp [h] at hk
        omega
      have hz1 : U y n = 0 := by
        apply sum_eq_zero
        intro k hk
        obtain ⟨i,hi⟩ := hz0 k hk
        exact prod_eq_zero (mem_univ i) (by simp [hy0,hi])
      rw [hz1,mul_zero]
      apply sum_eq_zero (fun k hk => ?_) |>.le
      obtain ⟨i,hi⟩ := hz0 k hk
      exact prod_eq_zero (mem_univ i) (by simp [hy0,hi])
    let t := fun i => b⁻¹ * y i
    have ht : t ∈ K := ⟨fun i => mul_nonneg (inv_nonneg.mpr hb.le) (hy i),
      by simp [t, ← mul_sum, ← show b = ∑ i, y i from rfl, hb.ne']⟩
    have hl : W t n ≤ c * U t n := (div_le_iff₀ (hp t ht)).mp (hmax ht)
    have hw : W t n = (b⁻¹)^n * W y n := by
      simp only [W,t,mul_pow,mul_div_assoc, scale]
    have hu : U t n = (b⁻¹)^n * U y n := by simp only [U,t,mul_pow,scale]
    rw [hw,hu,mul_left_comm c] at hl
    exact le_of_mul_le_mul_left hl (by positivity)
  have all : ∀ i j, z i = z j := by
    intro i j
    suffices ∀ a b, ¬ z a < z b from le_antisymm (le_of_not_gt (this j i)) (le_of_not_gt (this i j))
    intro a b hab
    cases r with
    | zero => exact Fin.elim0 a
    | succ r =>
      cases r with
      | zero => exact (lt_irrefl _ (by rw [show a = b by ext; omega] at hab; exact hab))
      | succ m =>
        let e := Equiv.swap 0 a
        let d := Equiv.swap 1 (e.symm b)
        have hd : e.symm b ≠ 0 := by
          intro h
          have he := congrArg e h
          simp [e] at he
          exact hab.ne (congrArg z he.symm)
        have he0 : e (d 0) = a := by
          rw [show d 0 = 0 from Equiv.swap_apply_of_ne_of_ne (by simp) hd.symm]
          simp [e]
        have he1 : e (d 1) = b := by rw [show d 1 = e.symm b by simp [d], e.apply_symm_apply]
        have hq : W (fun i => z (e (d i))) n = c * U (fun i => z (e (d i))) n := by
          have hw := perm (fun i k => z i ^ k / (k+1).factorial) (d.trans e) n
          have hu := perm (fun i k => z i ^ k) (d.trans e) n
          simp only [Equiv.trans_apply] at hw hu
          rw [W,U,hw,hu]
          exact eq
        apply atPair _ (fun i => hz.1 (e (d i))) n hn c upper hq
        simpa [he0,he1] using hab
  let a := z ⟨0,hr⟩
  have ha : 0 < a := by
    obtain ⟨i,hi⟩ := existsPos z hz
    exact hi.trans_eq (all i ⟨0,hr⟩)
  have he : z = fun _ => a * 1 := funext fun i => by rw [mul_one]; exact all i _
  have hu : U z n = a^n * U (fun _ : Fin r => 1) n := by rw [he]; simp only [U,mul_pow,scale]
  have hw : W z n = a^n * W (fun _ : Fin r => 1) n := by
    rw [he]; simp only [W,mul_pow,mul_div_assoc,scale]
  rw [hu,hw,mul_left_comm c] at eq
  have hc := mul_left_cancel₀ (pow_ne_zero n ha.ne') eq
  rw [hc,mul_assoc, mul_comm (U (fun _ : Fin r => 1) n), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (upper x hx) (posS (fun _ _ => by positivity) _)

private def count (r n : ℕ) := U (fun _ : Fin r => 1) n
private def weight (r n : ℕ) := W (fun _ : Fin r => 1) n

private theorem countEq (r n : ℕ) :
    count (r+1) n = ((n+r).choose n : ℝ) := by
  induction n generalizing r with
  | zero => simp [count,U,Szero]
  | succ n ih =>
    induction r with
    | zero =>
      rw [count,U,split, Finset.Nat.sum_antidiagonal_succ']
      simp [emptyS]
    | succ r ih' =>
      have he : count (r+1+1) (n+1) = count (r+1) (n+1) + count (r+1+1) n := by
        unfold count U
        rw [split (n := n+1), Finset.Nat.sum_antidiagonal_succ, split (n := n)]
        simp
      rw [he, ih', ih, show n+1+(r+1) = (n+1+r)+1 by omega, show n+(r+1)=n+1+r by omega,
        Nat.choose_succ_succ', Nat.cast_add, add_comm]

private theorem weightRec (r n : ℕ) :
    (n+1 + (r+1 : ℝ)) * weight (r+1) (n+1) =
      (r+1 : ℝ) * (weight r (n+1) + weight (r+1) n) := by
  let g := fun i : Fin (r+1) => fun k : ℕ => if i = 0 then (k+1 : ℝ) * M k else M k
  have he : S g (n+1) = weight r (n+1) + weight (r+1) n := by
    simp only [weight,W,one_pow,← M.eq_def]
    rw [split g, Finset.Nat.sum_antidiagonal_succ, split (n := n)]
    congr 1
    · simp [g,M]
    · refine sum_congr rfl fun t _ => ?_
      simp only [g, if_true, Fin.succ_ne_zero, if_false, M, Nat.factorial_succ (t.1+1),
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
  have hi : ∀ i : Fin (r+1), S (fun j k => if j = i then (k+1 : ℝ)*M k else M k) (n+1) =
      S g (n+1) := by
    intro i
    let e := Equiv.swap 0 i
    rw [← perm g e]
    have h : ∀ j, e j = 0 ↔ j = i := fun j => by simp [e, ← Equiv.eq_symm_apply]
    simp [g,h]
  rw [← he]
  have hs : (r+1 : ℝ) * S g (n+1) = ∑ i : Fin (r+1),
      S (fun j k => if j = i then (k+1 : ℝ)*M k else M k) (n+1) := by simp [hi]
  rw [hs,weight,W]
  simp only [one_pow,← M.eq_def,S,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_finAntidiagonal.mp hk
  have h : ∀ i : Fin (r+1), (∏ j, if j = i then (k j+1 : ℝ)*M (k j) else M (k j)) =
      (k i+1 : ℝ) * ∏ j, M (k j) := by
    intro i
    rw [← prod_mul_prod_compl (s := ({i} : Finset _)), ← prod_mul_prod_compl (s := ({i} : Finset _))]
    simp only [prod_singleton, if_true, mul_assoc]
    congr 2
    exact prod_congr rfl fun j hj => if_neg (by simpa using hj)
  simp_rw [h]
  rw [← sum_mul, sum_add_distrib, ← Nat.cast_sum, hk']
  simp

private theorem weightEq (r n : ℕ) :
    weight r n * (n+r).factorial = (r.factorial : ℝ) * Nat.stirlingSecond (n+r) r := by
  induction n generalizing r with
  | zero => simp [weight,W,Szero,Nat.stirlingSecond_self]
  | succ n ih =>
    induction r with
    | zero =>
      simp [weight,W,emptyS,Nat.stirlingSecond_succ_zero]
    | succ r ih' =>
      have h := weightRec r n
      have h1 := ih (r+1)
      have h2 := ih'
      rw [Nat.succ_add, Nat.stirlingSecond_succ_succ, Nat.factorial_succ,
        Nat.factorial_succ r]
      rw [Nat.succ_add] at h2
      rw [Nat.factorial_succ r] at h1
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_succ] at h1 h2 ⊢
      linear_combination (↑(n+(r+1)).factorial : ℝ) * h + (r+1 : ℝ) * h1 + (r+1 : ℝ) * h2

private theorem weightPos {r : ℕ} (hr : 0 < r) (n : ℕ) : 0 < weight r n := by
  let i : Fin r := ⟨0,hr⟩
  let k : Fin r → ℕ := fun j => if j = i then n else 0
  apply sum_pos' (fun a _ => prod_nonneg fun j _ => by positivity)
    ⟨k,by simp [k],?_⟩
  exact prod_pos fun _ _ => by positivity

private theorem constant (r n : ℕ) : A n (r+1) = count (r+1) n / weight (r+1) n := by
  rw [A,countEq,show n+(r+1)-1=n+r by omega, ← weightEq]
  field_simp

private theorem simple {r : ℕ} (hr : 0 < r) (n : ℕ) (hn : 2 ≤ n)
    (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) : A n r * W x n ≤ U x n := by
  cases r with
  | zero => omega
  | succ r =>
    rw [constant,div_mul_eq_mul_div,div_le_iff₀ (weightPos hr n), mul_comm, mul_comm (U x n)]
    exact uniform hr n hn x hx

private theorem decreasing (r n : ℕ) (hn : 2 ≤ n) : A n (r+1+1) ≤ A n (r+1) := by
  let x : Fin (r+1+1) → ℝ := Fin.cons 0 (fun _ => 1)
  have h := simple (by omega) n hn x (by
    intro i
    cases i using Fin.cases <;> simp [x])
  have hu : U x n = count (r+1) n := by
    rw [U,split,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ']
    simp [x,count,U]
  have hw : W x n = weight (r+1) n := by
    rw [W,split,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ']
    simp [x,weight,W]
  rw [hu,hw] at h
  rw [constant r,le_div_iff₀ (weightPos (by omega) _)]
  exact h

private theorem descent (x k : ℕ) :
    (x.descFactorial (k+1) : ℝ) + (k : ℝ)*(k+1)/2 * x.descFactorial k ≤ (x : ℝ)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hl : (x.descFactorial (k+1) : ℝ) ≤ (x : ℝ) * x.descFactorial k := by
      rw [Nat.descFactorial_succ,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (by positivity)
    by_cases h : k+1 ≤ x
    · rw [Nat.descFactorial_succ x (k+1), Nat.cast_mul, Nat.cast_sub h, pow_succ]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ (x:ℝ) by positivity),
        mul_le_mul_of_nonneg_left hl (show 0 ≤ (k:ℝ)*(k+1) by positivity)]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : x < k+1), Nat.descFactorial_eq_zero_iff_lt.mpr
        (by omega : x < k+1+1)]
      simp

private theorem gap (x k : ℕ) :
    B x (k+1) + (k : ℝ)/3 * B x k ≤ (x : ℝ)^(k+1) / (k+1+1).factorial := by
  have h := descent x k
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose] at h
  have h' : (k : ℝ)/3 * (k+2) ≤ (k : ℝ)*(k+1)/2 := by
    cases k with
    | zero => norm_num
    | succ k => push_cast; nlinarith [show 0 ≤ (k:ℝ) by positivity]
  unfold B
  rw [le_div_iff₀ (by positivity),Nat.factorial_succ (k+1),Nat.factorial_succ k]
  rw [Nat.factorial_succ k] at h
  push_cast at h ⊢
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ (k.factorial:ℝ) * x.choose k by positivity)]

private theorem Bpos (x k : ℕ) : 0 ≤ B x k := by unfold B; positivity

private theorem decB (x k : ℕ) : B x (k+1) ≤ (x : ℝ)/2 * B x k := by
  have h : ((x.choose (k+1) : ℝ) * (k+1 : ℝ)) ≤ (x.choose k : ℝ) * x := by
    exact_mod_cast (Nat.choose_succ_right_eq x k).trans_le
      (Nat.mul_le_mul_left _ (Nat.sub_le x k))
  unfold B
  push_cast
  field_simp
  nlinarith [show 0 ≤ (k : ℝ) * (x.choose k : ℝ) * x by positivity]

private theorem Dpos {r : ℕ} (p : Fin r → ℕ) (n : ℕ) : 0 ≤ D p n :=
  posS (f := fun i => B (p i - 1)) (fun _ _ => Bpos _ _) n

private theorem Wge {r : ℕ} (p : Fin r → ℕ) (n : ℕ) :
    D p n ≤ W (fun i => (p i-1 : ℕ)) n := by
  apply monoS (f := fun i => B (p i-1)) (fun _ _ => Bpos _ _)
  intro i k
  cases k with
  | zero => simp [B]
  | succ k => exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ (k:ℝ)/3) (Bpos (p i-1) k))) (gap (p i - 1) k)

private theorem splitD {r : ℕ} (p : Fin (r+1) → ℕ) (n : ℕ) :
    D p (n+1) = D (Fin.tail p) (n+1) +
      ∑ z ∈ antidiagonal n, B (p 0 - 1) (z.1+1) * D (Fin.tail p) z.2 := by
  change S (fun i => B (p i-1)) _ = _
  rw [split,Finset.Nat.sum_antidiagonal_succ]
  simp only [B, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_add, div_one, one_mul]
  rfl

private theorem extra {r : ℕ} (p : Fin (r+1) → ℕ) (n : ℕ) :
    D p (n+1) - D (Fin.tail p) (n+1) ≤ ((p 0 - 1 : ℕ) : ℝ)/2 * D p n := by
  rw [splitD,add_sub_cancel_left]
  change _ ≤ _ * S (fun i => B (p i-1)) _
  rw [split,mul_sum]
  apply sum_le_sum
  intro z _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (decB _ _) (Dpos _ _)

private theorem loss {r : ℕ} (p : Fin r → ℕ) (n : ℕ) :
    D p (n+1) + (n : ℝ)/3 * D p n ≤ W (fun i => (p i-1 : ℕ)) (n+1) := by
  induction r generalizing n with
  | zero =>
    change S (fun i => B (p i-1)) (n+1) + _ * S (fun i => B (p i-1)) n ≤ _
    rw [W, emptyS, emptyS, emptyS]
    cases n <;> simp
  | succ r ih =>
    let x := p 0 - 1
    let q := Fin.tail p
    let v := fun i => ((q i - 1 : ℕ) : ℝ)
    let a := fun k : ℕ => (x : ℝ)^k / (k+1).factorial
    have h : D p n = ∑ z ∈ antidiagonal n, B x z.1 * D q z.2 :=
      split (fun i => B (p i-1)) n
    have hw : W (fun i => (p i-1 : ℕ)) (n+1) =
        ∑ z ∈ antidiagonal (n+1), a z.1 * W v z.2 :=
      split (fun i k => ((p i-1 : ℕ) : ℝ)^k / (k+1).factorial) (n+1)
    have ha : ∀ k, B x k ≤ a k := by
      rintro (_|k)
      · simp [a,B]
      · exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (Bpos _ _))) (gap x k)
    have hb : ∀ k, 0 ≤ a k := fun k => le_trans (Bpos _ _) (ha k)
    have h1 : ∑ z ∈ antidiagonal (n+1), B x z.1 * D q z.2 +
        ∑ z ∈ antidiagonal n, (z.1 : ℝ)/3 * (B x z.1 * D q z.2) ≤
        ∑ z ∈ antidiagonal (n+1), a z.1 * D q z.2 := by
      rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, add_assoc, ← sum_add_distrib]
      apply add_le_add (mul_le_mul_of_nonneg_right (ha _) (Dpos _ _))
      apply sum_le_sum
      intro z _
      rw [← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (gap x _) (Dpos _ _)
    have h2 : ∑ z ∈ antidiagonal (n+1), a z.1 * D q z.2 +
        ∑ z ∈ antidiagonal n, (z.2 : ℝ)/3 * (B x z.1 * D q z.2) ≤
        ∑ z ∈ antidiagonal (n+1), a z.1 * W v z.2 := by
      rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ', add_assoc, ← sum_add_distrib]
      apply add_le_add (mul_le_mul_of_nonneg_left (Wge q _) (hb _))
      apply sum_le_sum
      intro z _
      have hd := mul_le_mul_of_nonneg_left (ih q z.2) (hb z.1)
      have he := mul_le_mul_of_nonneg_left (ha z.1) (mul_nonneg (by positivity : 0 ≤ (z.2 : ℝ)/3) (Dpos q z.2))
      change a z.1 * (D q (z.2+1) + (z.2 : ℝ)/3 * D q z.2) ≤ a z.1 * W v (z.2+1) at hd
      linarith
    have h3 : (n : ℝ)/3 * D p n =
        ∑ z ∈ antidiagonal n, (z.1 : ℝ)/3 * (B x z.1 * D q z.2) +
        ∑ z ∈ antidiagonal n, (z.2 : ℝ)/3 * (B x z.1 * D q z.2) := by
      rw [h,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro z hz
      rw [← HasAntidiagonal.mem_antidiagonal.mp hz, Nat.cast_add]
      ring
    rw [hw,h3, ← add_assoc]
    rw [show D p (n+1) = S (fun i => B (p i-1)) (n+1) from rfl]
    rw [split]
    exact le_trans (add_le_add_left h1 _) h2

private def P {r : ℕ} (p : Fin r → ℕ) := ∏ i, (p i : ℝ)
private def L {r : ℕ} (p : Fin r → ℕ) (n : ℕ) :=
  P p * (∑ j ∈ range (n+1), (-1 : ℝ)^j * H p (n-j)) - (-1 : ℝ)^n

private theorem recL {r : ℕ} (p : Fin r → ℕ) (n : ℕ) :
    L p (n+1) = P p * H p (n+1) - L p n := by
  rw [L,L,sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, pow_succ, Nat.add_sub_add_right, mul_neg, mul_one,
    neg_mul, sum_neg_distrib]
  ring

private theorem recH {r : ℕ} (p : Fin (r+1) → ℕ) (n : ℕ) :
    H p (n+1) = H (Fin.tail p) (n+1) + ((p 0 - 1 : ℕ) : ℝ) * H p n := by
  unfold H
  change S (fun i k => ((p i-1 : ℕ) : ℝ)^k) _ = _ + _ * S (fun i k => ((p i-1 : ℕ) : ℝ)^k) _
  rw [split (n := n+1), Finset.Nat.sum_antidiagonal_succ, split (n := n), mul_sum]
  simp only [pow_zero,one_mul,pow_succ',mul_assoc]
  rfl

private theorem tel {r : ℕ} (p : Fin (r+1) → ℕ) (hp : 0 < p 0) (n : ℕ) :
    L p n = P (Fin.tail p) * ((p 0 - 1 : ℕ) : ℝ) * H p n + L (Fin.tail p) n := by
  have h : P p = (p 0 : ℝ) * P (Fin.tail p) := Fin.prod_univ_succ _
  have h0 : (p 0 : ℝ) = ((p 0 - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hp, Nat.cast_one]; ring
  induction n with
  | zero =>
    have hz : ∀ {r : ℕ} (t : Fin r → ℕ), H t 0 = 1 := by
      intro r t
      change S (fun i k => ((t i-1 : ℕ):ℝ)^k) 0 = _
      simp [Szero]
    simp [L,hz,h]
    linear_combination P (Fin.tail p) * h0
  | succ n ih =>
    rw [recL,recL,ih,h,h0,recH]
    ring

private theorem increment {r : ℕ} (p : Fin (r+1) → ℕ) (hp : 0 < p 0)
    (n : ℕ) (hn : 3 ≤ n) :
    A n (r+1) * ((p 0 : ℝ) * D p n - D (Fin.tail p) n) ≤ ((p 0 - 1 : ℕ) : ℝ) * H p n := by
  have he := extra p (n-1)
  have hl := loss p (n-1)
  rw [Nat.sub_add_cancel (by omega)] at he hl
  have h3 : 1/2 ≤ ((n-1:ℕ):ℝ)/3 := by
    have h : (2:ℝ) ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ n-1 by omega)
    linarith
  have hu : A n (r+1) * W (fun i => (p i-1 : ℕ)) n ≤ H p n :=
    simple (by omega) n (by omega) _ (fun i => by positivity)
  have ha : 0 ≤ A n (r+1) := by unfold A; positivity
  have hx : 0 ≤ ((p 0 - 1 : ℕ) : ℝ) := by positivity
  have h4 := mul_le_mul_of_nonneg_right h3 (Dpos p (n-1))
  have h5 := mul_le_mul_of_nonneg_left hl hx
  have h6 : (p 0 : ℝ) = ((p 0 - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hp, Nat.cast_one]; ring
  rw [h6]
  nlinarith [mul_le_mul_of_nonneg_left hu hx, mul_le_mul_of_nonneg_left he ha,
    mul_le_mul_of_nonneg_left h4 (mul_nonneg ha hx), mul_le_mul_of_nonneg_left h5 ha]

private theorem bound {r : ℕ} (p : Fin (r+1) → ℕ) (hp : ∀ i, 0 < p i)
    (n : ℕ) (hn : 3 ≤ n) : A n (r+1) * P p * D p n ≤ L p n := by
  induction r with
  | zero =>
    have h0 : L (Fin.tail p) n = 0 := by
      have h : ∀ m : ℕ, L (Fin.tail p) m = 0 := by
        intro m
        induction m with
        | zero =>
          have hz : H (Fin.tail p) 0 = 1 := by
            change S (fun i k => ((Fin.tail p i-1 : ℕ) : ℝ)^k) 0 = _
            simp [Szero]
          simp [L,P,hz]
        | succ m ih =>
          rw [recL,ih]
          change _ * S (fun i k => ((Fin.tail p i - 1 : ℕ) : ℝ)^k) _ - _ = _
          simp [emptyS]
      exact h n
    have h1 : D (Fin.tail p) n = 0 := by
      change S (fun i => B (Fin.tail p i-1)) n = _
      rw [emptyS,if_neg (by omega)]
    rw [tel p (hp 0),h0,add_zero,show P p = (p 0 : ℝ) by simp [P],show P (Fin.tail p) = 1 by simp [P],one_mul]
    have hd := increment p (hp 0) n hn
    rw [h1] at hd
    linarith
  | succ r ih =>
    rw [tel p (hp 0),show P p = (p 0 : ℝ) * P (Fin.tail p) from Fin.prod_univ_succ _]
    have hP : 0 ≤ P (Fin.tail p) := prod_nonneg fun i _ => by positivity
    have h1 := mul_le_mul_of_nonneg_left (increment p (hp 0) n hn) hP
    have h2 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (decreasing r n (by omega)) hP) (Dpos (Fin.tail p) n)).trans
        (ih (Fin.tail p) (fun i => hp i.succ))
    linarith

end
end OMA.S_mo_75722_c2

open OMA.S_mo_75722_c2

theorem OMA.solution : type_of% @OMA.S_mo_75722_c2.main := by
  intro n r hn hr p hp
  constructor
  · cases r with
    | zero => omega
    | succ r => exact bound p hp n hn
  · have ha : 0 ≤ A n r := by unfold A; positivity
    exact (mul_le_mul_of_nonneg_left (Wge p n) ha).trans
      (simple hr n (by omega) _ (fun i => by positivity))
