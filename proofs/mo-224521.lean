import OMAStatements.S_mo_224521
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

open OMA.S_mo_224521

def W30c (z : QComplex) : ℂ := ⟨(z.re : ℝ), (z.im : ℝ)⟩

theorem W30c_add (z w : QComplex) : W30c (qcAdd z w) = W30c z + W30c w := by
  apply Complex.ext <;> simp [W30c, qcAdd]

theorem W30c_sub (z w : QComplex) : W30c (qcSub z w) = W30c z - W30c w := by
  apply Complex.ext <;> simp [W30c, qcSub]

theorem W30c_mul (z w : QComplex) : W30c (qcMul z w) = W30c z * W30c w := by
  apply Complex.ext <;> simp [W30c, qcMul]

theorem W30c_zero : W30c qcZero = 0 := by
  apply Complex.ext <;> simp [W30c, qcZero]

theorem W30c_one : W30c qcOne = 1 := by
  apply Complex.ext <;> simp [W30c, qcOne]

theorem W30c_pow (z : QComplex) (n : ℕ) : W30c (qcPow z n) = W30c z ^ n := by
  induction n with
  | zero => exact W30c_one
  | succ n ih => simp only [qcPow, W30c_mul, ih, pow_succ]

theorem W30_nsq (z : QComplex) : ((qcNormSq z : ℚ) : ℝ) = ‖W30c z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [qcNormSq, W30c]

theorem W30_lip_iff (u v : QComplex) (L : ℚ) (hL : 0 ≤ L) :
    qcNormSq u ≤ L * L * qcNormSq v ↔ ‖W30c u‖ ≤ (L : ℝ) * ‖W30c v‖ := by
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rw [W30_nsq, W30_nsq]
  have hL' : (0 : ℝ) ≤ L := by exact_mod_cast hL
  have hu := norm_nonneg (W30c u)
  have hv := norm_nonneg (W30c v)
  have h2 : 0 ≤ (L:ℝ) * ‖W30c v‖ := mul_nonneg hL' hv
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul'' hc hc h2 h2]
  · intro h
    nlinarith [mul_le_mul h h hu h2]

theorem W30_mod_iff (u : QComplex) (n : ℕ) :
    qcNormSq u * ((n : ℚ) * (n : ℚ)) ≤ 1 ↔ ‖W30c u‖ * n ≤ 1 := by
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rw [W30_nsq]
  have h0 : 0 ≤ ‖W30c u‖ * n := by positivity
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul'' hc hc zero_le_one zero_le_one]
  · intro h
    nlinarith [mul_le_mul h h h0 zero_le_one]

theorem W30_disk (u : QComplex) (R : ℚ) (hR : 0 ≤ R) (h : qcNormSq u ≤ R * R) :
    ‖W30c u‖ ≤ (R : ℝ) := by
  have h' : ((qcNormSq u : ℚ) : ℝ) ≤ ((R * R : ℚ) : ℝ) := by exact_mod_cast h
  rw [W30_nsq] at h'
  push_cast at h'
  have hR' : (0:ℝ) ≤ R := by exact_mod_cast hR
  nlinarith [norm_nonneg (W30c u)]

theorem W30_1a (D : QComplex → Prop) (f : QComplex → QComplex) (L : ℕ)
    (hf : IsLipschitzOn D f (L : ℚ)) : HasUniformModulus D f (lipModulus L) := by
  intro k z w hz hw hzw
  rw [W30_mod_iff] at hzw ⊢
  obtain ⟨hL0, hL⟩ := hf
  have h1 := (W30_lip_iff _ _ _ hL0).1 (hL z w hz hw)
  simp only [lipModulus, W30c_sub] at hzw h1 ⊢
  push_cast at hzw h1 ⊢
  have hn := norm_nonneg (W30c z - W30c w)
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hL' : (0:ℝ) ≤ L := Nat.cast_nonneg L
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ k + 1)]

theorem W30_1b (D : QComplex → Prop) (f g : QComplex → QComplex) (hf hg : ℕ → ℕ)
    (Hf : HasUniformModulus D f hf) (Hg : HasUniformModulus D g hg) :
    HasUniformModulus D (fun z => qcAdd (f z) (g z)) (sumModulus hf hg) := by
  intro k z w hz hw hzw
  have hzw' := (W30_mod_iff _ _).1 hzw
  have hn := norm_nonneg (W30c (qcSub z w))
  have h1 : qcNormSq (qcSub z w) * (((hf (2*k+1) + 1 : ℕ) : ℚ) * ((hf (2*k+1) + 1 : ℕ) : ℚ)) ≤ 1 := by
    rw [W30_mod_iff]
    refine le_trans ?_ hzw'
    apply mul_le_mul_of_nonneg_left _ hn
    have := le_max_left (hf (2*k+1)) (hg (2*k+1))
    simp only [sumModulus]
    exact_mod_cast Nat.add_le_add_right this 1
  have h2 : qcNormSq (qcSub z w) * (((hg (2*k+1) + 1 : ℕ) : ℚ) * ((hg (2*k+1) + 1 : ℕ) : ℚ)) ≤ 1 := by
    rw [W30_mod_iff]
    refine le_trans ?_ hzw'
    apply mul_le_mul_of_nonneg_left _ hn
    have := le_max_right (hf (2*k+1)) (hg (2*k+1))
    simp only [sumModulus]
    exact_mod_cast Nat.add_le_add_right this 1
  have e1 := (W30_mod_iff _ _).1 (Hf (2*k+1) z w hz hw h1)
  have e2 := (W30_mod_iff _ _).1 (Hg (2*k+1) z w hz hw h2)
  rw [W30_mod_iff]
  simp only [W30c_sub, W30c_add] at e1 e2 ⊢
  push_cast at e1 e2 ⊢
  have tri : ‖W30c (f z) + W30c (g z) - (W30c (f w) + W30c (g w))‖ ≤
      ‖W30c (f z) - W30c (f w)‖ + ‖W30c (g z) - W30c (g w)‖ := by
    rw [show W30c (f z) + W30c (g z) - (W30c (f w) + W30c (g w)) =
      (W30c (f z) - W30c (f w)) + (W30c (g z) - W30c (g w)) by ring]
    exact norm_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_right tri (by positivity : (0:ℝ) ≤ k + 1),
    norm_nonneg (W30c (f z) - W30c (f w)), norm_nonneg (W30c (g z) - W30c (g w))]

theorem W30_1c (D1 D2 : QComplex → Prop) (f g : QComplex → QComplex) (hf hg : ℕ → ℕ)
    (hD : ∀ z, D1 z → D2 (f z)) (Hf : HasUniformModulus D1 f hf)
    (Hg : HasUniformModulus D2 g hg) :
    HasUniformModulus D1 (fun z => g (f z)) (compModulus hf hg) := by
  intro k z w hz hw hzw
  exact Hg k (f z) (f w) (hD z hz) (hD w hw) (Hf (hg k) z w hz hw hzw)

theorem W30_1d (D : QComplex → Prop) (f g : QComplex → QComplex) (M : ℕ) (hf hg : ℕ → ℕ)
    (hfM : ∀ z, D z → qcNormSq (f z) ≤ (M : ℚ) * (M : ℚ))
    (hgM : ∀ z, D z → qcNormSq (g z) ≤ (M : ℚ) * (M : ℚ))
    (Hf : HasUniformModulus D f hf) (Hg : HasUniformModulus D g hg) :
    HasUniformModulus D (fun z => qcMul (f z) (g z)) (mulModulus M hf hg) := by
  intro k z w hz hw hzw
  have hzw' := (W30_mod_iff _ _).1 hzw
  have hn := norm_nonneg (W30c (qcSub z w))
  have h1 : qcNormSq (qcSub z w) * (((hf (2 * M * (k + 1)) + 1 : ℕ) : ℚ) *
      ((hf (2 * M * (k + 1)) + 1 : ℕ) : ℚ)) ≤ 1 := by
    rw [W30_mod_iff]
    refine le_trans ?_ hzw'
    apply mul_le_mul_of_nonneg_left _ hn
    have := le_max_left (hf (2 * M * (k + 1))) (hg (2 * M * (k + 1)))
    simp only [mulModulus]
    exact_mod_cast Nat.add_le_add_right this 1
  have h2 : qcNormSq (qcSub z w) * (((hg (2 * M * (k + 1)) + 1 : ℕ) : ℚ) *
      ((hg (2 * M * (k + 1)) + 1 : ℕ) : ℚ)) ≤ 1 := by
    rw [W30_mod_iff]
    refine le_trans ?_ hzw'
    apply mul_le_mul_of_nonneg_left _ hn
    have := le_max_right (hf (2 * M * (k + 1))) (hg (2 * M * (k + 1)))
    simp only [mulModulus]
    exact_mod_cast Nat.add_le_add_right this 1
  have e1 := (W30_mod_iff _ _).1 (Hf _ z w hz hw h1)
  have e2 := (W30_mod_iff _ _).1 (Hg _ z w hz hw h2)
  have bf := W30_disk (f z) M (by positivity) (hfM z hz)
  have bg := W30_disk (g w) M (by positivity) (hgM w hw)
  rw [W30_mod_iff]
  simp only [W30c_sub, W30c_mul] at e1 e2 ⊢
  push_cast at e1 e2 bf bg ⊢
  have key : ‖W30c (f z) * W30c (g z) - W30c (f w) * W30c (g w)‖ ≤
      M * ‖W30c (g z) - W30c (g w)‖ + M * ‖W30c (f z) - W30c (f w)‖ := by
    rw [show W30c (f z) * W30c (g z) - W30c (f w) * W30c (g w) =
      W30c (f z) * (W30c (g z) - W30c (g w)) + W30c (g w) * (W30c (f z) - W30c (f w)) by ring]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, norm_mul]
    gcongr
  have a1 := norm_nonneg (W30c (f z) - W30c (f w))
  have a2 := norm_nonneg (W30c (g z) - W30c (g w))
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hM : (0:ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith [mul_le_mul_of_nonneg_right key (by positivity : (0:ℝ) ≤ k + 1)]

theorem W30_eval (a : ℕ → QComplex) (N : ℕ) (z : QComplex) :
    W30c (evalPoly a N z) = ∑ n ∈ Finset.range N, W30c (a n) * W30c z ^ n := by
  induction N with
  | zero => simp [evalPoly, W30c_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [evalPoly, W30c_add, W30c_mul, W30c_pow]

theorem W30_plb (B : ℕ → ℚ) (R : ℚ) (N : ℕ) :
    polyLipBound B R N = ∑ n ∈ Finset.range N, (n : ℚ) * B n * R ^ (n - 1) := by
  induction N with
  | zero => simp [polyLipBound]
  | succ N ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem W30_powdiff (Z W : ℂ) (R : ℝ) (hZ : ‖Z‖ ≤ R) (hW : ‖W‖ ≤ R) (n : ℕ) :
    ‖Z ^ n - W ^ n‖ ≤ n * R ^ (n - 1) * ‖Z - W‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hR : 0 ≤ R := le_trans (norm_nonneg _) hZ
    have e : Z ^ (n + 1) - W ^ (n + 1) = Z ^ n * (Z - W) + (Z ^ n - W ^ n) * W := by ring
    rw [e]
    calc ‖Z ^ n * (Z - W) + (Z ^ n - W ^ n) * W‖
        ≤ ‖Z ^ n * (Z - W)‖ + ‖(Z ^ n - W ^ n) * W‖ := norm_add_le _ _
      _ = ‖Z‖ ^ n * ‖Z - W‖ + ‖Z ^ n - W ^ n‖ * ‖W‖ := by
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ R ^ n * ‖Z - W‖ + (n * R ^ (n - 1) * ‖Z - W‖) * R := by
          gcongr
      _ = ((n + 1 : ℕ) : ℝ) * R ^ (n + 1 - 1) * ‖Z - W‖ := by
          cases n with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            push_cast
            ring

theorem W30_part2 (a : ℕ → QComplex) (B : ℕ → ℚ) (R : ℚ) (N : ℕ) (hR : 0 ≤ R)
    (hB : ∀ n, n < N → 0 ≤ B n ∧ qcNormSq (a n) ≤ B n * B n) :
    IsLipschitzOn (closedDisk R) (evalPoly a N) (polyLipBound B R N) := by
  have hL0 : 0 ≤ polyLipBound B R N := by
    rw [W30_plb]
    apply Finset.sum_nonneg
    intro n hn
    have := (hB n (Finset.mem_range.1 hn)).1
    positivity
  refine ⟨hL0, fun z w hz hw => ?_⟩
  rw [W30_lip_iff _ _ _ hL0]
  have hZ := W30_disk z R hR hz
  have hW := W30_disk w R hR hw
  rw [W30c_sub, W30c_sub, W30_eval, W30_eval, ← Finset.sum_sub_distrib, W30_plb]
  push_cast
  rw [Finset.sum_mul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n hn => ?_)
  have hBn := hB n (Finset.mem_range.1 hn)
  have hA : ‖W30c (a n)‖ ≤ (B n : ℝ) := W30_disk (a n) (B n) hBn.1 hBn.2
  have hB0 : (0:ℝ) ≤ B n := by exact_mod_cast hBn.1
  rw [← mul_sub, norm_mul]
  calc ‖W30c (a n)‖ * ‖W30c z ^ n - W30c w ^ n‖
      ≤ (B n : ℝ) * (n * (R:ℝ) ^ (n - 1) * ‖W30c z - W30c w‖) := by
        gcongr
        exact W30_powdiff _ _ _ hZ hW n
    _ = (n : ℝ) * (B n : ℝ) * (R:ℝ) ^ (n - 1) * ‖W30c z - W30c w‖ := by ring

theorem W30_part3 (D : QComplex → Prop) (f : QComplex → QComplex)
    (seq : ℕ → QComplex → QComplex) (r : ℕ → ℕ) (h : ℕ → ℕ → ℕ)
    (hconv : ∀ k z, D z →
          qcNormSq (qcSub (f z) (seq (r k) z)) *
            (((3 * k + 3 : Nat) : ℚ) * ((3 * k + 3 : Nat) : ℚ)) ≤ 1)
    (hmod : ∀ n, HasUniformModulus D (seq n) (h n)) :
    HasUniformModulus D f (unifLimitModulus r h) := by
  intro k z w hz hw hzw
  have e1 := (W30_mod_iff _ _).1 (hconv k z hz)
  have e2 := (W30_mod_iff _ _).1 (hconv k w hw)
  have e3 := (W30_mod_iff _ _).1 (hmod (r k) (3 * k + 2) z w hz hw hzw)
  rw [W30_mod_iff]
  simp only [W30c_sub] at e1 e2 e3 ⊢
  push_cast at e1 e2 e3 ⊢
  have tri : ‖W30c (f z) - W30c (f w)‖ ≤ ‖W30c (f z) - W30c (seq (r k) z)‖ +
      ‖W30c (seq (r k) z) - W30c (seq (r k) w)‖ + ‖W30c (f w) - W30c (seq (r k) w)‖ := by
    rw [show W30c (f z) - W30c (f w) = (W30c (f z) - W30c (seq (r k) z)) +
      (W30c (seq (r k) z) - W30c (seq (r k) w)) - (W30c (f w) - W30c (seq (r k) w)) by ring]
    refine le_trans (norm_sub_le _ _) ?_
    gcongr
    exact norm_add_le _ _
  have a1 := norm_nonneg (W30c (f z) - W30c (seq (r k) z))
  have a2 := norm_nonneg (W30c (seq (r k) z) - W30c (seq (r k) w))
  have a3 := norm_nonneg (W30c (f w) - W30c (seq (r k) w))
  nlinarith [mul_le_mul_of_nonneg_right tri (by positivity : (0:ℝ) ≤ k + 1)]

theorem W30_lip_mono (D : QComplex → Prop) (f : QComplex → QComplex) (L L' : ℚ)
    (h : IsLipschitzOn D f L) (hLL : L ≤ L') : IsLipschitzOn D f L' := by
  obtain ⟨hL0, hL⟩ := h
  refine ⟨le_trans hL0 hLL, fun z w hz hw => le_trans (hL z w hz hw) ?_⟩
  have : 0 ≤ qcNormSq (qcSub z w) := by
    unfold qcNormSq; nlinarith [sq_nonneg (qcSub z w).re, sq_nonneg (qcSub z w).im]
  have : L * L ≤ L' * L' := by nlinarith
  nlinarith

theorem W30_natFact (n : ℕ) : natFact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natFact, ih, Nat.factorial_succ]

theorem W30_expsum (N : ℕ) : (∑ n ∈ Finset.range N, (n : ℝ) * (1 / (n.factorial : ℝ))) ≤ 3 := by
  cases N with
  | zero => simp
  | succ M =>
    rw [Finset.sum_range_succ']
    have e : ∀ i ∈ Finset.range M, ((i + 1 : ℕ) : ℝ) * (1 / ((i + 1).factorial : ℝ)) =
        1 ^ i / (i.factorial : ℝ) := by
      intro i _
      rw [Nat.factorial_succ, one_pow]
      push_cast
      field_simp
    rw [Finset.sum_congr rfl e]
    have h1 := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one M
    have h2 := Real.exp_one_lt_three
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith

theorem W30_part4a (N : ℕ) :
    IsLipschitzOn (closedDisk 1) (expPartial N) 3 ∧
    HasUniformModulus (closedDisk 1) (expPartial N) (lipModulus 3) := by
  have hlip0 := W30_part2 (fun n => qcOfRat (1 / (natFact n : ℚ))) (fun n => 1 / (natFact n : ℚ))
    1 N zero_le_one (fun n _ => ⟨by positivity, by simp [qcNormSq, qcOfRat]⟩)
  have hb : polyLipBound (fun n => 1 / (natFact n : ℚ)) 1 N ≤ 3 := by
    rw [W30_plb]
    have := W30_expsum N
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    simp only [one_pow, mul_one, W30_natFact]
    exact this
  have hlip : IsLipschitzOn (closedDisk 1) (expPartial N) 3 := W30_lip_mono _ _ _ _ hlip0 hb
  refine ⟨hlip, ?_⟩
  apply W30_1a
  rw [show ((3:ℕ):ℚ) = 3 by norm_num]
  exact hlip

theorem W30_dir (a : ℕ → QComplex) (phi : ℕ → QComplex → QComplex) (N : ℕ) (s : QComplex) :
    W30c (dirichletPartial a phi N s) =
      ∑ n ∈ Finset.range N, W30c (a (n + 1)) * W30c (phi (n + 1) s) := by
  induction N with
  | zero => simp [dirichletPartial, W30c_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [dirichletPartial, W30c_add, W30c_mul]

theorem W30_sqsum (N : ℕ) : (∑ n ∈ Finset.range N, 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) ≤ 2 := by
  have key : ∀ M : ℕ, (∑ n ∈ Finset.range (M + 1), 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) ≤
      2 - 1 / ((M:ℝ) + 1) := by
    intro M
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have e : 1 / ((M:ℝ) + 1) - 1 / ((M:ℝ) + 1 + 1) - 1 / (((M + 1 : ℕ) : ℝ) + 1) /
          (((M + 1 : ℕ) : ℝ) + 1) * 1 = 1 / (((M:ℝ) + 1) * ((M:ℝ) + 2) * ((M:ℝ) + 2)) := by
        push_cast
        field_simp
        ring
      have hp : 0 ≤ 1 / (((M:ℝ) + 1) * ((M:ℝ) + 2) * ((M:ℝ) + 2)) := by positivity
      push_cast at ih ⊢
      have e2 : 1 / (((M:ℝ) + 1 + 1) * ((M:ℝ) + 1 + 1)) =
          1 / ((M:ℝ) + 1 + 1) / ((M:ℝ) + 1 + 1) * 1 := by
        field_simp
      push_cast at e
      rw [e2]
      linarith
  cases N with
  | zero => simp
  | succ M =>
    have := key M
    have : 0 ≤ 1 / ((M:ℝ) + 1) := by positivity
    linarith

theorem W30_part4b (D : QComplex → Prop) (a : ℕ → QComplex) (phi : ℕ → QComplex → QComplex)
    (B : ℕ) (N : ℕ)
    (ha : ∀ n, 1 ≤ n → n ≤ N → qcNormSq (a n) ≤ (B : ℚ) * (B : ℚ))
    (hphi : ∀ n, 1 ≤ n → n ≤ N → IsLipschitzOn D (phi n) (1 / ((n : ℚ) * (n : ℚ)))) :
    IsLipschitzOn D (dirichletPartial a phi N) ((2 * B : Nat) : ℚ) ∧
    HasUniformModulus D (dirichletPartial a phi N) (lipModulus (2 * B)) := by
  have hlip : IsLipschitzOn D (dirichletPartial a phi N) ((2 * B : Nat) : ℚ) := by
    refine ⟨by positivity, fun z w hz hw => ?_⟩
    rw [W30_lip_iff _ _ _ (by positivity)]
    rw [W30c_sub, W30c_sub, W30_dir, W30_dir, ← Finset.sum_sub_distrib]
    have hterm : ∀ n ∈ Finset.range N,
        ‖W30c (a (n + 1)) * W30c (phi (n + 1) z) - W30c (a (n + 1)) * W30c (phi (n + 1) w)‖ ≤
          (B : ℝ) * (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) * ‖W30c z - W30c w‖) := by
      intro n hn
      have hn' := Finset.mem_range.1 hn
      have hA : ‖W30c (a (n + 1))‖ ≤ ((B : ℚ) : ℝ) :=
        W30_disk _ _ (by positivity) (ha (n + 1) (by omega) (by omega))
      obtain ⟨h0, hl⟩ := hphi (n + 1) (by omega) (by omega)
      have hP := (W30_lip_iff _ _ _ h0).1 (hl z w hz hw)
      rw [W30c_sub, W30c_sub] at hP
      push_cast at hA hP
      rw [← mul_sub, norm_mul]
      gcongr
    calc ‖∑ n ∈ Finset.range N, (W30c (a (n + 1)) * W30c (phi (n + 1) z) -
            W30c (a (n + 1)) * W30c (phi (n + 1) w))‖
        ≤ ∑ n ∈ Finset.range N, ‖W30c (a (n + 1)) * W30c (phi (n + 1) z) -
            W30c (a (n + 1)) * W30c (phi (n + 1) w)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, (B : ℝ) * (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) *
            ‖W30c z - W30c w‖) := Finset.sum_le_sum hterm
      _ = (B : ℝ) * (∑ n ∈ Finset.range N, 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) *
            ‖W30c z - W30c w‖ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro n _
          ring
      _ ≤ (B : ℝ) * 2 * ‖W30c z - W30c w‖ := by
          gcongr
          exact W30_sqsum N
      _ = (((2 * B : ℕ) : ℚ) : ℝ) * ‖W30c z - W30c w‖ := by push_cast; ring
  exact ⟨hlip, W30_1a D _ (2 * B) hlip⟩

theorem W30_grid (f : ℚ → ℚ) (m : ℕ) (j : ℕ) :
    (∃ i, i ≤ j ∧ gridMax f m j = f ((i : ℚ) / (m : ℚ))) ∧
    (∀ i, i ≤ j → f ((i : ℚ) / (m : ℚ)) ≤ gridMax f m j) := by
  induction j with
  | zero =>
    refine ⟨⟨0, le_rfl, by simp [gridMax]⟩, fun i hi => ?_⟩
    have : i = 0 := by omega
    subst this
    simp [gridMax]
  | succ j ih =>
    obtain ⟨⟨i0, hi0, he⟩, hall⟩ := ih
    refine ⟨?_, ?_⟩
    · show ∃ i, i ≤ j + 1 ∧
        max (gridMax f m j) (f (((j + 1 : ℕ) : ℚ) / ((m : ℕ) : ℚ))) = f ((i : ℚ) / m)
      rcases le_total (gridMax f m j) (f (((j + 1 : ℕ) : ℚ) / m)) with h | h
      · exact ⟨j + 1, le_rfl, by rw [max_eq_right h]⟩
      · exact ⟨i0, by omega, by rw [max_eq_left h, he]⟩
    · intro i hi
      show f _ ≤ max (gridMax f m j) _
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · exact le_trans (hall i (by omega)) (le_max_left _ _)
      · have : i = j + 1 := by omega
        subst this
        exact le_max_right _ _

theorem W30_part5 (f : ℚ → ℚ) (h : ℕ → ℕ) (hf : HasRealUniformModulus f h) :
    (∀ k : ℕ, ∃ x : ℚ, 0 ≤ x ∧ x ≤ 1 ∧ f x = approxSup f h k) ∧
    (∀ (k : ℕ) (x : ℚ), 0 ≤ x → x ≤ 1 → f x ≤ approxSup f h k + 1 / ((k + 1 : ℕ) : ℚ)) := by
  constructor
  · intro k
    obtain ⟨⟨i, hi, he⟩, -⟩ := W30_grid f (h k + 1) (h k + 1)
    refine ⟨(i : ℚ) / ((h k + 1 : ℕ) : ℚ), by positivity, ?_, he.symm⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast hi
  · intro k x hx0 hx1
    have hmpos : (0 : ℚ) < ((h k + 1 : ℕ) : ℚ) := by positivity
    set m : ℕ := h k + 1 with hm
    set i : ℕ := ⌊x * m⌋₊ with hi
    have hxm : x * m ≤ m := by nlinarith
    have hi_le : i ≤ m := by
      rw [hi]
      exact Nat.floor_le_of_le (by exact_mod_cast hxm)
    have h1 : (i : ℚ) ≤ x * m := Nat.floor_le (by positivity)
    have h2 : x * m < i + 1 := Nat.lt_floor_add_one _
    have hclose : (x - i / m) * (x - i / m) * ((m : ℚ) * m) ≤ 1 := by
      have e : (x - i / m) * (x - i / m) * ((m : ℚ) * m) = (x * m - i) * (x * m - i) := by
        field_simp
      rw [e]
      have : 0 ≤ x * m - i := by linarith
      have : x * m - i < 1 := by linarith
      nlinarith
    have hy0 : (0:ℚ) ≤ i / m := by positivity
    have hy1 : (i : ℚ) / m ≤ 1 := by
      rw [div_le_one hmpos]
      exact_mod_cast hi_le
    have hmod := hf k x (i / m) hx0 hx1 hy0 hy1 hclose
    have hgrid := (W30_grid f m m).2 i hi_le
    have hk : (0:ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    have hd : f x - f (i / m) ≤ 1 / ((k + 1 : ℕ) : ℚ) := by
      rw [le_div_iff₀ hk]
      nlinarith [sq_nonneg ((f x - f (i / m)) * ((k + 1 : ℕ) : ℚ) - 1)]
    show f x ≤ gridMax f m m + 1 / ((k + 1 : ℕ) : ℚ)
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_224521.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro D f L hf; exact W30_1a D f L hf
  · intro D f g hf hg Hf Hg; exact W30_1b D f g hf hg Hf Hg
  · intro D1 D2 f g hf hg hD Hf Hg; exact W30_1c D1 D2 f g hf hg hD Hf Hg
  · intro D f g M hf hg hfM hgM Hf Hg; exact W30_1d D f g M hf hg hfM hgM Hf Hg
  · intro a B R N hR hB; exact W30_part2 a B R N hR hB
  · intro D f seq r h hconv hmod; exact W30_part3 D f seq r h hconv hmod
  · intro N; exact W30_part4a N
  · intro D a phi B N ha hphi; exact W30_part4b D a phi B N ha hphi
  · intro f h hf; exact W30_part5 f h hf
