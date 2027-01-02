import OMAStatements.S_mo_242802_c2

open Matrix
namespace OMA.S_mo_242802_c2

/-! ### Section 1: Dissipation bilinear form and elementary quadratic inequalities -/

private def diss {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) : ℝ :=
  -(x ⬝ᵥ ((B + Bᵀ) *ᵥ y))

private lemma dotProduct_transpose_mulVec {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (x y : Fin d → ℝ) :
    x ⬝ᵥ (Bᵀ *ᵥ y) = (B *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private lemma diss_eq_neg_ip {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) :
    diss B x y = -((B *ᵥ x) ⬝ᵥ y + x ⬝ᵥ (B *ᵥ y)) := by
  rw [diss, add_mulVec, dotProduct_add, dotProduct_transpose_mulVec]
  ring

private lemma diss_symm {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) :
    diss B x y = diss B y x := by
  rw [diss_eq_neg_ip, diss_eq_neg_ip, dotProduct_comm (B *ᵥ x) y, dotProduct_comm x (B *ᵥ y)]
  ring

private lemma diss_self_eq {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    diss B x x = -(2 * (x ⬝ᵥ (B *ᵥ x))) := by
  rw [diss_eq_neg_ip, dotProduct_comm (B *ᵥ x) x]
  ring

private lemma diss_add_left {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (x₁ x₂ y : Fin d → ℝ) :
    diss B (x₁ + x₂) y = diss B x₁ y + diss B x₂ y := by
  simp only [diss, add_dotProduct]
  ring

private lemma diss_add_right {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (x y₁ y₂ : Fin d → ℝ) :
    diss B x (y₁ + y₂) = diss B x y₁ + diss B x y₂ := by
  simp only [diss, mulVec_add, dotProduct_add]
  ring

private lemma diss_sub_left {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (x₁ x₂ y : Fin d → ℝ) :
    diss B (x₁ - x₂) y = diss B x₁ y - diss B x₂ y := by
  simp only [diss, sub_dotProduct]
  ring

private lemma diss_sub_right {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (x y₁ y₂ : Fin d → ℝ) :
    diss B x (y₁ - y₂) = diss B x y₁ - diss B x y₂ := by
  simp only [diss, mulVec_sub, dotProduct_sub]
  ring

private lemma diss_smul_left {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (x y : Fin d → ℝ) :
    diss B (c • x) y = c * diss B x y := by
  simp only [diss, smul_dotProduct, smul_eq_mul]
  ring

private lemma diss_smul_right {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (x y : Fin d → ℝ) :
    diss B x (c • y) = c * diss B x y := by
  simp only [diss, mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

private lemma diss_sum_left {d : ℕ} {ι : Type*} (B : Matrix (Fin d) (Fin d) ℝ)
    (s : Finset ι) (f : ι → Fin d → ℝ) (y : Fin d → ℝ) :
    diss B (∑ i ∈ s, f i) y = ∑ i ∈ s, diss B (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diss]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, diss_add_left, ih, Finset.sum_insert ha]

private lemma diss_sum_right {d : ℕ} {ι : Type*} (B : Matrix (Fin d) (Fin d) ℝ)
    (s : Finset ι) (x : Fin d → ℝ) (f : ι → Fin d → ℝ) :
    diss B x (∑ i ∈ s, f i) = ∑ i ∈ s, diss B x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diss]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, diss_add_right, ih, Finset.sum_insert ha]

private lemma diss_smul_mat {d : ℕ} (t : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (x y : Fin d → ℝ) :
    diss (t • A) x y = t * diss A x y := by
  simp only [diss, transpose_smul, ← smul_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

private lemma diss_nonneg {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hdiss : ∀ v, v ⬝ᵥ ((B + Bᵀ) *ᵥ v) ≤ 0) (x : Fin d → ℝ) :
    0 ≤ diss B x x := by
  unfold diss
  linarith [hdiss x]

private lemma dotProduct_self_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma abs_diss_le {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hdiss : ∀ v, v ⬝ᵥ ((B + Bᵀ) *ᵥ v) ≤ 0) {α : ℝ} (hα : 0 < α) (x y : Fin d → ℝ) :
    |diss B x y| ≤ (α / 2) * diss B x x + (1 / (2 * α)) * diss B y y := by
  have h1 : 0 ≤ diss B (α • x + y) (α • x + y) := diss_nonneg hdiss _
  have h2 : 0 ≤ diss B (α • x - y) (α • x - y) := diss_nonneg hdiss _
  rw [diss_add_left, diss_add_right, diss_add_right, diss_smul_left, diss_smul_right,
    diss_smul_left, diss_smul_right, diss_symm B y x] at h1
  rw [diss_sub_left, diss_sub_right, diss_sub_right, diss_smul_left, diss_smul_right,
    diss_smul_left, diss_smul_right, diss_symm B y x] at h2
  rw [abs_le]
  constructor
  · have hmul : 0 ≤ 2 * α * ((α / 2) * diss B x x + (1 / (2 * α)) * diss B y y + diss B x y) := by
      have : 2 * α * ((α / 2) * diss B x x + (1 / (2 * α)) * diss B y y + diss B x y) =
          α * (α * diss B x x) + α * diss B x y + (α * diss B x y + diss B y y) := by
        field_simp
        ring
      linarith
    nlinarith
  · have hmul : 0 ≤ 2 * α * ((α / 2) * diss B x x + (1 / (2 * α)) * diss B y y - diss B x y) := by
      have : 2 * α * ((α / 2) * diss B x x + (1 / (2 * α)) * diss B y y - diss B x y) =
          α * (α * diss B x x) - α * diss B x y - (α * diss B x y - diss B y y) := by
        field_simp
        ring
      linarith
    nlinarith

private lemma diss_self_le_of_bound {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 < c) {x : Fin d → ℝ} (hb : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ c ^ 2 * (x ⬝ᵥ x)) :
    diss B x x ≤ 2 * c * (x ⬝ᵥ x) := by
  have h0 : 0 ≤ (c • x + B *ᵥ x) ⬝ᵥ (c • x + B *ᵥ x) := dotProduct_self_nonneg _
  rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, dotProduct_comm (B *ᵥ x) x] at h0
  simp only [smul_eq_mul] at h0
  have hd := diss_self_eq B x
  nlinarith

private lemma pow_mulVec_bound {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hb : ∀ v, (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)) (u : Fin d → ℝ) :
    ∀ k m : ℕ, m ≤ k →
      ((B ^ k) *ᵥ u) ⬝ᵥ ((B ^ k) *ᵥ u) ≤
        c ^ (2 * (k - m)) * (((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u)) := by
  intro k m hmk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
  have hsub : m + r - m = r := Nat.add_sub_cancel_left m r
  rw [hsub]
  clear hmk hsub
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : (B ^ (m + (r + 1))) *ᵥ u = B *ᵥ ((B ^ (m + r)) *ᵥ u) := by
      rw [← Nat.add_assoc, pow_succ', Matrix.mulVec_mulVec]
    rw [hstep]
    have h1 := hb ((B ^ (m + r)) *ᵥ u)
    have h2 : c ^ 2 * (((B ^ (m + r)) *ᵥ u) ⬝ᵥ ((B ^ (m + r)) *ᵥ u)) ≤
        c ^ 2 * (c ^ (2 * r) * (((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u))) :=
      mul_le_mul_of_nonneg_left ih (sq_nonneg c)
    have hpow : c ^ (2 * (r + 1)) = c ^ 2 * c ^ (2 * r) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add, mul_comm]
    rw [hpow, mul_assoc]
    linarith [h1, h2]

private lemma truncExp_scale {d : ℕ} (n : ℕ) (t : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    truncExp n t A = truncExp n 1 (t • A) := by
  unfold truncExp
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_pow, one_pow, smul_smul]
  congr 1
  ring

private lemma truncExp_succ {d : ℕ} (n : ℕ) (s : ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    truncExp (n + 1) s B =
      truncExp n s B + (s ^ (n + 1) / ((n + 1).factorial : ℝ)) • B ^ (n + 1) := by
  unfold truncExp
  rw [Finset.sum_range_succ]

private lemma truncExp_zero_time {d : ℕ} (n : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) :
    truncExp n 0 B = 1 := by
  unfold truncExp
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

private lemma ip_step {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (a b : ℕ) :
    ((B ^ (a + 1)) *ᵥ u) ⬝ᵥ ((B ^ b) *ᵥ u) =
      -(((B ^ a) *ᵥ u) ⬝ᵥ ((B ^ (b + 1)) *ᵥ u)) - diss B ((B ^ a) *ᵥ u) ((B ^ b) *ᵥ u) := by
  have h1 : (B ^ (a + 1)) *ᵥ u = B *ᵥ ((B ^ a) *ᵥ u) := by rw [pow_succ', Matrix.mulVec_mulVec]
  have h2 : (B ^ (b + 1)) *ᵥ u = B *ᵥ ((B ^ b) *ᵥ u) := by rw [pow_succ', Matrix.mulVec_mulVec]
  rw [h1, h2, diss_eq_neg_ip]
  ring

private lemma ip_succ_self {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (a : ℕ) :
    ((B ^ (a + 1)) *ᵥ u) ⬝ᵥ ((B ^ a) *ᵥ u) = -(1 / 2 : ℝ) * diss B ((B ^ a) *ᵥ u) ((B ^ a) *ᵥ u) := by
  have h1 : (B ^ (a + 1)) *ᵥ u = B *ᵥ ((B ^ a) *ᵥ u) := by rw [pow_succ', Matrix.mulVec_mulVec]
  rw [h1, dotProduct_comm, diss_self_eq]
  ring

/-! ### Section 2: Master energy identity via polynomial differentiation in `s` -/

private lemma hasDerivAt_truncExp_mulVec_coord {d : ℕ} (n : ℕ) (hn : 1 ≤ n)
    (B : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (r : Fin d) (s : ℝ) :
    HasDerivAt (fun s => (truncExp n s B *ᵥ u) r)
      ((B *ᵥ (truncExp (n - 1) s B *ᵥ u)) r) s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hsub]
  have hfun : (fun s => (truncExp (m + 1) s B *ᵥ u) r) =
      fun s => ∑ j ∈ Finset.range (m + 2),
        (s ^ j / (j.factorial : ℝ)) * (((B ^ j) *ᵥ u) r) := by
    ext x
    simp only [truncExp, sum_mulVec, Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  have hderiv :
      HasDerivAt (fun s => ∑ j ∈ Finset.range (m + 2),
          (s ^ j / (j.factorial : ℝ)) * (((B ^ j) *ᵥ u) r))
        (∑ j ∈ Finset.range (m + 2),
          ((j : ℝ) * s ^ (j - 1) / (j.factorial : ℝ)) * (((B ^ j) *ᵥ u) r)) s := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hp := (hasDerivAt_pow j s).div_const (j.factorial : ℝ)
    simpa [mul_div_assoc] using hp.mul_const (((B ^ j) *ᵥ u) r)
  refine hderiv.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
  have hrhs : (B *ᵥ (truncExp m s B *ᵥ u)) r =
      ∑ j ∈ Finset.range (m + 1),
        (s ^ j / (j.factorial : ℝ)) * (((B ^ (j + 1)) *ᵥ u) r) := by
    simp only [truncExp, sum_mulVec, mulVec_sum, Finset.sum_apply, smul_mulVec, mulVec_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ', Matrix.mulVec_mulVec]
  rw [hrhs]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac, Nat.add_sub_cancel]
  field_simp

private lemma energy_identity {d : ℕ} (n : ℕ) (hn : 1 ≤ n)
    (B : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    (truncExp n 1 B *ᵥ u) ⬝ᵥ (truncExp n 1 B *ᵥ u) - u ⬝ᵥ u =
      -(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (1 / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ))) *
            diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u)) +
      (2 / (n.factorial : ℝ)) * ∑ j ∈ Finset.range n,
          (1 / ((j.factorial : ℝ) * (n + j + 1 : ℝ))) *
            (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 1)) *ᵥ u)) := by
  let F : ℝ → ℝ := fun s => (truncExp n s B *ᵥ u) ⬝ᵥ (truncExp n s B *ᵥ u)
  let G : ℝ → ℝ := fun s =>
    u ⬝ᵥ u -
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (s ^ (i + j + 1) / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ))) *
            diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u)) +
      (2 / (n.factorial : ℝ)) * ∑ j ∈ Finset.range n,
          (s ^ (n + j + 1) / ((j.factorial : ℝ) * (n + j + 1 : ℝ))) *
            (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 1)) *ᵥ u))
  have hF0 : F 0 = u ⬝ᵥ u := by simp [F, truncExp_zero_time]
  have hG0 : G 0 = u ⬝ᵥ u := by
    simp only [G]
    have hs1 : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((0 : ℝ) ^ (i + j + 1) / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ))) *
          diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      simp [zero_pow (Nat.succ_ne_zero _)]
    have hs2 : (∑ j ∈ Finset.range n,
        ((0 : ℝ) ^ (n + j + 1) / ((j.factorial : ℝ) * (n + j + 1 : ℝ))) *
          (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 1)) *ᵥ u))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [zero_pow (Nat.succ_ne_zero _)]
    rw [hs1, hs2]
    ring
  have hderivEq : ∀ s : ℝ, deriv (fun s => F s - G s) s = 0 := by
    intro s
    have hFderiv : HasDerivAt F
        (2 * ((truncExp n s B *ᵥ u) ⬝ᵥ (B *ᵥ (truncExp (n - 1) s B *ᵥ u)))) s := by
      have hsum : HasDerivAt (fun x => ∑ r : Fin d,
          (truncExp n x B *ᵥ u) r * (truncExp n x B *ᵥ u) r)
          (∑ r : Fin d,
            ((B *ᵥ (truncExp (n - 1) s B *ᵥ u)) r * (truncExp n s B *ᵥ u) r +
             (truncExp n s B *ᵥ u) r * (B *ᵥ (truncExp (n - 1) s B *ᵥ u)) r)) s := by
        refine HasDerivAt.fun_sum fun r _ => ?_
        have hr := hasDerivAt_truncExp_mulVec_coord n hn B u r s
        exact hr.mul hr
      exact hsum.congr_deriv (by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring)
    have hGderiv : HasDerivAt G
        (-(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (s ^ (i + j) / ((i.factorial : ℝ) * (j.factorial : ℝ))) *
              diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u)) +
         (2 / (n.factorial : ℝ)) * ∑ j ∈ Finset.range n,
            (s ^ (n + j) / (j.factorial : ℝ)) *
              (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 1)) *ᵥ u))) s := by
      have h1 : HasDerivAt (fun x => ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (x ^ (i + j + 1) / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ))) *
            diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u))
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (s ^ (i + j) / ((i.factorial : ℝ) * (j.factorial : ℝ))) *
              diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u)) s := by
        refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
        have hp := (hasDerivAt_pow (i + j + 1) s).div_const
          ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ))
        have hmul := hp.mul_const (diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u))
        refine hmul.congr_deriv ?_
        have hne : (i : ℝ) + (j : ℝ) + 1 ≠ 0 := by positivity
        rw [Nat.add_sub_cancel]
        push_cast
        field_simp
      have h2 : HasDerivAt (fun x => ∑ j ∈ Finset.range n,
          (x ^ (n + j + 1) / ((j.factorial : ℝ) * (n + j + 1 : ℝ))) *
            (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 1)) *ᵥ u)))
          (∑ j ∈ Finset.range n,
            (s ^ (n + j) / (j.factorial : ℝ)) *
              (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 1)) *ᵥ u))) s := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        have hp := (hasDerivAt_pow (n + j + 1) s).div_const
          ((j.factorial : ℝ) * (n + j + 1 : ℝ))
        have hmul := hp.mul_const (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 1)) *ᵥ u))
        refine hmul.congr_deriv ?_
        have hne : (n : ℝ) + (j : ℝ) + 1 ≠ 0 := by positivity
        rw [Nat.add_sub_cancel]
        push_cast
        field_simp
      have h3 := ((hasDerivAt_const s (u ⬝ᵥ u)).sub h1).add (h2.const_mul (2 / (n.factorial : ℝ)))
      exact h3.congr_deriv (by ring)
    have hsplit : truncExp n s B =
        truncExp (n - 1) s B + (s ^ n / (n.factorial : ℝ)) • B ^ n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Nat.add_sub_cancel, truncExp_succ]
    have hsame :
        2 * ((truncExp n s B *ᵥ u) ⬝ᵥ (B *ᵥ (truncExp (n - 1) s B *ᵥ u))) =
        -(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (s ^ (i + j) / ((i.factorial : ℝ) * (j.factorial : ℝ))) *
              diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u)) +
         (2 / (n.factorial : ℝ)) * ∑ j ∈ Finset.range n,
            (s ^ (n + j) / (j.factorial : ℝ)) *
              (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 1)) *ᵥ u)) := by
      rw [hsplit, add_mulVec, add_dotProduct, smul_mulVec, smul_dotProduct, smul_eq_mul, mul_add]
      have hterm1 : 2 * ((truncExp (n - 1) s B *ᵥ u) ⬝ᵥ (B *ᵥ (truncExp (n - 1) s B *ᵥ u))) =
          -(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (s ^ (i + j) / ((i.factorial : ℝ) * (j.factorial : ℝ))) *
              diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u)) := by
        have hneg : 2 * ((truncExp (n - 1) s B *ᵥ u) ⬝ᵥ (B *ᵥ (truncExp (n - 1) s B *ᵥ u))) =
            -diss B (truncExp (n - 1) s B *ᵥ u) (truncExp (n - 1) s B *ᵥ u) := by
          rw [diss_self_eq]
          ring
        rw [hneg]
        congr 1
        have hrange : n - 1 + 1 = n := Nat.sub_add_cancel hn
        have hexp : truncExp (n - 1) s B *ᵥ u =
            ∑ i ∈ Finset.range n, (s ^ i / (i.factorial : ℝ)) • ((B ^ i) *ᵥ u) := by
          rw [truncExp, hrange, sum_mulVec]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_mulVec]
        rw [hexp, diss_sum_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [diss_sum_right]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [diss_smul_left, diss_smul_right, pow_add]
        ring
      have hterm2 : 2 * (s ^ n / (n.factorial : ℝ) *
            (((B ^ n) *ᵥ u) ⬝ᵥ (B *ᵥ (truncExp (n - 1) s B *ᵥ u)))) =
          (2 / (n.factorial : ℝ)) * ∑ j ∈ Finset.range n,
            (s ^ (n + j) / (j.factorial : ℝ)) *
              (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 1)) *ᵥ u)) := by
        have hrange : n - 1 + 1 = n := Nat.sub_add_cancel hn
        have hexp : B *ᵥ (truncExp (n - 1) s B *ᵥ u) =
            ∑ j ∈ Finset.range n, (s ^ j / (j.factorial : ℝ)) • ((B ^ (j + 1)) *ᵥ u) := by
          rw [truncExp, hrange, sum_mulVec, mulVec_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_mulVec, mulVec_smul, pow_succ', Matrix.mulVec_mulVec]
        rw [hexp, dotProduct_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dotProduct_smul, smul_eq_mul, pow_add]
        ring
      rw [hterm1, hterm2]
    have hdiff := hFderiv.sub hGderiv
    rw [hsame, sub_self] at hdiff
    exact hdiff.deriv
  have hdiff : Differentiable ℝ (fun s => F s - G s) := by
    intro s
    have hFdiff : DifferentiableAt ℝ F s := by
      have hsum : HasDerivAt (fun x => ∑ r : Fin d,
          (truncExp n x B *ᵥ u) r * (truncExp n x B *ᵥ u) r) _ s :=
        HasDerivAt.fun_sum fun r _ =>
          (hasDerivAt_truncExp_mulVec_coord n hn B u r s).mul
            (hasDerivAt_truncExp_mulVec_coord n hn B u r s)
      exact hsum.differentiableAt
    have hGdiff : DifferentiableAt ℝ G s := by
      have hg1 : DifferentiableAt ℝ (fun x => ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (x ^ (i + j + 1) / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ))) *
            diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u)) s :=
        DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
          (((differentiableAt_pow _).div_const _).mul_const _)
      have hg2 : DifferentiableAt ℝ (fun x => ∑ j ∈ Finset.range n,
          (x ^ (n + j + 1) / ((j.factorial : ℝ) * (n + j + 1 : ℝ))) *
            (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 1)) *ᵥ u))) s :=
        DifferentiableAt.fun_sum fun j _ =>
          (((differentiableAt_pow _).div_const _).mul_const _)
      exact ((differentiableAt_const _).sub hg1).add (hg2.const_mul _)
    exact hFdiff.sub hGdiff
  have hconst := is_const_of_deriv_eq_zero hdiff hderivEq 1 0
  simp only [hF0, hG0, sub_self] at hconst
  have hFG1 : F 1 = G 1 := sub_eq_zero.mp hconst
  simp only [F, G, one_pow] at hFG1
  linarith

/-! ### Section 3: Explicit constant `c_3 = 1` for `n = 3` over `ℝ` -/

private lemma truncExp_three_real {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hdiss : ∀ v, v ⬝ᵥ ((A + Aᵀ) *ᵥ v) ≤ 0) (t : ℝ) (ht : 0 ≤ t)
    (hb : ∀ v, t ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) ≤ v ⬝ᵥ v) (u : Fin d → ℝ) :
    (truncExp 3 t A *ᵥ u) ⬝ᵥ (truncExp 3 t A *ᵥ u) ≤ u ⬝ᵥ u := by
  let B : Matrix (Fin d) (Fin d) ℝ := t • A
  have hBdiss : ∀ v, v ⬝ᵥ ((B + Bᵀ) *ᵥ v) ≤ 0 := by
    intro v
    have h : v ⬝ᵥ ((B + Bᵀ) *ᵥ v) = t * (v ⬝ᵥ ((A + Aᵀ) *ᵥ v)) := by
      simp only [B, transpose_smul, ← smul_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [h]
    exact mul_nonpos_of_nonneg_of_nonpos ht (hdiss v)
  have hBnorm : ∀ v, (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ v ⬝ᵥ v := by
    intro v
    have h : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = t ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
      simp only [B, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [h]
    exact hb v
  rw [truncExp_scale]
  let w0 : Fin d → ℝ := u
  let w1 : Fin d → ℝ := B *ᵥ u
  let w2 : Fin d → ℝ := (B ^ 2) *ᵥ u
  let w3 : Fin d → ℝ := (B ^ 3) *ᵥ u
  have hBw0 : B *ᵥ w0 = w1 := rfl
  have hBw1 : B *ᵥ w1 = w2 := by simp [w1, w2, pow_two, Matrix.mulVec_mulVec]
  have hBw2 : B *ᵥ w2 = w3 := by simp [w2, w3, pow_succ', Matrix.mulVec_mulVec]
  have hp3 : truncExp 3 1 B *ᵥ u = w0 + w1 + (1 / 2 : ℝ) • w2 + (1 / 6 : ℝ) • w3 := by
    simp only [truncExp, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      one_pow, Nat.factorial, Nat.cast_one, div_one, pow_zero, one_smul, pow_one, Nat.cast_mul,
      add_mulVec, one_mulVec, smul_mulVec, w0, w1, w2, w3]
    norm_num
  have h1 : 0 ≤ diss B (w0 + (1 / 2 : ℝ) • w1 + (1 / 6 : ℝ) • w2)
      (w0 + (1 / 2 : ℝ) • w1 + (1 / 6 : ℝ) • w2) := diss_nonneg hBdiss _
  have h2 : 0 ≤ diss B (w1 + w2) (w1 + w2) := diss_nonneg hBdiss _
  have h3 : 0 ≤ (w2 + w3) ⬝ᵥ (w2 + w3) := dotProduct_self_nonneg _
  have h4 : 0 ≤ w2 ⬝ᵥ w2 - w3 ⬝ᵥ w3 := by
    have := hBnorm w2
    rw [hBw2] at this
    linarith
  have hid :
      u ⬝ᵥ u - (truncExp 3 1 B *ᵥ u) ⬝ᵥ (truncExp 3 1 B *ᵥ u) =
        diss B (w0 + (1 / 2 : ℝ) • w1 + (1 / 6 : ℝ) • w2)
          (w0 + (1 / 2 : ℝ) • w1 + (1 / 6 : ℝ) • w2) +
        (1 / 12 : ℝ) * diss B (w1 + w2) (w1 + w2) +
        (1 / 36 : ℝ) * ((w2 + w3) ⬝ᵥ (w2 + w3)) +
        (1 / 18 : ℝ) * (w2 ⬝ᵥ w2 - w3 ⬝ᵥ w3) := by
    rw [hp3]
    simp only [diss_eq_neg_ip, mulVec_add, mulVec_smul, hBw0, hBw1, hBw2, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm w1 w0, dotProduct_comm w2 w0, dotProduct_comm w3 w0,
      dotProduct_comm w2 w1, dotProduct_comm w3 w1, dotProduct_comm w3 w2]
    ring
  linarith

/-! ### Section 4: Positive definiteness of the Hilbert matrix and strong stability for `n % 4 = 3` -/

private noncomputable def hilbertMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => 1 / ((i : ℝ) + (j : ℝ) + 1)

private lemma hilbertMat_isHermitian (m : ℕ) : (hilbertMat m).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, hilbertMat, Matrix.of_apply]
  ring

private lemma hilbertMat_quad_eq_integral (m : ℕ) (x : Fin m → ℝ) :
    x ⬝ᵥ (hilbertMat m *ᵥ x) =
      ∫ s in (0 : ℝ)..1, (∑ i : Fin m, x i * s ^ (i : ℕ)) ^ 2 := by
  have hsq : ∀ s : ℝ, (∑ i : Fin m, x i * s ^ (i : ℕ)) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, (x i * x j) * s ^ ((i : ℕ) + (j : ℕ)) := by
    intro s
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  simp_rw [hsq]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [dotProduct, mulVec, hilbertMat, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
      push_cast
      ring
    · intro j _
      exact ((continuous_pow _).const_mul _).intervalIntegrable 0 1
  · intro i _
    exact (continuous_finsetSum _ fun j _ =>
      (continuous_pow _).const_mul _).intervalIntegrable 0 1

private lemma hilbertMat_posDef (m : ℕ) : (hilbertMat m).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hilbertMat_isHermitian m, fun x hx => ?_⟩
  simp only [star_trivial]
  rw [hilbertMat_quad_eq_integral]
  let p : Polynomial ℝ := ∑ i : Fin m, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)
  have hp_eval : ∀ s : ℝ, p.eval s = ∑ i : Fin m, x i * s ^ (i : ℕ) := by
    intro s
    simp [p, Polynomial.eval_finsetSum]
  have hp_ne : p ≠ 0 := by
    intro hp0
    apply hx
    funext i
    have hc := congrArg (fun q : Polynomial ℝ => q.coeff (i : ℕ)) hp0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single i] at hc
    · simpa using hc
    · intro j _ hji
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
      simp [hne]
    · simp
  have hex : ∃ s₀ ∈ Set.Icc (0 : ℝ) 1, 0 < (∑ i : Fin m, x i * s₀ ^ (i : ℕ)) ^ 2 := by
    have hinf : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
    have hfin : {s : ℝ | p.eval s = 0}.Finite := by
      refine (p.roots.toFinset.finite_toSet).subset ?_
      intro s hs
      simp only [Set.mem_ofPred_eq] at hs
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
      exact hs
    obtain ⟨s₀, hs₀Icc, hs₀ne⟩ := (hinf.sdiff hfin).nonempty
    refine ⟨s₀, hs₀Icc, ?_⟩
    rw [← hp_eval]
    exact sq_pos_of_ne_zero hs₀ne
  obtain ⟨s₀, hs₀Icc, hs₀pos⟩ := hex
  have hcont : ContinuousOn (fun s : ℝ => (∑ i : Fin m, x i * s ^ (i : ℕ)) ^ 2)
      (Set.Icc 0 1) :=
    ((continuous_finsetSum _ fun i _ =>
      (continuous_pow _).const_mul _).pow 2).continuousOn
  exact intervalIntegral.integral_pos (by norm_num) hcont (fun s _ => sq_nonneg _)
    ⟨s₀, hs₀Icc, hs₀pos⟩

private lemma hilbert_diss_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    ∃ ε > (0 : ℝ), ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ),
      (∀ v, v ⬝ᵥ ((B + Bᵀ) *ᵥ v) ≤ 0) →
      ∀ w : Fin m → (Fin d → ℝ),
        ε * ∑ i : Fin m, diss B (w i) (w i) ≤
          ∑ i : Fin m, ∑ j : Fin m,
            (1 / ((i : ℝ) + (j : ℝ) + 1)) * diss B (w i) (w j) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hpd := hilbertMat_posDef m
  have hh := hilbertMat_isHermitian m
  let ev : Fin m → ℝ := hh.eigenvalues
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty ev
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    intro r _
    exact hpd.eigenvalues_pos r
  have hε_le : ∀ r : Fin m, ε ≤ ev r := fun r => Finset.inf'_le ev (Finset.mem_univ r)
  refine ⟨ε, hε_pos, fun d B hdiss w => ?_⟩
  let U : Matrix (Fin m) (Fin m) ℝ := hh.eigenvectorUnitary
  have hU_mul : U * Uᵀ = 1 := by
    have hmem : U * star U = 1 := Unitary.coe_mul_star_self hh.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hmem
  have hspec : hilbertMat m = U * diagonal ev * Uᵀ := by
    have hs := hh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, ev, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Function.comp_def, RCLike.ofReal_real_eq_id] using hs
  have hentry : ∀ i j : Fin m,
      (1 / ((i : ℝ) + (j : ℝ) + 1)) - (if i = j then ε else 0) =
        ∑ r : Fin m, (ev r - ε) * U i r * U j r := by
    intro i j
    have h1 : (hilbertMat m) i j = ∑ r : Fin m, ev r * U i r * U j r := by
      rw [hspec, Matrix.mul_apply]
      simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, transpose_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    have h2 : (if i = j then ε else 0) = ∑ r : Fin m, ε * U i r * U j r := by
      have hUU : (U * Uᵀ) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j :=
        congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hU_mul
      rw [Matrix.mul_apply, one_apply] at hUU
      have hmul := congrArg (fun z : ℝ => ε * z) hUU
      simp only [transpose_apply, Finset.mul_sum, mul_ite, mul_one, mul_zero] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    change (hilbertMat m) i j - (if i = j then ε else 0) = _
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have hnonneg :
      0 ≤ ∑ r : Fin m, (ev r - ε) * diss B (∑ i : Fin m, U i r • w i)
        (∑ j : Fin m, U j r • w j) := by
    refine Finset.sum_nonneg fun r _ => mul_nonneg (sub_nonneg.mpr (hε_le r)) (diss_nonneg hdiss _)
  have hexpand :
      ∑ r : Fin m, (ev r - ε) * diss B (∑ i : Fin m, U i r • w i)
          (∑ j : Fin m, U j r • w j) =
        (∑ i : Fin m, ∑ j : Fin m,
          (1 / ((i : ℝ) + (j : ℝ) + 1)) * diss B (w i) (w j)) -
        ε * ∑ i : Fin m, diss B (w i) (w i) := by
    have hL :
        ∑ r : Fin m, (ev r - ε) * diss B (∑ i : Fin m, U i r • w i)
            (∑ j : Fin m, U j r • w j) =
          ∑ i : Fin m, ∑ j : Fin m,
            (∑ r : Fin m, (ev r - ε) * U i r * U j r) * diss B (w i) (w j) := by
      simp_rw [diss_sum_left, diss_sum_right, diss_smul_left, diss_smul_right, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hL]
    simp_rw [← hentry, sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji.symm]
    · simp
  linarith

private lemma hilbert_factorial_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    ∃ ε > (0 : ℝ), ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ),
      (∀ v, v ⬝ᵥ ((B + Bᵀ) *ᵥ v) ≤ 0) →
      ∀ u : Fin d → ℝ,
        ε * ∑ i ∈ Finset.range m, diss B ((B ^ i) *ᵥ u) ((B ^ i) *ᵥ u) ≤
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            (1 / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ))) *
              diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u) := by
  obtain ⟨ε₀, hε₀, hhilb⟩ := hilbert_diss_lower_bound m hm
  let facMax : ℝ := (m.factorial : ℝ) ^ 2
  have hfacMax_pos : 0 < facMax := by positivity
  refine ⟨ε₀ / facMax, div_pos hε₀ hfacMax_pos, fun d B hdiss u => ?_⟩
  let w : Fin m → (Fin d → ℝ) := fun i => (1 / ((i : ℕ).factorial : ℝ)) • ((B ^ (i : ℕ)) *ᵥ u)
  have h1 := hhilb d B hdiss w
  have hR : ∑ i : Fin m, ∑ j : Fin m,
        (1 / ((i : ℝ) + (j : ℝ) + 1)) * diss B (w i) (w j) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        (1 / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ))) *
          diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w, diss_smul_left, diss_smul_right]
    field_simp
  have hL : (ε₀ / facMax) * ∑ i ∈ Finset.range m, diss B ((B ^ i) *ᵥ u) ((B ^ i) *ᵥ u) ≤
      ε₀ * ∑ i : Fin m, diss B (w i) (w i) := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [w, diss_smul_left, diss_smul_right]
    have hfac_le : ((i : ℕ).factorial : ℝ) ≤ (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (le_of_lt i.isLt)
    have hfac_pos : 0 < ((i : ℕ).factorial : ℝ) := by positivity
    have hsq_le : ((i : ℕ).factorial : ℝ) ^ 2 ≤ facMax := by
      exact pow_le_pow_left₀ (le_of_lt hfac_pos) hfac_le 2
    have hinv : 1 / facMax ≤ 1 / ((i : ℕ).factorial : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hfac_pos) hsq_le
    have hd_nn : 0 ≤ diss B ((B ^ (i : ℕ)) *ᵥ u) ((B ^ (i : ℕ)) *ᵥ u) := diss_nonneg hdiss _
    have hcoeff : ε₀ / facMax ≤ ε₀ * (1 / ((i : ℕ).factorial : ℝ) * (1 / ((i : ℕ).factorial : ℝ))) := by
      have hsq : 1 / ((i : ℕ).factorial : ℝ) * (1 / ((i : ℕ).factorial : ℝ)) =
          1 / ((i : ℕ).factorial : ℝ) ^ 2 := by ring
      rw [hsq, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (le_of_lt hε₀)
    have := mul_le_mul_of_nonneg_right hcoeff hd_nn
    linarith
  linarith

private lemma abs_diss_cross_bound {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (i j : ℕ) (hmax : m ≤ max i j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (c : ℝ),
      (∀ v, v ⬝ᵥ ((B + Bᵀ) *ᵥ v) ≤ 0) →
      0 < c → c ≤ 1 →
      (∀ v, (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)) →
      ∀ u : Fin d → ℝ,
        |diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u)| ≤
          δ * (∑ r ∈ Finset.range m, diss B ((B ^ r) *ᵥ u) ((B ^ r) *ᵥ u)) +
            K * c * (((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u)) := by
  have helper : ∀ (a b : ℕ), m ≤ a →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (c : ℝ),
        (∀ v, v ⬝ᵥ ((B + Bᵀ) *ᵥ v) ≤ 0) →
        0 < c → c ≤ 1 →
        (∀ v, (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)) →
        ∀ u : Fin d → ℝ,
          |diss B ((B ^ a) *ᵥ u) ((B ^ b) *ᵥ u)| ≤
            δ * (∑ r ∈ Finset.range m, diss B ((B ^ r) *ᵥ u) ((B ^ r) *ᵥ u)) +
              K * c * (((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u)) := by
    intro a b ha
    by_cases hb : m ≤ b
    · refine ⟨2, by norm_num, fun d B c hdiss hc hc1 hbn u => ?_⟩
      have ham := abs_diss_le hdiss (α := 1) one_pos ((B ^ a) *ᵥ u) ((B ^ b) *ᵥ u)
      have hda : diss B ((B ^ a) *ᵥ u) ((B ^ a) *ᵥ u) ≤
          2 * c * (((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u)) := by
        have h1 := diss_self_le_of_bound hc (hbn ((B ^ a) *ᵥ u))
        have h2 := pow_mulVec_bound hbn u a m ha
        have hcpow : c ^ (2 * (a - m)) ≤ 1 := pow_le_one₀ (le_of_lt hc) hc1
        have hnn : 0 ≤ ((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u) := dotProduct_self_nonneg _
        have h2' : ((B ^ a) *ᵥ u) ⬝ᵥ ((B ^ a) *ᵥ u) ≤ ((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u) := by
          nlinarith
        nlinarith
      have hdb : diss B ((B ^ b) *ᵥ u) ((B ^ b) *ᵥ u) ≤
          2 * c * (((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u)) := by
        have h1 := diss_self_le_of_bound hc (hbn ((B ^ b) *ᵥ u))
        have h2 := pow_mulVec_bound hbn u b m hb
        have hcpow : c ^ (2 * (b - m)) ≤ 1 := pow_le_one₀ (le_of_lt hc) hc1
        have hnn : 0 ≤ ((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u) := dotProduct_self_nonneg _
        have h2' : ((B ^ b) *ᵥ u) ⬝ᵥ ((B ^ b) *ᵥ u) ≤ ((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u) := by
          nlinarith
        nlinarith
      have hsum_nn : 0 ≤ ∑ r ∈ Finset.range m, diss B ((B ^ r) *ᵥ u) ((B ^ r) *ᵥ u) :=
        Finset.sum_nonneg fun r _ => diss_nonneg hdiss _
      nlinarith
    · have hblt : b < m := Nat.lt_of_not_ge hb
      refine ⟨1 / (2 * δ), by positivity, fun d B c hdiss hc hc1 hbn u => ?_⟩
      have ham := abs_diss_le hdiss (α := 2 * δ) (by positivity) ((B ^ b) *ᵥ u) ((B ^ a) *ᵥ u)
      rw [diss_symm] at ham
      have hda : diss B ((B ^ a) *ᵥ u) ((B ^ a) *ᵥ u) ≤
          2 * c * (((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u)) := by
        have h1 := diss_self_le_of_bound hc (hbn ((B ^ a) *ᵥ u))
        have h2 := pow_mulVec_bound hbn u a m ha
        have hcpow : c ^ (2 * (a - m)) ≤ 1 := pow_le_one₀ (le_of_lt hc) hc1
        have hnn : 0 ≤ ((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u) := dotProduct_self_nonneg _
        have h2' : ((B ^ a) *ᵥ u) ⬝ᵥ ((B ^ a) *ᵥ u) ≤ ((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u) := by
          nlinarith
        nlinarith
      have hmem : diss B ((B ^ b) *ᵥ u) ((B ^ b) *ᵥ u) ≤
          ∑ r ∈ Finset.range m, diss B ((B ^ r) *ᵥ u) ((B ^ r) *ᵥ u) :=
        Finset.single_le_sum (f := fun r => diss B ((B ^ r) *ᵥ u) ((B ^ r) *ᵥ u))
          (fun r _ => diss_nonneg hdiss _) (Finset.mem_range.mpr hblt)
      have hcoeff1 : 2 * δ / 2 = δ := by ring
      have hcoeff2 : 1 / (2 * (2 * δ)) * (2 * c) = 1 / (2 * δ) * c := by
        field_simp
      have hpos2 : 0 ≤ 1 / (2 * (2 * δ)) := by positivity
      have hterm2 := mul_le_mul_of_nonneg_left hda hpos2
      have hterm1 := mul_le_mul_of_nonneg_left hmem (le_of_lt hδ)
      have hterm2' : 1 / (2 * (2 * δ)) * diss B ((B ^ a) *ᵥ u) ((B ^ a) *ᵥ u) ≤
          1 / (2 * δ) * c * (((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u)) := by
        calc 1 / (2 * (2 * δ)) * diss B ((B ^ a) *ᵥ u) ((B ^ a) *ᵥ u)
            ≤ 1 / (2 * (2 * δ)) * (2 * c * (((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u))) := hterm2
          _ = (1 / (2 * (2 * δ)) * (2 * c)) * (((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u)) := by ring
          _ = 1 / (2 * δ) * c * (((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u)) := by rw [hcoeff2]
      rw [hcoeff1] at ham
      linarith [ham, hterm1, hterm2']
  rcases le_max_iff.mp hmax with hi | hj
  · exact helper i j hi
  · obtain ⟨K, hK, hbound⟩ := helper j i hj
    refine ⟨K, hK, fun d B c hdiss hc hc1 hbn u => ?_⟩
    rw [diss_symm]
    exact hbound d B c hdiss hc hc1 hbn u

private lemma abs_ip_pow_bound (m : ℕ) :
    ∀ (gap : ℕ) (a b : ℕ), a - b = gap → b ≤ a → 2 * m + 1 ≤ a + b →
    ∀ (δ : ℝ), 0 < δ →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (c : ℝ),
      (∀ v, v ⬝ᵥ ((B + Bᵀ) *ᵥ v) ≤ 0) →
      0 < c → c ≤ 1 →
      (∀ v, (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)) →
      ∀ u : Fin d → ℝ,
        |((B ^ a) *ᵥ u) ⬝ᵥ ((B ^ b) *ᵥ u)| ≤
          δ * (∑ r ∈ Finset.range m, diss B ((B ^ r) *ᵥ u) ((B ^ r) *ᵥ u)) +
            K * c * (((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u)) := by
  intro gap
  induction gap using Nat.strong_induction_on with
  | _ gap ih =>
    intro a b hgap hba hsum δ hδ
    match gap with
    | 0 =>
      have hab : a = b := by omega
      subst hab
      have hma : m + 1 ≤ a := by omega
      refine ⟨1, by norm_num, fun d B c hdiss hc hc1 hbn u => ?_⟩
      have hnn := dotProduct_self_nonneg ((B ^ a) *ᵥ u)
      rw [abs_of_nonneg hnn]
      have hpow := pow_mulVec_bound hbn u a m (by omega)
      have hcpow : c ^ (2 * (a - m)) ≤ c := by
        have hexp : 1 ≤ 2 * (a - m) := by omega
        calc c ^ (2 * (a - m)) ≤ c ^ 1 := pow_le_pow_of_le_one (le_of_lt hc) hc1 hexp
          _ = c := pow_one c
      have hmnn := dotProduct_self_nonneg ((B ^ m) *ᵥ u)
      have hsum_nn : 0 ≤ ∑ r ∈ Finset.range m, diss B ((B ^ r) *ᵥ u) ((B ^ r) *ᵥ u) :=
        Finset.sum_nonneg fun r _ => diss_nonneg hdiss _
      nlinarith
    | 1 =>
      have hab : a = b + 1 := by omega
      subst hab
      have hmb : m ≤ b := by omega
      refine ⟨1, by norm_num, fun d B c hdiss hc hc1 hbn u => ?_⟩
      rw [ip_succ_self]
      have hdb_nn := diss_nonneg hdiss ((B ^ b) *ᵥ u)
      rw [abs_of_nonpos (by linarith)]
      have h1 := diss_self_le_of_bound hc (hbn ((B ^ b) *ᵥ u))
      have h2 := pow_mulVec_bound hbn u b m hmb
      have hcpow : c ^ (2 * (b - m)) ≤ 1 := pow_le_one₀ (le_of_lt hc) hc1
      have hmnn := dotProduct_self_nonneg ((B ^ m) *ᵥ u)
      have h2' : ((B ^ b) *ᵥ u) ⬝ᵥ ((B ^ b) *ᵥ u) ≤ ((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u) := by
        nlinarith
      have hsum_nn : 0 ≤ ∑ r ∈ Finset.range m, diss B ((B ^ r) *ᵥ u) ((B ^ r) *ᵥ u) :=
        Finset.sum_nonneg fun r _ => diss_nonneg hdiss _
      nlinarith
    | gap' + 2 =>
      have ha1 : a = (a - 1) + 1 := by omega
      have hih := ih gap' (by omega) (a - 1) (b + 1) (by omega) (by omega) (by omega)
        (δ / 2) (by positivity)
      obtain ⟨K1, hK1, hb1⟩ := hih
      have hcross := abs_diss_cross_bound (m := m) (δ := δ / 2) (by positivity)
        (a - 1) b (by omega)
      obtain ⟨K2, hK2, hb2⟩ := hcross
      refine ⟨K1 + K2, by linarith, fun d B c hdiss hc hc1 hbn u => ?_⟩
      have hstep : ((B ^ a) *ᵥ u) ⬝ᵥ ((B ^ b) *ᵥ u) =
          -(((B ^ (a - 1)) *ᵥ u) ⬝ᵥ ((B ^ (b + 1)) *ᵥ u)) -
            diss B ((B ^ (a - 1)) *ᵥ u) ((B ^ b) *ᵥ u) := by
        conv_lhs => rw [ha1]
        exact ip_step B u (a - 1) b
      rw [hstep]
      have htri : |-(((B ^ (a - 1)) *ᵥ u) ⬝ᵥ ((B ^ (b + 1)) *ᵥ u)) -
            diss B ((B ^ (a - 1)) *ᵥ u) ((B ^ b) *ᵥ u)| ≤
          |((B ^ (a - 1)) *ᵥ u) ⬝ᵥ ((B ^ (b + 1)) *ᵥ u)| +
            |diss B ((B ^ (a - 1)) *ᵥ u) ((B ^ b) *ᵥ u)| := by
        have := abs_add_le (-(((B ^ (a - 1)) *ᵥ u) ⬝ᵥ ((B ^ (b + 1)) *ᵥ u)))
          (-diss B ((B ^ (a - 1)) *ᵥ u) ((B ^ b) *ᵥ u))
        simpa [sub_eq_add_neg, abs_neg] using this
      have h1 := hb1 d B c hdiss hc hc1 hbn u
      have h2 := hb2 d B c hdiss hc hc1 hbn u
      linarith

private lemma ip_reduce_steps {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    ∀ (s a b : ℕ), s ≤ a →
      ((B ^ a) *ᵥ u) ⬝ᵥ ((B ^ b) *ᵥ u) =
        (-1 : ℝ) ^ s * (((B ^ (a - s)) *ᵥ u) ⬝ᵥ ((B ^ (b + s)) *ᵥ u)) +
        ∑ t ∈ Finset.range s, (-1 : ℝ) ^ (t + 1) *
          diss B ((B ^ (a - 1 - t)) *ᵥ u) ((B ^ (b + t)) *ᵥ u) := by
  intro s
  induction s with
  | zero => intro a b _; simp
  | succ s ih =>
    intro a b hsa
    have h1 := ih a b (by omega)
    rw [h1, Finset.sum_range_succ]
    have ha_sub : a - s = (a - (s + 1)) + 1 := by omega
    have hstep : ((B ^ (a - s)) *ᵥ u) ⬝ᵥ ((B ^ (b + s)) *ᵥ u) =
        -(((B ^ (a - (s + 1))) *ᵥ u) ⬝ᵥ ((B ^ (b + (s + 1))) *ᵥ u)) -
          diss B ((B ^ (a - (s + 1))) *ᵥ u) ((B ^ (b + s)) *ᵥ u) := by
      conv_lhs => rw [ha_sub]
      have hadd : b + (s + 1) = (b + s) + 1 := by omega
      rw [hadd]
      exact ip_step B u (a - (s + 1)) (b + s)
    have hidx : a - 1 - s = a - (s + 1) := by omega
    rw [hstep, hidx, pow_succ]
    ring

private lemma strongly_stable_mod4_eq_3 (r : ℕ) :
    ∃ c > (0 : ℝ),
      ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ), (∀ v, v ⬝ᵥ ((A + Aᵀ) *ᵥ v) ≤ 0) →
        ∀ t : ℝ, 0 ≤ t → (∀ v, t ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) ≤ c ^ 2 * (v ⬝ᵥ v)) →
          ∀ v, (truncExp (4 * r + 3) t A *ᵥ v) ⬝ᵥ (truncExp (4 * r + 3) t A *ᵥ v) ≤ v ⬝ᵥ v := by
  let m : ℕ := 2 * r + 2
  let n : ℕ := 4 * r + 3
  have hn_eq : n = 2 * m - 1 := by omega
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨ε, hε, hhilb⟩ := hilbert_factorial_lower_bound m hm1
  -- Total count of cross terms to absorb into `ε`:
  -- Term 1 off-block: at most `n * n` pairs; Term 2 j=0: `m - 1` terms; Term 2 j>=1: `n - 1` terms.
  let Ntot : ℕ := n * n + (m - 1) + (n - 1) + 1
  have hNtot_pos : (0 : ℝ) < (Ntot : ℝ) := by positivity
  let δ : ℝ := ε / (Ntot : ℝ)
  have hδ : 0 < δ := div_pos hε hNtot_pos
  -- Bound each off-block pair `(i, j)` in Term 1 with weight `w1 i j`
  let w1 : ℕ → ℕ → ℝ := fun i j => 1 / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ))
  have hw1_pos : ∀ i j, 0 < w1 i j := fun i j => by unfold w1; positivity
  -- Collect K bounds for all three finite families using Classical.choose
  have hT1 : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, m ≤ max i j →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (c : ℝ),
        (∀ v, v ⬝ᵥ ((B + Bᵀ) *ᵥ v) ≤ 0) → 0 < c → c ≤ 1 →
        (∀ v, (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)) → ∀ u : Fin d → ℝ,
        w1 i j * |diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u)| ≤
          δ * (∑ k ∈ Finset.range m, diss B ((B ^ k) *ᵥ u) ((B ^ k) *ᵥ u)) +
            K * c * (((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u)) := by
    intro i _ j _ hmax
    obtain ⟨K, hK, hb⟩ := abs_diss_cross_bound (m := m) (δ := δ / w1 i j)
      (div_pos hδ (hw1_pos i j)) i j hmax
    refine ⟨w1 i j * K, mul_nonneg (le_of_lt (hw1_pos i j)) hK,
      fun d B c hdiss hc hc1 hbn u => ?_⟩
    have hmul := mul_le_mul_of_nonneg_left (hb d B c hdiss hc hc1 hbn u) (le_of_lt (hw1_pos i j))
    have hcancel : w1 i j * (δ / w1 i j) = δ := mul_div_cancel₀ δ (ne_of_gt (hw1_pos i j))
    rw [mul_add, ← mul_assoc, hcancel, ← mul_assoc, ← mul_assoc] at hmul
    exact hmul
  -- Bound the `m - 1` dissipation terms from `j = 0` of Term 2
  let w20 : ℝ := 2 / ((n + 1).factorial : ℝ)
  have hw20_pos : 0 < w20 := by unfold w20; positivity
  have hT20 : ∀ k ∈ Finset.range (m - 1),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (c : ℝ),
        (∀ v, v ⬝ᵥ ((B + Bᵀ) *ᵥ v) ≤ 0) → 0 < c → c ≤ 1 →
        (∀ v, (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)) → ∀ u : Fin d → ℝ,
        w20 * |diss B ((B ^ (n - 1 - k)) *ᵥ u) ((B ^ (1 + k)) *ᵥ u)| ≤
          δ * (∑ idx ∈ Finset.range m, diss B ((B ^ idx) *ᵥ u) ((B ^ idx) *ᵥ u)) +
            K * c * (((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u)) := by
    intro k hk
    have hklt : k < m - 1 := Finset.mem_range.mp hk
    have hmax : m ≤ max (n - 1 - k) (1 + k) := by omega
    obtain ⟨K, hK, hb⟩ := abs_diss_cross_bound (m := m) (δ := δ / w20)
      (div_pos hδ hw20_pos) (n - 1 - k) (1 + k) hmax
    refine ⟨w20 * K, mul_nonneg (le_of_lt hw20_pos) hK, fun d B c hdiss hc hc1 hbn u => ?_⟩
    have hmul := mul_le_mul_of_nonneg_left (hb d B c hdiss hc hc1 hbn u) (le_of_lt hw20_pos)
    have hcancel : w20 * (δ / w20) = δ := mul_div_cancel₀ δ (ne_of_gt hw20_pos)
    rw [mul_add, ← mul_assoc, hcancel, ← mul_assoc, ← mul_assoc] at hmul
    exact hmul
  -- Bound the `j ≥ 1` terms of Term 2
  let w2 : ℕ → ℝ := fun j => (2 / (n.factorial : ℝ)) * (1 / ((j.factorial : ℝ) * (n + j + 1 : ℝ)))
  have hw2_pos : ∀ j, 0 < w2 j := fun j => by unfold w2; positivity
  have hT2j : ∀ j ∈ Finset.range (n - 1),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (c : ℝ),
        (∀ v, v ⬝ᵥ ((B + Bᵀ) *ᵥ v) ≤ 0) → 0 < c → c ≤ 1 →
        (∀ v, (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)) → ∀ u : Fin d → ℝ,
        w2 (j + 1) * |((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 2)) *ᵥ u)| ≤
          δ * (∑ idx ∈ Finset.range m, diss B ((B ^ idx) *ᵥ u) ((B ^ idx) *ᵥ u)) +
            K * c * (((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u)) := by
    intro j hj
    have hjlt : j < n - 1 := Finset.mem_range.mp hj
    have hle : j + 2 ≤ n := by omega
    have hsum : 2 * m + 1 ≤ n + (j + 2) := by omega
    obtain ⟨K, hK, hb⟩ := abs_ip_pow_bound m (n - (j + 2)) n (j + 2) rfl hle hsum
      (δ / w2 (j + 1)) (div_pos hδ (hw2_pos (j + 1)))
    refine ⟨w2 (j + 1) * K, mul_nonneg (le_of_lt (hw2_pos (j + 1))) hK,
      fun d B c hdiss hc hc1 hbn u => ?_⟩
    have hmul := mul_le_mul_of_nonneg_left (hb d B c hdiss hc hc1 hbn u)
      (le_of_lt (hw2_pos (j + 1)))
    have hcancel : w2 (j + 1) * (δ / w2 (j + 1)) = δ :=
      mul_div_cancel₀ δ (ne_of_gt (hw2_pos (j + 1)))
    rw [mul_add, ← mul_assoc, hcancel, ← mul_assoc, ← mul_assoc] at hmul
    exact hmul
  -- Extract total constant `Ktot` by summing chosen constants
  let K1 : ℕ → ℕ → ℝ := fun i j =>
    if h : i ∈ Finset.range n ∧ j ∈ Finset.range n ∧ m ≤ max i j then
      Classical.choose (hT1 i h.1 j h.2.1 h.2.2)
    else 0
  let K20 : ℕ → ℝ := fun k =>
    if h : k ∈ Finset.range (m - 1) then Classical.choose (hT20 k h) else 0
  let K2j : ℕ → ℝ := fun j =>
    if h : j ∈ Finset.range (n - 1) then Classical.choose (hT2j j h) else 0
  let Ktot : ℝ :=
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, K1 i j) +
    (∑ k ∈ Finset.range (m - 1), K20 k) +
    (∑ j ∈ Finset.range (n - 1), K2j j)
  have hKtot_nn : 0 ≤ Ktot := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      dsimp only [K1]
      split_ifs with h
      · exact (Classical.choose_spec (hT1 i h.1 j h.2.1 h.2.2)).1
      · exact le_rfl
    · refine Finset.sum_nonneg fun k hk => ?_
      dsimp only [K20]
      rw [dif_pos hk]
      exact (Classical.choose_spec (hT20 k hk)).1
    · refine Finset.sum_nonneg fun j hj => ?_
      dsimp only [K2j]
      rw [dif_pos hj]
      exact (Classical.choose_spec (hT2j j hj)).1
  let c : ℝ := min 1 (w20 / (Ktot + 1))
  have hc_pos : 0 < c := lt_min one_pos (div_pos hw20_pos (by linarith))
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hKc : Ktot * c ≤ w20 := by
    have hc2 : c ≤ w20 / (Ktot + 1) := min_le_right _ _
    have hmul : Ktot * c ≤ Ktot * (w20 / (Ktot + 1)) := mul_le_mul_of_nonneg_left hc2 hKtot_nn
    have hfrac : Ktot * (w20 / (Ktot + 1)) ≤ w20 := by
      have hpos : 0 < Ktot + 1 := by linarith
      rw [mul_div_assoc', div_le_iff₀ hpos]
      nlinarith
    linarith
  refine ⟨c, hc_pos, fun d A hdiss t ht htb u => ?_⟩
  let B : Matrix (Fin d) (Fin d) ℝ := t • A
  have hBdiss : ∀ v, v ⬝ᵥ ((B + Bᵀ) *ᵥ v) ≤ 0 := by
    intro v
    have h : v ⬝ᵥ ((B + Bᵀ) *ᵥ v) = t * (v ⬝ᵥ ((A + Aᵀ) *ᵥ v)) := by
      simp only [B, transpose_smul, ← smul_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [h]
    exact mul_nonpos_of_nonneg_of_nonpos ht (hdiss v)
  have hBnorm : ∀ v, (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v) := by
    intro v
    have h : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = t ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
      simp only [B, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [h]
    exact htb v
  change (truncExp n t A *ᵥ u) ⬝ᵥ (truncExp n t A *ᵥ u) ≤ u ⬝ᵥ u
  rw [truncExp_scale]
  have hid := energy_identity n hn1 B u
  -- Let `S = ∑ idx ∈ Finset.range m, diss B (B^idx *ᵥ u) (B^idx *ᵥ u)` and `M = ||B^m u||^2`.
  let S : ℝ := ∑ idx ∈ Finset.range m, diss B ((B ^ idx) *ᵥ u) ((B ^ idx) *ᵥ u)
  let M : ℝ := ((B ^ m) *ᵥ u) ⬝ᵥ ((B ^ m) *ᵥ u)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun idx _ => diss_nonneg hBdiss _
  have hM_nn : 0 ≤ M := dotProduct_self_nonneg _
  -- Split Term 1 into block `(i < m ∧ j < m)` and off-block `(m ≤ max i j)`
  have hTerm1 :
      -(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          w1 i j * diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u)) ≤
        -ε * S +
          ((n * n : ℕ) : ℝ) * δ * S +
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, K1 i j) * c * M := by
    have hsplit :
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            w1 i j * diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u) =
          (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            w1 i j * diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u)) +
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            if m ≤ max i j then w1 i j * diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u) else 0 := by
      have hmn : m ≤ n := by omega
      have hblock :
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
              w1 i j * diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u) =
            ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
              if ¬ m ≤ max i j then w1 i j * diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u) else 0 := by
        symm
        rw [← Finset.sum_subset (Finset.range_mono hmn)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have him : i < m := Finset.mem_range.mp hi
          rw [← Finset.sum_subset (Finset.range_mono hmn)]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hjm : j < m := Finset.mem_range.mp hj
            have hnot : ¬ m ≤ max i j := by omega
            simp [hnot]
          · intro j _ hjm
            have hge : m ≤ max i j := by simp only [Finset.mem_range] at hjm; omega
            simp [hge]
        · intro i _ him
          refine Finset.sum_eq_zero fun j _ => ?_
          have hge : m ≤ max i j := by simp only [Finset.mem_range] at him; omega
          simp [hge]
      rw [hblock, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : m ≤ max i j <;> simp [h]
    have hlow := hhilb d B hBdiss u
    have hoff :
        -(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            if m ≤ max i j then w1 i j * diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u) else 0) ≤
          ((n * n : ℕ) : ℝ) * δ * S +
            (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, K1 i j) * c * M := by
      have h1 :
          -(∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
              if m ≤ max i j then w1 i j * diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u) else 0) ≤
            ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
              (δ * S + K1 i j * c * M) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j hj => ?_
        by_cases hmax : m ≤ max i j
        · simp only [if_pos hmax]
          have hK1eq : K1 i j = Classical.choose (hT1 i hi j hj hmax) := dif_pos ⟨hi, hj, hmax⟩
          have hspec := (Classical.choose_spec (hT1 i hi j hj hmax)).2 d B c hBdiss hc_pos hc_le1
            hBnorm u
          rw [← hK1eq] at hspec
          have habs : -(w1 i j * diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u)) ≤
              w1 i j * |diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u)| := by
            have := neg_le_abs (diss B ((B ^ i) *ᵥ u) ((B ^ j) *ᵥ u))
            have hpos := le_of_lt (hw1_pos i j)
            nlinarith
          linarith
        · simp only [if_neg hmax, neg_zero]
          have hK10 : K1 i j = 0 := by
            dsimp only [K1]
            rw [dif_neg (fun h => hmax h.2.2)]
          rw [hK10]
          have : 0 ≤ δ * S := mul_nonneg (le_of_lt hδ) hS_nn
          have : 0 ≤ 0 * c * M := by ring_nf; exact le_rfl
          linarith
      have h2 :
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (δ * S + K1 i j * c * M) =
            ((n * n : ℕ) : ℝ) * δ * S +
              (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, K1 i j) * c * M := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_mul, Nat.cast_mul]
        ring
      linarith
    linarith [hsplit, hlow, hoff]
  -- Split Term 2 into `j = 0` and `j ≥ 1`
  have hTerm2 :
      (2 / (n.factorial : ℝ)) * ∑ j ∈ Finset.range n,
          (1 / ((j.factorial : ℝ) * (n + j + 1 : ℝ))) *
            (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 1)) *ᵥ u)) ≤
        -w20 * M +
          (((m - 1 : ℕ) : ℝ) * δ * S + (∑ k ∈ Finset.range (m - 1), K20 k) * c * M) +
          (((n - 1 : ℕ) : ℝ) * δ * S + (∑ j ∈ Finset.range (n - 1), K2j j) * c * M) := by
    have hsplit2 :
        (2 / (n.factorial : ℝ)) * ∑ j ∈ Finset.range n,
            (1 / ((j.factorial : ℝ) * (n + j + 1 : ℝ))) *
              (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 1)) *ᵥ u)) =
          w20 * (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ 1) *ᵥ u)) +
          ∑ j ∈ Finset.range (n - 1),
            w2 (j + 1) * (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 2)) *ᵥ u)) := by
      have hsum_split :
          ∑ j ∈ Finset.range n,
              (1 / ((j.factorial : ℝ) * (n + j + 1 : ℝ))) *
                (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 1)) *ᵥ u)) =
            (1 / (((0 : ℕ).factorial : ℝ) * (n + (0 : ℕ) + 1 : ℝ))) *
                (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ 1) *ᵥ u)) +
            ∑ j ∈ Finset.range (n - 1),
              (1 / (((j + 1).factorial : ℝ) * (n + (j + 1) + 1 : ℝ))) *
                (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 2)) *ᵥ u)) := by
        have hrg : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1
        rw [hrg, Finset.sum_range_succ', add_comm]
        simp only [zero_add, Nat.cast_add, Nat.cast_one]
      rw [hsum_split, mul_add, Finset.mul_sum]
      have h0 : (2 / (n.factorial : ℝ)) *
          ((1 / (((0 : ℕ).factorial : ℝ) * (n + (0 : ℕ) + 1 : ℝ))) *
            (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ 1) *ᵥ u))) =
          w20 * (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ 1) *ᵥ u)) := by
        simp only [w20, Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul, Nat.cast_one,
          Nat.cast_zero, add_zero, one_mul, Nat.cast_add]
        field_simp
      rw [h0]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [w2]
      push_cast
      ring
    -- Reduce `j = 0` term by `ip_reduce_steps` with `s = m - 1 = 2r + 1` (odd!)
    have hj0 :
        w20 * (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ 1) *ᵥ u)) ≤
          -w20 * M +
            (((m - 1 : ℕ) : ℝ) * δ * S + (∑ k ∈ Finset.range (m - 1), K20 k) * c * M) := by
      have hred := ip_reduce_steps B u (m - 1) n 1 (by omega)
      have hnm : n - (m - 1) = m := by omega
      have h1m : 1 + (m - 1) = m := by omega
      have hodd : (-1 : ℝ) ^ (m - 1) = -1 := by
        have hm1' : m - 1 = 2 * r + 1 := by omega
        rw [hm1', pow_add, pow_mul]
        norm_num
      rw [hnm, h1m, hodd] at hred
      rw [hred, mul_add, Finset.mul_sum]
      have hsum_le :
          ∑ k ∈ Finset.range (m - 1),
              w20 * ((-1 : ℝ) ^ (k + 1) *
                diss B ((B ^ (n - 1 - k)) *ᵥ u) ((B ^ (1 + k)) *ᵥ u)) ≤
            ∑ k ∈ Finset.range (m - 1), (δ * S + K20 k * c * M) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hK20eq : K20 k = Classical.choose (hT20 k hk) := dif_pos hk
        have hspec := (Classical.choose_spec (hT20 k hk)).2 d B c hBdiss hc_pos hc_le1 hBnorm u
        rw [← hK20eq] at hspec
        have habs :
            w20 * ((-1 : ℝ) ^ (k + 1) *
              diss B ((B ^ (n - 1 - k)) *ᵥ u) ((B ^ (1 + k)) *ᵥ u)) ≤
            w20 * |diss B ((B ^ (n - 1 - k)) *ᵥ u) ((B ^ (1 + k)) *ᵥ u)| := by
          have h1 : (-1 : ℝ) ^ (k + 1) *
              diss B ((B ^ (n - 1 - k)) *ᵥ u) ((B ^ (1 + k)) *ᵥ u) ≤
              |diss B ((B ^ (n - 1 - k)) *ᵥ u) ((B ^ (1 + k)) *ᵥ u)| := by
            rcases neg_one_pow_eq_or ℝ (k + 1) with h | h <;> rw [h]
            · simpa using le_abs_self _
            · simpa using neg_le_abs _
          exact mul_le_mul_of_nonneg_left h1 (le_of_lt hw20_pos)
        linarith
      have hsum_eq :
          ∑ k ∈ Finset.range (m - 1), (δ * S + K20 k * c * M) =
            ((m - 1 : ℕ) : ℝ) * δ * S + (∑ k ∈ Finset.range (m - 1), K20 k) * c * M := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_mul]
        ring
      change w20 * (-1 * M) + _ ≤ _
      linarith
    -- Bound `j ≥ 1` sum
    have hjge1 :
        ∑ j ∈ Finset.range (n - 1),
            w2 (j + 1) * (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 2)) *ᵥ u)) ≤
          ((n - 1 : ℕ) : ℝ) * δ * S + (∑ j ∈ Finset.range (n - 1), K2j j) * c * M := by
      have hle1 :
          ∑ j ∈ Finset.range (n - 1),
              w2 (j + 1) * (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 2)) *ᵥ u)) ≤
            ∑ j ∈ Finset.range (n - 1), (δ * S + K2j j * c * M) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hK2jeq : K2j j = Classical.choose (hT2j j hj) := dif_pos hj
        have hspec := (Classical.choose_spec (hT2j j hj)).2 d B c hBdiss hc_pos hc_le1 hBnorm u
        rw [← hK2jeq] at hspec
        have habs : w2 (j + 1) * (((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 2)) *ᵥ u)) ≤
            w2 (j + 1) * |((B ^ n) *ᵥ u) ⬝ᵥ ((B ^ (j + 2)) *ᵥ u)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt (hw2_pos (j + 1)))
        linarith
      have heq1 :
          ∑ j ∈ Finset.range (n - 1), (δ * S + K2j j * c * M) =
            ((n - 1 : ℕ) : ℝ) * δ * S + (∑ j ∈ Finset.range (n - 1), K2j j) * c * M := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_mul]
        ring
      linarith
    linarith [hsplit2, hj0, hjge1]
  -- Combine Term 1 and Term 2!
  have hScoeff : (((n * n : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ)) * δ ≤ ε := by
    have hle : (((n * n : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ)) ≤ (Ntot : ℝ) := by
      dsimp only [Ntot]
      push_cast
      linarith
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hδ)
    have hcancel : (Ntot : ℝ) * δ = ε := mul_div_cancel₀ ε (ne_of_gt hNtot_pos)
    linarith
  have hSterm : (-ε + (((n * n : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ)) * δ) * S ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hS_nn
  have hMterm : (-w20 + Ktot * c) * M ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hM_nn
  have hcombine :
      (truncExp n 1 B *ᵥ u) ⬝ᵥ (truncExp n 1 B *ᵥ u) - u ⬝ᵥ u ≤
        (-ε + (((n * n : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ)) * δ) * S +
          (-w20 + Ktot * c) * M := by
    dsimp only [w1] at hTerm1
    dsimp only [Ktot]
    linarith [hid, hTerm1, hTerm2]
  linarith

/-! ### Section 5: Counterexamples for `n % 4 = 1` and `n % 4 = 2` via `2 × 2` skew-symmetric matrix -/

private def skewJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

private lemma skewJ_diss (v : Fin 2 → ℝ) : v ⬝ᵥ ((skewJ + skewJᵀ) *ᵥ v) ≤ 0 := by
  simp [skewJ, mulVec, dotProduct, Fin.sum_univ_two]

private lemma skewJ_diss_eq_zero (x y : Fin 2 → ℝ) : diss skewJ x y = 0 := by
  simp [diss, skewJ, mulVec, dotProduct, Fin.sum_univ_two]

private lemma skewJ_norm (v : Fin 2 → ℝ) : (skewJ *ᵥ v) ⬝ᵥ (skewJ *ᵥ v) = v ⬝ᵥ v := by
  simp [skewJ, mulVec, dotProduct, Fin.sum_univ_two]
  ring

private lemma skewJ_sq : skewJ ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewJ, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

private lemma skewJ_pow_four : skewJ ^ 4 = 1 := by
  have : (4 : ℕ) = 2 * 2 := rfl
  rw [this, pow_mul, skewJ_sq]
  simp

private lemma skewJ_pow_mod4 (k : ℕ) : skewJ ^ k = skewJ ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, skewJ_pow_four, one_pow, one_mul]

private lemma not_strongly_stable_mod4_eq_1_or_2 (n : ℕ) (hmod : n % 4 = 1 ∨ n % 4 = 2) :
    ¬ ∃ c > (0 : ℝ),
      ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ), (∀ v, v ⬝ᵥ ((A + Aᵀ) *ᵥ v) ≤ 0) →
        ∀ t : ℝ, 0 ≤ t → (∀ v, t ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) ≤ c ^ 2 * (v ⬝ᵥ v)) →
          ∀ v, (truncExp n t A *ᵥ v) ⬝ᵥ (truncExp n t A *ᵥ v) ≤ v ⬝ᵥ v := by
  rintro ⟨c, hc, h⟩
  have hn1 : 1 ≤ n := by omega
  let e0 : Fin 2 → ℝ := ![1, 0]
  have hle : ∀ t : ℝ, 0 ≤ t → t ≤ c →
      (truncExp n t skewJ *ᵥ e0) ⬝ᵥ (truncExp n t skewJ *ᵥ e0) - e0 ⬝ᵥ e0 ≤ 0 := by
    intro t ht htc
    have hbound : ∀ v, t ^ 2 * ((skewJ *ᵥ v) ⬝ᵥ (skewJ *ᵥ v)) ≤ c ^ 2 * (v ⬝ᵥ v) := by
      intro v
      rw [skewJ_norm]
      have hsq : t ^ 2 ≤ c ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq (dotProduct_self_nonneg v)
    linarith [h 2 skewJ skewJ_diss t ht hbound e0]
  have hformula : ∀ t : ℝ,
      (truncExp n t skewJ *ᵥ e0) ⬝ᵥ (truncExp n t skewJ *ᵥ e0) - e0 ⬝ᵥ e0 =
        (2 / (n.factorial : ℝ)) * ∑ j ∈ Finset.range n,
          (t ^ (n + j + 1) / ((j.factorial : ℝ) * (n + j + 1 : ℝ))) *
            (((skewJ ^ n) *ᵥ e0) ⬝ᵥ ((skewJ ^ (j + 1)) *ᵥ e0)) := by
    intro t
    rw [truncExp_scale, energy_identity n hn1 (t • skewJ) e0]
    have hd0 : ∀ i j : ℕ, diss (t • skewJ) (((t • skewJ) ^ i) *ᵥ e0)
        (((t • skewJ) ^ j) *ᵥ e0) = 0 := by
      intro i j
      rw [diss_smul_mat, skewJ_diss_eq_zero, mul_zero]
    simp_rw [hd0, mul_zero, Finset.sum_const_zero, neg_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_pow, smul_pow, smul_mulVec, smul_mulVec, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul, pow_add, pow_one]
    ring
  rcases hmod with hm1 | hm2
  · -- Case `n % 4 = 1`: factor out `t ^ (n + 1)`, leading term `j = 0` is `2 / (n + 1)! > 0`
    let R : ℝ → ℝ := fun t =>
      (2 / (n.factorial : ℝ)) * ∑ j ∈ Finset.range n,
        (t ^ j / ((j.factorial : ℝ) * (n + j + 1 : ℝ))) *
          (((skewJ ^ n) *ᵥ e0) ⬝ᵥ ((skewJ ^ (j + 1)) *ᵥ e0))
    have hfact : ∀ t : ℝ,
        (truncExp n t skewJ *ᵥ e0) ⬝ᵥ (truncExp n t skewJ *ᵥ e0) - e0 ⬝ᵥ e0 =
          t ^ (n + 1) * R t := by
      intro t
      rw [hformula t]
      simp only [R, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : t ^ (n + j + 1) = t ^ (n + 1) * t ^ j := by
        rw [← pow_add]
        congr 1
        omega
      rw [hexp]
      ring
    have hR0 : R 0 = 2 / ((n + 1).factorial : ℝ) := by
      simp only [R]
      rw [Finset.sum_eq_single 0]
      · have hJn : skewJ ^ n = skewJ := by rw [skewJ_pow_mod4, hm1, pow_one]
        have hip : ((skewJ ^ n) *ᵥ e0) ⬝ᵥ ((skewJ ^ 1) *ᵥ e0) = 1 := by
          rw [hJn, pow_one, skewJ_norm]
          simp [e0, dotProduct, Fin.sum_univ_two]
        rw [zero_add, hip, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_one,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_zero, add_zero]
        push_cast
        field_simp
      · intro j _ hj
        simp [zero_pow hj]
      · intro h0
        exact absurd (Finset.mem_range.mpr hn1) h0
    have hR0_pos : 0 < R 0 := by rw [hR0]; positivity
    have hRcont : Continuous R :=
      continuous_const.mul (continuous_finsetSum _ fun j _ =>
        ((continuous_pow j).div_const _).mul continuous_const)
    have hnhds : ∀ᶠ t in nhds (0 : ℝ), 0 < R t :=
      hRcont.continuousAt.tendsto.eventually (Ioi_mem_nhds hR0_pos)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ, hpos⟩ := hnhds
    let t₀ : ℝ := min c (δ / 2)
    have ht₀_pos : 0 < t₀ := lt_min hc (by positivity)
    have ht₀_lt : dist t₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hgt : 0 < (truncExp n t₀ skewJ *ᵥ e0) ⬝ᵥ (truncExp n t₀ skewJ *ᵥ e0) - e0 ⬝ᵥ e0 := by
      rw [hfact t₀]
      exact mul_pos (pow_pos ht₀_pos _) (hpos ht₀_lt)
    linarith [hle t₀ (le_of_lt ht₀_pos) (min_le_left _ _)]
  · -- Case `n % 4 = 2`: `j = 0` vanishes, factor out `t ^ (n + 2)`, leading term `j = 1` > 0
    have hn2 : 2 ≤ n := by omega
    have hj0_zero : ((skewJ ^ n) *ᵥ e0) ⬝ᵥ ((skewJ ^ 1) *ᵥ e0) = 0 := by
      have hJn : skewJ ^ n = -1 := by rw [skewJ_pow_mod4, hm2, skewJ_sq]
      rw [hJn, pow_one]
      simp [skewJ, e0, mulVec, dotProduct, Fin.sum_univ_two]
    let R : ℝ → ℝ := fun t =>
      (2 / (n.factorial : ℝ)) * ∑ j ∈ Finset.range (n - 1),
        (t ^ j / (((j + 1).factorial : ℝ) * (n + (j + 1) + 1 : ℝ))) *
          (((skewJ ^ n) *ᵥ e0) ⬝ᵥ ((skewJ ^ (j + 2)) *ᵥ e0))
    have hfact : ∀ t : ℝ,
        (truncExp n t skewJ *ᵥ e0) ⬝ᵥ (truncExp n t skewJ *ᵥ e0) - e0 ⬝ᵥ e0 =
          t ^ (n + 2) * R t := by
      intro t
      rw [hformula t]
      have hsum_split :
          ∑ j ∈ Finset.range n,
              (t ^ (n + j + 1) / ((j.factorial : ℝ) * (n + j + 1 : ℝ))) *
                (((skewJ ^ n) *ᵥ e0) ⬝ᵥ ((skewJ ^ (j + 1)) *ᵥ e0)) =
            ∑ j ∈ Finset.range (n - 1),
              (t ^ (n + (j + 1) + 1) / (((j + 1).factorial : ℝ) * (n + (j + 1) + 1 : ℝ))) *
                (((skewJ ^ n) *ᵥ e0) ⬝ᵥ ((skewJ ^ (j + 2)) *ᵥ e0)) := by
        have hrg : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
        rw [hrg, Finset.sum_range_succ', zero_add, hj0_zero, mul_zero, add_zero]
        simp only [Nat.cast_add, Nat.cast_one]
      rw [hsum_split]
      simp only [R, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : t ^ (n + (j + 1) + 1) = t ^ (n + 2) * t ^ j := by
        rw [← pow_add]
        congr 1
        omega
      rw [hexp]
      ring
    have hR0 : R 0 = 2 / ((n.factorial : ℝ) * (n + 2 : ℝ)) := by
      simp only [R]
      rw [Finset.sum_eq_single 0]
      · have hJn : skewJ ^ n = -1 := by rw [skewJ_pow_mod4, hm2, skewJ_sq]
        have hip : ((skewJ ^ n) *ᵥ e0) ⬝ᵥ ((skewJ ^ 2) *ᵥ e0) = 1 := by
          rw [hJn, skewJ_sq]
          simp [e0, dotProduct, Fin.sum_univ_two]
        simp only [zero_add, hip, pow_zero, Nat.factorial_one, Nat.cast_one, one_mul, mul_one,
          Nat.cast_zero]
        field_simp
        ring
      · intro j _ hj
        simp [zero_pow hj]
      · intro h0
        exact absurd (Finset.mem_range.mpr (by omega)) h0
    have hR0_pos : 0 < R 0 := by rw [hR0]; positivity
    have hRcont : Continuous R :=
      continuous_const.mul (continuous_finsetSum _ fun j _ =>
        ((continuous_pow j).div_const _).mul continuous_const)
    have hnhds : ∀ᶠ t in nhds (0 : ℝ), 0 < R t :=
      hRcont.continuousAt.tendsto.eventually (Ioi_mem_nhds hR0_pos)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ, hpos⟩ := hnhds
    let t₀ : ℝ := min c (δ / 2)
    have ht₀_pos : 0 < t₀ := lt_min hc (by positivity)
    have ht₀_lt : dist t₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hgt : 0 < (truncExp n t₀ skewJ *ᵥ e0) ⬝ᵥ (truncExp n t₀ skewJ *ᵥ e0) - e0 ⬝ᵥ e0 := by
      rw [hfact t₀]
      exact mul_pos (pow_pos ht₀_pos _) (hpos ht₀_lt)
    linarith [hle t₀ (le_of_lt ht₀_pos) (min_le_left _ _)]

/-! ### Section 6: Counterexample for `n = 4m` (`m ≥ 1`) via `(2m+1) × (2m+1)` tridiagonal matrix -/

private def tridiagMat (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j =>
    if (i : ℕ) = (j : ℕ) + 1 then 1
    else if (j : ℕ) = (i : ℕ) + 1 then -1
    else if (i : ℕ) = k ∧ (j : ℕ) = k then -1
    else 0

private lemma tridiagMat_add_transpose (k : ℕ) (i j : Fin (k + 1)) :
    (tridiagMat k + (tridiagMat k)ᵀ) i j =
      if (i : ℕ) = k ∧ (j : ℕ) = k then -2 else 0 := by
  simp only [Matrix.add_apply, transpose_apply, tridiagMat, Matrix.of_apply]
  split_ifs <;> first | omega | norm_num

private lemma tridiagMat_diss_eq (k : ℕ) (x y : Fin (k + 1) → ℝ) :
    diss (tridiagMat k) x y =
      2 * x ⟨k, Nat.lt_succ_self k⟩ * y ⟨k, Nat.lt_succ_self k⟩ := by
  simp only [diss, dotProduct, mulVec]
  simp_rw [tridiagMat_add_transpose]
  rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_self k⟩]
  · rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_self k⟩]
    · simp
      ring
    · intro j _ hj
      have hjne : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
      simp [hjne]
    · simp
  · intro i _ hi
    have hine : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
    simp [hine]
  · simp

private lemma tridiagMat_diss (k : ℕ) (v : Fin (k + 1) → ℝ) :
    v ⬝ᵥ ((tridiagMat k + (tridiagMat k)ᵀ) *ᵥ v) ≤ 0 := by
  have h := tridiagMat_diss_eq k v v
  unfold diss at h
  nlinarith [sq_nonneg (v ⟨k, Nat.lt_succ_self k⟩)]

private lemma frobenius_norm_bound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) * (v ⬝ᵥ v) := by
  simp only [dotProduct, mulVec]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => v j)
  simpa [sq] using hcs

private def basisE0 (k : ℕ) : Fin (k + 1) → ℝ :=
  fun i => if (i : ℕ) = 0 then 1 else 0

private lemma tridiagMat_pow_e0_support (k : ℕ) :
    ∀ r : ℕ,
      (∀ i : Fin (k + 1), r < (i : ℕ) → ((tridiagMat k ^ r) *ᵥ basisE0 k) i = 0) ∧
      (∀ hr : r ≤ k, ((tridiagMat k ^ r) *ᵥ basisE0 k) ⟨r, Nat.lt_succ_of_le hr⟩ = 1) := by
  intro r
  induction r with
  | zero =>
    refine ⟨fun i hi => ?_, fun _ => ?_⟩
    · simp [basisE0, Nat.ne_of_gt hi]
    · simp [basisE0]
  | succ r ih =>
    rcases ih with ⟨ih0, ih1⟩
    have hstep : ∀ i : Fin (k + 1),
        ((tridiagMat k ^ (r + 1)) *ᵥ basisE0 k) i =
          ∑ j : Fin (k + 1), tridiagMat k i j * ((tridiagMat k ^ r) *ᵥ basisE0 k) j := by
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      rfl
    refine ⟨fun i hi => ?_, fun hr => ?_⟩
    · rw [hstep i]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : r < (j : ℕ)
      · rw [ih0 j hj, mul_zero]
      · have hjle : (j : ℕ) ≤ r := Nat.le_of_not_lt hj
        have hmat : tridiagMat k i j = 0 := by
          simp only [tridiagMat, Matrix.of_apply]
          split_ifs <;> first | rfl | omega
        rw [hmat, zero_mul]
    · rw [hstep ⟨r + 1, Nat.lt_succ_of_le hr⟩]
      rw [Finset.sum_eq_single ⟨r, Nat.lt_succ_of_le (by omega)⟩]
      · have hmat : tridiagMat k ⟨r + 1, Nat.lt_succ_of_le hr⟩
            ⟨r, Nat.lt_succ_of_le (by omega)⟩ = 1 := by
          simp [tridiagMat]
        rw [hmat, one_mul, ih1 (by omega)]
      · intro j _ hjne
        by_cases hj : r < (j : ℕ)
        · rw [ih0 j hj, mul_zero]
        · have hjlt : (j : ℕ) < r := by
            have : (j : ℕ) ≠ r := fun h => hjne (Fin.ext h)
            omega
          have hmat : tridiagMat k ⟨r + 1, Nat.lt_succ_of_le hr⟩ j = 0 := by
            simp only [tridiagMat, Matrix.of_apply]
            split_ifs <;> first | rfl | omega
          rw [hmat, zero_mul]
      · simp

private lemma tridiagMat_ip_2k_1 (m : ℕ) (hm : 1 ≤ m) :
    ((tridiagMat (2 * m) ^ (4 * m)) *ᵥ basisE0 (2 * m)) ⬝ᵥ
      ((tridiagMat (2 * m) ^ 1) *ᵥ basisE0 (2 * m)) = 1 := by
  let k : ℕ := 2 * m
  have hk2 : 2 ≤ k := by omega
  have hred := ip_reduce_steps (tridiagMat k) (basisE0 k) (k - 1) (2 * k) 1 (by omega)
  have hsum0 :
      ∑ t ∈ Finset.range (k - 1), (-1 : ℝ) ^ (t + 1) *
        diss (tridiagMat k) ((tridiagMat k ^ (2 * k - 1 - t)) *ᵥ basisE0 k)
          ((tridiagMat k ^ (1 + t)) *ᵥ basisE0 k) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have htlt : t < k - 1 := Finset.mem_range.mp ht
    rw [tridiagMat_diss_eq]
    have hlt_k : 1 + t < (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).val := by
      change 1 + t < k
      omega
    have h0 := (tridiagMat_pow_e0_support k (1 + t)).1 ⟨k, Nat.lt_succ_self k⟩ hlt_k
    rw [h0, mul_zero, mul_zero]
  have h2k_sub : 2 * k - (k - 1) = k + 1 := by omega
  have h1_add : 1 + (k - 1) = k := by omega
  have h4m : 4 * m = 2 * k := by omega
  rw [h4m, hred, hsum0, add_zero, h2k_sub, h1_add, ip_succ_self, tridiagMat_diss_eq]
  have he1 := (tridiagMat_pow_e0_support k k).2 le_rfl
  rw [he1]
  have hodd : (-1 : ℝ) ^ (k - 1) = -1 := by
    have hk' : k - 1 = 2 * (m - 1) + 1 := by omega
    rw [hk', pow_add, pow_mul]
    norm_num
  rw [hodd]
  ring

private lemma shifted_half_double_sum (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
      (1 / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ))) *
        ((-(1 / 2 : ℝ)) ^ (k - i) / ((k - i).factorial : ℝ)) *
        ((-(1 / 2 : ℝ)) ^ (k - j) / ((k - j).factorial : ℝ)) =
      1 / ((k.factorial : ℝ) ^ 2 * (2 * k + 1 : ℝ) * (4 : ℝ) ^ k) := by
  have hpoly : ∀ s : ℝ,
      ∑ i ∈ Finset.range (k + 1),
        ((-(1 / 2 : ℝ)) ^ (k - i) / ((i.factorial : ℝ) * ((k - i).factorial : ℝ))) * s ^ i =
        (1 / (k.factorial : ℝ)) * (s - 1 / 2) ^ k := by
    intro s
    have hbin : (s + -(1 / 2 : ℝ)) ^ k =
        ∑ i ∈ Finset.range (k + 1),
          s ^ i * (-(1 / 2 : ℝ)) ^ (k - i) * (Nat.choose k i : ℝ) := add_pow s (-(1 / 2 : ℝ)) k
    rw [sub_eq_add_neg, hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : (Nat.choose k i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hif : (i.factorial : ℝ) ≠ 0 := by positivity
    have hkf : ((k - i).factorial : ℝ) ≠ 0 := by positivity
    have hkf0 : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    rw [← hch]
    ring
  have hint_lhs :
      ∫ s in (0 : ℝ)..1,
        (∑ i ∈ Finset.range (k + 1),
          ((-(1 / 2 : ℝ)) ^ (k - i) / ((i.factorial : ℝ) * ((k - i).factorial : ℝ))) * s ^ i) ^ 2 =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        (1 / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ))) *
          ((-(1 / 2 : ℝ)) ^ (k - i) / ((k - i).factorial : ℝ)) *
          ((-(1 / 2 : ℝ)) ^ (k - j) / ((k - j).factorial : ℝ)) := by
    have hsq : ∀ s : ℝ,
        (∑ i ∈ Finset.range (k + 1),
          ((-(1 / 2 : ℝ)) ^ (k - i) / ((i.factorial : ℝ) * ((k - i).factorial : ℝ))) * s ^ i) ^ 2 =
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          (((-(1 / 2 : ℝ)) ^ (k - i) / ((i.factorial : ℝ) * ((k - i).factorial : ℝ))) *
           ((-(1 / 2 : ℝ)) ^ (k - j) / ((j.factorial : ℝ) * ((k - j).factorial : ℝ)))) *
            s ^ (i + j) := by
      intro s
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]
      ring
    simp_rw [hsq]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_pow]
        simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
        push_cast
        field_simp
      · intro j _
        exact ((continuous_pow _).const_mul _).intervalIntegrable 0 1
    · intro i _
      exact (continuous_finsetSum _ fun j _ =>
        (continuous_pow _).const_mul _).intervalIntegrable 0 1
  have hint_rhs :
      ∫ s in (0 : ℝ)..1, ((1 / (k.factorial : ℝ)) * (s - 1 / 2) ^ k) ^ 2 =
        1 / ((k.factorial : ℝ) ^ 2 * (2 * k + 1 : ℝ) * (4 : ℝ) ^ k) := by
    have hsq : ∀ s : ℝ, ((1 / (k.factorial : ℝ)) * (s - 1 / 2) ^ k) ^ 2 =
        (1 / (k.factorial : ℝ) ^ 2) * (s - 1 / 2) ^ (2 * k) := by
      intro s
      rw [mul_pow, ← pow_mul, mul_comm k 2, _root_.one_div_pow]
    simp_rw [hsq]
    rw [intervalIntegral.integral_const_mul]
    have hcomp : ∫ s in (0 : ℝ)..1, (s - 1 / 2 : ℝ) ^ (2 * k) =
        ((1 / 2 : ℝ) ^ (2 * k + 1) - (-(1 / 2 : ℝ)) ^ (2 * k + 1)) / (2 * k + 1 : ℝ) := by
      have h1 := intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ (2 * k)) (1 / 2 : ℝ)
        (a := (0 : ℝ)) (b := (1 : ℝ))
      rw [integral_pow] at h1
      norm_num at h1
      exact h1
    rw [hcomp]
    have hneg : (-(1 / 2 : ℝ)) ^ (2 * k + 1) = -((1 / 2 : ℝ) ^ (2 * k + 1)) := by
      rw [neg_pow, pow_add, pow_mul]
      norm_num
    rw [hneg]
    have hpow4 : (1 / 2 : ℝ) ^ (2 * k + 1) = 1 / (2 * (4 : ℝ) ^ k) := by
      rw [pow_add, pow_mul, _root_.one_div_pow, _root_.one_div_pow, pow_one]
      norm_num
    rw [hpow4]
    have hne1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have hne2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hne3 : (4 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    norm_num
  rw [← hint_lhs]
  simp_rw [hpoly]
  exact hint_rhs

private lemma choose_central_lt_four_pow (k : ℕ) (hk : 1 ≤ k) :
    (Nat.choose (2 * k) k : ℝ) < (4 : ℝ) ^ k := by
  have hlt : Nat.choose (2 * k) k < 4 ^ k := by
    have hsum : ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i = 2 ^ (2 * k) :=
      Nat.sum_range_choose (2 * k)
    have h24 : 2 ^ (2 * k) = 4 ^ k := by
      rw [pow_mul]
      norm_num
    rw [h24] at hsum
    rw [← hsum]
    have hpair : ({0, k} : Finset ℕ) ⊆ Finset.range (2 * k + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      rcases hx with rfl | rfl <;> omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => Nat.choose (2 * k) i)
      hpair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ k), Nat.choose_zero_right] at hle
    omega
  exact_mod_cast hlt

private lemma not_strongly_stable_mod4_eq_0 (m : ℕ) (hm : 1 ≤ m) :
    ¬ ∃ c > (0 : ℝ),
      ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ), (∀ v, v ⬝ᵥ ((A + Aᵀ) *ᵥ v) ≤ 0) →
        ∀ t : ℝ, 0 ≤ t → (∀ v, t ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) ≤ c ^ 2 * (v ⬝ᵥ v)) →
          ∀ v, (truncExp (4 * m) t A *ᵥ v) ⬝ᵥ (truncExp (4 * m) t A *ᵥ v) ≤ v ⬝ᵥ v := by
  rintro ⟨c, hc, h⟩
  let k : ℕ := 2 * m
  let n : ℕ := 4 * m
  have hn_eq : n = 2 * k := by omega
  have hk1 : 1 ≤ k := by omega
  have hn1 : 1 ≤ n := by omega
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := tridiagMat k
  let e0 : Fin (k + 1) → ℝ := basisE0 k
  let ek : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  let Mfrob : ℝ := (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (A i j) ^ 2) + 1
  have hMfrob_pos : 0 < Mfrob := by
    have : 0 ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (A i j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith
  let u : ℝ → (Fin (k + 1) → ℝ) := fun t => truncExp k (-t / 2) A *ᵥ e0
  have hu_le : ∀ t : ℝ, 0 ≤ t → t ≤ c / (Mfrob + 1) →
      (truncExp n t A *ᵥ u t) ⬝ᵥ (truncExp n t A *ᵥ u t) - u t ⬝ᵥ u t ≤ 0 := by
    intro t ht htc
    have hbound : ∀ v, t ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) ≤ c ^ 2 * (v ⬝ᵥ v) := by
      intro v
      have hf := frobenius_norm_bound A v
      have hMle : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (A i j) ^ 2) ≤ (Mfrob + 1) ^ 2 := by
        dsimp only [Mfrob]
        nlinarith [hMfrob_pos]
      have htsq : t ^ 2 * (Mfrob + 1) ^ 2 ≤ c ^ 2 := by
        have h1 : t * (Mfrob + 1) ≤ c := (le_div_iff₀ (by linarith)).mp htc
        have h2 : 0 ≤ t * (Mfrob + 1) := mul_nonneg ht (by linarith)
        nlinarith
      have hnn := dotProduct_self_nonneg v
      have h1 : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ (Mfrob + 1) ^ 2 * (v ⬝ᵥ v) :=
        le_trans hf (mul_le_mul_of_nonneg_right hMle hnn)
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
      nlinarith
    linarith [h (k + 1) A (tridiagMat_diss k) t ht hbound (u t)]
  -- Define continuous factor `g i t` such that `t^i * ((A^i) *ᵥ u t) ek = t^k * g i t`
  let g : ℕ → ℝ → ℝ := fun i t =>
    ∑ r ∈ Finset.range (k + 1),
      if i + r < k then 0
      else ((-(1 / 2 : ℝ)) ^ r / (r.factorial : ℝ)) * t ^ (i + r - k) *
        (((A ^ (i + r)) *ᵥ e0) ek)
  have hg_eq : ∀ (i : ℕ) (t : ℝ), t ^ i * (((A ^ i) *ᵥ u t) ek) = t ^ k * g i t := by
    intro i t
    have hexp : (A ^ i) *ᵥ u t =
        ∑ r ∈ Finset.range (k + 1),
          (((-t / 2) ^ r / (r.factorial : ℝ)) • ((A ^ (i + r)) *ᵥ e0)) := by
      simp only [u, truncExp, sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mulVec_mulVec, ← pow_add]
    rw [hexp, Finset.sum_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hlt : i + r < k
    · simp only [if_pos hlt, mul_zero]
      have hz := (tridiagMat_pow_e0_support k (i + r)).1 ek hlt
      rw [hz, mul_zero, mul_zero]
    · simp only [if_neg hlt]
      have hneg : (-t / 2) ^ r = t ^ r * (-(1 / 2 : ℝ)) ^ r := by
        rw [← mul_pow]
        congr 1
        ring
      have hpow : t ^ i * t ^ r = t ^ k * t ^ (i + r - k) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      rw [hneg]
      calc
        t ^ i * (t ^ r * (-(1 / 2 : ℝ)) ^ r / (r.factorial : ℝ) * (((A ^ (i + r)) *ᵥ e0) ek))
            = (t ^ i * t ^ r) * ((-(1 / 2 : ℝ)) ^ r / (r.factorial : ℝ) *
                (((A ^ (i + r)) *ᵥ e0) ek)) := by ring
        _ = (t ^ k * t ^ (i + r - k)) * ((-(1 / 2 : ℝ)) ^ r / (r.factorial : ℝ) *
                (((A ^ (i + r)) *ᵥ e0) ek)) := by rw [hpow]
        _ = t ^ k * (((-(1 / 2 : ℝ)) ^ r / (r.factorial : ℝ)) * t ^ (i + r - k) *
                (((A ^ (i + r)) *ᵥ e0) ek)) := by ring
  have hg_cont : ∀ i : ℕ, Continuous (g i) := by
    intro i
    refine continuous_finsetSum _ fun r _ => ?_
    by_cases hlt : i + r < k
    · simp [hlt]; exact continuous_const
    · simp only [if_neg hlt]
      exact (continuous_const.mul (continuous_pow _)).mul continuous_const
  have hg_zero : ∀ i : ℕ,
      g i 0 = if i ≤ k then (-(1 / 2 : ℝ)) ^ (k - i) / ((k - i).factorial : ℝ) else 0 := by
    intro i
    dsimp only [g]
    by_cases hik : i ≤ k
    · rw [if_pos hik, Finset.sum_eq_single (k - i)]
      · have hsum : i + (k - i) = k := Nat.add_sub_of_le hik
        have hnot : ¬ i + (k - i) < k := by omega
        have hsub : i + (k - i) - k = 0 := by omega
        rw [if_neg hnot, hsub, pow_zero, mul_one, hsum]
        have he1 := (tridiagMat_pow_e0_support k k).2 le_rfl
        rw [he1, mul_one]
      · intro r _ hrne
        by_cases hlt : i + r < k
        · simp [hlt]
        · rw [if_neg hlt]
          have hpos : i + r - k ≠ 0 := by omega
          simp [zero_pow hpos]
      · intro hnotmem
        exact absurd (Finset.mem_range.mpr (by omega)) hnotmem
    · rw [if_neg hik]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hnot : ¬ i + r < k := by omega
      have hpos : i + r - k ≠ 0 := by omega
      rw [if_neg hnot]
      simp [zero_pow hpos]
  let F1 : ℝ → ℝ := fun t =>
    2 * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (1 / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ))) * g i t * g j t
  let F2 : ℝ → ℝ := fun t =>
    (2 / (n.factorial : ℝ)) * ∑ j ∈ Finset.range n,
      (t ^ j / ((j.factorial : ℝ) * (n + j + 1 : ℝ))) *
        (((A ^ n) *ᵥ u t) ⬝ᵥ ((A ^ (j + 1)) *ᵥ u t))
  have hfact : ∀ t : ℝ,
      (truncExp n t A *ᵥ u t) ⬝ᵥ (truncExp n t A *ᵥ u t) - u t ⬝ᵥ u t =
        t ^ (2 * k + 1) * (F2 t - F1 t) := by
    intro t
    rw [truncExp_scale, energy_identity n hn1 (t • A) (u t)]
    have hT1 :
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (1 / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ))) *
              diss (t • A) (((t • A) ^ i) *ᵥ u t) (((t • A) ^ j) *ᵥ u t) =
          t ^ (2 * k + 1) * F1 t := by
      simp only [F1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [diss_smul_mat, smul_pow, smul_pow, smul_mulVec, smul_mulVec,
        diss_smul_left, diss_smul_right, tridiagMat_diss_eq]
      have hgi := hg_eq i t
      have hgj := hg_eq j t
      have hpow : t ^ (2 * k + 1) = t * t ^ k * t ^ k := by
        rw [pow_succ, two_mul, pow_add]
        ring
      calc
        1 / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ)) *
            (t * (t ^ i * (t ^ j * (2 * (((A ^ i) *ᵥ u t) ek) * (((A ^ j) *ᵥ u t) ek)))))
            = 1 / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ)) *
                (2 * t * (t ^ i * (((A ^ i) *ᵥ u t) ek)) * (t ^ j * (((A ^ j) *ᵥ u t) ek))) := by
              ring
        _ = 1 / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ)) *
                (2 * t * (t ^ k * g i t) * (t ^ k * g j t)) := by rw [hgi, hgj]
        _ = t ^ (2 * k + 1) * (2 *
              (1 / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ)) * g i t * g j t)) := by
              rw [hpow]; ring
    have hT2 :
        (2 / (n.factorial : ℝ)) * ∑ j ∈ Finset.range n,
            (1 / ((j.factorial : ℝ) * (n + j + 1 : ℝ))) *
              ((((t • A) ^ n) *ᵥ u t) ⬝ᵥ (((t • A) ^ (j + 1)) *ᵥ u t)) =
          t ^ (2 * k + 1) * F2 t := by
      simp only [F2]
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [smul_pow, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hpow : t ^ n * t ^ (j + 1) = t ^ (2 * k + 1) * t ^ j := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      calc
        1 / ((j.factorial : ℝ) * (n + j + 1 : ℝ)) *
            (t ^ (j + 1) * (t ^ n * (((A ^ n) *ᵥ u t) ⬝ᵥ ((A ^ (j + 1)) *ᵥ u t))))
            = (t ^ n * t ^ (j + 1)) *
                (1 / ((j.factorial : ℝ) * (n + j + 1 : ℝ)) *
                  (((A ^ n) *ᵥ u t) ⬝ᵥ ((A ^ (j + 1)) *ᵥ u t))) := by ring
        _ = (t ^ (2 * k + 1) * t ^ j) *
                (1 / ((j.factorial : ℝ) * (n + j + 1 : ℝ)) *
                  (((A ^ n) *ᵥ u t) ⬝ᵥ ((A ^ (j + 1)) *ᵥ u t))) := by rw [hpow]
        _ = t ^ (2 * k + 1) *
              (t ^ j / ((j.factorial : ℝ) * (n + j + 1 : ℝ)) *
                (((A ^ n) *ᵥ u t) ⬝ᵥ ((A ^ (j + 1)) *ᵥ u t))) := by ring
    rw [hT1, hT2]
    ring
  have hF1_zero : F1 0 = 2 / ((k.factorial : ℝ) ^ 2 * (2 * k + 1 : ℝ) * (4 : ℝ) ^ k) := by
    simp only [F1]
    have hkn : k + 1 ≤ n := by omega
    have hsum :
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (1 / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ))) * g i 0 * g j 0 =
          ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
            (1 / ((i.factorial : ℝ) * (j.factorial : ℝ) * (i + j + 1 : ℝ))) *
              ((-(1 / 2 : ℝ)) ^ (k - i) / ((k - i).factorial : ℝ)) *
              ((-(1 / 2 : ℝ)) ^ (k - j) / ((k - j).factorial : ℝ)) := by
      rw [← Finset.sum_subset (Finset.range_mono hkn)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← Finset.sum_subset (Finset.range_mono hkn)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [hg_zero i, hg_zero j, if_pos hik, if_pos hjk]
        · intro j _ hjn
          have hnot : ¬ j ≤ k := fun h => hjn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
          rw [hg_zero j, if_neg hnot, mul_zero]
      · intro i _ hin
        have hnot : ¬ i ≤ k := fun h => hin (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hg_zero i, if_neg hnot, mul_zero, zero_mul]
    rw [hsum, shifted_half_double_sum]
    ring
  have hF2_zero : F2 0 = 2 / ((2 * k + 1).factorial : ℝ) := by
    simp only [F2]
    rw [Finset.sum_eq_single 0]
    · have hu0 : u 0 = e0 := by
        simp only [u, neg_zero, zero_div, truncExp_zero_time, one_mulVec]
      rw [hu0, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero,
        add_zero]
      have hip : ((A ^ n) *ᵥ e0) ⬝ᵥ ((A ^ 1) *ᵥ e0) = 1 := tridiagMat_ip_2k_1 m hm
      rw [hip, mul_one, hn_eq, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      field_simp
    · intro j _ hj
      simp [zero_pow hj]
    · intro h0
      exact absurd (Finset.mem_range.mpr hn1) h0
  have hdiff_pos : 0 < F2 0 - F1 0 := by
    rw [hF2_zero, hF1_zero]
    have hch : (Nat.choose (2 * k) k : ℝ) * ((k.factorial : ℝ) ^ 2) = ((2 * k).factorial : ℝ) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      have h2 : 2 * k - k = k := by omega
      rw [h2] at h1
      have h3 : (Nat.choose (2 * k) k : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ) =
          ((2 * k).factorial : ℝ) := by exact_mod_cast h1
      linarith [sq (k.factorial : ℝ)]
    have hlt := choose_central_lt_four_pow k hk1
    have hpos1 : 0 < (k.factorial : ℝ) ^ 2 := by positivity
    have hpos2 : 0 < (2 * k + 1 : ℝ) := by positivity
    have hpos3 : 0 < (4 : ℝ) ^ k := by positivity
    have hfac : ((2 * k + 1).factorial : ℝ) = (2 * k + 1 : ℝ) * ((2 * k).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    rw [hfac, sub_pos, div_lt_div_iff₀ (by positivity) (by positivity), ← hch]
    have hprod_pos : 0 < (k.factorial : ℝ) ^ 2 * (2 * k + 1 : ℝ) := mul_pos hpos1 hpos2
    nlinarith [hlt, hprod_pos]
  have hF1_cont : Continuous F1 :=
    continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ =>
        (continuous_const.mul (hg_cont i)).mul (hg_cont j))
  have hu_coord_cont : ∀ r : Fin (k + 1), Continuous (fun t => u t r) := by
    intro r
    have hfun : (fun t => u t r) = fun t => ∑ s ∈ Finset.range (k + 1),
        ((-t / 2) ^ s / (s.factorial : ℝ)) * (((A ^ s) *ᵥ e0) r) := by
      ext t
      simp only [u, truncExp, sum_mulVec, Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    exact continuous_finsetSum _ fun s _ =>
      (((continuous_neg.div_const 2).pow s).div_const _).mul continuous_const
  have hF2_cont : Continuous F2 := by
    refine continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
    refine ((continuous_pow j).div_const _).mul ?_
    simp only [dotProduct, mulVec]
    exact continuous_finsetSum _ fun r _ =>
      (continuous_finsetSum _ fun s _ => continuous_const.mul (hu_coord_cont s)).mul
        (continuous_finsetSum _ fun s _ => continuous_const.mul (hu_coord_cont s))
  have hnhds : ∀ᶠ t in nhds (0 : ℝ), 0 < F2 t - F1 t :=
    (hF2_cont.sub hF1_cont).continuousAt.tendsto.eventually (Ioi_mem_nhds hdiff_pos)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ, hpos⟩ := hnhds
  let t₀ : ℝ := min (c / (Mfrob + 1)) (δ / 2)
  have ht₀_pos : 0 < t₀ := lt_min (div_pos hc (by linarith)) (by positivity)
  have ht₀_lt : dist t₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hgt : 0 < (truncExp n t₀ A *ᵥ u t₀) ⬝ᵥ (truncExp n t₀ A *ᵥ u t₀) - u t₀ ⬝ᵥ u t₀ := by
    rw [hfact t₀]
    exact mul_pos (pow_pos ht₀_pos _) (hpos ht₀_lt)
  linarith [hu_le t₀ (le_of_lt ht₀_pos) (min_le_left _ _)]

/-! ### Section 7: Realification equivalence between `ℂ` and `ℝ` -/

private def realVec {d : ℕ} (v : Fin d → ℂ) : Fin (d + d) → ℝ :=
  Sum.elim (fun i => (v i).re) (fun i => (v i).im) ∘ finSumFinEquiv.symm

private def complexVec {d : ℕ} (w : Fin (d + d) → ℝ) : Fin d → ℂ :=
  fun i => ⟨w (finSumFinEquiv (Sum.inl i)), w (finSumFinEquiv (Sum.inr i))⟩

private lemma realVec_complexVec {d : ℕ} (w : Fin (d + d) → ℝ) :
    realVec (complexVec w) = w := by
  funext x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  rw [realVec, Function.comp_apply, Equiv.symm_apply_apply]
  cases s with
  | inl i => simp [complexVec]
  | inr i => simp [complexVec]

private def realMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  (Matrix.fromBlocks (A.map Complex.re) (-(A.map Complex.im))
    (A.map Complex.im) (A.map Complex.re)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private lemma realVec_dotProduct {d : ℕ} (u v : Fin d → ℂ) :
    realVec u ⬝ᵥ realVec v = (star u ⬝ᵥ v).re := by
  simp only [dotProduct, realVec, Function.comp_apply]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma realMat_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    realMat A *ᵥ realVec v = realVec (A *ᵥ v) := by
  funext x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  simp only [mulVec, dotProduct, realMat, realVec, submatrix_apply, Function.comp_apply,
    Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  cases s with
  | inl i =>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.map_apply,
      Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re]
    ring
  | inr i =>
    simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.map_apply,
      Complex.im_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_im]
    ring

private lemma realMat_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (realMat A)ᵀ = realMat Aᴴ := by
  ext x y
  obtain ⟨sx, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨sy, rfl⟩ := finSumFinEquiv.surjective y
  simp only [transpose_apply, realMat, submatrix_apply, Equiv.symm_apply_apply]
  cases sx <;> cases sy <;>
    simp [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      conjTranspose_apply]

private lemma realMat_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    realMat (A + B) = realMat A + realMat B := by
  ext x y
  obtain ⟨sx, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨sy, rfl⟩ := finSumFinEquiv.surjective y
  simp only [realMat, submatrix_apply, Equiv.symm_apply_apply, Matrix.add_apply]
  cases sx <;> cases sy <;> (
    simp [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂];
    try ring)

private lemma realMat_smul {d : ℕ} (r : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    realMat ((r : ℂ) • A) = r • realMat A := by
  ext x y
  obtain ⟨sx, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨sy, rfl⟩ := finSumFinEquiv.surjective y
  simp only [realMat, submatrix_apply, Equiv.symm_apply_apply, Matrix.smul_apply, smul_eq_mul]
  cases sx <;> cases sy <;>
    simp [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]

private lemma realMat_one (d : ℕ) : realMat (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext x y
  obtain ⟨sx, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨sy, rfl⟩ := finSumFinEquiv.surjective y
  simp only [realMat, submatrix_apply, Equiv.symm_apply_apply, one_apply]
  cases sx with
  | inl a =>
    cases sy with
    | inl b =>
      simp only [fromBlocks_apply₁₁, Matrix.map_apply, one_apply,
        EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq]
      split_ifs <;> simp
    | inr b =>
      simp only [fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.map_apply, one_apply,
        EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, ite_false]
      split_ifs <;> simp
  | inr a =>
    cases sy with
    | inl b =>
      simp only [fromBlocks_apply₂₁, Matrix.map_apply, one_apply,
        EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, ite_false]
      split_ifs <;> simp
    | inr b =>
      simp only [fromBlocks_apply₂₂, Matrix.map_apply, one_apply,
        EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq]
      split_ifs <;> simp

private lemma realMat_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    realMat (A * B) = realMat A * realMat B := by
  apply Matrix.ext_of_mulVec_single
  intro x
  have h1 : ∀ w : Fin (d + d) → ℝ, realMat (A * B) *ᵥ w = (realMat A * realMat B) *ᵥ w := by
    intro w
    rw [← realVec_complexVec w, realMat_mulVec, ← Matrix.mulVec_mulVec, ← realMat_mulVec,
      ← realMat_mulVec, Matrix.mulVec_mulVec]
  exact h1 (Pi.single x 1)

private lemma realMat_pow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (j : ℕ) :
    realMat (A ^ j) = realMat A ^ j := by
  induction j with
  | zero => simp [realMat_one]
  | succ j ih => rw [pow_succ, pow_succ, realMat_mul, ih]

private lemma realMat_truncExpC {d : ℕ} (n : ℕ) (t : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    realMat (truncExpC n t A) = truncExp n t (realMat A) := by
  unfold truncExpC truncExp
  induction (Finset.range (n + 1)) using Finset.induction_on with
  | empty =>
    ext x y
    obtain ⟨sx, rfl⟩ := finSumFinEquiv.surjective x
    obtain ⟨sy, rfl⟩ := finSumFinEquiv.surjective y
    cases sx <;> cases sy <;> simp [realMat]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, realMat_add, ih, realMat_smul, realMat_pow]

private lemma complex_of_real_bound {n : ℕ} {c : ℝ}
    (hreal : ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ), (∀ v, v ⬝ᵥ ((A + Aᵀ) *ᵥ v) ≤ 0) →
      ∀ t : ℝ, 0 ≤ t → (∀ v, t ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) ≤ c ^ 2 * (v ⬝ᵥ v)) →
        ∀ v, (truncExp n t A *ᵥ v) ⬝ᵥ (truncExp n t A *ᵥ v) ≤ v ⬝ᵥ v) :
    ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ),
      (∀ v, (star v ⬝ᵥ ((Aᴴ + A) *ᵥ v)).re ≤ 0) →
      ∀ t : ℝ, 0 ≤ t →
        (∀ v, t ^ 2 * (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re ≤ c ^ 2 * (star v ⬝ᵥ v).re) →
        ∀ v, (star (truncExpC n t A *ᵥ v) ⬝ᵥ (truncExpC n t A *ᵥ v)).re ≤
          (star v ⬝ᵥ v).re := by
  intro d A hdiss t ht htb v
  have hdissR : ∀ w : Fin (d + d) → ℝ, w ⬝ᵥ ((realMat A + (realMat A)ᵀ) *ᵥ w) ≤ 0 := by
    intro w
    rw [← realVec_complexVec w, realMat_transpose, ← realMat_add, add_comm A Aᴴ,
      realMat_mulVec, realVec_dotProduct]
    exact hdiss (complexVec w)
  have htbR : ∀ w : Fin (d + d) → ℝ,
      t ^ 2 * ((realMat A *ᵥ w) ⬝ᵥ (realMat A *ᵥ w)) ≤ c ^ 2 * (w ⬝ᵥ w) := by
    intro w
    rw [← realVec_complexVec w, realMat_mulVec, realVec_dotProduct, realVec_dotProduct]
    exact htb (complexVec w)
  have hres := hreal (d + d) (realMat A) hdissR t ht htbR (realVec v)
  rw [← realMat_truncExpC, realMat_mulVec, realVec_dotProduct, realVec_dotProduct] at hres
  exact hres

private lemma real_of_complex_bound {n : ℕ} {c : ℝ}
    (hcomp : ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ),
      (∀ v, (star v ⬝ᵥ ((Aᴴ + A) *ᵥ v)).re ≤ 0) →
      ∀ t : ℝ, 0 ≤ t →
        (∀ v, t ^ 2 * (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)).re ≤ c ^ 2 * (star v ⬝ᵥ v).re) →
        ∀ v, (star (truncExpC n t A *ᵥ v) ⬝ᵥ (truncExpC n t A *ᵥ v)).re ≤
          (star v ⬝ᵥ v).re) :
    ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ), (∀ v, v ⬝ᵥ ((A + Aᵀ) *ᵥ v) ≤ 0) →
      ∀ t : ℝ, 0 ≤ t → (∀ v, t ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) ≤ c ^ 2 * (v ⬝ᵥ v)) →
        ∀ v, (truncExp n t A *ᵥ v) ⬝ᵥ (truncExp n t A *ᵥ v) ≤ v ⬝ᵥ v := by
  intro d A hdiss t ht htb v
  let AC : Matrix (Fin d) (Fin d) ℂ := A.map Complex.ofReal
  have hAC_H : ACᴴ = Aᵀ.map Complex.ofReal := by
    ext i j
    simp [AC, conjTranspose_apply]
  have hAC_mulVec : ∀ w : Fin d → ℂ,
      (AC *ᵥ w) = fun i => ⟨(A *ᵥ fun j => (w j).re) i, (A *ᵥ fun j => (w j).im) i⟩ := by
    intro w
    funext i
    apply Complex.ext <;> simp [AC, mulVec, dotProduct]
  have hdissC : ∀ w : Fin d → ℂ, (star w ⬝ᵥ ((ACᴴ + AC) *ᵥ w)).re ≤ 0 := by
    intro w
    have hre : (star w ⬝ᵥ ((ACᴴ + AC) *ᵥ w)).re =
        (fun j => (w j).re) ⬝ᵥ ((A + Aᵀ) *ᵥ (fun j => (w j).re)) +
        (fun j => (w j).im) ⬝ᵥ ((A + Aᵀ) *ᵥ (fun j => (w j).im)) := by
      simp only [dotProduct, mulVec, Matrix.add_apply, hAC_H, AC, Matrix.map_apply,
        Pi.star_apply, RCLike.star_def, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hre]
    linarith [hdiss (fun j => (w j).re), hdiss (fun j => (w j).im)]
  have htbC : ∀ w : Fin d → ℂ,
      t ^ 2 * (star (AC *ᵥ w) ⬝ᵥ (AC *ᵥ w)).re ≤ c ^ 2 * (star w ⬝ᵥ w).re := by
    intro w
    have h1 : (star (AC *ᵥ w) ⬝ᵥ (AC *ᵥ w)).re =
        ((A *ᵥ fun j => (w j).re) ⬝ᵥ (A *ᵥ fun j => (w j).re)) +
        ((A *ᵥ fun j => (w j).im) ⬝ᵥ (A *ᵥ fun j => (w j).im)) := by
      rw [hAC_mulVec]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have h2 : (star w ⬝ᵥ w).re =
        ((fun j => (w j).re) ⬝ᵥ (fun j => (w j).re)) +
        ((fun j => (w j).im) ⬝ᵥ (fun j => (w j).im)) := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [h1, h2]
    linarith [htb (fun j => (w j).re), htb (fun j => (w j).im)]
  have hAC_pow : ∀ j : ℕ, AC ^ j = (A ^ j).map Complex.ofReal := by
    intro j
    induction j with
    | zero =>
      ext a b
      simp only [pow_zero, Matrix.map_apply, one_apply]
      split_ifs <;> simp
    | succ j ih =>
      rw [pow_succ, pow_succ, ih]
      ext a b
      simp [AC, Matrix.mul_apply]
  have htruncC : truncExpC n t AC = (truncExp n t A).map Complex.ofReal := by
    ext a b
    simp only [truncExpC, truncExp, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, hAC_pow]
    push_cast
    rfl
  have hres := hcomp d AC hdissC t ht htbC (fun i => (v i : ℂ))
  rw [htruncC] at hres
  have hlhs : (star ((truncExp n t A).map Complex.ofReal *ᵥ fun i => (v i : ℂ)) ⬝ᵥ
        ((truncExp n t A).map Complex.ofReal *ᵥ fun i => (v i : ℂ))).re =
      (truncExp n t A *ᵥ v) ⬝ᵥ (truncExp n t A *ᵥ v) := by
    have hmv : (truncExp n t A).map Complex.ofReal *ᵥ (fun i => (v i : ℂ)) =
        fun i => ((truncExp n t A *ᵥ v) i : ℂ) := by
      funext i
      simp [mulVec, dotProduct]
    rw [hmv]
    simp [dotProduct, Complex.mul_re]
  have hrhs : (star (fun i => (v i : ℂ)) ⬝ᵥ (fun i => (v i : ℂ))).re = v ⬝ᵥ v := by
    simp [dotProduct, Complex.mul_re]
  rw [hlhs, hrhs] at hres
  exact hres

private lemma real_char (n : ℕ) :
    (∃ c > (0 : ℝ),
      ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ), (∀ v, v ⬝ᵥ ((A + Aᵀ) *ᵥ v) ≤ 0) →
        ∀ t : ℝ, 0 ≤ t → (∀ v, t ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) ≤ c ^ 2 * (v ⬝ᵥ v)) →
          ∀ v, (truncExp n t A *ᵥ v) ⬝ᵥ (truncExp n t A *ᵥ v) ≤ v ⬝ᵥ v) ↔
    (n = 0 ∨ n % 4 = 3) := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hn0, hne3⟩
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 := by omega
    rcases hmod with h0 | h12
    · obtain ⟨m, hm⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
      have hm1 : 1 ≤ m := by omega
      subst hm
      exact not_strongly_stable_mod4_eq_0 m hm1 h
    · exact not_strongly_stable_mod4_eq_1_or_2 n h12 h
  · rintro (rfl | h3)
    · refine ⟨1, one_pos, fun d A _ t _ _ v => ?_⟩
      simp [truncExp]
    · obtain ⟨r, hr⟩ : ∃ r, n = 4 * r + 3 := ⟨n / 4, by omega⟩
      subst hr
      exact strongly_stable_mod4_eq_3 r

end OMA.S_mo_242802_c2

open OMA.S_mo_242802_c2

theorem OMA.solution : type_of% @OMA.S_mo_242802_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [real_char]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl <;> omega
  · exact real_char
  · intro n
    rw [← real_char n]
    constructor
    · rintro ⟨c, hc, hcomp⟩
      exact ⟨c, hc, real_of_complex_bound hcomp⟩
    · rintro ⟨c, hc, hreal⟩
      exact ⟨c, hc, complex_of_real_bound hreal⟩
  · intro d A hdiss t ht htb v
    exact complex_of_real_bound (c := 1) (fun d' A' hdiss' t' ht' htb' v' =>
      truncExp_three_real A' hdiss' t' ht' (fun w => by simpa using htb' w) v')
      d A hdiss t ht (fun w => by simpa using htb w) v
