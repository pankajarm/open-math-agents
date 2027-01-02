import OMAStatements.S_oeis_a386658_c2
import Mathlib

/-! Proof of oeis-a386658-c2. Part (i) is the proof on upstream main of the former edition
(former edition by @Volkopat; proof on main by @StarrySky123123, PR #322271, shortening the
solution of @caa1982), copied with renamed namespaces as `A386658C2P.partOne`; its own comment:
work in ZMod 6; the horizontal and vertical shifts commute, and Pascal's identity combines them
into the required binomial sum; rows 0, 1, 2 and columns 0 through 7 determine every iterate.
Part (ii), new, calls no copied lemma. `key_coeff` and the Lagrange inversion argument are
adapted from a formal Lagrange inversion lemma over the rationals (derivatives and coefficient
extraction only), here in the form: if R Q = 1, Q(0) = K(0) = H(0) = 1 and
(n+1) [x^(n+1)] K = [x^n] R^(n+1) H' for all n, then K(x Q(x)) = H(x). With Q = e^x,
R = e^(-x), H = e^(c x) this gives K_c(x e^x) = e^(c x) for K_c = Sum_k c (c-k)^(k-1) x^k/k!,
so e^(c W) = K_c(x e^x)(W) = K_c, as x e^x composed with W is x. Expanding (5^m x + W)^m
by the binomial theorem, only m <= n contribute to x^n; regrouping the double sum
(`Finset.sum_range_diag_flip`) gives n! Sum_j 5^(j^2)/j! [x^(n-j)] e^(5^j W), which is the
closed formula `a n`. Part (iii) follows from (i) and (ii). -/


/- Work in ZMod 6. The horizontal and vertical shifts commute, and
Pascal's identity combines them into the required binomial sum.
Rows 0,1,2 and columns 0 through 7 determine every iterate. -/
open Finset OMA.S_oeis_a386658_c2
namespace A386658C2P

abbrev R := ZMod 6
def W (i j : ℕ) : R :=
  if j = 0 then 5^(i^2) else 5^(i*(i+1)) * (5^i - j)^(j-1)
def T (f : ℕ → ℕ → R) (i j : ℕ) := f (i+1) j + f i (j+1)

lemma pascal (n i j : ℕ) : T^[n] W i j =
    ∑ k ∈ range (n+1), (n.choose k : R) * W (i+k) (j+(n-k)) := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',T,ih,ih,sum_choose_succ_mul (fun k l => W (i+k) (j+l)),add_comm]
    simp only [Nat.add_right_comm i 1,add_assoc]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [show n+1-k=1+(n-k) by have := mem_range.mp hk; lia]

lemma inc (x : R) (n m : ℕ) (h : 0 < n) : x^(n + 2*m) = x^n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show n+2*(m+1)=n+2*m-1+3 by lia,pow_add,show ∀ y : R, y^3=y by decide,← pow_succ,Nat.sub_add_cancel (by lia),ih]

lemma tile (n : ℕ) : ∀ i j : ℕ,
    (0 < i → T^[n] W (i+2) j = T^[n] W i j) ∧
    (2 ≤ j → T^[n] W i (j+6) = T^[n] W i j) := by
  induction n with
  | zero =>
    intro i j
    simp only [Function.iterate_zero_apply, W]
    constructor
    · intro h
      rw [show (i+2)^2 = i^2+2*(2*i+2) by ring, inc _ _ _ (by positivity),
        show (i+2)*(i+2+1)=i*(i+1)+2*(2*i+3) by ring, inc _ _ _ (by positivity),
        inc _ i 1 h]
    · intro h
      rw [if_neg (by lia), if_neg (by lia), Nat.cast_add, show ((6:ℕ):R)=0 by decide,
        add_zero, show j+6-1=j-1+2*3 by lia, inc _ _ _ (by lia)]
  | succ n ih =>
    intro i j
    simp only [Function.iterate_succ_apply',T]
    have a := ih (i+1) j
    have b := ih i (j+1)
    grind

lemma cycle : T^[12] W = T^[6] W := by
  funext i j
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : i < 3
    · clear ih
      induction j using Nat.strong_induction_on with
      | _ j hj =>
        by_cases u : j < 8
        · interval_cases i <;> interval_cases j <;> decide +kernel
        rw [show j=j-6+6 by lia, (tile _ _ _).2 (by lia),
            (tile _ _ _).2 (by lia), hj _ (by lia)]
    · rw [show i=i-2+2 by lia, (tile _ _ _).1 (by lia),
        (tile _ _ _).1 (by lia), ih _ (by lia)]

end A386658C2P
open A386658C2P in
theorem A386658C2P.partOne :
    ∀ n : ℕ, 6 ≤ n → a n ≡ targetMod6 n [ZMOD 6] := by
  intro n hn
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  have eq : (a n : ZMod 6) = T^[n] W 0 0 := by
    rw [pascal, sum_range_succ, a, add_comm]
    push_cast
    simp [W]
    apply sum_congr rfl
    intro k hk
    simp [Nat.sub_ne_zero_of_lt (mem_range.mp hk),mul_assoc]
  rw [eq]
  clear eq
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 12
    · interval_cases n <;> decide +kernel
    obtain ⟨m,rfl⟩ := le_iff_exists_add'.mp (le_of_not_gt h)
    rw [Function.iterate_add_apply, cycle, ← Function.iterate_add_apply,
      ih (m+6) (by lia) (by lia)]
    simp [targetMod6, show (m+12)%6 = (m+6)%6 by lia]

open PowerSeries
namespace A386658C2

lemma key_coeff (Q R : ℚ⟦X⟧) (hRQ : R * Q = 1) (i j : ℕ) :
    coeff (i + j) (R ^ (i + j + 1) * (X * Q) ^ i * d⁄dX ℚ (X * Q)) =
      if j = 0 then 1 else 0 := by
  have hD : d⁄dX ℚ (X * Q) = Q + X * d⁄dX ℚ Q := by
    rw [Derivation.leibniz]; simp; ring
  have h1 : R ^ (i + j + 1) * (X * Q) ^ i * d⁄dX ℚ (X * Q) =
      X ^ i * (R ^ j * (R * Q) + X * (R ^ (j + 1) * d⁄dX ℚ Q)) * (R * Q) ^ i := by
    rw [hD]; ring
  rw [h1, hRQ, one_pow, mul_one, mul_one, coeff_X_pow_mul']
  simp only [le_add_iff_nonneg_right, zero_le, if_true, Nat.add_sub_cancel_left]
  -- R' = - R^2 Q'
  have hR' : d⁄dX ℚ R = -(R ^ 2 * d⁄dX ℚ Q) := by
    have h := congrArg (d⁄dX ℚ) hRQ
    rw [Derivation.leibniz, derivative_one] at h
    simp only [smul_eq_mul] at h
    linear_combination R * h - (d⁄dX ℚ R) * hRQ
  rcases j with _ | j
  · simp [coeff_zero_eq_constantCoeff]
  · simp only [Nat.add_one_ne_zero, if_false, map_add]
    have hpow : d⁄dX ℚ (R ^ (j + 1)) = -((j + 1 : ℚ⟦X⟧) * (R ^ (j + 2) * d⁄dX ℚ Q)) := by
      rw [derivative_pow, hR']; simp; ring
    have hc : coeff (j + 1) (X * (R ^ (j + 1 + 1) * d⁄dX ℚ Q)) * ((j : ℚ) + 1) =
        - coeff (j + 1) (R ^ (j + 1)) * ((j : ℚ) + 1) := by
      rw [coeff_succ_X_mul]
      have h2 := congrArg (coeff j) hpow
      rw [coeff_derivative] at h2
      have h3 : ((j + 1 : ℚ⟦X⟧) * (R ^ (j + 2) * d⁄dX ℚ Q)) =
          C ((j : ℚ) + 1) * (R ^ (j + 2) * d⁄dX ℚ Q) := by simp
      rw [h3, map_neg, coeff_C_mul] at h2

      linear_combination h2
    have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
    have := mul_right_cancel₀ hj hc
    rw [this]; ring


end A386658C2

namespace A386658C2

open PowerSeries Finset OMA.S_oeis_a386658_c2

lemma lagrangeB (Q R K H : ℚ⟦X⟧) (hRQ : R * Q = 1) (hQ0 : constantCoeff Q = 1)
    (hK0 : constantCoeff K = 1) (hH0 : constantCoeff H = 1)
    (hK : ∀ n : ℕ, ((n : ℚ) + 1) * coeff (n + 1) K = coeff n (R ^ (n + 1) * d⁄dX ℚ H)) :
    K.subst (X * Q) = H := by
  have hF : HasSubst (X * Q) := HasSubst.of_constantCoeff_zero' (by simp)
  have hR0 : constantCoeff R = 1 := by
    have := congrArg constantCoeff hRQ
    rw [map_mul, hQ0, mul_one, map_one] at this; exact this
  set T : ℚ⟦X⟧ := K.subst (X * Q) with hT
  have hT' : d⁄dX ℚ T = (d⁄dX ℚ K).subst (X * Q) * d⁄dX ℚ (X * Q) := derivative_subst hF
  have hmain : ∀ n : ℕ, coeff n (R ^ (n + 1) * d⁄dX ℚ T) =
      coeff n (R ^ (n + 1) * d⁄dX ℚ H) := by
    intro n
    set D := d⁄dX ℚ K
    obtain ⟨W, hW⟩ : X ^ (n + 1) ∣ D - (trunc (n + 1) D : ℚ⟦X⟧) := by
      rw [X_pow_dvd_iff]
      intro m hm
      simp [coeff_trunc, hm]
    have hDe : D = (trunc (n + 1) D : ℚ⟦X⟧) + X ^ (n + 1) * W := by
      rw [← hW]; ring
    have hsub : D.subst (X * Q) = (∑ i ∈ Finset.range (n + 1), C (coeff i D) * (X * Q) ^ i)
        + (X * Q) ^ (n + 1) * W.subst (X * Q) := by
      conv_lhs => rw [hDe]
      rw [subst_add hF, subst_mul hF, subst_pow hF, subst_X hF, subst_coe hF,
        Polynomial.aeval_eq_sum_range' (natDegree_trunc_lt D n)]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [coeff_trunc, if_pos (Finset.mem_range.mp hi), Algebra.smul_def]
      rfl
    rw [hT', hsub]
    have e1 : R ^ (n + 1) * ((∑ i ∈ Finset.range (n + 1), C (coeff i D) * (X * Q) ^ i
        + (X * Q) ^ (n + 1) * W.subst (X * Q)) * d⁄dX ℚ (X * Q)) =
        (∑ i ∈ Finset.range (n + 1), C (coeff i D) *
          (R ^ (n + 1) * (X * Q) ^ i * d⁄dX ℚ (X * Q)))
        + X ^ (n + 1) * (R ^ (n + 1) * Q ^ (n + 1) * W.subst (X * Q) * d⁄dX ℚ (X * Q)) := by
      simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · ring
    rw [e1, map_add, coeff_X_pow_mul', if_neg (by omega), add_zero, map_sum]
    rw [Finset.sum_eq_single n]
    · rw [coeff_C_mul]
      have := key_coeff Q R hRQ n 0
      simp only [add_zero, if_true] at this
      rw [this, mul_one, coeff_derivative, ← hK n]
      ring
    · intro i hi hin
      have hi' : i < n := by have := Finset.mem_range.mp hi; omega
      rw [coeff_C_mul]
      have := key_coeff Q R hRQ i (n - i)
      rw [show i + (n - i) = n by omega, if_neg (by omega)] at this
      rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hU : ∀ n : ℕ, coeff n (d⁄dX ℚ T) = coeff n (d⁄dX ℚ H) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h := hmain n
      have h2 : coeff n (R ^ (n + 1) * (d⁄dX ℚ T - d⁄dX ℚ H)) = 0 := by
        rw [mul_sub, map_sub, h, sub_self]
      rw [coeff_mul, Finset.sum_eq_single (0, n)] at h2
      · rw [coeff_zero_eq_constantCoeff_apply, map_pow, hR0, one_pow, one_mul, map_sub,
          sub_eq_zero] at h2
        exact h2
      · rintro ⟨a, b⟩ hab hne
        have hab : a + b = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        have hb : b < n := by
          rcases Nat.eq_zero_or_pos a with ha | ha
          · subst ha; simp at hne; omega
          · omega
        rw [map_sub, ih b hb, sub_self, mul_zero]
      · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)) h
  have hTX : d⁄dX ℚ T = d⁄dX ℚ H := by
    ext n; exact hU n
  refine derivative.ext hTX ?_
  have h1 : T = (K - 1).subst (X * Q) + 1 := by
    rw [hT, subst_sub hF, ← coe_substAlgHom hF, map_one]; ring
  have h2 : MvPowerSeries.constantCoeff ((K - 1).subst (X * Q)) = 0 :=
    constantCoeff_subst_eq_zero (by
      have h0 : constantCoeff (X * Q) = 0 := by simp
      exact h0) _ (by simp [hK0])
  rw [h1, map_add, hH0]
  erw [h2]
  simp

end A386658C2

namespace A386658C2

open PowerSeries Finset OMA.S_oeis_a386658_c2

/-- e.g.f. of c (c - k)^(k-1), k >= 1, with 1 at k = 0. -/
noncomputable def K (c : ℚ) : ℚ⟦X⟧ :=
  mk fun k => if k = 0 then 1 else c * (c - k) ^ (k - 1) / (k.factorial : ℚ)

lemma coeff_rexp (c : ℚ) (n : ℕ) : coeff n (rescale c (exp ℚ)) = c ^ n / (n.factorial : ℚ) := by
  rw [coeff_rescale, coeff_exp]; simp [div_eq_mul_inv]

lemma rexp_mul (a b : ℚ) : rescale a (exp ℚ) * rescale b (exp ℚ) = rescale (a + b) (exp ℚ) :=
  exp_mul_exp_eq_exp_add a b

lemma RQ : rescale (-1 : ℚ) (exp ℚ) * exp ℚ = 1 := by
  have h := rexp_mul (-1) 1
  rw [rescale_one, RingHom.id_apply] at h
  rw [h]; ext n
  rw [coeff_rexp, coeff_one]
  rcases n with _ | n <;> simp

lemma Rpow_mul (c : ℚ) (k : ℕ) :
    rescale (-1 : ℚ) (exp ℚ) ^ k * rescale c (exp ℚ) = rescale (c - k) (exp ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_comm _ (rescale (-1 : ℚ) (exp ℚ)), mul_assoc, ih, rexp_mul]
    congr 1; push_cast; ring_nf

lemma deriv_rexp (c : ℚ) : d⁄dX ℚ (rescale c (exp ℚ)) = C c * rescale c (exp ℚ) := by
  ext n
  rw [coeff_derivative, coeff_C_mul, coeff_rexp, coeff_rexp, Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma K_subst (c : ℚ) : (K c).subst xexp = rescale c (exp ℚ) := by
  have hx : xexp = X * exp ℚ := rfl
  rw [hx]
  refine lagrangeB (exp ℚ) (rescale (-1 : ℚ) (exp ℚ)) (K c) (rescale c (exp ℚ)) RQ
    (by simp [constantCoeff_exp]) (by simp [K, ← coeff_zero_eq_constantCoeff_apply])
    (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_rexp]; simp) ?_
  intro n
  rw [deriv_rexp, mul_left_comm, Rpow_mul, coeff_C_mul, coeff_rexp, K, coeff_mk,
    if_neg (Nat.succ_ne_zero n), Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

lemma xexp0 : constantCoeff xexp = 0 := by simp [xexp]

lemma hx1 : IsUnit (coeff 1 xexp) := by simp [xexp, coeff_succ_X_mul]

lemma hsW : HasSubst lambertW := HasSubst.substInvOfIsUnit _ hx1

lemma hsg : HasSubst xexp := HasSubst.of_constantCoeff_zero' xexp0

lemma gW : xexp.subst lambertW = X := subst_substInvOfIsUnit_right _ xexp0 hx1

lemma W0 : constantCoeff lambertW = 0 := constantCoeff_substInvOfIsUnit _ hx1

lemma expcW (c : ℚ) : (rescale c (exp ℚ)).subst lambertW = K c := by
  rw [← K_subst c, subst_comp_subst_apply hsg hsW, gW, X_subst]

lemma Wpow_coeff (k r : ℕ) (h : k < r) : coeff k (lambertW ^ r) = 0 := by
  have hX : (X : ℚ⟦X⟧) ∣ lambertW := X_dvd_iff.mpr W0
  have : (X : ℚ⟦X⟧) ^ r ∣ lambertW ^ r := pow_dvd_pow_of_dvd hX r
  exact X_pow_dvd_iff.mp this k h

lemma coeff_expcW (c : ℚ) (k : ℕ) : coeff k ((rescale c (exp ℚ)).subst lambertW) =
    ∑ r ∈ range (k + 1), c ^ r / (r.factorial : ℚ) * coeff k (lambertW ^ r) := by
  rw [coeff_subst' hsW]
  rw [finsum_eq_sum_of_support_subset _ (s := range (k + 1))]
  · refine sum_congr rfl fun r _ => ?_
    rw [coeff_rexp, smul_eq_mul]
  · intro r hr
    simp only [Function.mem_support] at hr
    simp only [coe_range, Set.mem_Iio]
    by_contra h
    exact hr (by rw [Wpow_coeff k r (by omega), smul_zero])

lemma coeff_K (c : ℚ) (k : ℕ) :
    ∑ r ∈ range (k + 1), c ^ r / (r.factorial : ℚ) * coeff k (lambertW ^ r) =
      if k = 0 then 1 else c * (c - k) ^ (k - 1) / (k.factorial : ℚ) := by
  rw [← coeff_expcW, expcW, K, coeff_mk]

end A386658C2

namespace A386658C2

open PowerSeries Finset OMA.S_oeis_a386658_c2

lemma term_coeff (m n : ℕ) : coeff n (egfTerm m) = ∑ j ∈ range (m + 1),
    (m.choose j : ℚ) * ((5 : ℚ) ^ m) ^ j *
      (if j ≤ n then coeff (n - j) (lambertW ^ (m - j)) else 0) := by
  rw [egfTerm, add_pow, map_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : (C ((5 : ℚ) ^ m) * X) ^ j * lambertW ^ (m - j) * ((m.choose j : ℕ) : ℚ⟦X⟧) =
      C ((m.choose j : ℚ) * ((5 : ℚ) ^ m) ^ j) * (X ^ j * lambertW ^ (m - j)) := by
    rw [mul_pow, ← map_pow, map_mul, map_natCast]; ring
  rw [e, coeff_C_mul, coeff_X_pow_mul']

lemma term_zero (m n : ℕ) (h : n < m) : coeff n (egfTerm m) = 0 := by
  have hX : (X : ℚ⟦X⟧) ∣ C ((5 : ℚ) ^ m) * X + lambertW :=
    dvd_add (dvd_mul_left _ _) (X_dvd_iff.mpr W0)
  exact X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX m) n h

lemma b_sum (n : ℕ) : b n = (n.factorial : ℚ) *
    ∑ m ∈ range (n + 1), coeff n (egfTerm m) / (m.factorial : ℚ) := by
  rw [b, tsum_eq_sum (s := range (n + 1))]
  intro m hm
  rw [term_zero m n (by simp at hm; omega), zero_div]

lemma b_formula (n : ℕ) : b n = (n.factorial : ℚ) * ∑ j ∈ range (n + 1),
    (5 : ℚ) ^ (j * j) / (j.factorial : ℚ) *
      (if n - j = 0 then 1 else
        (5 : ℚ) ^ j * ((5 : ℚ) ^ j - ((n - j : ℕ) : ℚ)) ^ (n - j - 1) /
          ((n - j).factorial : ℚ)) := by
  rw [b_sum]
  congr 1
  set F : ℕ → ℕ → ℚ := fun j r => (5 : ℚ) ^ (j * j) / (j.factorial : ℚ) *
    (((5 : ℚ) ^ j) ^ r / (r.factorial : ℚ) * coeff (n - j) (lambertW ^ r)) with hF
  have step1 : ∀ m ∈ range (n + 1), coeff n (egfTerm m) / (m.factorial : ℚ) =
      ∑ j ∈ range (m + 1), F j (m - j) := by
    intro m hm
    have hm' : m ≤ n := by simp at hm; omega
    rw [term_coeff, sum_div]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ m := by simp at hj; omega
    rw [if_pos (by omega), hF]
    simp only
    rw [← Nat.choose_mul_factorial_mul_factorial hj']
    push_cast
    rw [show m = j + (m - j) by omega]
    simp only [Nat.add_sub_cancel_left]
    rw [show ((5 : ℚ) ^ (j + (m - j))) ^ j = (5 : ℚ) ^ (j * j) * ((5 : ℚ) ^ j) ^ (m - j) by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring]
    have h1 : ((j.factorial : ℚ)) ≠ 0 := by positivity
    have h2 : (((m - j).factorial : ℚ)) ≠ 0 := by positivity
    rw [Nat.choose_symm_add]
    field_simp
    have h3 : (((j + (m - j)).choose (m - j) : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    rw [mul_comm, mul_div_assoc, div_self h3, mul_one]
  rw [sum_congr rfl step1, sum_range_diag_flip]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by simp at hj; omega
  rw [hF]
  simp only
  rw [← mul_sum, show n + 1 - j = n - j + 1 by omega, coeff_K]

end A386658C2

namespace A386658C2

open PowerSeries Finset OMA.S_oeis_a386658_c2

lemma b_eq_a (n : ℕ) : b n = (a n : ℚ) := by
  rw [b_formula, a, sum_range_succ, Nat.sub_self, if_pos rfl, mul_add]
  push_cast
  rw [add_comm]
  congr 1
  · have h : ((n.factorial : ℚ)) ≠ 0 := by positivity
    field_simp
    ring_nf
  · rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k < n := by simpa using hk
    rw [if_neg (by omega)]
    have h1 : ((k.factorial : ℚ)) ≠ 0 := by positivity
    have h2 : (((n - k).factorial : ℚ)) ≠ 0 := by positivity
    rw [← Nat.choose_mul_factorial_mul_factorial hk'.le]
    push_cast
    field_simp
    ring

end A386658C2

open A386658C2 OMA.S_oeis_a386658_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386658_c2.main := by
  refine ⟨A386658C2P.partOne, b_eq_a, fun n hn => ⟨a n, b_eq_a n, A386658C2P.partOne n hn⟩⟩
