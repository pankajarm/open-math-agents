import OMAStatements.S_mo_320588
import Mathlib

namespace OMA_H_S
open OMA.S_mo_320588 Filter Topology

theorem summ (a t z : ℝ) : Summable (coeff a t z) := by
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2*|t| + |a| + 8*|z|)
  filter_upwards [h] with k hk
  have ha := abs_nonneg a
  have ht := abs_nonneg t
  have hz := abs_nonneg z
  have h1 : |a+k| ≤ 2*k := by
    have := abs_add_le a (k:ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)] at this
    linarith
  have h2 : (k:ℝ)/2 ≤ t+k := by
    have := neg_abs_le t
    linarith
  have h3 : |(a+k)*z / ((t+k)*(k+1 : ℝ))| ≤ 1/2 := by
    rcases eq_or_lt_of_le (Nat.cast_nonneg k : (0:ℝ) ≤ k) with hk0 | hk0
    · have hz0 : z = 0 := by
        have : |z| ≤ 0 := by linarith
        exact abs_nonpos_iff.mp this
      simp [hz0]
    · have htk : 0 < t+k := by linarith
      have hd : 0 < (t+k)*(k+1 : ℝ) := by positivity
      rw [abs_div, abs_mul, abs_of_pos hd, div_le_iff₀ hd]
      have e1 : |a+k| * |z| ≤ 2*k*|z| := mul_le_mul_of_nonneg_right h1 hz
      have e2 : (k:ℝ)/2 * (8*|z|) ≤ (t+k)*(k+1) :=
        mul_le_mul h2 (by linarith) (by positivity) htk.le
      linarith
  simp only [coeff]
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)

theorem shift (a t z : ℝ) (h : ∀ k : ℕ, t+k ≠ 0) (k : ℕ) :
    coeff a (t+1) z k * (t+k) = coeff a t z k * t := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    have h1 : t+k ≠ 0 := h k
    have h2 : t+1+(k:ℝ) ≠ 0 := by
      have := h (k+1)
      push_cast at this
      intro h0; apply this; linarith
    have h3 : (k:ℝ)+1 ≠ 0 := by positivity
    have e : coeff a (t+1) z k = coeff a t z k * t / (t+k) := by
      rw [eq_div_iff h1]; exact ih
    simp only [coeff, e]
    push_cast
    have h4 : t+((k:ℝ)+1) ≠ 0 := by intro h0; apply h2; linarith
    field_simp
    ring

theorem contig (a t z : ℝ) (h : ∀ k : ℕ, t+k ≠ 0) :
    M a t z = (1+z/t) * M a (t+1) z - (z/t) * ((t+1-a)/(t+1)) * M a (t+1+1) z := by
  have ht : t ≠ 0 := by simpa using h 0
  have h' : ∀ k : ℕ, t+1+(k:ℝ) ≠ 0 := by
    intro k h0
    apply h (k+1); push_cast; linarith
  have ht1 : t+1 ≠ 0 := by simpa using h' 0
  have key : ∀ k : ℕ, t*(t+1)*coeff a t z k - (t+1)*(t+z)*coeff a (t+1) z k
      + z*(t+1-a)*coeff a (t+1+1) z k
      = (t+1) * ((k:ℝ) * coeff a (t+1) z k - ((k+1 : ℕ):ℝ) * coeff a (t+1) z (k+1)) := by
    intro k
    have e1 := shift a t z h k
    have e2 := shift a (t+1) z h' k
    have hk := h' k
    have h3 : (k:ℝ)+1 ≠ 0 := by positivity
    have e3 : coeff a (t+1+1) z k = coeff a (t+1) z k * (t+1) / (t+1+k) := by
      rw [eq_div_iff hk]; exact e2
    have e4 : coeff a t z k = coeff a (t+1) z k * (t+k) / t := by
      rw [eq_div_iff ht]; exact e1.symm
    have e5 : coeff a (t+1) z (k+1) = coeff a (t+1) z k * ((a+k)*z / ((t+1+k)*(k+1 : ℝ))) := rfl
    rw [e3, e4, e5]
    push_cast
    field_simp
    ring
  have s0 := (summ a t z).hasSum
  have s1 := (summ a (t+1) z).hasSum
  have s2 := (summ a (t+1+1) z).hasSum
  have hs := ((s0.mul_left (t*(t+1))).sub (s1.mul_left ((t+1)*(t+z)))).add (s2.mul_left (z*(t+1-a)))
  have hf : Summable (fun k : ℕ => (k:ℝ) * coeff a (t+1) z k) := by
    rw [← summable_nat_add_iff 1]
    have : Summable (fun k : ℕ => (k:ℝ) * coeff a (t+1) z k - ((k+1 : ℕ):ℝ) * coeff a (t+1) z (k+1)) := by
      have := hs.summable.mul_left (t+1)⁻¹
      refine this.congr (fun k => ?_)
      rw [key k, ← mul_assoc, inv_mul_cancel₀ ht1, one_mul]
    have hg : Summable (fun k : ℕ => (k:ℝ) * coeff a (t+1) z k) := by
      apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2*|t+1| + |a| + 16*|z| + 1)
      filter_upwards [h] with k hk
      have ha := abs_nonneg a
      have htt := abs_nonneg (t+1)
      have hz := abs_nonneg z
      have hk0 : (0:ℝ) < k := by linarith
      have h1 : |a+k| ≤ 2*k := by
        have := abs_add_le a (k:ℝ)
        rw [abs_of_nonneg hk0.le] at this
        linarith
      have h2 : (k:ℝ)/2 ≤ t+1+k := by
        have := neg_abs_le (t+1)
        linarith
      have htk : 0 < t+1+k := by linarith
      have hd : 0 < (t+1+k)*(k+1 : ℝ) := by positivity
      have h3 : ((k:ℝ)+1) * |(a+k)*z / ((t+1+k)*(k+1 : ℝ))| ≤ 1/2 * k := by
        rw [abs_div, abs_mul, abs_of_pos hd]
        have : ((k:ℝ)+1) * (|a+k| * |z| / ((t+1+k)*(k+1))) = |a+k| * |z| / (t+1+k) := by
          field_simp
        rw [this, div_le_iff₀ htk]
        have e1 : |a+k| * |z| ≤ 2*k*|z| := mul_le_mul_of_nonneg_right h1 hz
        have e2 : (k:ℝ)/2 * (8*|z|) ≤ (t+1+k)*(k/2) := by
          apply mul_le_mul h2 (by linarith) (by positivity) htk.le
        have := mul_nonneg hk0.le hz
        linarith
      simp only [coeff]
      rw [norm_mul, norm_mul, norm_mul]
      have n1 : ‖((k+1 : ℕ):ℝ)‖ = (k:ℝ)+1 := by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; push_cast; ring
      have n2 : ‖(k:ℝ)‖ = k := Real.norm_of_nonneg hk0.le
      rw [n1, n2]
      have := mul_le_mul_of_nonneg_right h3 (norm_nonneg (coeff a (t+1) z k))
      simp only [Real.norm_eq_abs] at this ⊢
      linarith
    exact (summable_nat_add_iff 1).mpr hg
  have tel : HasSum (fun k : ℕ => (k:ℝ) * coeff a (t+1) z k - ((k+1 : ℕ):ℝ) * coeff a (t+1) z (k+1)) 0 := by
    have h1 := hf.hasSum
    have h2 := (hasSum_nat_add_iff' 1).mpr h1
    have h3 := h1.sub h2
    simpa using h3
  have hs' := (tel.mul_left (t+1)).congr_fun key
  have := hs.unique hs'
  rw [mul_zero] at this
  unfold M
  field_simp
  linear_combination this

theorem bound (a t z : ℝ) (ht : 0 < t) (hs : scale a z ≤ t) :
    |M a t z - 1| ≤ scale a z / t := by
  set q := (|a|+1)*|z|/t with hq
  have hq0 : 0 ≤ q := by positivity
  have hq2 : q ≤ 1/2 := by
    rw [hq, div_le_iff₀ ht]
    unfold scale at hs
    linarith
  have hc : ∀ k : ℕ, |coeff a t z k| ≤ q^k := by
    intro k
    induction k with
    | zero => simp [coeff]
    | succ k ih =>
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have hd : 0 < (t+k)*(k+1 : ℝ) := by positivity
      have h3 : |(a+k)*z / ((t+k)*(k+1 : ℝ))| ≤ q := by
        rw [abs_div, abs_mul, abs_of_pos hd, hq, div_le_div_iff₀ hd ht]
        have h1 : |a+k| ≤ (|a|+1)*(k+1) := by
          have := abs_add_le a (k:ℝ)
          rw [abs_of_nonneg hk] at this
          have := mul_nonneg (abs_nonneg a) hk
          linarith
        have h2 : |a+k| * t ≤ (|a|+1)*(k+1) * (t+k) :=
          mul_le_mul h1 (by linarith) ht.le (by positivity)
        have := mul_le_mul_of_nonneg_right h2 (abs_nonneg z)
        linarith
      simp only [coeff]
      rw [abs_mul, pow_succ]
      exact mul_le_mul ih h3 (abs_nonneg _) (pow_nonneg hq0 _)
  have e : M a t z - 1 = ∑' k, coeff a t z (k+1) := by
    unfold M
    rw [(summ a t z).tsum_eq_zero_add]
    simp [coeff]
  have hg : HasSum (fun k : ℕ => q^(k+1)) (q * (1-q)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hq0 (by linarith : q < 1)).mul_left q
    refine this.congr_fun (fun k => ?_)
    rw [pow_succ, mul_comm]
  have := tsum_of_norm_bounded (f := fun k => coeff a t z (k+1)) hg (fun k => by
    rw [Real.norm_eq_abs]; exact hc (k+1))
  rw [Real.norm_eq_abs, ← e] at this
  refine this.trans ?_
  have h2 : q * (1-q)⁻¹ ≤ 2*q := by
    have : (1-q)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have := mul_le_mul_of_nonneg_left this hq0
    linarith
  refine h2.trans (le_of_eq ?_)
  rw [hq]; unfold scale; ring

end OMA_H_S

open OMA.S_mo_320588 Filter Topology OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_320588.main := by
  intro a b z r hb
  have hbn : ∀ n : ℕ, ∀ k : ℕ, b+(n:ℝ)+k ≠ 0 := by
    intro n k
    have := hb (n+k)
    push_cast at this
    rwa [add_assoc]
  have inv : ∀ n : ℕ, M a (b+1) z - r * M a b z =
      (weights a b z r n).1 * M a (b+n+1) z + (weights a b z r n).2 * M a (b+n) z := by
    intro n
    induction n with
    | zero => simp [weights]; ring
    | succ n ih =>
      rw [ih, contig a (b+n) z (hbn n)]
      have e : b+((n+1 : ℕ):ℝ) = b+n+1 := by push_cast; ring
      rw [e]
      simp only [weights]
      ring
  have part1 : ∀ n : ℕ, ready a b z n →
      |M a (b+1) z - r * M a b z - center a b z r n| ≤ radius a b z r n := by
    intro n hn
    obtain ⟨h0, h1⟩ := hn
    have hs : 0 ≤ scale a z := by unfold scale; positivity
    have b1 := bound a (b+n) z h0 h1
    have b2 := bound a (b+n+1) z (by linarith) (by linarith)
    have b3 : |M a (b+n+1) z - 1| ≤ scale a z / (b+n) :=
      b2.trans (div_le_div_of_nonneg_left hs h0 (by linarith))
    rw [inv n]
    unfold center radius
    have e : (weights a b z r n).1 * M a (b+n+1) z + (weights a b z r n).2 * M a (b+n) z
        - ((weights a b z r n).1 + (weights a b z r n).2)
        = (weights a b z r n).1 * (M a (b+n+1) z - 1) + (weights a b z r n).2 * (M a (b+n) z - 1) := by ring
    rw [e, add_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left b3 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left b1 (abs_nonneg _))
  have htop : Tendsto (fun n : ℕ => b+(n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have part2 : Tendsto (radius a b z r) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (2*|z|+2))
    set C := |z*a| with hC
    have hC0 : 0 ≤ C := abs_nonneg _
    let P : ℕ → ℝ := fun n => max |(weights a b z r n).1 + (weights a b z r n).2| (|(weights a b z r n).2|/2)
    let Q : ℕ → ℝ := fun n => P n * Real.exp (2*C/(b+n-1))
    have hP : ∀ n, 0 ≤ P n := fun n => le_max_of_le_left (abs_nonneg _)
    have step : ∀ n, N ≤ n → Q (n+1) ≤ Q n := by
      intro n hn
      have ht := hN n hn
      have hz := abs_nonneg z
      set t := b+(n:ℝ) with htd
      have t0 : 0 < t := by linarith
      have t1 : 0 < t-1 := by linarith
      set u := (weights a b z r n).1 with hu
      set v := (weights a b z r n).2 with hv
      have w1 : (weights a b z r (n+1)).1 = -v * (z/t) * ((t+1-a)/(t+1)) := rfl
      have w2 : (weights a b z r (n+1)).2 = u + v*(1+z/t) := rfl
      have S : |u+v| ≤ P n := le_max_left _ _
      have V : |v| ≤ 2 * P n := by
        have : |v|/2 ≤ P n := le_max_right _ _
        linarith
      have es : (weights a b z r (n+1)).1 + (weights a b z r (n+1)).2 = (u+v) + v * ((z*a)/(t*(t+1))) := by
        rw [w1, w2]
        have : t+1 ≠ 0 := by positivity
        have : t ≠ 0 := t0.ne'
        field_simp
        ring
      have ew : (weights a b z r (n+1)).2 = (u+v) + v*(z/t) := by rw [w2]; ring
      have hzt : |z/t| ≤ 1/2 := by
        rw [abs_div, abs_of_pos t0, div_le_iff₀ t0]; linarith
      have hza : |(z*a)/(t*(t+1))| ≤ C/t^2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < t*(t+1)), ← hC]
        apply div_le_div_of_nonneg_left hC0 (by positivity)
        have e : t*(t+1) = t^2 + t := by ring
        linarith
      have hP' : P (n+1) ≤ P n * (1 + 2*C/t^2) := by
        have hc : 0 ≤ 2*C/t^2 := by positivity
        have hPc := mul_nonneg (hP n) hc
        apply max_le
        · rw [es]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]
          have := mul_le_mul V hza (abs_nonneg _) (by have := hP n; positivity)
          have e : P n * (1 + 2*C/t^2) = P n + 2 * P n * (C/t^2) := by ring
          linarith
        · rw [ew]
          have h1 := abs_add_le (u+v) (v*(z/t))
          rw [abs_mul] at h1
          have h2 := mul_le_mul V hzt (abs_nonneg _) (by have := hP n; positivity)
          have e : P n * (1 + 2*C/t^2) = P n + P n * (2*C/t^2) := by ring
          linarith
      have hP'' : P (n+1) ≤ P n * Real.exp (2*C/t^2) := by
        refine hP'.trans (mul_le_mul_of_nonneg_left ?_ (hP n))
        rw [add_comm]; exact Real.add_one_le_exp _
      have e : b+((n+1 : ℕ):ℝ)-1 = t := by rw [htd]; push_cast; ring
      simp only [Q]
      rw [e, ← htd]
      refine (mul_le_mul_of_nonneg_right hP'' (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hP n)
      have k : 1/t^2 + 1/t ≤ 1/(t-1) := by
        have e1 : 1/t^2 + 1/t = (1+t)/t^2 := by field_simp
        rw [e1, div_le_div_iff₀ (by positivity) t1]
        have e2 : (1+t)*(t-1) = t^2 - 1 := by ring
        linarith
      have := mul_le_mul_of_nonneg_left k (by linarith : 0 ≤ 2*C)
      have e3 : 2*C/t^2 + 2*C/t = 2*C*(1/t^2 + 1/t) := by ring
      have e4 : 2*C/(t-1) = 2*C*(1/(t-1)) := by ring
      linarith
    have mono : ∀ n, N ≤ n → Q n ≤ Q N := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact (step n hn).trans ih
    have hs : 0 ≤ scale a z := by unfold scale; positivity
    have lim : Tendsto (fun n : ℕ => 5 * Q N * (scale a z / (b+n))) atTop (𝓝 0) := by
      have := (htop.const_div_atTop (scale a z)).const_mul (5 * Q N)
      simpa using this
    apply squeeze_zero' _ _ lim
    · filter_upwards [eventually_ge_atTop N] with n hn
      have ht := hN n hn
      have := abs_nonneg z
      have : 0 < b+(n:ℝ) := by linarith
      unfold radius; positivity
    · filter_upwards [eventually_ge_atTop N] with n hn
      have ht := hN n hn
      have hz := abs_nonneg z
      have t0 : 0 < b+(n:ℝ) := by linarith
      have hPQ : P n ≤ Q N := by
        refine le_trans ?_ (mono n hn)
        have : 1 ≤ Real.exp (2*C/(b+n-1)) := by
          apply Real.one_le_exp
          apply div_nonneg (by linarith) (by linarith)
        exact le_mul_of_one_le_right (hP n) this
      unfold radius
      apply mul_le_mul_of_nonneg_right _ (div_nonneg hs t0.le)
      have S : |(weights a b z r n).1 + (weights a b z r n).2| ≤ P n := le_max_left _ _
      have V : |(weights a b z r n).2|/2 ≤ P n := le_max_right _ _
      have U : |(weights a b z r n).1| ≤ |(weights a b z r n).1 + (weights a b z r n).2| + |(weights a b z r n).2| := by
        have := abs_sub ((weights a b z r n).1 + (weights a b z r n).2) (weights a b z r n).2
        rwa [add_sub_cancel_right] at this
      linarith
  refine ⟨part1, part2, fun hM => ?_⟩
  have equiv : r ≠ M a (b+1) z / M a b z ↔ M a (b+1) z - r * M a b z ≠ 0 := by
    rw [Ne, Ne, sub_eq_zero, eq_div_iff hM]
    exact not_congr eq_comm
  rw [equiv]
  constructor
  · intro hR
    have hpos : 0 < |M a (b+1) z - r * M a b z|/2 := by
      have := abs_pos.mpr hR
      linarith
    have e1 := part2.eventually (gt_mem_nhds hpos)
    have e2 := htop.eventually_ge_atTop (scale a z + 1)
    obtain ⟨n, h1, h2⟩ := (e1.and e2).exists
    have hs : 0 ≤ scale a z := by unfold scale; positivity
    have hr : ready a b z n := ⟨by linarith, by linarith⟩
    refine ⟨n, hr, ?_⟩
    have := part1 n hr
    have := abs_sub_abs_le_abs_sub (M a (b+1) z - r * M a b z) (center a b z r n)
    linarith
  · rintro ⟨n, hr, h⟩ h0
    have := part1 n hr
    rw [h0, zero_sub, abs_neg] at this
    linarith
