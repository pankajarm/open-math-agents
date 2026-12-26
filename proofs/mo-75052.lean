import OMAStatements.S_mo_75052
import Mathlib

open Filter Topology Real OMA.S_mo_75052

namespace OMA_H_S

lemma dist_pos {κ : Type*} [Fintype κ] (r x : κ → ℝ) (j : κ) (hj : x j ≠ 0) (k : ℕ) :
    0 < distance r x k := by
  refine sqrt_pos.2 (Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, ?_⟩)
  have := mul_ne_zero hj (exp_pos ((k:ℝ) * r j)).ne'
  positivity

lemma bound {κ : Type*} [Fintype κ] (r x : κ → ℝ) (j : κ) (hj : x j ≠ 0)
    (h : ∀ i, x i ≠ 0 → r i ≤ r j) : ∃ B, ∀ k : ℕ,
    |log (distance r x k) - log (distance r x 0) - k * r j| ≤ B := by
  have h0 := dist_pos r x j hj 0
  refine ⟨log (distance r x 0) - log |x j|, fun k => ?_⟩
  have hk := dist_pos r x j hj k
  have hxj : 0 < |x j| := abs_pos.2 hj
  have up : distance r x k ≤ distance r x 0 * exp (k * r j) := by
    have e : distance r x 0 * exp (k * r j) = sqrt (∑ i, (x i * exp (k * r j))^2) := by
      unfold distance
      have : ∑ i, (x i * exp (k * r j))^2 = (∑ i, (x i * exp (((0:ℕ):ℝ) * r i))^2) * exp (k * r j)^2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by simp [mul_pow]
      rw [this, sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _), sqrt_sq (exp_pos _).le]
    rw [e]
    refine sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    by_cases hi : x i = 0
    · simp [hi]
    · rw [mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.2 ?_) 2) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (h i hi) (Nat.cast_nonneg _)
  have lo : |x j| * exp (k * r j) ≤ distance r x k := by
    have e : |x j| * exp (k * r j) = sqrt ((x j * exp (k * r j))^2) := by
      rw [sqrt_sq_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    rw [e]
    exact sqrt_le_sqrt (Finset.single_le_sum (f := fun i => (x i * exp (k * r i))^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have up' := log_le_log hk up
  have lo' := log_le_log (mul_pos hxj (exp_pos _)) lo
  rw [log_mul h0.ne' (exp_pos _).ne', log_exp] at up'
  rw [log_mul hxj.ne' (exp_pos _).ne', log_exp] at lo'
  have x0 : |x j| ≤ distance r x 0 := by
    have : |x j| = sqrt ((x j * exp (((0:ℕ):ℝ) * r j))^2) := by simp [sqrt_sq_eq_abs]
    rw [this]
    exact sqrt_le_sqrt (Finset.single_le_sum (f := fun i => (x i * exp (((0:ℕ):ℝ) * r i))^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have := log_le_log hxj x0
  rw [abs_le]
  constructor <;> linarith

lemma growth {κ : Type*} [Fintype κ] (r x : κ → ℝ) (j : κ) (hj : x j ≠ 0)
    (h : ∀ i, x i ≠ 0 → r i ≤ r j) : Growth r x (r j) := by
  obtain ⟨B, hB⟩ := bound r x j hj h
  unfold Growth
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat B)
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have e : (log (distance r x k) - log (distance r x 0)) / k - r j
      = (log (distance r x k) - log (distance r x 0) - k * r j) / k := by
    field_simp
  rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hk']
  gcongr
  exact hB k

lemma cur {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℕ → ℝ) (hd : ∀ i k, 0 < d i k) (k : ℕ) :
    log 2 * curve d k = (∑ i, (log (d i k) - log (d i 0))) / Fintype.card ι := by
  have : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have l2 : 0 < log 2 := log_pos one_lt_two
  unfold curve
  simp only [hd, if_true]
  field_simp

end OMA_H_S

open OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_75052.main := by
  have l2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι _ _ d hd
    have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hp : ∀ k, (∏ i, d i k / d i 0) = exp (Fintype.card ι * (curve d k * log 2)) := by
      intro k
      have : (Fintype.card ι : ℝ) * (curve d k * log 2) = ∑ i, (log (d i k) - log (d i 0)) := by
        rw [mul_comm (curve d k), cur d hd]
        field_simp
      rw [this, exp_sum]
      exact Finset.prod_congr rfl fun i _ => by rw [exp_sub, exp_log (hd _ _), exp_log (hd _ _)]
    have c0 : curve d 0 = 0 := by simp [curve]
    refine ⟨c0, hp, ?_, ?_, ?_⟩
    · intro k hk
      rw [hp, hk, exp_nat_mul]
      congr 1
      have : exp (10 * log 2) = exp (log 2) ^ 10 := by
        rw [← exp_nat_mul]; norm_num
      rw [this, exp_log two_pos]; norm_num
    · intro h M hh hM
      refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (log 2 * M / h))
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (0:ℝ) < k := by exact_mod_cast hk
      unfold estimate
      rw [c0, sub_zero, Nat.sub_zero, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos l2,
        abs_of_pos (mul_pos hk' hh), div_div, mul_comm h]
      gcongr
      exact hM k
    · intro a b h c hab hh
      have hD : (0:ℝ) < ((b-a : ℕ):ℝ) * h :=
        mul_pos (by exact_mod_cast Nat.sub_pos_of_lt hab) hh
      have key : ∀ ε : ℝ, (∀ i, |log (d i b) - log (d i a) - c * ((b-a : ℕ) * h)| ≤ ε) →
          |estimate d a b h - c| ≤ ε / ((b-a : ℕ) * h) := by
        intro ε he
        unfold estimate
        rw [mul_sub, cur d hd, cur d hd]
        set D := ((b-a : ℕ):ℝ) * h with hDe
        set S := ∑ i, (log (d i b) - log (d i a) - c * D) with hS
        have e : ((∑ i, (log (d i b) - log (d i 0))) / Fintype.card ι -
            (∑ i, (log (d i a) - log (d i 0))) / Fintype.card ι) / D - c
            = (S / Fintype.card ι) / D := by
          have : S = (∑ i, (log (d i b) - log (d i 0))) - (∑ i, (log (d i a) - log (d i 0)))
              - Fintype.card ι * (c * D) := by
            rw [hS, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const,
              ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this]
          field_simp
        rw [e, abs_div, abs_of_pos hD]
        gcongr
        rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => he i).trans ?_)
        simp [mul_comm]
      refine ⟨fun he => ?_, key⟩
      have := key 0 fun i => by
        rw [he i, log_mul (hd _ _).ne' (exp_pos _).ne', log_exp]
        simp
      rw [zero_div, abs_nonpos_iff, sub_eq_zero] at this
      exact this
  · intro κ _ r x j hj h
    exact growth r x j hj h
  · intro ι κ _ _ _ r v j hr hv
    have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hpos : ∀ s k, 0 < distance r (v s) k := fun s k => dist_pos r (v s) j (hv s) k
    have e : (fun k : ℕ => log 2 * curve (fun s => distance r (v s)) k / k) = fun k : ℕ =>
        (∑ s, (log (distance r (v s) k) - log (distance r (v s) 0)) / k) / Fintype.card ι := by
      funext k
      rw [cur _ hpos, ← Finset.sum_div, div_right_comm]
    rw [e]
    have ht := (tendsto_finsetSum Finset.univ fun s _ =>
      growth r (v s) j (hv s) (fun i _ => hr i)).div_const (Fintype.card ι : ℝ)
    have : (∑ _s : ι, r j) / (Fintype.card ι : ℝ) = r j := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
    rwa [this] at ht
  · intro b _
    have g : ∀ j : Fin 3, Growth (model b) (axis j) (model b j) := by
      intro j
      refine growth _ _ j (by simp [axis]) fun i hi => ?_
      have : i = j := by
        by_contra h
        exact hi (if_neg h)
      rw [this]
    refine ⟨l2, by simpa [model] using g 0, by simpa [model] using g 1,
      by simpa [model] using g 2, fun k => ?_⟩
    have hd : ∀ n : ℕ, distance (model b) (axis 0) n = exp (n * log 2) := by
      intro n
      simp [distance, axis, model, Fin.sum_univ_three, sqrt_sq (exp_pos _).le]
    have hc := cur (fun _ : Unit => distance (model b) (axis 0))
      (fun _ n => by rw [hd]; exact exp_pos _) k
    have e : (∑ _s : Unit, (log (distance (model b) (axis 0) k) - log (distance (model b) (axis 0) 0)))
        / (Fintype.card Unit : ℝ) = log 2 * k := by
      simp [hd, mul_comm]
    rw [e] at hc
    exact mul_left_cancel₀ l2.ne' hc
