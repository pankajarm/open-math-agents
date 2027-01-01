import OMAStatements.S_arxiv_2403_06646_c2
import Mathlib

namespace KansaTPS
open OMA.S_arxiv_2403_06646_c2

noncomputable def F (m : ℕ) (s : ℝ) : ℝ := s ^ (m + 2) * Real.log s / 2
noncomputable def G (m : ℕ) (s : ℝ) : ℝ := s ^ (m + 1) * ((m + 2) * Real.log s + 1) / 2

lemma nrm_sq (x : ℝ × ℝ) : nrm x ^ 2 = x.1 ^ 2 + x.2 ^ 2 := Real.sq_sqrt (by positivity)
lemma nrm_nonneg (x : ℝ × ℝ) : 0 ≤ nrm x := Real.sqrt_nonneg _

lemma tps_eq (m : ℕ) (x : ℝ × ℝ) : tps (m + 2) x = F m (x.1 ^ 2 + x.2 ^ 2) := by
  unfold tps F
  rw [pow_mul, nrm_sq]
  unfold nrm
  rw [Real.log_sqrt (by positivity)]; ring

lemma deriv_zero {h : ℝ → ℝ} {a : ℝ} (hc : Continuous h) : HasDerivAt (fun s => (s - a) * h s) (h a) a := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have : s - a ≠ 0 := sub_ne_zero.2 hs
  simp [slope_def_field]
  field_simp

lemma F_deriv (m : ℕ) (s : ℝ) : HasDerivAt (F m) (G m s) s := by
  rcases eq_or_ne s 0 with rfl | hs
  · have h := deriv_zero (a := 0) (h := fun s : ℝ => s ^ m * (s * Real.log s) / 2)
      (((continuous_pow m).mul Real.continuous_mul_log).div_const 2)
    have e : F m = fun s : ℝ => (s - 0) * (s ^ m * (s * Real.log s) / 2) := by
      funext s; unfold F; ring
    rw [e]
    exact h.congr_deriv (by simp [G])
  · have h := (((hasDerivAt_id s).pow (m + 2)).mul (Real.hasDerivAt_log hs)).div_const 2
    refine h.congr_deriv ?_
    simp only [G, id]
    push_cast
    field_simp
    simp [pow_succ]
    ring

lemma G_cont (m : ℕ) : Continuous (G m) := by
  have e : G m = fun s : ℝ => s ^ m * ((m + 2) * (s * Real.log s) + s) / 2 := by
    funext s; unfold G; ring
  rw [e]
  have := Real.continuous_mul_log
  fun_prop

noncomputable def G' (m : ℕ) (s : ℝ) : ℝ :=
  ((m + 1) * s ^ m * ((m + 2) * Real.log s + 1) + (m + 2) * s ^ m) / 2

lemma G_deriv (m : ℕ) {s : ℝ} (hs : s ≠ 0) : HasDerivAt (G m) (G' m s) s := by
  have h := (((hasDerivAt_id s).pow (m + 1)).mul
    (((Real.hasDerivAt_log hs).const_mul ((m : ℝ) + 2)).add_const 1)).div_const 2
  refine h.congr_deriv ?_
  simp only [G', id]
  push_cast
  simp only [pow_succ]
  field_simp
  simp
  ring

lemma first (m : ℕ) (a c : ℝ) :
    deriv (fun s => F m ((s - a) ^ 2 + c)) = fun s => (s - a) * (2 * G m ((s - a) ^ 2 + c)) := by
  funext s
  have h := (F_deriv m ((s - a) ^ 2 + c)).comp s ((((hasDerivAt_id s).sub_const a).pow 2).add_const c)
  refine (h.congr_deriv ?_).deriv
  simp; ring

lemma second (m : ℕ) (a c x : ℝ) (h : (x - a) ^ 2 + c ≠ 0) :
    deriv (deriv (fun s => F m ((s - a) ^ 2 + c))) x =
      2 * G m ((x - a) ^ 2 + c) + 4 * (x - a) ^ 2 * G' m ((x - a) ^ 2 + c) := by
  rw [first]
  have h1 := (G_deriv m h).comp x ((((hasDerivAt_id x).sub_const a).pow 2).add_const c)
  have h2 := ((hasDerivAt_id x).sub_const a).mul (h1.const_mul 2)
  refine (h2.congr_deriv ?_).deriv
  simp; ring

lemma second_zero (m : ℕ) (a : ℝ) : deriv (deriv (fun s => F m ((s - a) ^ 2 + 0))) a = 0 := by
  rw [first]
  have h := deriv_zero (a := a) (h := fun s : ℝ => 2 * G m ((s - a) ^ 2 + 0))
    (continuous_const.mul ((G_cont m).comp (by fun_prop)))
  rw [h.deriv]; simp [G]

lemma lap_form (m : ℕ) (p q : ℝ × ℝ) : lap (fun x => tps (m + 2) (x - q)) p =
    deriv (deriv (fun s => F m ((s - q.1) ^ 2 + (p.2 - q.2) ^ 2))) p.1 +
    deriv (deriv (fun s => F m ((s - q.2) ^ 2 + (p.1 - q.1) ^ 2))) p.2 := by
  unfold lap
  simp only [tps_eq, Prod.fst_sub, Prod.snd_sub]
  congr 3
  funext s; rw [add_comm]

lemma lap_self (m : ℕ) (p : ℝ × ℝ) : lap (fun x => tps (m + 2) (x - p)) p = 0 := by
  rw [lap_form]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, second_zero]
  simp

lemma lap_eq (m : ℕ) (p q : ℝ × ℝ) (h : 0 < nrm (p - q)) :
    lap (fun x => tps (m + 2) (x - q)) p =
      4 * (m + 2) * (nrm (p - q) ^ 2) ^ (m + 1) * ((m + 2) * Real.log (nrm (p - q)) + 1) := by
  have h2 : nrm (p - q) ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := nrm_sq _
  have h3 : Real.log (nrm (p - q)) = Real.log (nrm (p - q) ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
  have h4 : 0 < nrm (p - q) ^ 2 := by positivity
  rw [lap_form, second _ _ _ _ (by rw [← h2]; exact h4.ne'), second _ _ _ _ (by rw [add_comm, ← h2]; exact h4.ne'),
    add_comm ((p.2 - q.2) ^ 2), ← h2, h3]
  have h5 : (p.2 - q.2) ^ 2 = nrm (p - q) ^ 2 - (p.1 - q.1) ^ 2 := by linarith
  rw [h5]
  generalize nrm (p - q) ^ 2 = s
  unfold G G'
  ring

lemma tps_self (m : ℕ) (p : ℝ × ℝ) : tps (m + 2) (p - p) = 0 := by simp [tps_eq, F]

variable {N : ℕ} (m : ℕ) (P : Fin N → ℝ × ℝ) (inner : Fin N → Bool)

lemma diag (i : Fin N) : kansa (m + 2) P inner i i = 0 := by
  unfold kansa; split_ifs
  · exact lap_self m _
  · exact tps_self m _

lemma log_exp_iff {d : ℝ} (hd : 0 < d) :
    ((m : ℝ) + 2) * Real.log d + 1 = 0 ↔ d = Real.exp (-1 / ((m + 2 : ℕ) : ℝ)) := by
  have hm : (0 : ℝ) < m + 2 := by positivity
  push_cast
  have e : (m + 2 : ℝ) * (-1 / (m + 2)) = -1 := by field_simp
  constructor
  · intro h
    have : Real.log d = -1 / (m + 2) := by rw [eq_div_iff hm.ne']; linarith
    rw [← this, Real.exp_log hd]
  · intro h
    rw [h, Real.log_exp]; linarith

lemma off_pos (i j : Fin N) (h : 1 < nrm (P i - P j)) : 0 < kansa (m + 2) P inner i j := by
  have hl := Real.log_pos h
  have h0 : 0 < nrm (P i - P j) := by linarith
  unfold kansa; split_ifs
  · rw [lap_eq m _ _ h0]; positivity
  · unfold tps; positivity

lemma off_neg (i j : Fin N) (h0 : 0 < nrm (P i - P j))
    (h : nrm (P i - P j) < Real.exp (-1 / ((m + 2 : ℕ) : ℝ))) : kansa (m + 2) P inner i j < 0 := by
  have hm : (0 : ℝ) < m + 2 := by positivity
  have hl := (Real.log_lt_iff_lt_exp h0).2 h
  push_cast at hl
  rw [lt_div_iff₀ hm] at hl
  unfold kansa; split_ifs
  · rw [lap_eq m _ _ h0]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  · unfold tps
    exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith)

lemma off_ne (i j : Fin N) (h0 : 0 < nrm (P i - P j)) : kansa (m + 2) P inner i j ≠ 0 ↔
    (inner i = true → nrm (P i - P j) ≠ Real.exp (-1 / ((m + 2 : ℕ) : ℝ))) ∧
    (inner i = false → nrm (P i - P j) ≠ 1) := by
  unfold kansa
  cases hi : inner i
  · simp only [Bool.false_eq_true, if_false, false_imp_iff, true_and, true_imp_iff]
    unfold tps
    rw [mul_ne_zero_iff]
    have : nrm (P i - P j) ^ (2 * (m + 2)) ≠ 0 := by positivity
    simp only [this, ne_eq, not_false_eq_true, true_and, Real.log_eq_zero]
    constructor
    · intro h e; exact h (Or.inr (Or.inl e))
    · rintro h (e | e | e)
      · linarith
      · exact h e
      · linarith
  · simp only [if_true, true_imp_iff, Bool.true_eq_false, false_imp_iff, and_true]
    rw [lap_eq m _ _ h0, mul_ne_zero_iff, ne_eq (nrm (P i - P j)), ← log_exp_iff m h0]
    have : 4 * ((m : ℝ) + 2) * (nrm (P i - P j) ^ 2) ^ (m + 1) ≠ 0 := by positivity
    simp [this]

end KansaTPS

open KansaTPS OMA.S_arxiv_2403_06646_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_06646_c2.main := by
  intro ν hν
  obtain ⟨m, rfl⟩ : ∃ m, ν = m + 2 := ⟨ν - 2, by omega⟩
  refine ⟨fun P inner hP => ?_, fun P inner h => ?_, fun P inner h => ?_⟩
  · have hs : nrm (P 1 - P 0) = nrm (P 0 - P 1) := by
      unfold nrm; congr 1; simp; ring
    have h0 : 0 < nrm (P 0 - P 1) := by
      refine lt_of_le_of_ne (nrm_nonneg _) fun e => hP ?_
      have := nrm_sq (P 0 - P 1)
      rw [← e] at this
      simp only [Prod.fst_sub, Prod.snd_sub] at this
      have a1 : (P 0).1 - (P 1).1 = 0 := by nlinarith [sq_nonneg ((P 0).1 - (P 1).1), sq_nonneg ((P 0).2 - (P 1).2)]
      have a2 : (P 0).2 - (P 1).2 = 0 := by nlinarith [sq_nonneg ((P 0).1 - (P 1).1), sq_nonneg ((P 0).2 - (P 1).2)]
      exact Prod.ext (by linarith) (by linarith)
    have o1 := off_ne m P inner 0 1 h0
    have o2 := off_ne m P inner 1 0 (by rw [hs]; exact h0)
    rw [hs] at o2
    have hd : (kansa (m + 2) P inner).det = -(kansa (m + 2) P inner 0 1 * kansa (m + 2) P inner 1 0) := by
      rw [Matrix.det_fin_two, diag m P inner 0, diag m P inner 1]; ring
    rw [hd, neg_ne_zero, mul_ne_zero_iff, o1, o2, Fin.exists_fin_two, Fin.exists_fin_two]
    generalize nrm (P 0 - P 1) = d
    cases inner 0 <;> cases inner 1 <;> simp [and_comm]
  · rw [Matrix.det_fin_three, diag m P inner 0, diag m P inner 1, diag m P inner 2]
    have a := off_pos m P inner 0 1 (h _ _ (by decide))
    have b := off_pos m P inner 1 2 (h _ _ (by decide))
    have c := off_pos m P inner 2 0 (h _ _ (by decide))
    have d := off_pos m P inner 0 2 (h _ _ (by decide))
    have e := off_pos m P inner 1 0 (h _ _ (by decide))
    have f := off_pos m P inner 2 1 (h _ _ (by decide))
    have := mul_pos (mul_pos a b) c
    have := mul_pos (mul_pos d e) f
    apply ne_of_gt; linarith
  · rw [Matrix.det_fin_three, diag m P inner 0, diag m P inner 1, diag m P inner 2]
    have k := fun i j hij => off_neg m P inner i j (h i j hij).1 (h i j hij).2
    have a := k 0 1 (by decide)
    have b := k 1 2 (by decide)
    have c := k 2 0 (by decide)
    have d := k 0 2 (by decide)
    have e := k 1 0 (by decide)
    have f := k 2 1 (by decide)
    have := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg a b) c
    have := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg d e) f
    apply ne_of_lt; linarith
