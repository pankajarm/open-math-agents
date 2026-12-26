import OMAStatements.S_mo_254379
import Mathlib

namespace OMA_H_O
open OMA.S_mo_254379 Finset Real

lemma avg_nonneg {ι : Type} (s : Finset ι) (x : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ x i) : 0 ≤ avg s x :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

lemma avg_le {ι : Type} (s : Finset ι) (x : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ i ∈ s, x i ≤ M) : avg s x ≤ M := by
  unfold avg
  apply div_le_of_le_mul₀ (Nat.cast_nonneg _) hM
  have := sum_le_card_nsmul s x M h
  rw [nsmul_eq_mul] at this
  linarith

lemma le_avg {ι : Type} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ) (M : ℝ)
    (h : ∀ i ∈ s, M ≤ x i) : M ≤ avg s x := by
  unfold avg
  have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [le_div_iff₀ hc]
  have := card_nsmul_le_sum s x M h
  rw [nsmul_eq_mul] at this
  linarith

lemma avg_const {ι : Type} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ) (M : ℝ)
    (h : ∀ i ∈ s, x i = M) : avg s x = M :=
  le_antisymm (by
    unfold avg
    have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hc.ne'])
    (le_avg s hs x M fun i hi => (h i hi).ge)

lemma sum_eq {ι : Type} (s : Finset ι) (x : ι → ℝ) : ∑ i ∈ s, x i = s.card * avg s x := by
  unfold avg
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
    field_simp

lemma avg_exp_pos {ι : Type} (s : Finset ι) (hs : s.Nonempty) (d : ι → ℝ) :
    0 < avg s fun i => exp (d i) :=
  div_pos (sum_pos (fun _ _ => exp_pos _) hs) (by exact_mod_cast hs.card_pos)

lemma key {ι : Type} (s : Finset ι) (d : ι → ℝ) (A B : ℝ)
    (hA : A = avg s fun i => exp (d i)) (hB : B = avg s fun i => exp (-d i)) :
    ∑ i ∈ s, (exp (d i) - A)^2 * exp (-d i) = s.card * A * (A * B - 1) := by
  have h : ∀ i ∈ s, (exp (d i) - A)^2 * exp (-d i) = exp (d i) - 2 * A + A^2 * exp (-d i) := by
    intro i _
    have : exp (d i) * exp (-d i) = 1 := by rw [← exp_add]; simp
    linear_combination (exp (d i) - 2 * A) * this
  rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, ← mul_sum s (fun i => exp (-d i)), sum_eq s fun i => exp (d i),
    sum_eq s fun i => exp (-d i), ← hA, ← hB, sum_const, nsmul_eq_mul]
  ring

lemma one_le {ι : Type} (s : Finset ι) (hs : s.Nonempty) (d : ι → ℝ) :
    1 ≤ (avg s fun i => exp (d i)) * avg s fun i => exp (-d i) := by
  have k := key s d _ _ rfl rfl
  have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h0 : 0 ≤ ∑ i ∈ s, (exp (d i) - avg s fun i => exp (d i))^2 * exp (-d i) :=
    sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (exp_pos _).le
  rw [k] at h0
  have := nonneg_of_mul_nonneg_right h0 (mul_pos hc (avg_exp_pos s hs d))
  linarith

lemma eq_case {ι : Type} (s : Finset ι) (d : ι → ℝ)
    (h : (avg s fun i => exp (d i)) * (avg s fun i => exp (-d i)) = 1) :
    ∀ i ∈ s, d i = log (avg s fun i => exp (d i)) := by
  have k := key s d _ _ rfl rfl
  rw [h, sub_self, mul_zero,
    sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (sq_nonneg _) (exp_pos _).le] at k
  intro i hi
  have h1 := (mul_eq_zero.mp (k i hi)).resolve_right (exp_pos _).ne'
  have h2 := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
  rw [← h2, log_exp]

variable {n k : ℕ}

lemma depth_nonneg (G : Fin n → Fin n → Prop) (v x : Fin n) : 0 ≤ depth G v x :=
  Nat.cast_nonneg _

lemma feat2 (G : Fin n → Fin n → Prop) (v : Fin n) (hs : (roots G v).Nonempty) :
    (feature G v).2 = log ((avg (roots G v) fun i => exp (depth G v i)) *
      avg (roots G v) fun i => exp (-depth G v i)) := by
  rw [log_mul (avg_exp_pos _ hs _).ne' (avg_exp_pos _ hs fun i => -depth G v i).ne']
  rfl

lemma feat2_nonneg (G : Fin n → Fin n → Prop) (v : Fin n) (hs : (roots G v).Nonempty) :
    0 ≤ (feature G v).2 := by
  rw [feat2 G v hs]
  exact log_nonneg (one_le _ hs _)

lemma feat1 (G : Fin n → Fin n → Prop) (v : Fin n) (L : ℝ) (hL : 0 ≤ L)
    (hs : (roots G v).Nonempty) (hd : ∀ x ∈ roots G v, depth G v x ≤ L) :
    0 ≤ (feature G v).1 ∧ (feature G v).1 ≤ L := by
  have p0 : 0 ≤ log (avg (roots G v) fun i => exp (depth G v i)) :=
    log_nonneg (le_avg _ hs _ _ fun i _ => one_le_exp (depth_nonneg G v i))
  have p1 : log (avg (roots G v) fun i => exp (depth G v i)) ≤ L := by
    rw [log_le_iff_le_exp (avg_exp_pos _ hs _)]
    exact avg_le _ _ _ (exp_pos _).le fun i hi => exp_le_exp.mpr (hd i hi)
  have hp := avg_exp_pos _ hs fun i => -depth G v i
  have q0 : log (avg (roots G v) fun i => exp (-depth G v i)) ≤ 0 :=
    log_nonpos hp.le (avg_le _ _ _ zero_le_one fun i _ =>
      exp_le_one_iff.mpr (neg_nonpos.mpr (depth_nonneg G v i)))
  have q1 : -L ≤ log (avg (roots G v) fun i => exp (-depth G v i)) := by
    rw [le_log_iff_exp_le hp]
    exact le_avg _ hs _ _ fun i hi => exp_le_exp.mpr (neg_le_neg (hd i hi))
  simp only [feature]
  constructor <;> linarith

lemma sq_min {ι : Type} (s : Finset ι) (x : ι → ℝ) (t : ℝ) :
    ∑ i ∈ s, (x i - avg s x)^2 ≤ ∑ i ∈ s, (x i - t)^2 := by
  have h : ∑ i ∈ s, (x i - t)^2 - ∑ i ∈ s, (x i - avg s x)^2 = s.card * (avg s x - t)^2 := by
    rw [← sum_sub_distrib, sum_congr rfl (fun i _ => show (x i - t)^2 - (x i - avg s x)^2 =
      2 * (avg s x - t) * x i + (t^2 - (avg s x)^2) by ring), sum_add_distrib, ← mul_sum,
      sum_eq s x, sum_const, nsmul_eq_mul]
    ring
  have : 0 ≤ (s.card : ℝ) * (avg s x - t)^2 := by positivity
  linarith

lemma loss_eq (G : Fin n → Fin n → Prop) (a : Fin n → Fin k) (c : Fin k → ℝ × ℝ) :
    loss G a c = ∑ j, (∑ v ∈ cluster a j, ((feature G v).1 - (c j).1)^2 +
      ∑ v ∈ cluster a j, ((feature G v).2 - (c j).2^2)^2) := by
  unfold loss
  rw [← sum_fiberwise univ a]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [(mem_filter.mp hv).2]

lemma fit_min (G : Fin n → Fin n → Prop) (h : ∀ v, (roots G v).Nonempty)
    (a : Fin n → Fin k) (c : Fin k → ℝ × ℝ) : loss G a (fit G a) ≤ loss G a c := by
  rw [loss_eq, loss_eq]
  refine sum_le_sum fun j _ => add_le_add (sq_min _ _ _) ?_
  have : (fit G a j).2^2 = avg (cluster a j) fun v => (feature G v).2 :=
    sq_sqrt (avg_nonneg _ _ fun v _ => feat2_nonneg G v (h v))
  rw [this]
  exact sq_min _ _ _

lemma feat_const (G : Fin n → Fin n → Prop) (v : Fin n) (hs : (roots G v).Nonempty) (d : ℝ)
    (h : ∀ x ∈ roots G v, depth G v x = d) : feature G v = (d, 0) := by
  have h1 := avg_const _ hs (fun i => exp (depth G v i)) (exp d) fun i hi => by simp only [h i hi]
  have h2 := avg_const _ hs (fun i => exp (-depth G v i)) (exp (-d)) fun i hi => by
    simp only [h i hi]
  simp only [feature, h1, h2, log_exp]
  ext <;> simp

theorem mainp : ∀ (n : ℕ) (G : Fin n → Fin n → Prop) (L : ℝ),
    0 ≤ L → (∀ v, (roots G v).Nonempty) →
    (∀ v, ∀ x ∈ roots G v, depth G v x ≤ L) →
    (∀ (k : ℕ) (a : Fin n → Fin k), valid L (fit G a) ∧
      ∀ c, loss G a (fit G a) ≤ loss G a c) ∧
    (∀ k : ℕ, 0 < k → ∃ a : Fin n → Fin k, valid L (fit G a) ∧
      ∀ (b : Fin n → Fin k) (c : Fin k → ℝ × ℝ), loss G a (fit G a) ≤ loss G b c) ∧
    (strictLayers G ↔ ∃ (a : Fin n → Fin n) (c : Fin n → ℝ × ℝ), valid L c ∧
      (∀ j, (c j).2 = 0) ∧ loss G a c = 0) := by
  intro n G L hL hr hd
  have hv : ∀ (k : ℕ) (a : Fin n → Fin k), valid L (fit G a) := fun k a j =>
    ⟨avg_nonneg _ _ fun v _ => (feat1 G v L hL (hr v) (hd v)).1,
      avg_le _ _ _ hL fun v _ => (feat1 G v L hL (hr v) (hd v)).2, sqrt_nonneg _⟩
  refine ⟨fun k a => ⟨hv k a, fit_min G hr a⟩, fun k hk => ?_, ?_, ?_⟩
  · haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    obtain ⟨a, ha⟩ := Finite.exists_min fun a : Fin n → Fin k => loss G a (fit G a)
    exact ⟨a, hv k a, fun b c => (ha b).trans (fit_min G hr b c)⟩
  · intro h
    choose d hd1 _ using h
    refine ⟨id, fun v => (d v, 0), fun v => ?_, fun _ => rfl, ?_⟩
    · obtain ⟨x, hx⟩ := hr v
      have e := hd1 v x hx
      exact ⟨(depth_nonneg G v x).trans_eq e, e.symm.trans_le (hd v x hx), le_rfl⟩
    · unfold loss
      refine sum_eq_zero fun v _ => ?_
      rw [feat_const G v (hr v) (d v) (hd1 v)]
      simp
  · rintro ⟨a, c, _, hc, h0⟩ v
    unfold loss at h0
    rw [sum_eq_zero_iff_of_nonneg fun v _ => by positivity] at h0
    have h1 := h0 v (mem_univ v)
    rw [hc (a v)] at h1
    have h2 : (feature G v).2 = 0 := by
      have : (feature G v).2 ^ 2 = 0 := by
        nlinarith [sq_nonneg ((feature G v).1 - (c (a v)).1), sq_nonneg (feature G v).2]
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have h3 : (avg (roots G v) fun i => exp (depth G v i)) *
        (avg (roots G v) fun i => exp (-depth G v i)) = 1 := by
      rw [feat2 G v (hr v)] at h2
      exact eq_one_of_pos_of_log_eq_zero (lt_of_lt_of_le one_pos (one_le _ (hr v) _)) h2
    have h4 := eq_case _ _ h3
    refine ⟨_, h4, fun y hy => ?_⟩
    obtain ⟨x, hx⟩ := hr v
    exact (hy x hx).symm.trans (h4 x hx)

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_254379.main := OMA_H_O.mainp
