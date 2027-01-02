import OMAStatements.S_mo_149232_c2
import Mathlib

namespace P3_mo_149232

/-- The norm form of the cubic field of discriminant 49. -/
def F (a b c : ℤ) : ℤ :=
  a^3 - a^2*b + 5*a^2*c - 2*a*b^2 - a*b*c + 6*a*c^2 + b^3 - b^2*c - 2*b*c^2 + c^3

lemma key2 : ∀ a b c : ZMod 2,
    a^3 - a^2*b + 5*a^2*c - 2*a*b^2 - a*b*c + 6*a*c^2 + b^3 - b^2*c - 2*b*c^2 + c^3 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by decide

lemma two_dvd_of_F (a b c : ℤ) (h : F a b c = 0) : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have h' : ((F a b c : ℤ) : ZMod 2) = 0 := by rw [h]; simp
  simp only [F] at h'
  push_cast at h'
  obtain ⟨ha, hb, hc⟩ := key2 _ _ _ h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb, (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mp hc⟩

lemma descent : ∀ k : ℕ, ∀ a b c : ℤ, F a b c = 0 →
    (2 : ℤ)^k ∣ a ∧ (2 : ℤ)^k ∣ b ∧ (2 : ℤ)^k ∣ c := by
  intro k
  induction k with
  | zero => intro a b c _; simp
  | succ k ih =>
    intro a b c h
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ := two_dvd_of_F a b c h
    have h8 : F (2 * a') (2 * b') (2 * c') = 8 * F a' b' c' := by simp only [F]; ring
    have h0 : F a' b' c' = 0 := by rw [h8] at h; omega
    obtain ⟨ha, hb, hc⟩ := ih a' b' c' h0
    rw [pow_succ']
    exact ⟨mul_dvd_mul_left 2 ha, mul_dvd_mul_left 2 hb, mul_dvd_mul_left 2 hc⟩

lemma eq_zero_of_pow_dvd (a : ℤ) (h : ∀ k : ℕ, (2 : ℤ)^k ∣ a) : a = 0 := by
  by_contra ha
  have h1 := Int.natAbs_dvd_natAbs.mpr (h a.natAbs)
  rw [Int.natAbs_pow] at h1
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h1
  have h3 := Nat.lt_two_pow_self (n := a.natAbs)
  simp at h2
  omega

lemma F_ne_zero (x : Fin 3 → ℤ) (hx : x ≠ 0) : F (x 0) (x 1) (x 2) ≠ 0 := by
  intro h
  apply hx
  funext i
  fin_cases i
  · exact eq_zero_of_pow_dvd _ fun k => (descent k _ _ _ h).1
  · exact eq_zero_of_pow_dvd _ fun k => (descent k _ _ _ h).2.1
  · exact eq_zero_of_pow_dvd _ fun k => (descent k _ _ _ h).2.2

noncomputable def p (t : ℝ) : ℝ := t^3 + t^2 - 2*t - 1

lemma p_cont : ContinuousOn p (Set.univ) := by
  unfold p; fun_prop

lemma root_in (a b : ℝ) (hab : a ≤ b) (h : p a < 0 ∧ 0 < p b ∨ p b < 0 ∧ 0 < p a) :
    ∃ t, a < t ∧ t < b ∧ p t = 0 := by
  have hc : ContinuousOn p (Set.Icc a b) := p_cont.mono (Set.subset_univ _)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := intermediate_value_Ioo hab hc ⟨h1, h2⟩
    exact ⟨t, ht1, ht2, ht⟩
  · obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := intermediate_value_Ioo' hab hc ⟨h1, h2⟩
    exact ⟨t, ht1, ht2, ht⟩

/-- The extremal matrix with the Vieta relations of its nodes. -/
lemma exists_roots : ∃ t1 t2 t3 : ℝ, t1 + t2 + t3 = -1 ∧ t1*t2 + t1*t3 + t2*t3 = -2 ∧
    t1*t2*t3 = 1 := by
  obtain ⟨t1, a1, b1, h1⟩ := root_in (-2) (-1) (by norm_num) (Or.inl (by norm_num [p]))
  obtain ⟨t2, a2, b2, h2⟩ := root_in (-1) 0 (by norm_num) (Or.inr (by norm_num [p]))
  obtain ⟨t3, a3, b3, h3⟩ := root_in 1 2 (by norm_num) (Or.inl (by norm_num [p]))
  unfold p at h1 h2 h3
  have s12 : t1^2 + t1*t2 + t2^2 + t1 + t2 - 2 = 0 := by
    have : (t1 - t2) * (t1^2 + t1*t2 + t2^2 + t1 + t2 - 2) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  have s13 : t1^2 + t1*t3 + t3^2 + t1 + t3 - 2 = 0 := by
    have : (t1 - t3) * (t1^2 + t1*t3 + t3^2 + t1 + t3 - 2) = 0 := by linear_combination h1 - h3
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  have e1 : t1 + t2 + t3 = -1 := by
    have : (t2 - t3) * (t1 + t2 + t3 + 1) = 0 := by linear_combination s12 - s13
    have := (mul_eq_zero.mp this).resolve_left (by linarith)
    linarith
  have e2 : t1*t2 + t1*t3 + t2*t3 = -2 := by linear_combination (t1 + t2) * e1 - s12
  have e3 : t1*t2*t3 = 1 := by linear_combination h1 - t1^2 * e1 + t1 * e2
  exact ⟨t1, t2, t3, e1, e2, e3⟩

end P3_mo_149232

open P3_mo_149232 in
theorem OMA.solution : type_of% @OMA.S_mo_149232_c2.main := by
  obtain ⟨t1, t2, t3, h1, h2, h3⟩ := exists_roots
  set A : Matrix (Fin 3) (Fin 3) ℝ := !![1, t1, t1^2; 1, t2, t2^2; 1, t3, t3^2] with hA
  have hdet2 : A.det ^ 2 = 49 := by
    rw [Matrix.det_fin_three]
    simp only [hA, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.tail_cons, Matrix.head_fin_const]
    linear_combination
      (t1^3*t2^2 - 2*t1^3*t2*t3 + t1^3*t3^2 + t1^2*t2^3 + 15*t1^2*t2^2*t3 - t1^2*t2^2
        + 15*t1^2*t2*t3^2 + 2*t1^2*t2*t3 + t1^2*t3^3 - t1^2*t3^2 - 2*t1*t2^3*t3
        + 15*t1*t2^2*t3^2 + 2*t1*t2^2*t3 - 2*t1*t2*t3^3 + 2*t1*t2*t3^2 - 4*t1*t2*t3
        + t2^3*t3^2 + t2^2*t3^3 - t2^2*t3^2) * h1
      + (-4*t1^2*t2^2 - 8*t1^2*t2*t3 - 4*t1^2*t3^2 - 8*t1*t2^2*t3 - 8*t1*t2*t3^2
        - 18*t1*t2*t3 + 9*t1*t2 + 9*t1*t3 - 4*t2^2*t3^2 + 9*t2*t3 - 18) * h2
      + (-27*t1*t2*t3 + 13) * h3
  have habs : |A.det| = 7 := by
    have h0 : |A.det| ^ 2 = 49 := by rw [sq_abs]; exact hdet2
    nlinarith [abs_nonneg A.det]
  have hne : A.det ≠ 0 := by intro h; rw [h] at habs; norm_num at habs
  have hprod : ∀ x : Fin 3 → ℤ, ∏ j, ∑ k, A j k * (x k : ℝ) = (F (x 0) (x 1) (x 2) : ℝ) := by
    intro x
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, hA, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const, F]
    push_cast
    set x0 : ℝ := (x 0 : ℝ)
    set x1 : ℝ := (x 1 : ℝ)
    set x2 : ℝ := (x 2 : ℝ)
    linear_combination
      (-2*t1*t2*t3*x0*x2^2 + t1*t2*t3*x1^2*x2 + t1*t2*x0*x1*x2 + t1*t3*x0*x1*x2 + t1*x0^2*x2
        + t2*t3*x0*x1*x2 + t2*x0^2*x2 + t3*x0^2*x2 + x0^2*x1 - x0^2*x2) * h1
      + (t1*t2*t3*x1*x2^2 + t1*t2*x0*x2^2 + t1*t3*x0*x2^2 + t2*t3*x0*x2^2 - 2*x0^2*x2
        + x0*x1^2 - x0*x1*x2 - 2*x0*x2^2) * h2
      + (t1*t2*t3*x2^3 - 3*x0*x1*x2 + 2*x0*x2^2 + x1^3 - x1^2*x2 - 2*x1*x2^2 + x2^3) * h3
  have hlow : ∀ x : Fin 3 → ℤ, x ≠ 0 → |A.det| / 7 ≤ |∏ j, ∑ k, A j k * (x k : ℝ)| := by
    intro x hx
    rw [hprod x, habs, ← Int.cast_abs]
    have : (1 : ℤ) ≤ |F (x 0) (x 1) (x 2)| := Int.one_le_abs (F_ne_zero x hx)
    have : (1 : ℝ) ≤ ((|F (x 0) (x 1) (x 2)| : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  refine ⟨⟨A, hne, hlow⟩, ?_⟩
  intro c hc
  obtain ⟨x, hx, hle⟩ := hc A hne
  have := hlow x hx
  rw [habs] at this hle
  linarith
