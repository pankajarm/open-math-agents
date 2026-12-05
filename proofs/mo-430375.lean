import OMAStatements.S_mo_430375

-- Problem: High-dimensional uniform distribution counterexample
-- Credit: @pankajarm

namespace OMA.P_mo_430375

open OMA.S_mo_430375

private lemma sum_option_bool (g : A → ℝ) :
    (∑ a : A, g a) = g none + g (some true) + g (some false) := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  ring

private lemma sum_f_zero {n : ℕ} {x : Fin (n + 1) → A}
    (h : (∑ i : Fin (n + 1), f (x i)) = 0) : x = fun _ => none := by
  let s1 := Finset.univ.filter fun i : Fin (n + 1) => x i = some true
  let s2 := Finset.univ.filter fun i : Fin (n + 1) => x i = some false
  have hterm : ∀ i : Fin (n + 1),
      f (x i) = (if x i = some true then (1 : ℝ) else 0) -
        (if x i = some false then Real.sqrt 2 else 0) := by
    intro i
    cases hx : x i with
    | none => simp [f]
    | some b => cases b <;> simp [f]
  have hsum : (∑ i : Fin (n + 1), f (x i)) =
      (s1.card : ℝ) - (s2.card : ℝ) * Real.sqrt 2 := by
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at h
  have hc2 : s2.card = 0 := by
    by_contra hne
    have hpos : (0 : ℝ) < (s2.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hsq : Real.sqrt 2 = ((s1.card : ℚ) / (s2.card : ℚ) : ℚ) := by
      push_cast
      rw [eq_div_iff hpos.ne']
      linarith
    exact irrational_sqrt_two ⟨(s1.card : ℚ) / (s2.card : ℚ), hsq.symm⟩
  have hc1 : s1.card = 0 := by
    rw [hc2] at h
    simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_eq_zero] at h
    exact h
  funext i
  cases hx : x i with
  | none => rfl
  | some b =>
    cases b with
    | true =>
      have hi : i ∈ s1 := by simp [s1, hx]
      have : s1.card ≠ 0 := (Finset.card_pos.mpr ⟨i, hi⟩).ne'
      exact (this hc1).elim
    | false =>
      have hi : i ∈ s2 := by simp [s2, hx]
      have : s2.card ≠ 0 := (Finset.card_pos.mpr ⟨i, hi⟩).ne'
      exact (this hc2).elim

private lemma shell_eq (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    shell n δ = {fun _ => none} := by
  ext x
  simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    have hneg : mean (fun a => -f a) x = -mean f x := by
      simp [mean, Finset.sum_neg_distrib, neg_div]
    rw [hneg] at h2
    have hmean0 : mean f x = 0 := by linarith
    have hden : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsum0 : (∑ i : Fin (n + 1), f (x i)) = 0 := by
      dsimp only [mean] at hmean0
      have hden' : (n : ℝ) + 1 ≠ 0 := by positivity
      exact (div_eq_zero_iff.mp hmean0).resolve_right hden'
    exact sum_f_zero hsum0
  · rintro rfl
    have hm1 : mean f (fun _ : Fin (n + 1) => none) = 0 := by simp [mean, f]
    have hm2 : mean (fun a => -f a) (fun _ : Fin (n + 1) => none) = 0 := by simp [mean, f]
    rw [hm1, hm2]
    exact ⟨⟨le_rfl, hδ.le⟩, ⟨le_rfl, hδ.le⟩⟩

private lemma mass_eq_zero (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : mass n δ = 0 := by
  dsimp only [mass]
  rw [shell_eq n hδ]
  simp

end OMA.P_mo_430375

theorem OMA.solution : type_of% @OMA.S_mo_430375.main := by
  open OMA.S_mo_430375 in
  refine ⟨fun n δ hδ => OMA.P_mo_430375.shell_eq n hδ, ?_,
    fun n δ hδ => OMA.P_mo_430375.mass_eq_zero n hδ, ?_, ?_⟩
  · let t : ℝ := Real.log (Real.sqrt 2) / (1 + Real.sqrt 2)
    have hden : 0 < 1 + Real.sqrt 2 := by positivity
    have hsq2_pos : 0 < Real.sqrt 2 := by positivity
    have hexp : Real.exp t = Real.sqrt 2 * Real.exp (t * (-Real.sqrt 2)) := by
      have ht : t * (1 + Real.sqrt 2) = Real.log (Real.sqrt 2) := div_mul_cancel₀ _ hden.ne'
      have hsplit : t = Real.log (Real.sqrt 2) + t * (-Real.sqrt 2) := by linarith
      calc Real.exp t = Real.exp (Real.log (Real.sqrt 2) + t * (-Real.sqrt 2)) := by
            congr 1
        _ = Real.sqrt 2 * Real.exp (t * (-Real.sqrt 2)) := by
            rw [Real.exp_add, Real.exp_log hsq2_pos]
    have hsum1 : (∑ a : A, p t a * f a) = 0 := by
      rw [OMA.P_mo_430375.sum_option_bool]
      simp only [p, f, mul_zero, mul_one]
      rw [hexp]
      ring
    refine ⟨t, hsum1, ?_⟩
    have : (∑ a : A, p t a * (-f a)) = -(∑ a : A, p t a * f a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [this, hsum1, neg_zero]
  · refine ⟨fun _ => 0, ?_, tendsto_const_nhds⟩
    intro δ hδ
    simp only [OMA.P_mo_430375.mass_eq_zero _ hδ]
    exact tendsto_const_nhds
  · intro t
    dsimp only [p]
    rw [OMA.P_mo_430375.sum_option_bool]
    positivity
