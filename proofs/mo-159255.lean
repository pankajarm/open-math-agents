import OMAStatements.S_mo_159255

namespace OMA.S_mo_159255.Sol1
open MvPolynomial Function

variable {K : Type} [Field K] {n : ℕ}

lemma eval_comp (y : Fin n → K) (f : Fin n → MvPolynomial (Fin n) K) (P : MvPolynomial (Fin n) K) :
    eval y (aeval f P) = eval (fun j => eval y (f j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma eval_dehom (i : Fin n) (y : Fin n → K) (P : MvPolynomial (Fin n) K) :
    eval y (dehom i P) = eval (update y i 1) P := by
  have e : (fun j => eval y (if j = i then (1 : MvPolynomial (Fin n) K) else X j)) = update y i 1 := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [dehom, eval_comp, e]

lemma deriv_dehom (i j : Fin n) (hji : j ≠ i) (y : Fin n → K) (P : MvPolynomial (Fin n) K) :
    eval y (pderiv j (dehom i P)) = eval (update y i 1) (pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [dehom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, eval_dehom]
    by_cases hk : k = i
    · subst hk; simp [dehom, hji, Pi.single_apply]
    · simp [dehom, hk, Pi.single_apply, update_apply]

lemma chart_hom {m : ℕ} {Q : MvPolynomial (Fin n) K} (hQ : Q.IsHomogeneous m) (i : Fin n) :
    chart i Q = X i ^ m * dehom i Q := by
  have hc : (chart i : MvPolynomial (Fin n) K →ₐ[K] _) =
      aeval fun j => X i * (if j = i then 1 else X j) := by
    unfold chart; congr 1; funext j; split_ifs <;> simp
  rw [hc, dehom]
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hdeg := hQ (mem_support_iff.1 hs)
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← hdeg, Finsupp.weight_apply]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum]
  ring

end OMA.S_mo_159255.Sol1

open OMA.S_mo_159255 OMA.S_mo_159255.Sol1 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_159255.main := by
  refine ⟨fun K _ n m Q hQ i => chart_hom hQ i, ?_⟩
  intro K _ n d F hF i
  set N := F.totalDegree
  let G : MvPolynomial (Fin n) K :=
    ∑ k ∈ Finset.range (N + 1), X i ^ (k - d) * dehom i (homogeneousComponent k F)
  have hchart : chart i F = X i ^ d * G := by
    conv_lhs => rw [← sum_homogeneousComponent F]
    simp only [G, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [chart_hom (homogeneousComponent_isHomogeneous k F)]
    by_cases hk : k < d
    · simp [hF k hk]
    · rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (not_lt.1 hk)]
  have hFd : ∀ k, k ≠ d → ∀ y : Fin n → K, y i = 0 →
      eval y (X i ^ (k - d) * dehom i (homogeneousComponent k F)) = 0 := by
    intro k hk y hy
    rcases lt_or_gt_of_ne hk with h | h
    · simp [hF k h]
    · simp [hy, zero_pow (Nat.sub_ne_zero_of_lt h)]
  have hGy : ∀ y : Fin n → K, y i = 0 →
      eval y G = eval y (dehom i (homogeneousComponent d F)) := by
    intro y hy
    simp only [G, map_sum]
    by_cases hd : d ∈ Finset.range (N + 1)
    · rw [Finset.sum_eq_single d (fun k _ hk => hFd k hk y hy) (fun h => absurd hd h)]
      simp
    · rw [Finset.sum_eq_zero (fun k _ => ?_)]
      · rw [homogeneousComponent_eq_zero d F (by simp [Finset.mem_range] at hd; omega)]
        simp
      · by_cases hk : k = d
        · subst hk; exact absurd (by assumption) hd
        · exact hFd k hk y hy
  refine ⟨G, hchart, ?_, hGy, ?_⟩
  · intro x hx
    have e := congrArg (eval (fun j => if j = i then x i else x j / x i)) hchart
    rw [chart, eval_comp] at e
    have hx' : (fun j => eval (fun j => if j = i then x i else x j / x i)
        (if j = i then X i else X i * X j)) = x := by
      funext j; by_cases h : j = i
      · subst h; simp
      · simp [h]; field_simp
    rw [hx'] at e
    rw [e]; simp [hx]
  · intro hsm y hy hG0
    by_contra hne
    push_neg at hne
    set Q := homogeneousComponent d F
    let z := Function.update y i 1
    have hz : z ≠ 0 := by
      intro h; have := congrFun h i; simp [z] at this
    have hQz : eval z Q = 0 := by rw [← eval_dehom, ← hGy y hy, hG0]
    have hder : ∀ j, j ≠ i → eval z (pderiv j Q) = 0 := by
      intro j hj
      rw [← deriv_dehom i j hj, ← hne j hj]
      simp only [G, map_sum]
      rw [Finset.sum_eq_single d]
      · simp [Q]
      · intro k _ hk
        rcases lt_or_gt_of_ne hk with h | h
        · simp [hF k h]
        · simp [Derivation.leibniz, pderiv_X, hj, hy, zero_pow (Nat.sub_ne_zero_of_lt h),
            Pi.single_apply]
      · intro hd
        rw [homogeneousComponent_eq_zero d F (by simp [Finset.mem_range] at hd; omega)]
        simp
    have heul := congrArg (eval z) (homogeneousComponent_isHomogeneous d F).sum_X_mul_pderiv
    simp only [map_sum, map_mul, eval_X, map_nsmul] at heul
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hder j hj, mul_zero])
      (by simp)] at heul
    simp only [z, Function.update_self, one_mul] at heul
    obtain ⟨j, hj⟩ := hsm z hz hQz
    have hQz' : eval (Function.update y i 1) (homogeneousComponent d F) = 0 := hQz
    by_cases hji : j = i
    · subst hji; apply hj; rw [heul, hQz', smul_zero]
    · exact hj (hder j hji)
