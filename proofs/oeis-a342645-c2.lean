import OMAStatements.S_oeis_a342645_c2

/-!
# Proof of `oeis-a342645-c2`

- Part 1 (`parent_main`): Proves the diagonal polynomial theorem verbatim, adapted from
  the parent proof of `oeis-a342645` by `@M00M00M00` (PR 229054) and `@Cameron-Lyons`
  (latest shortening on main).
- Part 2 (`macmahon`): Proves MacMahon's major-index generating polynomial by inserting the
  largest element `Fin.last s` into `Equiv.Perm (Fin s)` and showing the major-index shift
  is an injective map `Fin (s + 1) → Fin (s + 1)`.
- Part 3 (`majPoly_spec`): Connects MacMahon's polynomial to `triangle n k` via formal power
  series `(1 - X) * subst L (exp ℚ) = 1` where `L = ∑_{i >= 1} X^i / i`, establishing the
  existence and uniqueness of `P_n(x)` and `n! * P_n.coeff k = triangle n k`.
- Part 4 (`examples`): Verifies rows 2 and 3 and `triangle n (n - 1) = (n^2 - 3n) / 2`.

Credit: `@pankajarm`; extending `oeis-a342645` by `@darylmartis` (statement PR 80620),
`@M00M00M00` (first proof PR 229054), and `@Cameron-Lyons` (latest shortening on main).
-/

namespace A342645C2

open OMA.S_oeis_a342645_c2
open Polynomial Finset

/-! ### Part 1: Parent diagonal polynomial theorem -/

private lemma shiftAux (A B : ℚ[X]) (m j : ℕ) :
    (A * (X * B) ^ j).coeff m = if j ≤ m then (A * B ^ j).coeff (m - j) else 0 := by
  rw [mul_pow, mul_left_comm, coeff_X_pow_mul']

private lemma coeff_binomial (A B : ℚ[X]) (m N : ℕ) :
    (A * (1 + X * B) ^ N).coeff m =
      ∑ j ∈ range (m + 1), (N.choose j : ℚ) * (A * (X * B) ^ j).coeff m := by
  rw [add_comm, add_pow, mul_sum, finsetSum_coeff]
  simp only [one_pow, mul_one, ← mul_assoc, coeff_mul_natCast]
  refine sum_congr_of_eq_on_inter ?_ ?_ fun _ _ _ => mul_comm _ _
  · intro j _ hj
    simp only [mem_range] at hj
    rw [shiftAux, if_neg (by omega), zero_mul]
  · intro j _ hj
    simp only [mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

private noncomputable def cc (m j : ℕ) : ℚ :=
  (euler m * (X * logTail m) ^ j).coeff m

private noncomputable def PP (m : ℕ) : ℚ[X] :=
  ∑ j ∈ range (m + 1), C (cc m j / (j.factorial : ℚ)) * descPochhammer ℚ (m + j)

private lemma parent_main :
    ∀ m : ℕ, ∃ P : ℚ[X], P.natDegree = 2 * m ∧
      P.leadingCoeff = ((2 : ℚ) ^ m * (m.factorial : ℚ))⁻¹ ∧
      ∀ n : ℕ, m ≤ n → P.eval (n : ℚ) = triangle n (n - m) := by
  intro m
  have L : (PP m).natDegree ≤ 2 * m := by
    unfold PP
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    have := mem_range.mp hj
    omega
  have top : (PP m).coeff (2 * m) = ((2 : ℚ) ^ m * m.factorial)⁻¹ := by
    have e : (euler m).eval 0 = 1 := by
      rw [euler, eval_prod]
      exact prod_eq_one fun j _ => by simp
    have t : (logTail m).eval 0 = 2⁻¹ := by
      rw [logTail, eval_finsetSum, sum_range_succ']
      simp
    have h1 : (descPochhammer ℚ (m + m)).coeff (2 * m) = 1 := by
      simpa [two_mul, descPochhammer_natDegree] using
        (monic_descPochhammer ℚ (m + m)).coeff_natDegree
    rw [PP, finsetSum_coeff, sum_range_succ, Finset.sum_eq_zero, zero_add, coeff_C_mul, h1,
      mul_one, cc, shiftAux, if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_mul,
      eval_pow, e, t, one_mul, inv_pow, div_eq_mul_inv, mul_inv]
    intro j hj
    have := mem_range.mp hj
    have hd : (descPochhammer ℚ (m + j)).natDegree < 2 * m := by
      rw [descPochhammer_natDegree]; omega
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt hd, mul_zero]
  have D := natDegree_eq_of_le_of_coeff_ne_zero L (by rw [top]; positivity)
  refine ⟨PP m, D, by rw [leadingCoeff, D, top], ?_⟩
  intro n h
  unfold triangle
  rw [if_pos (Nat.sub_le n m), Nat.sub_sub_self h, coeff_binomial, mul_sum]
  unfold PP
  rw [eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  have hf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  unfold cc
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    ← Nat.descFactorial_mul_descFactorial (Nat.le_add_right m j), Nat.add_sub_cancel_left,
    Nat.descFactorial_eq_factorial_mul_choose (n - m) j]
  push_cast
  rw [div_mul_eq_mul_div, div_eq_iff hf]
  ring

/-! ### Part 2: MacMahon's major-index generating polynomial -/

private def insertLast {s : ℕ} (π : Equiv.Perm (Fin s)) (j : Fin (s + 1)) :
    Equiv.Perm (Fin (s + 1)) where
  toFun k :=
    if h1 : k.1 < j.1 then (π ⟨k.1, by omega⟩).castSucc
    else if h2 : k.1 = j.1 then Fin.last s
    else (π ⟨k.1 - 1, by omega⟩).castSucc
  invFun y :=
    if h : y.1 < s then
      let i := π.symm ⟨y.1, h⟩
      if i.1 < j.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
    else j
  left_inv k := by
    by_cases h1 : k.1 < j.1
    · have hlt : (π ⟨k.1, by omega⟩).1 < s := (π ⟨k.1, by omega⟩).2
      simp only [dif_pos h1, Fin.val_castSucc, dif_pos hlt]
      have hsymm : π.symm ⟨(π ⟨k.1, by omega⟩).1, hlt⟩ = ⟨k.1, by omega⟩ := by simp
      apply Fin.ext
      simp only [hsymm, if_pos h1]
    · by_cases h2 : k.1 = j.1
      · simp only [dif_neg h1, dif_pos h2, Fin.val_last, lt_irrefl, ↓reduceDIte]
        exact Fin.ext h2.symm
      · have hlt : (π ⟨k.1 - 1, by omega⟩).1 < s := (π ⟨k.1 - 1, by omega⟩).2
        simp only [dif_neg h1, dif_neg h2, Fin.val_castSucc, dif_pos hlt]
        have hsymm : π.symm ⟨(π ⟨k.1 - 1, by omega⟩).1, hlt⟩ = ⟨k.1 - 1, by omega⟩ := by simp
        have hnot : ¬ (k.1 - 1 < j.1) := by omega
        apply Fin.ext
        simp only [hsymm, if_neg hnot]
        omega
  right_inv y := by
    by_cases h : y.1 < s
    · simp only [dif_pos h]
      by_cases hi : (π.symm ⟨y.1, h⟩).1 < j.1
      · simp only [if_pos hi, dif_pos hi]
        have happ : π ⟨(π.symm ⟨y.1, h⟩).1, by omega⟩ = ⟨y.1, h⟩ := by simp
        exact Fin.ext (by simp [happ])
      · have h1 : ¬ ((π.symm ⟨y.1, h⟩).1 + 1 < j.1) := by omega
        have h2 : ¬ ((π.symm ⟨y.1, h⟩).1 + 1 = j.1) := by omega
        simp only [if_neg hi, dif_neg h1, dif_neg h2]
        exact Fin.ext (by simp)
    · simp only [dif_neg h, lt_irrefl, ↓reduceDIte]
      exact Fin.ext (by simp; omega)

private def removeLast {s : ℕ} (σ : Equiv.Perm (Fin (s + 1))) : Equiv.Perm (Fin s) :=
  let j := σ.symm (Fin.last s)
  have hne : ∀ i : Fin s, (σ (if i.1 < j.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩)).1 < s := by
    intro i
    have h1 : (if i.1 < j.1 then (⟨i.1, by omega⟩ : Fin (s + 1)) else ⟨i.1 + 1, by omega⟩) ≠ j := by
      intro heq
      split_ifs at heq with hi
      · have := congrArg Fin.val heq; dsimp at this; omega
      · have := congrArg Fin.val heq; dsimp at this; omega
    have h2 : σ (if i.1 < j.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩) ≠ Fin.last s := by
      intro heq
      exact h1 (by simpa [j] using congrArg σ.symm heq)
    have h3 := (σ (if i.1 < j.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩)).2
    have h4 : (σ (if i.1 < j.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩)).1 ≠ s :=
      fun h => h2 (Fin.ext h)
    omega
  have hne_inv : ∀ y : Fin s, σ.symm y.castSucc ≠ j := by
    intro y heq
    have := congrArg σ heq
    simp [j] at this
  { toFun := fun i => ⟨(σ (if i.1 < j.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩)).1, hne i⟩
    invFun := fun y =>
      let k := σ.symm y.castSucc
      have hkj : k.1 ≠ j.1 := fun h => hne_inv y (Fin.ext h)
      if hk : k.1 < j.1 then ⟨k.1, by omega⟩ else ⟨k.1 - 1, by omega⟩
    left_inv := by
      intro i
      have h1 : σ.symm (⟨(σ (if i.1 < j.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩)).1, hne i⟩ : Fin s).castSucc =
          (if i.1 < j.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩) := by
        have hcast : (⟨(σ (if i.1 < j.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩)).1, hne i⟩ : Fin s).castSucc =
            σ (if i.1 < j.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩) := Fin.ext rfl
        rw [hcast, σ.symm_apply_apply]
      dsimp only
      apply Fin.ext
      by_cases hi : i.1 < j.1
      · have hval : (σ.symm (⟨(σ (if i.1 < j.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩)).1, hne i⟩ : Fin s).castSucc).1 = i.1 := by
          rw [h1, if_pos hi]
        simp only [hval, dif_pos hi]
      · have hval : (σ.symm (⟨(σ (if i.1 < j.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩)).1, hne i⟩ : Fin s).castSucc).1 = i.1 + 1 := by
          rw [h1, if_neg hi]
        have hnot : ¬ (i.1 + 1 < j.1) := by omega
        simp only [hval, dif_neg hnot]
        omega
    right_inv := by
      intro y
      dsimp only
      have hkj : σ.symm y.castSucc ≠ j := hne_inv y
      have hval : (σ.symm y.castSucc).1 ≠ j.1 := fun h => hkj (Fin.ext h)
      by_cases hk : (σ.symm y.castSucc).1 < j.1
      · simp only [dif_pos hk]
        have hlt : (⟨(σ.symm y.castSucc).1, by omega⟩ : Fin s).1 < j.1 := hk
        simp only [if_pos hlt]
        have hσk : σ ⟨(σ.symm y.castSucc).1, by omega⟩ = y.castSucc := by
          simp
        exact Fin.ext (by simp [hσk])
      · simp only [dif_neg hk]
        have hnot : ¬ (⟨(σ.symm y.castSucc).1 - 1, by omega⟩ : Fin s).1 < j.1 := by dsimp; omega
        simp only [if_neg hnot]
        have hσk : σ ⟨(σ.symm y.castSucc).1 - 1 + 1, by omega⟩ = y.castSucc := by
          have hk1 : (⟨(σ.symm y.castSucc).1 - 1 + 1, by omega⟩ : Fin (s + 1)) = σ.symm y.castSucc :=
            Fin.ext (by dsimp; omega)
          rw [hk1]
          exact σ.apply_symm_apply y.castSucc
        exact Fin.ext (by simp [hσk]) }

private def permSplitEquiv (s : ℕ) :
    Equiv.Perm (Fin s) × Fin (s + 1) ≃ Equiv.Perm (Fin (s + 1)) where
  toFun p := insertLast p.1 p.2
  invFun σ := (removeLast σ, σ.symm (Fin.last s))
  left_inv := by
    rintro ⟨π, j⟩
    have hj : (insertLast π j).symm (Fin.last s) = j := by
      simp [insertLast]
    apply Prod.ext
    · ext i
      simp only [removeLast, Equiv.coe_fn_mk, hj]
      by_cases hi : i.1 < j.1
      · simp only [if_pos hi, insertLast, Equiv.coe_fn_mk, dif_pos hi, Fin.val_castSucc]
      · have h1 : ¬ (i.1 + 1 < j.1) := by omega
        have h2 : ¬ (i.1 + 1 = j.1) := by omega
        simp only [if_neg hi, insertLast, Equiv.coe_fn_mk, dif_neg h1, dif_neg h2,
          Fin.val_castSucc, Nat.add_sub_cancel]
    · exact hj
  right_inv := by
    intro σ
    ext k
    simp only [insertLast, removeLast, Equiv.coe_fn_mk]
    by_cases h1 : k.1 < (σ.symm (Fin.last s)).1
    · simp only [dif_pos h1, Fin.val_castSucc, if_pos h1]
    · by_cases h2 : k.1 = (σ.symm (Fin.last s)).1
      · simp only [dif_neg h1, dif_pos h2, Fin.val_last]
        have hk : k = σ.symm (Fin.last s) := Fin.ext h2
        rw [hk]
        simp
      · have hnot : ¬ (k.1 - 1 < (σ.symm (Fin.last s)).1) := by omega
        simp only [dif_neg h1, dif_neg h2, Fin.val_castSucc, if_neg hnot]
        have hk : (⟨k.1 - 1 + 1, by omega⟩ : Fin (s + 1)) = k := Fin.ext (by dsimp; omega)
        rw [hk]

private def descentSet {s : ℕ} (π : Equiv.Perm (Fin s)) : Finset (Fin (s - 1)) :=
  Finset.univ.filter (fun i : Fin (s - 1) => π ⟨i.1 + 1, by omega⟩ < π ⟨i.1, by omega⟩)

private def tailDescents {s : ℕ} (π : Equiv.Perm (Fin s)) (k : ℕ) : ℕ :=
  ((descentSet π).filter (fun i => k ≤ i.1)).card

private lemma tailDescents_step {s : ℕ} (π : Equiv.Perm (Fin s)) (k : ℕ) :
    tailDescents π k =
      tailDescents π (k + 1) +
        if h : k < s - 1 then
          if π ⟨k + 1, by omega⟩ < π ⟨k, by omega⟩ then 1 else 0
        else 0 := by
  unfold tailDescents
  by_cases hk : k < s - 1
  · by_cases hd : π ⟨k + 1, by omega⟩ < π ⟨k, by omega⟩
    · simp only [dif_pos hk, if_pos hd]
      have hmem : (⟨k, hk⟩ : Fin (s - 1)) ∈ descentSet π := by
        simp [descentSet, hd]
      have hnotmem : (⟨k, hk⟩ : Fin (s - 1)) ∉ (descentSet π).filter (fun i => k + 1 ≤ i.1) := by
        simp
      have heq : (descentSet π).filter (fun i => k ≤ i.1) =
          insert ⟨k, hk⟩ ((descentSet π).filter (fun i => k + 1 ≤ i.1)) := by
        ext i
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hi, hki⟩
          by_cases hkeq : i.1 = k
          · left; exact Fin.ext hkeq
          · right; exact ⟨hi, by omega⟩
        · rintro (rfl | ⟨hi, hki⟩)
          · exact ⟨hmem, le_rfl⟩
          · exact ⟨hi, by omega⟩
      rw [heq, card_insert_of_notMem hnotmem]
    · simp only [dif_pos hk, if_neg hd]
      have heq : (descentSet π).filter (fun i => k ≤ i.1) =
          (descentSet π).filter (fun i => k + 1 ≤ i.1) := by
        ext i
        simp only [mem_filter, descentSet, mem_univ, true_and]
        constructor
        · rintro ⟨hi, hki⟩
          refine ⟨hi, ?_⟩
          by_contra hlt
          have hkeq : i.1 = k := by omega
          have hi' : π ⟨k + 1, by omega⟩ < π ⟨k, by omega⟩ := by
            convert hi using 2 <;> exact Fin.ext (by dsimp; omega)
          exact hd hi'
        · rintro ⟨hi, hki⟩; exact ⟨hi, by omega⟩
      rw [heq, add_zero]
  · simp only [dif_neg hk, add_zero]
    congr 1
    ext i
    simp only [mem_filter]
    constructor <;> rintro ⟨hi, hki⟩ <;> exact ⟨hi, by omega⟩

private lemma tailDescents_le {s : ℕ} (π : Equiv.Perm (Fin s)) (k : ℕ) :
    tailDescents π k ≤ s - 1 - k := by
  unfold tailDescents
  have hsub : (descentSet π).filter (fun i : Fin (s - 1) => k ≤ i.1) ⊆
      Finset.univ.filter (fun i : Fin (s - 1) => k ≤ i.1) :=
    filter_subset_filter _ (subset_univ _)
  calc ((descentSet π).filter (fun i => k ≤ i.1)).card
      ≤ (Finset.univ.filter (fun i : Fin (s - 1) => k ≤ i.1)).card := card_le_card hsub
    _ ≤ s - 1 - k := by
      have hmap : (Finset.univ.filter (fun i : Fin (s - 1) => k ≤ i.1)).card ≤
          (Finset.Ico k (s - 1)).card := by
        refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
        · intro i hi
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hi
          simp only [mem_coe, mem_Ico]
          exact ⟨hi, i.2⟩
        · intro i₁ _ i₂ _ h; exact Fin.ext h
      simpa [Nat.card_Ico] using hmap

private lemma add_tailDescents_mono {s : ℕ} (π : Equiv.Perm (Fin s)) {a b : ℕ} (hab : a ≤ b) :
    a + tailDescents π a ≤ b + tailDescents π b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Nat.succ_eq_add_one]
    have hstep := tailDescents_step π m
    split_ifs at hstep <;> omega

private def majDelta {s : ℕ} (π : Equiv.Perm (Fin s)) (j : Fin (s + 1)) : ℕ :=
  if h : j.1 < s then
    if hj : 0 < j.1 then
      if π ⟨j.1, h⟩ < π ⟨j.1 - 1, by omega⟩ then
        1 + tailDescents π j.1
      else
        j.1 + 1 + tailDescents π j.1
    else
      j.1 + 1 + tailDescents π j.1
  else 0

private lemma majDelta_lt {s : ℕ} (π : Equiv.Perm (Fin s)) (j : Fin (s + 1)) :
    majDelta π j < s + 1 := by
  unfold majDelta
  have hle := tailDescents_le π j.1
  split_ifs <;> omega

private lemma majDelta_injective {s : ℕ} (π : Equiv.Perm (Fin s)) :
    Function.Injective (majDelta π) := by
  have hclass : ∀ j : Fin (s + 1),
      (j.1 = s ∧ majDelta π j = 0) ∨
      (∃ hj1 : 0 < j.1, ∃ hj2 : j.1 < s, π ⟨j.1, hj2⟩ < π ⟨j.1 - 1, by omega⟩ ∧
        majDelta π j = tailDescents π (j.1 - 1) ∧
        1 ≤ majDelta π j ∧ majDelta π j ≤ tailDescents π 0) ∨
      (∃ hj2 : j.1 < s, (∀ hj1 : 0 < j.1, ¬ π ⟨j.1, hj2⟩ < π ⟨j.1 - 1, by omega⟩) ∧
        majDelta π j = j.1 + 1 + tailDescents π j.1 ∧
        tailDescents π 0 + 1 ≤ majDelta π j) := by
    intro j
    by_cases h : j.1 < s
    · by_cases hj : 0 < j.1
      · by_cases hd : π ⟨j.1, h⟩ < π ⟨j.1 - 1, by omega⟩
        · right; left
          refine ⟨hj, h, hd, ?_, ?_, ?_⟩
          · have hstep := tailDescents_step π (j.1 - 1)
            have hlt : j.1 - 1 < s - 1 := by omega
            have hd' : π ⟨j.1 - 1 + 1, by omega⟩ < π ⟨j.1 - 1, by omega⟩ := by
              convert hd using 2; exact Fin.ext (by dsimp; omega)
            simp only [dif_pos hlt, if_pos hd'] at hstep
            have hsub : j.1 - 1 + 1 = j.1 := by omega
            rw [hsub] at hstep
            simp only [majDelta, dif_pos h, dif_pos hj, if_pos hd]
            omega
          · simp only [majDelta, dif_pos h, dif_pos hj, if_pos hd]; omega
          · have hstep := tailDescents_step π (j.1 - 1)
            have hlt : j.1 - 1 < s - 1 := by omega
            have hd' : π ⟨j.1 - 1 + 1, by omega⟩ < π ⟨j.1 - 1, by omega⟩ := by
              convert hd using 2; exact Fin.ext (by dsimp; omega)
            simp only [dif_pos hlt, if_pos hd'] at hstep
            have hsub : j.1 - 1 + 1 = j.1 := by omega
            rw [hsub] at hstep
            have hmono : tailDescents π (j.1 - 1) ≤ tailDescents π 0 := by
              unfold tailDescents
              exact card_le_card (filter_subset_filter _ (by
                intro i hi; exact hi)) |>.trans (by
                exact card_le_card (by intro i hi; simp only [mem_filter] at hi ⊢; exact ⟨hi.1, Nat.zero_le _⟩))
            simp only [majDelta, dif_pos h, dif_pos hj, if_pos hd]
            omega
        · right; right
          refine ⟨h, fun _ => hd, ?_, ?_⟩
          · simp only [majDelta, dif_pos h, dif_pos hj, if_neg hd]
          · have hm := add_tailDescents_mono π (Nat.zero_le j.1)
            simp only [majDelta, dif_pos h, dif_pos hj, if_neg hd]
            omega
      · right; right
        refine ⟨h, fun hj' => absurd hj' hj, ?_, ?_⟩
        · simp only [majDelta, dif_pos h, dif_neg hj]
        · have hm := add_tailDescents_mono π (Nat.zero_le j.1)
          simp only [majDelta, dif_pos h, dif_neg hj]
          omega
    · left
      exact ⟨by omega, by simp [majDelta, dif_neg h]⟩
  intro j₁ j₂ heq
  rcases hclass j₁ with ⟨h1s, h1v⟩ | ⟨h1p, h1lt, h1d, h1v, h1lo, h1hi⟩ | ⟨h1lt, h1nd, h1v, h1lo⟩
  · rcases hclass j₂ with ⟨h2s, _⟩ | ⟨_, _, _, _, h2lo, _⟩ | ⟨_, _, _, h2lo⟩
    · exact Fin.ext (by omega)
    · omega
    · omega
  · rcases hclass j₂ with ⟨_, h2v⟩ | ⟨h2p, h2lt, h2d, h2v, _, _⟩ | ⟨_, _, _, h2lo⟩
    · omega
    · by_contra hne
      have hlt_or : j₁.1 < j₂.1 ∨ j₂.1 < j₁.1 := by
        rcases lt_trichotomy j₁.1 j₂.1 with h | h | h
        · exact Or.inl h
        · exact absurd (Fin.ext h) hne
        · exact Or.inr h
      have hstrict : ∀ {a b : Fin (s + 1)}, a.1 < b.1 →
          ∀ (hap : 0 < a.1) (halt : a.1 < s), π ⟨a.1, halt⟩ < π ⟨a.1 - 1, by omega⟩ →
          tailDescents π (b.1 - 1) < tailDescents π (a.1 - 1) := by
        intro a b hab hap halt had
        have hstep := tailDescents_step π (a.1 - 1)
        have hlt : a.1 - 1 < s - 1 := by omega
        have hd' : π ⟨a.1 - 1 + 1, by omega⟩ < π ⟨a.1 - 1, by omega⟩ := by
          convert had using 2; exact Fin.ext (by dsimp; omega)
        simp only [dif_pos hlt, if_pos hd'] at hstep
        have hsub : a.1 - 1 + 1 = a.1 := by omega
        rw [hsub] at hstep
        have hle : tailDescents π (b.1 - 1) ≤ tailDescents π a.1 := by
          unfold tailDescents
          exact card_le_card (fun i hi => by
            simp only [mem_filter] at hi ⊢
            exact ⟨hi.1, by omega⟩)
        omega
      rcases hlt_or with hlt | hlt
      · have := hstrict hlt h1p h1lt h1d; omega
      · have := hstrict hlt h2p h2lt h2d; omega
    · omega
  · rcases hclass j₂ with ⟨_, h2v⟩ | ⟨_, _, _, _, _, h2hi⟩ | ⟨h2lt, h2nd, h2v, _⟩
    · omega
    · omega
    · by_contra hne
      have hlt_or : j₁.1 < j₂.1 ∨ j₂.1 < j₁.1 := by
        rcases lt_trichotomy j₁.1 j₂.1 with h | h | h
        · exact Or.inl h
        · exact absurd (Fin.ext h) hne
        · exact Or.inr h
      have hstrict : ∀ {a b : Fin (s + 1)}, a.1 < b.1 →
          ∀ (hblt : b.1 < s), (∀ hbp : 0 < b.1, ¬ π ⟨b.1, hblt⟩ < π ⟨b.1 - 1, by omega⟩) →
          a.1 + 1 + tailDescents π a.1 < b.1 + 1 + tailDescents π b.1 := by
        intro a b hab hblt hbnd
        have hbp : 0 < b.1 := by omega
        have hstep := tailDescents_step π (b.1 - 1)
        have hlt : b.1 - 1 < s - 1 := by omega
        have hnd' : ¬ π ⟨b.1 - 1 + 1, by omega⟩ < π ⟨b.1 - 1, by omega⟩ := by
          intro h; apply hbnd hbp; convert h using 2; exact Fin.ext (by dsimp; omega)
        simp only [dif_pos hlt, if_neg hnd', add_zero] at hstep
        have hsub : b.1 - 1 + 1 = b.1 := by omega
        rw [hsub] at hstep
        have hmono := add_tailDescents_mono π (show a.1 ≤ b.1 - 1 by omega)
        omega
      rcases hlt_or with hlt | hlt
      · have := hstrict hlt h2lt h2nd; omega
      · have := hstrict hlt h1lt h1nd; omega

private lemma majorIndex_insertLast {s : ℕ} (π : Equiv.Perm (Fin s)) (j : Fin (s + 1)) :
    majorIndex (insertLast π j) = majorIndex π + majDelta π j := by
  unfold majorIndex
  have hterm : ∀ i : Fin s,
      (if (insertLast π j) ⟨i.1 + 1, by omega⟩ < (insertLast π j) ⟨i.1, by omega⟩ then i.1 + 1 else 0) =
      if h1 : i.1 + 1 < j.1 then
        if π ⟨i.1 + 1, by omega⟩ < π ⟨i.1, by omega⟩ then i.1 + 1 else 0
      else if h2 : i.1 + 1 = j.1 then
        0
      else if h3 : i.1 = j.1 then
        j.1 + 1
      else
        if π ⟨i.1, by omega⟩ < π ⟨i.1 - 1, by omega⟩ then i.1 + 1 else 0 := by
    intro i
    by_cases h1 : i.1 + 1 < j.1
    · have hi : i.1 < j.1 := by omega
      simp only [insertLast, Equiv.coe_fn_mk, dif_pos h1, dif_pos hi, Fin.castSucc_lt_castSucc_iff]
    · by_cases h2 : i.1 + 1 = j.1
      · have hi : i.1 < j.1 := by omega
        simp only [insertLast, Equiv.coe_fn_mk, dif_neg h1, dif_pos h2, dif_pos hi]
        have hnot : ¬ (Fin.last s < (π ⟨i.1, by omega⟩).castSucc) := by
          simp [Fin.lt_def]
        simp [hnot]
      · by_cases h3 : i.1 = j.1
        · have hi1 : ¬ (i.1 + 1 < j.1) := by omega
          have hi2 : ¬ (i.1 + 1 = j.1) := by omega
          have hi0 : ¬ (i.1 < j.1) := by omega
          simp only [insertLast, Equiv.coe_fn_mk, dif_neg hi1, dif_neg hi2, dif_neg hi0, dif_pos h3]
          simp [h3]
        · have hi1 : ¬ (i.1 + 1 < j.1) := by omega
          have hi2 : ¬ (i.1 + 1 = j.1) := by omega
          have hi0 : ¬ (i.1 < j.1) := by omega
          simp only [insertLast, Equiv.coe_fn_mk, dif_neg hi1, dif_neg hi2, dif_neg hi0, dif_neg h3,
            Fin.castSucc_lt_castSucc_iff]
          have heq : (⟨i.1 + 1 - 1, by omega⟩ : Fin s) = ⟨i.1, by omega⟩ := Fin.ext (by dsimp)
          rw [heq]
  trans (∑ k ∈ range s,
      if h1 : k + 1 < j.1 then
        if hlt : k + 1 < s then
          if π ⟨k + 1, hlt⟩ < π ⟨k, by omega⟩ then k + 1 else 0
        else 0
      else if h2 : k + 1 = j.1 then 0
      else if h3 : k = j.1 then j.1 + 1
      else
        if hlt : k < s then
          if π ⟨k, hlt⟩ < π ⟨k - 1, by omega⟩ then k + 1 else 0
        else 0)
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hterm i]
    split_ifs <;> first | rfl | omega
  · -- Compute directly by splitting `range s` around `j.1`
    by_cases hjs : j.1 < s
    · -- `0 ≤ j.1 < s`
      have h1_sum : ∑ i : Fin (s - 1),
          (if π ⟨i.1 + 1, by omega⟩ < π ⟨i.1, by omega⟩ then i.1 + 1 else 0) =
          ∑ k ∈ range (s - 1),
            if hk : k < s - 1 then
              if π ⟨k + 1, by omega⟩ < π ⟨k, by omega⟩ then k + 1 else 0
            else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun i _ => ?_
        rw [dif_pos i.2]
      have htail : tailDescents π j.1 =
          ∑ k ∈ Ico j.1 (s - 1),
            if hk : k < s - 1 then
              if π ⟨k + 1, by omega⟩ < π ⟨k, by omega⟩ then 1 else 0
            else 0 := by
        unfold tailDescents descentSet
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
        trans (∑ k ∈ range (s - 1),
          if j.1 ≤ k then
            if hk : k < s - 1 then
              if π ⟨k + 1, by omega⟩ < π ⟨k, by omega⟩ then 1 else 0
            else 0
          else 0)
        · rw [← Fin.sum_univ_eq_sum_range]
          refine sum_congr rfl fun i _ => ?_
          rw [dif_pos i.2]
          split_ifs <;> rfl
        · rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun k _ => k) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [mem_filter, mem_range] at hk
            exact mem_Ico.mpr ⟨hk.2, hk.1⟩
          · intro _ _ _ _ h; exact h
          · intro k hk
            rw [mem_Ico] at hk
            exact ⟨k, mem_filter.mpr ⟨mem_range.mpr hk.2, hk.1⟩, rfl⟩
          · intro k hk
            simp only [mem_filter, mem_range] at hk
            simp only [dif_pos hk.1]
      -- Split LHS `range s` into `Ico 0 j.1`, `{j.1}`, `Ico (j.1 + 1) s`
      have hsplit_lhs : range s = Ico 0 j.1 ∪ {j.1} ∪ Ico (j.1 + 1) s := by
        ext k; simp only [mem_range, mem_union, mem_Ico, mem_singleton]; omega
      have hdisj1 : Disjoint (Ico 0 j.1) {j.1} := by
        rw [disjoint_singleton_right, mem_Ico]; omega
      have hdisj2 : Disjoint (Ico 0 j.1 ∪ {j.1}) (Ico (j.1 + 1) s) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [mem_union, mem_Ico, mem_singleton] at hk1 hk2
        omega
      rw [hsplit_lhs, sum_union hdisj2, sum_union hdisj1, sum_singleton]
      -- Evaluate middle term `k = j.1`
      have hmid : (if h1 : j.1 + 1 < j.1 then
          if hlt : j.1 + 1 < s then
            if π ⟨j.1 + 1, hlt⟩ < π ⟨j.1, by omega⟩ then j.1 + 1 else 0
          else 0
        else if h2 : j.1 + 1 = j.1 then 0
        else if h3 : j.1 = j.1 then j.1 + 1
        else
          if hlt : j.1 < s then
            if π ⟨j.1, hlt⟩ < π ⟨j.1 - 1, by omega⟩ then j.1 + 1 else 0
          else 0) = j.1 + 1 := by
        split_ifs <;> omega
      rw [hmid]
      -- Evaluate right part `Ico (j.1 + 1) s`, shift by `k ↦ k + 1` from `Ico j.1 (s - 1)`
      have hright : ∑ k ∈ Ico (j.1 + 1) s,
          (if h1 : k + 1 < j.1 then
            if hlt : k + 1 < s then
              if π ⟨k + 1, hlt⟩ < π ⟨k, by omega⟩ then k + 1 else 0
            else 0
          else if h2 : k + 1 = j.1 then 0
          else if h3 : k = j.1 then j.1 + 1
          else
            if hlt : k < s then
              if π ⟨k, hlt⟩ < π ⟨k - 1, by omega⟩ then k + 1 else 0
            else 0) =
          (∑ k ∈ Ico j.1 (s - 1),
            if hk : k < s - 1 then
              if π ⟨k + 1, by omega⟩ < π ⟨k, by omega⟩ then k + 1 else 0
            else 0) + tailDescents π j.1 := by
        rw [htail, ← Finset.sum_add_distrib]
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_Ico] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [mem_Ico] at hk₁ hk₂; omega
        · intro k hk; rw [mem_Ico] at hk
          exact ⟨k + 1, mem_Ico.mpr (by omega), by omega⟩
        · intro k hk
          rw [mem_Ico] at hk
          have h1 : ¬ (k + 1 < j.1) := by omega
          have h2 : ¬ (k + 1 = j.1) := by omega
          have h3 : ¬ (k = j.1) := by omega
          have hlt : k < s := hk.2
          have hlt' : k - 1 < s - 1 := by omega
          simp only [dif_neg h1, dif_neg h2, dif_neg h3, dif_pos hlt, dif_pos hlt']
          have hsub : k - 1 + 1 = k := by omega
          have hcond : (π ⟨k, hlt⟩ < π ⟨k - 1, by omega⟩) ↔
              (π ⟨k - 1 + 1, by omega⟩ < π ⟨k - 1, by omega⟩) := by
            constructor <;> (intro h; convert h using 2; exact Fin.ext (by dsimp; omega))
          by_cases hc : π ⟨k, hlt⟩ < π ⟨k - 1, by omega⟩
          · rw [if_pos hc, if_pos (hcond.mp hc), if_pos (hcond.mp hc)]; omega
          · rw [if_neg hc, if_neg (mt hcond.mpr hc), if_neg (mt hcond.mpr hc)]
      rw [hright, h1_sum]
      -- Split `range (s - 1)` into `Ico 0 j.1` and `Ico j.1 (s - 1)`
      have hsplit_rhs : range (s - 1) = Ico 0 (min j.1 (s - 1)) ∪ Ico j.1 (s - 1) := by
        ext k; simp only [mem_range, mem_union, mem_Ico]; omega
      have hdisj_rhs : Disjoint (Ico 0 (min j.1 (s - 1))) (Ico j.1 (s - 1)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2; rw [mem_Ico] at hk1 hk2; omega
      rw [hsplit_rhs, sum_union hdisj_rhs]
      -- Compare `Ico 0 j.1` on LHS with `Ico 0 (min j.1 (s - 1))` on RHS
      have hmin : min j.1 (s - 1) = j.1 := Nat.min_eq_left (by omega)
      rw [hmin]
      by_cases hj0 : 0 < j.1
      · have hIco_split : Ico 0 j.1 = Ico 0 (j.1 - 1) ∪ {j.1 - 1} := by
          ext k; simp only [mem_Ico, mem_union, mem_singleton]; omega
        have hdisj0 : Disjoint (Ico 0 (j.1 - 1)) {j.1 - 1} := by
          rw [disjoint_singleton_right, mem_Ico]; omega
        rw [hIco_split, sum_union hdisj0, sum_union hdisj0, sum_singleton, sum_singleton]
        have hsame : ∑ k ∈ Ico 0 (j.1 - 1),
            (if h1 : k + 1 < j.1 then
              if hlt : k + 1 < s then
                if π ⟨k + 1, hlt⟩ < π ⟨k, by omega⟩ then k + 1 else 0
              else 0
            else if h2 : k + 1 = j.1 then 0
            else if h3 : k = j.1 then j.1 + 1
            else
              if hlt : k < s then
                if π ⟨k, hlt⟩ < π ⟨k - 1, by omega⟩ then k + 1 else 0
              else 0) =
            ∑ k ∈ Ico 0 (j.1 - 1),
              if hk : k < s - 1 then
                if π ⟨k + 1, by omega⟩ < π ⟨k, by omega⟩ then k + 1 else 0
              else 0 := by
          refine sum_congr rfl fun k hk => ?_
          rw [mem_Ico] at hk
          rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
        rw [hsame]
        have hlast_lhs : (if h1 : j.1 - 1 + 1 < j.1 then
            if hlt : j.1 - 1 + 1 < s then
              if π ⟨j.1 - 1 + 1, hlt⟩ < π ⟨j.1 - 1, by omega⟩ then j.1 - 1 + 1 else 0
            else 0
          else if h2 : j.1 - 1 + 1 = j.1 then 0
          else if h3 : j.1 - 1 = j.1 then j.1 + 1
          else
            if hlt : j.1 - 1 < s then
              if π ⟨j.1 - 1, hlt⟩ < π ⟨j.1 - 1 - 1, by omega⟩ then j.1 - 1 + 1 else 0
            else 0) = 0 := by
          rw [dif_neg (by omega), dif_pos (by omega)]
        rw [hlast_lhs, add_zero]
        have hlast_rhs_lt : j.1 - 1 < s - 1 := by omega
        rw [dif_pos hlast_rhs_lt]
        have hcond : (π ⟨j.1 - 1 + 1, by omega⟩ < π ⟨j.1 - 1, by omega⟩) ↔
            (π ⟨j.1, hjs⟩ < π ⟨j.1 - 1, by omega⟩) := by
          constructor <;> (intro h; convert h using 2; exact Fin.ext (by dsimp; omega))
        simp only [majDelta, dif_pos hjs, dif_pos hj0]
        by_cases hd : π ⟨j.1, hjs⟩ < π ⟨j.1 - 1, by omega⟩
        · rw [if_pos (hcond.mpr hd), if_pos hd]; omega
        · rw [if_neg (mt hcond.mp hd), if_neg hd]; omega
      · have hjz : j.1 = 0 := by omega
        simp only [majDelta, dif_pos hjs, dif_neg hj0]
        simp only [hjz, Ico_self, sum_empty, zero_add]
        omega
    · -- `j.1 = s`
      have hjeq : j.1 = s := by omega
      simp only [majDelta, dif_neg hjs, add_zero]
      have h1_sum : ∑ i : Fin (s - 1),
          (if π ⟨i.1 + 1, by omega⟩ < π ⟨i.1, by omega⟩ then i.1 + 1 else 0) =
          ∑ k ∈ range (s - 1),
            if hk : k < s - 1 then
              if π ⟨k + 1, by omega⟩ < π ⟨k, by omega⟩ then k + 1 else 0
            else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun i _ => ?_
        rw [dif_pos i.2]
      rw [h1_sum]
      by_cases hs0 : s = 0
      · subst hs0; simp
      · have hsplit : range s = range (s - 1) ∪ {s - 1} := by
          ext k; simp only [mem_range, mem_union, mem_singleton]; omega
        have hdisj : Disjoint (range (s - 1)) {s - 1} := by
          rw [disjoint_singleton_right, mem_range]; omega
        rw [hsplit, sum_union hdisj, sum_singleton]
        have hlast : (if h1 : s - 1 + 1 < j.1 then
            if hlt : s - 1 + 1 < s then
              if π ⟨s - 1 + 1, hlt⟩ < π ⟨s - 1, by omega⟩ then s - 1 + 1 else 0
            else 0
          else if h2 : s - 1 + 1 = j.1 then 0
          else if h3 : s - 1 = j.1 then j.1 + 1
          else
            if hlt : s - 1 < s then
              if π ⟨s - 1, hlt⟩ < π ⟨s - 1 - 1, by omega⟩ then s - 1 + 1 else 0
            else 0) = 0 := by
          rw [dif_neg (by omega), dif_pos (by omega)]
        rw [hlast, add_zero]
        refine sum_congr rfl fun k hk => ?_
        have hks : k < s - 1 := mem_range.mp hk
        rw [dif_pos (by omega), dif_pos (by omega), dif_pos hks]

private lemma macmahon (s : ℕ) :
    (∑ π : Equiv.Perm (Fin s), (X : ℚ[X]) ^ majorIndex π) =
      ∏ j ∈ Finset.range s, ∑ r ∈ Finset.range (j + 1), (X : ℚ[X]) ^ r := by
  induction s with
  | zero =>
    simp [majorIndex]
  | succ s ih =>
    rw [Finset.prod_range_succ, ← ih]
    rw [← Equiv.sum_comp (permSplitEquiv s)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine sum_congr rfl fun π _ => ?_
    simp only [permSplitEquiv, Equiv.coe_fn_mk]
    have hsum : ∑ j : Fin (s + 1), (X : ℚ[X]) ^ majorIndex (insertLast π j) =
        (X : ℚ[X]) ^ majorIndex π * ∑ j : Fin (s + 1), (X : ℚ[X]) ^ majDelta π j := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [majorIndex_insertLast, pow_add]
    rw [hsum]
    congr 1
    -- `j ↦ ⟨majDelta π j, majDelta_lt π j⟩` is a bijection `Fin (s + 1) ≃ Fin (s + 1)`
    let f : Fin (s + 1) → Fin (s + 1) := fun j => ⟨majDelta π j, majDelta_lt π j⟩
    have hf_inj : Function.Injective f := fun a b h =>
      majDelta_injective π (congrArg Fin.val h)
    have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
    rw [← Fin.sum_univ_eq_sum_range (fun r => (X : ℚ[X]) ^ r)]
    exact Fintype.sum_bijective f hf_bij _ _ fun j => rfl

/-! ### Part 3: Formal power series bridge from MacMahon to `triangle` -/

private noncomputable def logPS : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (n : ℚ)⁻¹

private lemma logPS_constantCoeff : PowerSeries.constantCoeff logPS = 0 := by
  simp [logPS]

private lemma logPS_hasSubst : PowerSeries.HasSubst logPS :=
  PowerSeries.HasSubst.of_constantCoeff_zero logPS_constantCoeff

private lemma derivative_logPS :
    (1 - PowerSeries.X) * PowerSeries.derivative ℚ logPS = 1 := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero,
      PowerSeries.coeff_derivative]
    simp [logPS]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, ← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul',
      if_pos (Nat.succ_le_succ (Nat.zero_le n)), Nat.add_sub_cancel,
      PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, PowerSeries.coeff_one,
      if_neg (Nat.succ_ne_zero n)]
    simp only [logPS, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma derivative_exp_self :
    PowerSeries.derivative ℚ (PowerSeries.exp ℚ) = PowerSeries.exp ℚ := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
  simp only [Nat.factorial_succ, Nat.cast_mul]
  have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

private lemma one_sub_X_mul_exp_logPS :
    (1 - PowerSeries.X) * PowerSeries.subst logPS (PowerSeries.exp ℚ) = 1 := by
  set E : PowerSeries ℚ := PowerSeries.subst logPS (PowerSeries.exp ℚ)
  have hderiv : PowerSeries.derivative ℚ ((1 - PowerSeries.X) * E) = 0 := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, PowerSeries.derivative_X,
      PowerSeries.derivative_subst logPS_hasSubst, derivative_exp_self]
    simp only [smul_eq_mul, zero_sub]
    calc (1 - PowerSeries.X) * (PowerSeries.subst logPS (PowerSeries.exp ℚ) * PowerSeries.derivative ℚ logPS) + E * (-1)
        = E * ((1 - PowerSeries.X) * PowerSeries.derivative ℚ logPS - 1) := by ring
      _ = E * (1 - 1) := by rw [derivative_logPS]
      _ = 0 := by ring
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero, one_mul]
    dsimp only [E]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' logPS_hasSubst]
    rw [finsum_eq_single _ 0]
    · simp [PowerSeries.coeff_exp]
    · intro d hd
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        logPS_constantCoeff, zero_pow hd, smul_zero]
  | succ n =>
    have hc := congrArg (PowerSeries.coeff n) hderiv
    rw [PowerSeries.coeff_derivative, map_zero] at hc
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]
    exact (mul_eq_zero.mp hc).resolve_right hne

private lemma exp_logPS_pow (s : ℕ) :
    (PowerSeries.subst logPS (PowerSeries.exp ℚ)) ^ s =
      PowerSeries.subst logPS (PowerSeries.rescale (s : ℚ) (PowerSeries.exp ℚ)) := by
  induction s with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, PowerSeries.rescale_zero, RingHom.comp_apply,
      PowerSeries.constantCoeff_exp, map_one]
    ext n
    rw [PowerSeries.coeff_subst' logPS_hasSubst, finsum_eq_single _ 0]
    · simp
    · intro d hd
      rw [PowerSeries.coeff_one, if_neg hd, zero_smul]
  | succ s ih =>
    rw [pow_succ, ih]
    have hmul : PowerSeries.subst logPS (PowerSeries.rescale (s : ℚ) (PowerSeries.exp ℚ)) *
        PowerSeries.subst logPS (PowerSeries.exp ℚ) =
        PowerSeries.subst logPS (PowerSeries.rescale (s : ℚ) (PowerSeries.exp ℚ) *
          PowerSeries.rescale (1 : ℚ) (PowerSeries.exp ℚ)) := by
      rw [PowerSeries.rescale_one, RingHom.id_apply, ← PowerSeries.subst_mul logPS_hasSubst]
    rw [hmul, PowerSeries.exp_mul_exp_eq_exp_add]
    push_cast
    rfl

private noncomputable def logUnit : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n : ℚ) + 1)⁻¹

private lemma logPS_eq_X_mul_logUnit :
    logPS = PowerSeries.X * logUnit := by
  ext n
  cases n with
  | zero => simp [logPS]
  | succ n =>
    rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul',
      if_pos (Nat.succ_le_succ (Nat.zero_le n)), Nat.add_sub_cancel]
    simp [logPS, logUnit]

private lemma logUnit_eq_one_add_tail (m : ℕ) :
    ∀ d ≤ m, PowerSeries.coeff d logUnit =
      PowerSeries.coeff d ((1 + X * logTail m : ℚ[X]) : PowerSeries ℚ) := by
  intro d hd
  rw [Polynomial.coeff_coe]
  cases d with
  | zero =>
    simp [logUnit]
  | succ d =>
    simp only [logUnit, PowerSeries.coeff_mk, coeff_add, coeff_one,
      if_neg (Nat.succ_ne_zero d), zero_add, coeff_X_mul]
    unfold logTail
    rw [finsetSum_coeff, Finset.sum_eq_single d]
    · simp [coeff_C_mul, coeff_X_pow]
      ring
    · intro i _ hid
      simp [coeff_C_mul, coeff_X_pow, Ne.symm hid]
    · intro hd'
      exfalso; apply hd'; rw [mem_range]; omega

private lemma coeff_pow_eq_of_coeff_eq {f g : PowerSeries ℚ} {n : ℕ}
    (h : ∀ d ≤ n, PowerSeries.coeff d f = PowerSeries.coeff d g) (k : ℕ) :
    ∀ d ≤ n, PowerSeries.coeff d (f ^ k) = PowerSeries.coeff d (g ^ k) := by
  induction k with
  | zero => intro d _; simp
  | succ k ih =>
    intro d hd
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = d := HasAntidiagonal.mem_antidiagonal.mp hp
    rw [ih p.1 (by omega), h p.2 (by omega)]

private lemma coeff_mul_eq_of_coeff_eq {f₁ f₂ g₁ g₂ : PowerSeries ℚ} {n : ℕ}
    (h1 : ∀ d ≤ n, PowerSeries.coeff d f₁ = PowerSeries.coeff d f₂)
    (h2 : ∀ d ≤ n, PowerSeries.coeff d g₁ = PowerSeries.coeff d g₂) :
    ∀ d ≤ n, PowerSeries.coeff d (f₁ * g₁) = PowerSeries.coeff d (f₂ * g₂) := by
  intro d hd
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = d := HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

private lemma coeff_euler_eq {m n : ℕ} (hmn : m ≤ n) :
    ∀ d ≤ m, PowerSeries.coeff d ((euler n : ℚ[X]) : PowerSeries ℚ) =
      PowerSeries.coeff d ((euler m : ℚ[X]) : PowerSeries ℚ) := by
  induction hmn with
  | refl => intro _ _; rfl
  | @step r hmr ih =>
    intro d hd
    have hmr' : m ≤ r := hmr
    have hstep : euler (r + 1) = euler r * (1 - X ^ (r + 1)) := by
      unfold euler; rw [Finset.prod_range_succ]
    rw [hstep, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X, mul_sub, mul_one, map_sub]
    have hzero : PowerSeries.coeff d ((euler r : PowerSeries ℚ) * PowerSeries.X ^ (r + 1)) = 0 := by
      rw [mul_comm, PowerSeries.coeff_X_pow_mul']
      rw [if_neg (by omega)]
    rw [hzero, sub_zero]
    exact ih d hd

private lemma coeff_logPS_pow_eq_zero {k d : ℕ} (h : d < k) :
    PowerSeries.coeff d (logPS ^ k) = 0 := by
  rw [logPS_eq_X_mul_logUnit, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

private noncomputable def majPoly (n : ℕ) : ℚ[X] :=
  ∑ k ∈ range (n + 1), C (triangle n k / (n.factorial : ℚ)) * X ^ k

private lemma majPoly_coeff (n k : ℕ) (hk : k ≤ n) :
    (n.factorial : ℚ) * (majPoly n).coeff k = triangle n k := by
  unfold majPoly
  rw [finsetSum_coeff, Finset.sum_eq_single k]
  · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
    have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    field_simp
  · intro i _ hik
    rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hik), mul_zero]
  · intro hk'
    exfalso; apply hk'; rw [mem_range]; omega

private lemma majPoly_natDegree (n : ℕ) : (majPoly n).natDegree = n := by
  have hle : (majPoly n).natDegree ≤ n := by
    unfold majPoly
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact Nat.lt_succ_iff.mp (mem_range.mp hk)
  have htop : (majPoly n).coeff n = (n.factorial : ℚ)⁻¹ := by
    have h := majPoly_coeff n n le_rfl
    have ht : triangle n n = 1 := by
      simp [triangle, euler, coeff_zero_eq_eval_zero]
    rw [ht] at h
    exact eq_inv_of_mul_eq_one_right h
  exact natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [htop]; positivity)

private lemma majPoly_eval (n s : ℕ) (hns : n ≤ s) :
    (majPoly n).eval (s : ℚ) = (majCount s n : ℚ) := by
  -- Step 1: Relate `majCount s n` to `coeff n` of MacMahon's polynomial
  have hcount : (majCount s n : ℚ) =
      (∑ π : Equiv.Perm (Fin s), (X : ℚ[X]) ^ majorIndex π).coeff n := by
    rw [finsetSum_coeff]
    simp only [coeff_X_pow]
    unfold majCount
    rw [Finset.card_filter, Nat.cast_sum]
    refine sum_congr rfl fun π _ => ?_
    by_cases h : majorIndex π = n
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hcount, macmahon]
  -- Step 2: `(1 - X)^s * F_s = euler s` in `PowerSeries ℚ`
  set F : ℚ[X] := ∏ j ∈ range s, ∑ r ∈ range (j + 1), (X : ℚ[X]) ^ r
  have hmul_ps : ((1 - PowerSeries.X : PowerSeries ℚ) ^ s) * (F : PowerSeries ℚ) =
      (euler s : PowerSeries ℚ) := by
    have h1 : ((1 - X : ℚ[X]) ^ s * F : ℚ[X]) = euler s := by
      have : (1 - X : ℚ[X]) ^ s = ∏ _j ∈ range s, (1 - X : ℚ[X]) := by
        simp [Finset.prod_const]
      rw [this]
      dsimp only [F]
      rw [← Finset.prod_mul_distrib]
      unfold euler
      refine Finset.prod_congr rfl fun j _ => ?_
      have hgs := geom_sum_mul_neg (X : ℚ[X]) (j + 1)
      linear_combination hgs
    have h2 := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) h1
    simpa using h2
  -- Step 3: Multiply by `(subst logPS (exp ℚ)) ^ s`
  set Es : PowerSeries ℚ := PowerSeries.subst logPS (PowerSeries.rescale (s : ℚ) (PowerSeries.exp ℚ))
  have hF_ps : (F : PowerSeries ℚ) = (euler s : PowerSeries ℚ) * Es := by
    have hinv : (1 - PowerSeries.X) ^ s * Es = 1 := by
      dsimp only [Es]
      rw [← exp_logPS_pow, ← mul_pow, one_sub_X_mul_exp_logPS, one_pow]
    calc (F : PowerSeries ℚ)
        = ((1 - PowerSeries.X) ^ s * Es) * (F : PowerSeries ℚ) := by rw [hinv, one_mul]
      _ = ((1 - PowerSeries.X) ^ s * (F : PowerSeries ℚ)) * Es := by ring
      _ = (euler s : PowerSeries ℚ) * Es := by rw [hmul_ps]
  -- Step 4: Read `coeff n`
  rw [← Polynomial.coeff_coe, hF_ps]
  rw [coeff_mul_eq_of_coeff_eq (coeff_euler_eq hns) (fun _ _ => rfl) n le_rfl]
  rw [PowerSeries.coeff_mul]
  -- Expand `Es = subst logPS (rescale s (exp ℚ))`
  have hEs_coeff : ∀ d ≤ n, PowerSeries.coeff d Es =
      ∑ k ∈ range (n + 1), ((s : ℚ) ^ k / (k.factorial : ℚ)) * PowerSeries.coeff d (logPS ^ k) := by
    intro d hd
    dsimp only [Es]
    rw [PowerSeries.coeff_subst' logPS_hasSubst]
    rw [finsum_eq_sum_of_support_subset (s := range (n + 1))]
    · refine sum_congr rfl fun k _ => ?_
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      simp only [smul_eq_mul, div_eq_mul_inv, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    · intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      rw [mem_coe, mem_range]
      by_contra hge
      apply hk
      rw [coeff_logPS_pow_eq_zero (by omega), smul_zero]
  have hstep1 : ∑ p ∈ HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff p.1 (euler n : PowerSeries ℚ) * PowerSeries.coeff p.2 Es =
      ∑ p ∈ HasAntidiagonal.antidiagonal n,
        ∑ k ∈ range (n + 1),
          ((s : ℚ) ^ k / (k.factorial : ℚ)) *
            (PowerSeries.coeff p.1 (euler n : PowerSeries ℚ) * PowerSeries.coeff p.2 (logPS ^ k)) := by
    refine sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
    rw [hEs_coeff p.2 (by omega), Finset.mul_sum]
    refine sum_congr rfl fun k _ => by ring
  rw [hstep1, Finset.sum_comm]
  -- Evaluate `majPoly n` at `s`
  unfold majPoly
  rw [eval_finsetSum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [eval_mul, eval_C, eval_pow, eval_X, ← Finset.mul_sum, ← PowerSeries.coeff_mul]
  -- Show `(euler n * logPS ^ k).coeff n = (euler (n - k) * (1 + X * logTail (n - k)) ^ k).coeff (n - k)`
  have htrunc : PowerSeries.coeff n ((euler n : PowerSeries ℚ) * logPS ^ k) =
      (euler (n - k) * (1 + X * logTail (n - k)) ^ k).coeff (n - k) := by
    rw [logPS_eq_X_mul_logUnit, mul_pow, mul_left_comm, PowerSeries.coeff_X_pow_mul',
      if_pos hkn]
    rw [coeff_mul_eq_of_coeff_eq (coeff_euler_eq (Nat.sub_le n k))
      (coeff_pow_eq_of_coeff_eq (logUnit_eq_one_add_tail (n - k)) k) (n - k) le_rfl]
    rw [← Polynomial.coe_pow, ← Polynomial.coe_mul, Polynomial.coeff_coe]
  -- Combine factorial ratio
  unfold triangle
  rw [if_pos hkn, ← htrunc]
  have hf_n : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hf_k : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hdesc : (n.descFactorial (n - k) : ℚ) * (k.factorial : ℚ) = (n.factorial : ℚ) := by
    have hnat : n.descFactorial (n - k) * k.factorial = n.factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le n k)
      rw [Nat.sub_sub_self hkn] at h1
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      linarith
    exact_mod_cast hnat
  field_simp
  linear_combination (PowerSeries.coeff n ((euler n : PowerSeries ℚ) * logPS ^ k) * (s : ℚ) ^ k) * hdesc

private lemma majPoly_spec :
    ∀ n : ℕ, ∃! P : ℚ[X],
      P.natDegree = n ∧
      (∀ x : ℕ, n ≤ x → P.eval (x : ℚ) = (majCount x n : ℚ)) ∧
      (∀ k : ℕ, k ≤ n → (n.factorial : ℚ) * P.coeff k = triangle n k) := by
  intro n
  refine ⟨majPoly n, ⟨majPoly_natDegree n, majPoly_eval n, majPoly_coeff n⟩, ?_⟩
  rintro P ⟨_, hP_eval, _⟩
  by_contra hne
  have hsub_ne : P - majPoly n ≠ 0 := sub_ne_zero.mpr hne
  set d := (P - majPoly n).natDegree
  have hroots : ∀ x ∈ (Finset.Ico n (n + d + 1)).image (Nat.cast : ℕ → ℚ),
      x ∈ (P - majPoly n).roots := by
    intro q hq
    rw [mem_image] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    rw [mem_Ico] at hx
    rw [Polynomial.mem_roots hsub_ne, IsRoot.def, eval_sub, hP_eval x hx.1,
      majPoly_eval n x hx.1, sub_self]
  have hcard_le : ((Finset.Ico n (n + d + 1)).image (Nat.cast : ℕ → ℚ)).card ≤
      (P - majPoly n).roots.card := by
    calc ((Finset.Ico n (n + d + 1)).image (Nat.cast : ℕ → ℚ)).card
        = ((Finset.Ico n (n + d + 1)).image (Nat.cast : ℕ → ℚ)).val.card := rfl
      _ ≤ (P - majPoly n).roots.card :=
          Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr fun q hq => hroots q hq)
  have hcard_eq : ((Finset.Ico n (n + d + 1)).image (Nat.cast : ℕ → ℚ)).card = d + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Ico]
    omega
  have hbound := Polynomial.card_roots' (P - majPoly n)
  omega

/-! ### Part 4: Site examples -/

private lemma row2_examples :
    triangle 2 0 = -2 ∧ triangle 2 1 = -1 ∧ triangle 2 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold triangle
    have hp : euler 2 * (1 + X * logTail 2) ^ 0 = 1 - X - X ^ 2 + X ^ 3 := by
      simp [euler, Finset.prod_range_succ]; ring
    rw [if_pos (by omega), show (2 - 0 : ℕ) = 2 by rfl, hp]
    simp [coeff_one, coeff_X, coeff_X_pow]
  · unfold triangle
    have hp : euler 1 * (1 + X * logTail 1) ^ 1 =
        1 - C (1 / 2 : ℚ) * X - C (1 / 6 : ℚ) * X ^ 2 - C (1 / 3 : ℚ) * X ^ 3 := by
      simp only [euler, logTail, Finset.prod_range_succ, Finset.prod_range_zero,
        Finset.sum_range_succ, Finset.sum_range_zero, pow_one, one_mul, zero_add,
        Nat.cast_zero, Nat.cast_one, pow_zero, mul_one]
      have hC1 : (C ((2 : ℚ)⁻¹) : ℚ[X]) = C (1 / 2) := by norm_num
      have hC2 : (C ((1 + 2 : ℚ)⁻¹) : ℚ[X]) = C (1 / 3) := by norm_num
      rw [hC1, hC2]
      have hsub : (C (1 / 2 : ℚ) : ℚ[X]) - C (1 / 3 : ℚ) = C (1 / 6 : ℚ) := by
        rw [← map_sub]; norm_num
      have h1 : (1 : ℚ[X]) - C (1 / 2 : ℚ) = C (1 / 2 : ℚ) := by
        rw [← map_one C, ← map_sub]; norm_num
      linear_combination -(X ^ 2) * hsub - X * h1
    rw [if_pos (by omega), show (2 - 1 : ℕ) = 1 by rfl, hp]
    simp [coeff_one, coeff_X_pow]
  · simp [triangle, euler, coeff_zero_eq_eval_zero]

private lemma row3_examples :
    triangle 3 0 = 0 ∧ triangle 3 1 = -7 ∧ triangle 3 2 = 0 ∧ triangle 3 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold triangle
    have hp : euler 3 * (1 + X * logTail 3) ^ 0 =
        1 - X - X ^ 2 + X ^ 4 + X ^ 5 - X ^ 6 := by
      simp [euler, Finset.prod_range_succ]; ring
    rw [if_pos (by omega), show (3 - 0 : ℕ) = 3 by rfl, hp]
    simp [coeff_one, coeff_X, coeff_X_pow]
  · unfold triangle
    rw [if_pos (by omega), show (3 - 1 : ℕ) = 2 by rfl]
    have hp : euler 2 * (1 + X * logTail 2) ^ 1 =
        1 - C (1 / 2 : ℚ) * X - C (7 / 6 : ℚ) * X ^ 2 + C (5 / 12 : ℚ) * X ^ 3 -
          C (1 / 12 : ℚ) * X ^ 4 + C (1 / 12 : ℚ) * X ^ 5 + C (1 / 4 : ℚ) * X ^ 6 := by
      have h1 : euler 2 = 1 - X - X ^ 2 + X ^ 3 := by
        simp [euler, Finset.prod_range_succ]; ring
      have h2 : 1 + X * logTail 2 =
          1 + C (1 / 2 : ℚ) * X + C (1 / 3 : ℚ) * X ^ 2 + C (1 / 4 : ℚ) * X ^ 3 := by
        simp only [logTail, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, mul_one]
        have h12 : (C ((2 : ℚ)⁻¹) : ℚ[X]) = C (1 / 2) := by norm_num
        have h13 : (C ((1 + 2 : ℚ)⁻¹) : ℚ[X]) = C (1 / 3) := by norm_num
        have h14 : (C ((2 + 2 : ℚ)⁻¹) : ℚ[X]) = C (1 / 4) := by norm_num
        rw [h12, h13, h14]; ring
      rw [pow_one, h1, h2]
      have hc1 : (C (1 / 2 : ℚ) : ℚ[X]) - 1 = -C (1 / 2 : ℚ) := by
        rw [← map_one C, ← map_sub, ← map_neg]; norm_num
      have hc2 : (C (1 / 3 : ℚ) : ℚ[X]) - C (1 / 2 : ℚ) - 1 = -C (7 / 6 : ℚ) := by
        rw [← map_one C, ← map_sub, ← map_sub, ← map_neg]; norm_num
      have hc3 : (C (1 / 4 : ℚ) : ℚ[X]) - C (1 / 3 : ℚ) - C (1 / 2 : ℚ) + 1 = C (5 / 12 : ℚ) := by
        rw [← map_one C, ← map_sub, ← map_sub, ← map_add]; norm_num
      have hc4 : -(C (1 / 4 : ℚ) : ℚ[X]) - C (1 / 3 : ℚ) + C (1 / 2 : ℚ) = -(C (1 / 12 : ℚ)) := by
        rw [← map_neg, ← map_sub, ← map_add]; norm_num
      have hc5 : -(C (1 / 4 : ℚ) : ℚ[X]) + C (1 / 3 : ℚ) = C (1 / 12 : ℚ) := by
        rw [← map_neg, ← map_add]; norm_num
      linear_combination X * hc1 + X ^ 2 * hc2 + X ^ 3 * hc3 + X ^ 4 * hc4 + X ^ 5 * hc5
    rw [hp]
    simp [coeff_one, coeff_X_pow]
    norm_num
  · unfold triangle
    rw [if_pos (by omega), show (3 - 2 : ℕ) = 1 by rfl, coeff_binomial]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.choose_one_right,
      Nat.cast_ofNat, pow_one]
    have he1 : euler 1 = 1 - X := by simp [euler]
    have h0 : (euler 1).coeff 1 = -1 := by rw [he1, coeff_sub, coeff_one, coeff_X]; norm_num
    have h1 : (euler 1 * (X * logTail 1)).coeff 1 = (2 : ℚ)⁻¹ := by
      rw [he1, ← pow_one (X * logTail 1), shiftAux, if_pos le_rfl, Nat.sub_self, pow_one,
        coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_one, eval_X, sub_zero, one_mul]
      simp [logTail, Finset.sum_range_succ]
    rw [h0, h1]
    norm_num
  · simp [triangle, euler, coeff_zero_eq_eval_zero]

private lemma diag1_example (n : ℕ) (hn : 1 ≤ n) :
    triangle n (n - 1) = ((n : ℚ) ^ 2 - 3 * n) / 2 := by
  unfold triangle
  rw [if_pos (Nat.sub_le n 1), Nat.sub_sub_self hn, Nat.descFactorial_one, coeff_binomial]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.choose_one_right,
    pow_one]
  have he1 : euler 1 = 1 - X := by simp [euler]
  have h0 : (euler 1).coeff 1 = -1 := by rw [he1, coeff_sub, coeff_one, coeff_X]; norm_num
  have h1 : (euler 1 * (X * logTail 1)).coeff 1 = (2 : ℚ)⁻¹ := by
    rw [he1, ← pow_one (X * logTail 1), shiftAux, if_pos le_rfl, Nat.sub_self, pow_one,
      coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_one, eval_X, sub_zero, one_mul]
    simp [logTail, Finset.sum_range_succ]
  rw [h0, h1, Nat.cast_sub hn, Nat.cast_one]
  ring

end A342645C2

theorem OMA.solution : type_of% @OMA.S_oeis_a342645_c2.main :=
  ⟨A342645C2.parent_main,
   A342645C2.majPoly_spec,
   ⟨A342645C2.macmahon, A342645C2.row2_examples, A342645C2.row3_examples,
    A342645C2.diag1_example⟩⟩
