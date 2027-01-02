import OMAStatements.S_mo_358038_c2
import Mathlib

namespace OMA.W0_358

open OMA.S_mo_358038_c2

theorem perm_upper {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (h : ∀ i j, j < i → X i j = 0) :
    X.permanent = ∏ i, X i i := by
  unfold Matrix.permanent
  rw [Fintype.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp
  · intro σ hσ
    have hex : ∃ i, i < σ i := by
      by_contra hne
      push Not at hne
      apply hσ
      have hsum : ∑ i, ((σ i : Fin m) : ℕ) = ∑ i, ((i : Fin m) : ℕ) :=
        Equiv.sum_comp σ (fun i : Fin m => (i : ℕ))
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin m)), ((σ i : Fin m) : ℕ) ≤ ((i : Fin m) : ℕ) :=
        fun i _ => hne i
      have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hsum
      ext i
      simpa using heq i (Finset.mem_univ i)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (h _ _ hi)

theorem upper_mem {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (hX : X ∈ upperPos m) :
    X.permanent = ∏ i, X i i := perm_upper X hX.1

theorem convex_upper (m : ℕ) : Convex ℝ (upperPos m) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simp [hX.1 i j hij, hY.1 i j hij]
  · have h1 := hX.2 i
    have h2 := hY.2 i
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with h | h
    · subst h
      have : b = 1 := by linarith
      subst this
      simpa using h2
    · nlinarith [mul_pos h h1, mul_nonneg hb h2.le]

theorem perm_pos {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (hX : X ∈ upperPos m) :
    0 < X.permanent := by
  rw [upper_mem X hX]
  exact Finset.prod_pos fun i _ => hX.2 i

theorem concave_upper (m : ℕ) :
    ConcaveOn ℝ (upperPos m) (fun X => Real.log X.permanent) := by
  refine ⟨convex_upper m, fun X hX Y hY a b ha hb hab => ?_⟩
  have hZ := convex_upper m hX hY ha hb hab
  simp only
  rw [upper_mem X hX, upper_mem Y hY, upper_mem _ hZ,
    Real.log_prod (fun i _ => (hX.2 i).ne'), Real.log_prod (fun i _ => (hY.2 i).ne'),
    Real.log_prod (fun i _ => (hZ.2 i).ne'), smul_eq_mul, smul_eq_mul, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 (hX.2 i))
    (Set.mem_Ioi.2 (hY.2 i)) ha hb hab
  simpa [smul_eq_mul] using this

theorem bump_key (n : ℕ) (s : ℝ) (σ : Equiv.Perm (Fin (n + 2)))
    (h : ∀ i, bump n s (σ i) i ≠ 0) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have key : ∀ i, σ i = i ∨ (σ i = 0 ∧ i = 1) ∨ (σ i = 1 ∧ i = 0) := by
    intro i
    have hi := h i
    simp only [bump, Matrix.of_apply] at hi
    split_ifs at hi with h1 h2
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd rfl hi
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
  have hother : ∀ i, i ≠ 0 → i ≠ 1 → σ i = i := by
    intro i hi0 hi1
    rcases key i with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact absurd h hi1
    · exact absurd h hi0
  rcases key 1 with h1 | ⟨h1, _⟩ | ⟨_, h1⟩
  · left
    have h0 : σ 0 = 0 := by
      rcases key 0 with h0 | ⟨_, h0⟩ | ⟨h0, _⟩
      · exact h0
      · exact absurd h0 h01
      · exact absurd (σ.injective (h0.trans h1.symm)) h01
    ext i
    by_cases hi0 : i = 0
    · subst hi0; simp [h0]
    by_cases hi1 : i = 1
    · subst hi1; simp [h1]
    simp [hother i hi0 hi1]
  · right
    have h0 : σ 0 = 1 := by
      rcases key 0 with h0 | ⟨_, h0⟩ | ⟨h0, _⟩
      · exact absurd (σ.injective (h0.trans h1.symm)) h01
      · exact absurd h0 h01
      · exact h0
    ext i
    by_cases hi0 : i = 0
    · subst hi0; simp [h0]
    by_cases hi1 : i = 1
    · subst hi1; simp [h1]
    simp [hother i hi0 hi1, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  · exact absurd h1 h01.symm

theorem perm_bump (n : ℕ) (s : ℝ) : (bump n s).permanent = 1 + s ^ 2 := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
  unfold Matrix.permanent
  rw [Fintype.sum_eq_add (1 : Equiv.Perm (Fin (n + 2))) (Equiv.swap 0 1)]
  · have hA : ∏ i, bump n s ((1 : Equiv.Perm (Fin (n + 2))) i) i = 1 := by
      simp [bump]
    have hB : ∏ i, bump n s (Equiv.swap (0 : Fin (n + 2)) 1 i) i = s * s := by
      rw [Fintype.prod_eq_mul 0 1 h01]
      · simp [bump, h01, h01.symm]
      · intro x hx
        rw [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
        simp [bump]
    rw [hA, hB]
    ring
  · intro h
    have := congrArg (fun σ : Equiv.Perm (Fin (n + 2)) => σ 0) h
    simp at this
  · intro σ hσ
    by_contra hne
    have hall : ∀ i, bump n s (σ i) i ≠ 0 := by
      intro i hi
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    rcases bump_key n s σ hall with h | h
    · exact hσ.1 h
    · exact hσ.2 h

theorem bump_psd (n : ℕ) (s : ℝ) (hs : s ^ 2 = 1) : (bump n s).PosSemidef := by
  let v : Fin (n + 2) → ℝ := fun i => if i = 0 then 1 else if i = 1 then s else 0
  let d : Fin (n + 2) → ℝ := fun i => if i = 0 ∨ i = 1 then 0 else 1
  have hdec : bump n s = Matrix.diagonal d + Matrix.vecMulVec v (star v) := by
    have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
    have hss : s * s = 1 := by rw [← sq]; exact hs
    ext i j
    simp only [bump, Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, v, d, star_trivial]
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0; simp
      by_cases hj1 : j = 1
      · subst hj1; simp [h01]
      simp [hj0, hj1, Ne.symm hj0]
    by_cases hi1 : i = 1
    · subst hi1
      by_cases hj0 : j = 0
      · subst hj0; simp [h01, h01.symm]
      by_cases hj1 : j = 1
      · subst hj1; simp [h01.symm, hss]
      simp [hj0, hj1, Ne.symm hj1]
    by_cases hij : i = j
    · subst hij; simp [hi0, hi1]
    simp [hi0, hi1, hij]
  rw [hdec]
  refine Matrix.PosSemidef.add (Matrix.PosSemidef.diagonal ?_) (Matrix.posSemidef_vecMulVec_self_star v)
  intro i
  simp only [d, Pi.zero_apply]
  split_ifs <;> norm_num

end OMA.W0_358

theorem OMA.solution : type_of% @OMA.S_mo_358038_c2.main := by
  intro n
  have hmid : (1 / 2 : ℝ) • OMA.S_mo_358038_c2.bump n 1 + (1 / 2 : ℝ) • OMA.S_mo_358038_c2.bump n (-1)
      = 1 := by
    ext i j
    simp only [OMA.S_mo_358038_c2.bump, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Matrix.one_apply]
    split_ifs <;> norm_num
  have hI : (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).permanent = 1 := Matrix.permanent_one
  refine ⟨⟨OMA.W0_358.convex_upper _, ?_, ?_, fun X hX => OMA.W0_358.perm_pos X hX,
    OMA.W0_358.concave_upper _⟩, ⟨OMA.W0_358.bump_psd n 1 (by norm_num),
    OMA.W0_358.bump_psd n (-1) (by norm_num), ?_, ?_, ?_, ?_⟩, ⟨Matrix.PosSemidef.one, ?_, ?_⟩⟩
  · intro d hd
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)
    · simpa using hd i
  · refine ⟨Matrix.of fun i j => if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0,
      ⟨fun i j hij => ?_, fun i => ?_⟩, fun d hd => ?_⟩
    · have hne : i ≠ j := ne_of_gt hij
      have hno : ¬ (i = 0 ∧ j = 1) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hij (by simp)
      simp [hne, hno]
    · simp
    · have := congrFun (congrFun hd 0) 1
      have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
      simp [h01] at this
  · rw [OMA.W0_358.perm_bump]; norm_num
  · rw [OMA.W0_358.perm_bump]; norm_num
  · rw [hmid, hI]
  · rw [hmid, hI, OMA.W0_358.perm_bump, OMA.W0_358.perm_bump]
    norm_num
    positivity
  · exact Matrix.PosSemidef.one.smul (by norm_num)
  · have h2 : (1 / 2 : ℝ) • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) +
        (1 / 2 : ℝ) • ((3 : ℝ) • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)) =
        (2 : ℝ) • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) := by
      rw [smul_smul, ← add_smul]; norm_num
    rw [h2, Matrix.permanent_smul, hI, Matrix.permanent_smul, hI]
    norm_num
    have h3 : Real.log 3 < 2 * Real.log 2 := by
      rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    nlinarith
