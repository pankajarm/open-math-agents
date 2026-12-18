import OMAStatements.S_mo_324399
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace OMA_mo_324399

open OMA.S_mo_324399

private lemma normSq_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ normSq x := by
  dsimp only [normSq, dot]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

private lemma normSq_pos_of_ne_zero {m : ℕ} (x : Fin m → ℝ) (hx : x ≠ fun _ => 0) :
    0 < normSq x := by
  have hne : ∃ i, x i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hne
  dsimp only [normSq, dot]
  have hpos : 0 < x i * x i := mul_self_pos.mpr hi
  have hle : x i * x i ≤ ∑ j : Fin m, x j * x j :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  linarith

private lemma normSq_zero {m : ℕ} : normSq (fun _ : Fin m => (0 : ℝ)) = 0 := by
  simp [normSq, dot]

private lemma normSq_smul {m : ℕ} (c : ℝ) (x : Fin m → ℝ) :
    normSq (fun i => c * x i) = c ^ 2 * normSq x := by
  dsimp only [normSq, dot]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => by ring)

private lemma normSq_div_sqrt {m : ℕ} (x : Fin m → ℝ) (hx : x ≠ fun _ => 0) :
    normSq (fun i => x i / Real.sqrt (normSq x)) = 1 := by
  have hpos : 0 < normSq x := normSq_pos_of_ne_zero x hx
  have hsq : Real.sqrt (normSq x) ^ 2 = normSq x := Real.sq_sqrt (le_of_lt hpos)
  have hne : Real.sqrt (normSq x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have h1 : (fun i => x i / Real.sqrt (normSq x)) = fun i => (Real.sqrt (normSq x))⁻¹ * x i := by
    funext i; rw [div_eq_inv_mul]
  rw [h1, normSq_smul, inv_pow, hsq, inv_mul_cancel₀ (ne_of_gt hpos)]

private lemma dot_basisZero {n : ℕ} (hn : 1 ≤ n) (y : Fin (2 * n) → ℝ) :
    dot (basisZero n) y = y ⟨0, by omega⟩ := by
  dsimp only [dot, basisZero]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp
  · intro i _ hi
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma dot_comm {m : ℕ} (x y : Fin m → ℝ) : dot x y = dot y x := by
  dsimp only [dot]
  exact Finset.sum_congr rfl (fun i _ => mul_comm (x i) (y i))

private lemma normSq_sub_basisZero {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n) → ℝ) (hx : normSq x = 1) :
    normSq (fun i => x i - basisZero n i) = 2 * (1 - x ⟨0, by omega⟩) := by
  have h1 : normSq (fun i => x i - basisZero n i) =
      normSq x - 2 * dot (basisZero n) x + normSq (basisZero n) := by
    dsimp only [normSq, dot]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hb : normSq (basisZero n) = 1 := by
    dsimp only [normSq]; rw [dot_basisZero hn]; simp [basisZero]
  rw [h1, hx, hb, dot_basisZero hn]
  ring

private lemma normSq_add_basisZero {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n) → ℝ) (hx : normSq x = 1) :
    normSq (fun i => x i + basisZero n i) = 2 * (1 + x ⟨0, by omega⟩) := by
  have h1 : normSq (fun i => x i + basisZero n i) =
      normSq x + 2 * dot (basisZero n) x + normSq (basisZero n) := by
    dsimp only [normSq, dot]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hb : normSq (basisZero n) = 1 := by
    dsimp only [normSq]; rw [dot_basisZero hn]; simp [basisZero]
  rw [h1, hx, hb, dot_basisZero hn]
  ring

private lemma sq_le_normSq {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    x i ^ 2 ≤ normSq x := by
  dsimp only [normSq, dot]
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)

theorem main_proof (n : ℕ) (hn : 1 ≤ n) :
    ∃ (μ : (Fin (2 * n) → ℝ) → (Fin (2 * n) → ℝ) → (Fin (2 * n) → ℝ))
      (f : (Fin (2 * n) → ℝ) × (Fin (2 * n) → ℝ) → (Fin (2 * n) → ℝ) × ℝ)
      (c₁_pos c₁_neg c₂ : ℝ),
      (∀ x y, normSq x = 1 → normSq y = 1 → normSq (μ x y) = 1) ∧
      (∀ x y, normSq x + normSq y = 1 →
        normSq (f (x, y)).1 + ((f (x, y)).2) ^ 2 = 1) ∧
      (∀ y, normSq y = 1 → f (fun _ => 0, y) = (fun _ => 0, -1)) ∧
      (∀ x, normSq x = 1 → f (x, fun _ => 0) = (fun _ => 0, 1)) ∧
      (∀ x y, normSq x + normSq y = 1 → x ≠ (fun _ => 0) → y ≠ (fun _ => 0) →
        f (x, y) =
          (fun i => 2 * Real.sqrt (normSq x) * Real.sqrt (normSq y) *
              μ (fun j => x j / Real.sqrt (normSq x))
                (fun j => y j / Real.sqrt (normSq y)) i,
            normSq x - normSq y)) ∧
      (∀ x y, normSq x + normSq y = 1 →
        normSq (f (x, y)).1 + ((f (x, y)).2 + 1) ^ 2 = 4 * normSq x ∧
        normSq (f (x, y)).1 + ((f (x, y)).2 - 1) ^ 2 = 4 * normSq y) ∧
      (∀ y, normSq y = 1 → (μ (basisZero n) y = basisZero n ↔ y = basisZero n)) ∧
      c₂ ≠ 0 ∧
      (∃ C₂ : ℝ, ∀ y, normSq y = 1 →
        normSq (fun i => μ (basisZero n) y i -
          (basisZero n i + c₂ * tangentProj (fun j => y j - basisZero n j) i)) ≤
          C₂ * (normSq (fun j => y j - basisZero n j)) ^ 2) ∧
      (∀ x, normSq x = 1 →
        (μ x (basisZero n) = basisZero n ↔
          x = basisZero n ∨ x = fun i => -basisZero n i)) ∧
      c₁_pos ≠ 0 ∧ c₁_neg ≠ 0 ∧
      (∃ C₁ : ℝ,
        (∀ x, normSq x = 1 →
          normSq (fun i => μ x (basisZero n) i -
            (basisZero n i + c₁_pos * tangentProj (fun j => x j - basisZero n j) i)) ≤
            C₁ * (normSq (fun j => x j - basisZero n j)) ^ 2) ∧
        (∀ x, normSq x = 1 →
          normSq (fun i => μ x (basisZero n) i -
            (basisZero n i + c₁_neg * tangentProj (fun j => x j + basisZero n j) i)) ≤
            C₁ * (normSq (fun j => x j + basisZero n j)) ^ 2)) ∧
      |(orientSign (c₁_pos ^ (2 * n - 1)) + (-1) * orientSign (c₁_neg ^ (2 * n - 1))) *
        orientSign (c₂ ^ (2 * n - 1))| = 2 := by
  let μ : (Fin (2 * n) → ℝ) → (Fin (2 * n) → ℝ) → (Fin (2 * n) → ℝ) :=
    fun x y i => 2 * dot x y * x i - y i
  let f : (Fin (2 * n) → ℝ) × (Fin (2 * n) → ℝ) → (Fin (2 * n) → ℝ) × ℝ := fun p =>
    if p.1 = (fun _ => 0) then (fun _ => 0, -1)
    else if p.2 = (fun _ => 0) then (fun _ => 0, 1)
    else (fun i => 2 * Real.sqrt (normSq p.1) * Real.sqrt (normSq p.2) *
            μ (fun j => p.1 j / Real.sqrt (normSq p.1))
              (fun j => p.2 j / Real.sqrt (normSq p.2)) i,
          normSq p.1 - normSq p.2)
  have hμ_unit : ∀ x y, normSq x = 1 → normSq y = 1 → normSq (μ x y) = 1 := by
    intro x y hx hy
    have hexp : normSq (μ x y) =
        4 * (dot x y) ^ 2 * normSq x - 4 * (dot x y) ^ 2 + normSq y := by
      set d := dot x y
      have hmid : ∑ i : Fin (2 * n), 4 * d * x i * y i = 4 * d ^ 2 := by
        calc ∑ i : Fin (2 * n), 4 * d * x i * y i
            = ∑ i : Fin (2 * n), 4 * d * (x i * y i) := Finset.sum_congr rfl (fun i _ => by ring)
          _ = 4 * d * dot x y := by dsimp only [dot]; rw [← Finset.mul_sum]
          _ = 4 * d ^ 2 := by ring
      calc normSq (μ x y)
          = ∑ i : Fin (2 * n), (2 * d * x i - y i) * (2 * d * x i - y i) := rfl
        _ = ∑ i : Fin (2 * n), (4 * d ^ 2 * (x i * x i) - 4 * d * x i * y i + y i * y i) :=
              Finset.sum_congr rfl (fun i _ => by ring)
        _ = 4 * d ^ 2 * normSq x - 4 * d ^ 2 + normSq y := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmid]; rfl
    rw [hexp, hx, hy]
    ring
  have hf_norm : ∀ x y, normSq x + normSq y = 1 → normSq (f (x, y)).1 = 4 * normSq x * normSq y := by
    intro x y hxy
    dsimp only [f]
    split_ifs with hx0 hy0
    · rw [hx0, normSq_zero]; ring
    · rw [hy0, normSq_zero]; ring
    · rw [normSq_smul, hμ_unit _ _ (normSq_div_sqrt x hx0) (normSq_div_sqrt y hy0), mul_one]
      have hsqx : Real.sqrt (normSq x) ^ 2 = normSq x := Real.sq_sqrt (normSq_nonneg x)
      have hsqy : Real.sqrt (normSq y) ^ 2 = normSq y := Real.sq_sqrt (normSq_nonneg y)
      calc (2 * Real.sqrt (normSq x) * Real.sqrt (normSq y)) ^ 2
          = 4 * Real.sqrt (normSq x) ^ 2 * Real.sqrt (normSq y) ^ 2 := by ring
        _ = 4 * normSq x * normSq y := by rw [hsqx, hsqy]
  have hf_snd : ∀ x y, normSq x + normSq y = 1 → (f (x, y)).2 = normSq x - normSq y := by
    intro x y hxy
    dsimp only [f]
    split_ifs with hx0 hy0
    · rw [hx0, normSq_zero] at hxy ⊢; linarith
    · rw [hy0, normSq_zero] at hxy ⊢; linarith
    · rfl
  refine ⟨μ, f, 2, -2, -1, hμ_unit, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  -- 2. f maps S^{4n-1} to S^{2n}
  · intro x y hxy
    rw [hf_norm x y hxy, hf_snd x y hxy]
    nlinarith
  -- 3. f(0, y) = (0, -1)
  · intro y _
    dsimp only [f]
    simp
  -- 4. f(x, 0) = (0, 1)
  · intro x hx
    dsimp only [f]
    have hx0 : x ≠ fun _ => 0 := by
      intro h; rw [h, normSq_zero] at hx; norm_num at hx
    simp [hx0]
  -- 5. f away from poles
  · intro x y _ hx0 hy0
    dsimp only [f]
    simp [hx0, hy0]
  -- 6. Continuity moduli
  · intro x y hxy
    rw [hf_norm x y hxy, hf_snd x y hxy]
    constructor <;> nlinarith
  -- 7. Left slice preimage
  · intro y hy
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      dsimp only [μ] at hi
      rw [dot_basisZero hn] at hi
      by_cases h0 : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi0] at hi ⊢
        simp [basisZero] at hi ⊢
        linarith
      · simp [basisZero, h0] at hi ⊢
        linarith
    · rintro rfl
      funext i
      dsimp only [μ]
      rw [dot_basisZero hn]
      by_cases h0 : i.val = 0
      · simp [basisZero, h0]; norm_num
      · simp [basisZero, h0]
  -- 9. Left slice tangent differential (c₂ = -1, C₂ = 1)
  · refine ⟨1, fun y hy => ?_⟩
    have hdiff : (fun i => μ (basisZero n) y i -
        (basisZero n i + (-1) * tangentProj (fun j => y j - basisZero n j) i)) =
        fun i => if i.val = 0 then y ⟨0, by omega⟩ - 1 else 0 := by
      funext i
      dsimp only [μ, tangentProj]
      rw [dot_basisZero hn]
      by_cases h0 : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi0]
        simp [basisZero]; ring
      · simp [basisZero, h0]
    rw [hdiff]
    have hns : normSq (fun i : Fin (2 * n) => if i.val = 0 then y ⟨0, by omega⟩ - 1 else 0) =
        (y ⟨0, by omega⟩ - 1) ^ 2 := by
      dsimp only [normSq, dot]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [sq]
      · intro i _ hi
        have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hns, normSq_sub_basisZero hn y hy]
    nlinarith
  -- 10. Right slice preimage
  · intro x hx
    constructor
    · intro h
      have h0 := congrFun h ⟨0, by omega⟩
      dsimp only [μ] at h0
      rw [dot_comm, dot_basisZero hn] at h0
      simp only [basisZero, ↓reduceIte] at h0
      have hx0_sq : x ⟨0, by omega⟩ ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp hx0_sq with hpos | hneg
      · left
        funext i
        by_cases hi0 : i.val = 0
        · have hi0' : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi0']; simp [basisZero, hpos]
        · have hi := congrFun h i
          dsimp only [μ] at hi
          rw [dot_comm, dot_basisZero hn, hpos] at hi
          simp [basisZero, hi0] at hi ⊢
          linarith
      · right
        funext i
        by_cases hi0 : i.val = 0
        · have hi0' : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi0']; simp [basisZero, hneg]
        · have hi := congrFun h i
          dsimp only [μ] at hi
          rw [dot_comm, dot_basisZero hn, hneg] at hi
          simp [basisZero, hi0] at hi ⊢
          linarith
    · rintro (rfl | rfl)
      · funext i
        dsimp only [μ]
        rw [dot_comm, dot_basisZero hn]
        by_cases h0 : i.val = 0 <;> (simp [basisZero, h0]; try norm_num)
      · funext i
        dsimp only [μ]
        rw [dot_comm, dot_basisZero hn]
        by_cases h0 : i.val = 0 <;> (simp [basisZero, h0]; try norm_num)
  -- 13. Right slice tangent differentials (c₁_pos = 2, c₁_neg = -2, C₁ = 4)
  · refine ⟨4, ?_, ?_⟩
    · intro x hx
      set x0 := x ⟨0, by omega⟩
      have hx0_le : x0 ^ 2 ≤ 1 := by rw [← hx]; exact sq_le_normSq x ⟨0, by omega⟩
      have hdiff : (fun i => μ x (basisZero n) i -
          (basisZero n i + 2 * tangentProj (fun j => x j - basisZero n j) i)) =
          fun i => 2 * (x0 - 1) * (if i.val = 0 then x0 + 1 else x i) := by
        funext i
        dsimp only [μ, tangentProj]
        rw [dot_comm, dot_basisZero hn]
        by_cases h0 : i.val = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [hi0]
          simp [basisZero, x0]; ring
        · simp [basisZero, h0, x0]; ring
      rw [hdiff, normSq_smul, normSq_sub_basisZero hn x hx]
      have htail : normSq (fun i : Fin (2 * n) => if i.val = 0 then x0 + 1 else x i) = 2 * (x0 + 1) := by
        have h1 : normSq (fun i : Fin (2 * n) => if i.val = 0 then x0 + 1 else x i) - normSq x =
            (x0 + 1) ^ 2 - x0 ^ 2 := by
          dsimp only [normSq, dot]
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [x0, sq]
          · intro i _ hi
            have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
      rw [htail]
      nlinarith
    · intro x hx
      set x0 := x ⟨0, by omega⟩
      have hx0_le : x0 ^ 2 ≤ 1 := by rw [← hx]; exact sq_le_normSq x ⟨0, by omega⟩
      have hdiff : (fun i => μ x (basisZero n) i -
          (basisZero n i + (-2) * tangentProj (fun j => x j + basisZero n j) i)) =
          fun i => 2 * (x0 + 1) * (if i.val = 0 then x0 - 1 else x i) := by
        funext i
        dsimp only [μ, tangentProj]
        rw [dot_comm, dot_basisZero hn]
        by_cases h0 : i.val = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [hi0]
          simp [basisZero, x0]; ring
        · simp [basisZero, h0, x0]; ring
      rw [hdiff, normSq_smul, normSq_add_basisZero hn x hx]
      have htail : normSq (fun i : Fin (2 * n) => if i.val = 0 then x0 - 1 else x i) = 2 * (1 - x0) := by
        have h1 : normSq (fun i : Fin (2 * n) => if i.val = 0 then x0 - 1 else x i) - normSq x =
            (x0 - 1) ^ 2 - x0 ^ 2 := by
          dsimp only [normSq, dot]
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [x0, sq]
          · intro i _ hi
            have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
      rw [htail]
      nlinarith
  -- 14. Orientation-weighted Hopf invariant = 2
  · have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (2 * n - 1) := by positivity
    have hneg1 : (-2 : ℝ) ^ (2 * n - 1) < 0 := by
      rw [Odd.neg_pow hodd]; linarith
    have hneg2 : (-1 : ℝ) ^ (2 * n - 1) < 0 := by
      rw [Odd.neg_pow hodd, one_pow]; norm_num
    have hs1 : orientSign ((2 : ℝ) ^ (2 * n - 1)) = 1 := by
      simp [orientSign, hpos1]
    have hs2 : orientSign ((-2 : ℝ) ^ (2 * n - 1)) = -1 := by
      simp [orientSign, not_lt.mpr (le_of_lt hneg1), hneg1]
    have hs3 : orientSign ((-1 : ℝ) ^ (2 * n - 1)) = -1 := by
      simp [orientSign, not_lt.mpr (le_of_lt hneg2), hneg2]
    rw [hs1, hs2, hs3]
    norm_num

end OMA_mo_324399

theorem OMA.solution : type_of% @OMA.S_mo_324399.main := OMA_mo_324399.main_proof
