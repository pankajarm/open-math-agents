import OMAStatements.S_mo_61901
import Mathlib

open scoped RealInnerProductSpace

namespace OMA_H_S

lemma part1 (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
      (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) ≥
        (1 / (n : ℝ)) * (∑ i : Fin n, A i i) ^ 2 +
        (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (A i j - A j i) ^ 2) ∧
      ((∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) =
        (1 / (n : ℝ)) * (∑ i : Fin n, A i i) ^ 2 +
        (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (A i j - A j i) ^ 2) ↔
        ∀ i j : Fin n, A i j + A j i =
          if i = j then (2 / (n : ℝ)) * (∑ m : Fin n, A m m) else 0) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  set t := ∑ m : Fin n, A m m with ht
  set c : ℝ := (2 / (n : ℝ)) * t with hc
  set B : Fin n → Fin n → ℝ := fun i j => A i j + A j i - (if i = j then c else 0) with hB
  have key : (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) -
      ((1 / (n : ℝ)) * t ^ 2 + (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (A i j - A j i) ^ 2))
      = (1/4) * ∑ i, ∑ j, (B i j)^2 := by
    have hsw : (∑ i : Fin n, ∑ j : Fin n, (A j i) ^ 2) = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 :=
      Finset.sum_comm
    have h1 : ∀ i j : Fin n, (B i j)^2 = 2 * (A i j)^2 + 2 * (A j i)^2 - (A i j - A j i)^2
        - (if i = j then 2 * c * (A i j + A j i) - c^2 else 0) := by
      intro i j
      simp only [hB]
      split_ifs <;> ring
    have h2 : (∑ i, ∑ j, (B i j)^2) = 4 * (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2)
        - (∑ i : Fin n, ∑ j : Fin n, (A i j - A j i) ^ 2) - (4 * c * t - n * c^2) := by
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsw,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [h2, hc]
    field_simp
    ring
  have nn : 0 ≤ ∑ i, ∑ j, (B i j)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h i j
    have z : ∑ i, ∑ j, (B i j)^2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)] at z
    have z' := z i (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)] at z'
    have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (z' j (Finset.mem_univ _))
    simp only [hB] at this
    linarith
  · intro h
    have z : ∑ i, ∑ j, (B i j)^2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have : B i j = 0 := by
        simp only [hB]
        rw [h i j]
        ring
      rw [this]; ring
    rw [z] at key
    linarith

lemma maxSide_spec {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) :
    (∀ j, L j ≤ OMA.S_mo_61901.torusMaxSide hn L) ∧ ∃ j, L j = OMA.S_mo_61901.torusMaxSide hn L := by
  classical
  unfold OMA.S_mo_61901.torusMaxSide
  constructor
  · intro j
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · have := Finset.max'_mem (Finset.univ.image L) (Finset.image_nonempty.mpr ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
    rw [Finset.mem_image] at this
    obtain ⟨j, _, hj⟩ := this
    exact ⟨j, hj⟩

lemma diam_sq {n : ℕ} (L : Fin n → ℝ) :
    (OMA.S_mo_61901.torusDiam L)^2 = (∑ j, (L j)^2) / 4 := by
  unfold OMA.S_mo_61901.torusDiam
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  ring

end OMA_H_S

open OMA.S_mo_61901 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_61901.main := by
  refine ⟨part1, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn κ lam N Ed Es En Er hN hd hs h1 h2 h3 h4
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0:ℝ) < n := by linarith
    have h5 : (1 / (n : ℝ)) * Es + (1 / 2 : ℝ) * Ed + ((n : ℝ) - 1) * κ * N ≤ lam * N := by linarith
    constructor
    · have h6 : (n:ℝ) * ((1 / (n : ℝ)) * Es + (1 / 2 : ℝ) * Ed + ((n : ℝ) - 1) * κ * N)
          ≤ n * (lam * N) := mul_le_mul_of_nonneg_left h5 hn0.le
      have e : (n:ℝ) * ((1 / (n : ℝ)) * Es + (1 / 2 : ℝ) * Ed + ((n : ℝ) - 1) * κ * N)
          = Es + n * Ed / 2 + n * ((n:ℝ)-1) * κ * N := by
        field_simp
      rw [e] at h6
      have h7 : 0 ≤ ((n:ℝ) - 2) * Ed := mul_nonneg (by linarith) hd
      have h8 : (((n:ℝ)-1) * N) * (n * κ) ≤ (((n:ℝ)-1) * N) * lam := by
        have : (n:ℝ) * (lam * N) = (n-1) * lam * N + (Ed + Es) := by rw [← h1]; ring
        nlinarith
      exact le_of_mul_le_mul_left h8 (mul_pos (by linarith) hN)
    · intro h0
      subst h0
      have : N * (2 * ((n:ℝ)-1) * κ) ≤ N * lam := by nlinarith
      exact le_of_mul_le_mul_left this hN
  · intro n hn L hL
    obtain ⟨hle, j0, hj0⟩ := maxSide_spec hn L
    have hM : 0 < torusMaxSide hn L := hj0 ▸ hL j0
    have hS : 0 < ∑ j, (L j)^2 :=
      Finset.sum_pos (fun j _ => pow_pos (hL j) 2) ⟨j0, Finset.mem_univ _⟩
    have hpi := Real.pi_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
      unfold torusFirstEig torusEig
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => (k j : ℝ) ^ 2 / (L j) ^ 2)
        (fun j _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
      have h1 : (1:ℝ) ≤ (k i : ℝ)^2 := by
        have : (1:ℤ) ≤ (k i)^2 := by
          have : 0 < (k i)^2 := by
            have : k i ≠ 0 := hi
            positivity
          omega
        exact_mod_cast this
      exact div_le_div₀ (sq_nonneg _) h1 (pow_pos (hL i) 2)
        (pow_le_pow_left₀ (hL i).le (hle i) 2)
    · refine ⟨Pi.single j0 1, ?_, ?_⟩
      · intro h
        have := congrFun h j0
        simp at this
      · unfold torusEig torusFirstEig
        rw [Finset.sum_eq_single j0]
        · rw [Pi.single_eq_same, hj0]; push_cast; ring
        · intro b _ hb
          rw [Pi.single_eq_of_ne hb]; simp
        · simp
    · rw [diam_sq]
      unfold torusFirstEig
      have e : Real.pi ^ 2 / ((∑ j, (L j)^2) / 4) = 4 * Real.pi^2 / (∑ j, (L j)^2) := by
        field_simp
      rw [e]
      apply div_le_div_of_nonneg_left (by positivity) (pow_pos hM 2)
      rw [← hj0]
      exact Finset.single_le_sum (f := fun j => (L j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j0)
    · rw [diam_sq]
      unfold torusFirstEig
      have e : (n:ℝ) * Real.pi ^ 2 / ((∑ j, (L j)^2) / 4) = 4 * Real.pi^2 * n / (∑ j, (L j)^2) := by
        field_simp
      rw [e, div_le_div_iff₀ (pow_pos hM 2) hS]
      apply mul_le_mul_of_nonneg_left _ (by positivity) |>.trans_eq (mul_assoc _ _ _).symm
      have : ∑ j, (L j)^2 ≤ ∑ _j : Fin n, (torusMaxSide hn L)^2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hL j).le (hle j) 2
      simpa using this
  · intro n hn c hc
    obtain ⟨_, j0, hj0⟩ := maxSide_spec hn (fun _ : Fin n => c)
    rw [diam_sq]
    unfold torusFirstEig
    rw [← hj0]
    have : (n:ℝ) ≠ 0 := by positivity
    simp
    field_simp
  · intro n hn ε hε hε1 L
    have hn0 : 0 < n := by omega
    have hmax : torusMaxSide hn0 L = 1 := by
      obtain ⟨hle, j0, hj0⟩ := maxSide_spec hn0 L
      apply le_antisymm
      · rw [← hj0]
        simp only [L]
        split_ifs
        · exact le_refl _
        · exact hε1
      · have := hle ⟨0, hn0⟩
        simpa [L] using this
    constructor
    · unfold torusFirstEig
      rw [hmax]; ring
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Fin.prod_univ_succ]
      simp [L]
  · intro C₀ C₁ C₂ _ _ _ _ _ _ _ _ _ d₀ d₁ h Δ₀ Δ₁
    have hdd : ∀ f, d₁ (d₀ f) = 0 := fun f => by
      have := LinearMap.congr_fun h f
      simpa using this
    have hin : ∀ ω : C₁, ⟪Δ₁ ω, ω⟫ = ‖LinearMap.adjoint d₀ ω‖ ^ 2 + ‖d₁ ω‖ ^ 2 := by
      intro ω
      simp only [Δ₁, LinearMap.add_apply, LinearMap.comp_apply, inner_add_left,
        LinearMap.adjoint_inner_left]
      rw [← LinearMap.adjoint_inner_right d₀, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
    refine ⟨hin, ?_, ?_, ?_⟩
    · intro ω
      constructor
      · intro h0
        have := hin ω
        rw [h0, inner_zero_left] at this
        have a := sq_nonneg ‖LinearMap.adjoint d₀ ω‖
        have b := sq_nonneg ‖d₁ ω‖
        constructor
        · exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith))
        · exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith))
      · rintro ⟨a, b⟩
        simp [Δ₁, a, b]
    · intro f g
      rw [LinearMap.adjoint_inner_right, hdd, inner_zero_left]
    · rintro lam hl ⟨f, hf, he⟩
      have he' : LinearMap.adjoint d₀ (d₀ f) = lam • f := he
      refine ⟨d₀ f, ?_, ?_, hdd f⟩
      · intro h0
        rw [h0, map_zero] at he'
        exact (smul_ne_zero hl.ne' hf) he'.symm
      · simp only [Δ₁, LinearMap.add_apply, LinearMap.comp_apply, hdd, map_zero, add_zero, he', map_smul]
