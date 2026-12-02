import OMAStatements.S_mo_378880
import Mathlib

theorem OMA.mo378880_tri {s : Set (Fin 3 → ℝ)} (A B C x : Fin 3 → ℝ)
    (hA : A ∈ s) (hB : B ∈ s) (hC : C ∈ s) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (habc : a + b + c = 1) (hx : ∀ k, x k = a * A k + b * B k + c * C k) :
    x ∈ convexHull ℝ s := by
  have hx' : x = ∑ i : Fin 3, (![a, b, c] i) • (![A, B, C] i) := by
    funext k
    simp [Fin.sum_univ_three, hx k]
  rw [hx']
  apply (convex_convexHull ℝ s).sum_mem
  · intro i _
    fin_cases i <;> simpa
  · simpa [Fin.sum_univ_three] using habc
  · intro i _
    fin_cases i <;> simp <;> apply subset_convexHull <;> assumption

theorem OMA.solution : type_of% @OMA.S_mo_378880.main := by
  ext x
  constructor
  · rintro ⟨hx, hsum⟩
    simp only [Set.mem_setOf_eq] at hsum
    have hS : convexHull ℝ (Set.range OMA.S_mo_378880.vert) ⊆
        {y : Fin 3 → ℝ | -1 ≤ y 0 ∧ y 0 ≤ y 1 ∧ y 1 ≤ y 2 ∧ y 2 ≤ 1} := by
      apply convexHull_min
      · rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp [OMA.S_mo_378880.vert]
      · intro y hy z hz a b ha hb hab
        simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy hz ⊢
        obtain ⟨h1, h2, h3, h4⟩ := hy
        obtain ⟨g1, g2, g3, g4⟩ := hz
        refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg ha hb]
    obtain ⟨h1, h2, h3, h4⟩ := hS hx
    rcases le_total 0 (x 1) with h5 | h5
    · apply OMA.mo378880_tri ![-1, 0, 1] ![-1, 1 / 2, 1 / 2] ![0, 0, 0] x
        (by simp) (by simp) (by simp) (-x 0 - 2 * x 1) (2 * x 1) (1 + x 0)
        (by linarith) (by linarith) (by linarith) (by ring)
      intro k
      fin_cases k <;> simp <;> linarith
    · apply OMA.mo378880_tri ![-1, 0, 1] ![-1 / 2, -1 / 2, 1] ![0, 0, 0] x
        (by simp) (by simp) (by simp) (x 1 - x 0) (-2 * x 1) (1 + x 0 + x 1)
        (by linarith) (by linarith) (by linarith) (by ring)
      intro k
      fin_cases k <;> simp <;> linarith
  · intro hx
    revert x
    rw [← Set.subset_def]
    apply convexHull_min
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      have hv : ∀ i, OMA.S_mo_378880.vert i ∈ Set.range OMA.S_mo_378880.vert :=
        fun i => Set.mem_range_self i
      have h0 := hv 0
      have h1 := hv 1
      have h2 := hv 2
      have h3 := hv 3
      refine ⟨?_, ?_⟩
      · rcases hy with rfl | rfl | rfl | rfl
        · exact OMA.mo378880_tri _ _ _ _ h1 h2 h0 (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by intro k; fin_cases k <;>
              simp [OMA.S_mo_378880.vert] <;> norm_num)
        · exact OMA.mo378880_tri _ _ _ _ h1 h3 h0 (3 / 4) (1 / 4) 0 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by intro k; fin_cases k <;>
              simp [OMA.S_mo_378880.vert] <;> norm_num)
        · exact OMA.mo378880_tri _ _ _ _ h0 h2 h1 (1 / 4) (3 / 4) 0 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by intro k; fin_cases k <;>
              simp [OMA.S_mo_378880.vert] <;> norm_num)
        · exact OMA.mo378880_tri _ _ _ _ h0 h3 h1 (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by intro k; fin_cases k <;>
              simp [OMA.S_mo_378880.vert] <;> norm_num)
      · rcases hy with rfl | rfl | rfl | rfl <;> simp <;> norm_num
    · apply (convex_convexHull ℝ _).inter
      intro y hy z hz a b ha hb hab
      simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy hz ⊢
      linear_combination a * hy + b * hz

