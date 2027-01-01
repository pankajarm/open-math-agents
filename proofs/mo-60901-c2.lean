import OMAStatements.S_mo_60901_c2
import Mathlib

namespace CubeProjC2

open OMA.S_mo_60901_c2

lemma vertex_single {n : ℕ} (i : Fin n) :
    vertex (fun j => decide (j = i)) = EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [vertex]

lemma norm_proj_sq {n : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖L.starProjection x‖ ^ 2 =
      ∑ j, (inner ℝ ((stdOrthonormalBasis ℝ L j : L) : EuclideanSpace ℝ (Fin n)) x) ^ 2 := by
  set b := stdOrthonormalBasis ℝ L
  have h := b.sum_sq_inner_right (L.orthogonalProjectionOnto x)
  have hn : ‖L.starProjection x‖ = ‖L.orthogonalProjectionOnto x‖ := by
    rw [Submodule.starProjection_apply]; rfl
  rw [hn, ← h]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [Submodule.coe_inner]
  have hmem : ((b j : L) : EuclideanSpace ℝ (Fin n)) ∈ L := (b j).2
  rw [← Submodule.starProjection_apply, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hmem]

lemma sum_proj_sq {n : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∑ i : Fin n, ‖L.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 =
      Module.finrank ℝ L := by
  simp_rw [norm_proj_sq]
  rw [Finset.sum_comm]
  have : ∀ j, ∑ i : Fin n, (inner ℝ ((stdOrthonormalBasis ℝ L j : L) : EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.single i (1 : ℝ))) ^ 2 = 1 := by
    intro j
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_sq_inner_right
      ((stdOrthonormalBasis ℝ L j : L) : EuclideanSpace ℝ (Fin n))
    have hn1 : ‖((stdOrthonormalBasis ℝ L j : L) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      rw [← (stdOrthonormalBasis ℝ L).orthonormal.1 j]; rfl
    rw [hn1, one_pow] at h
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm]
    simp
  rw [Finset.sum_congr rfl (fun j _ => this j)]
  simp

lemma norm_vertex_sq {n : ℕ} (v : Fin n → Bool) :
    ‖vertex v‖ ^ 2 = ((Finset.univ.filter (fun i => v i = true)).card : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [vertex, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : v i <;> simp [h]

lemma inner_ones {n : ℕ} (v : Fin n → Bool) :
    inner ℝ (ones n) (vertex v) = ((Finset.univ.filter (fun i => v i = true)).card : ℝ) := by
  rw [← Finset.sum_boole]
  simp only [ones, vertex, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : v i <;> simp [h]

lemma norm_ones_sq (n : ℕ) : ‖ones n‖ ^ 2 = n := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [ones]

end CubeProjC2

open OMA.S_mo_60901_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_60901_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n L hn
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    have hsum : ∑ _i : Fin n, (Module.finrank ℝ L : ℝ) / n ≤
        ∑ i : Fin n, ‖L.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 := by
      rw [CubeProjC2.sum_proj_sq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp; rfl
    obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le hne hsum
    refine ⟨i, ?_, ?_⟩
    · rw [CubeProjC2.vertex_single]
      intro h
      have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
      simp at this
    · rw [CubeProjC2.vertex_single, PiLp.norm_single, norm_one, one_pow, mul_one]
      exact hi
  · intro n hn
    have hones : ones n ≠ 0 := by
      intro h
      have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x ⟨0, hn⟩) h
      simp [ones] at this
    refine ⟨?_, ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩
      rw [Submodule.finrank_orthogonal_span_singleton (n := m) hones]
      omega
    · intro v
      set k : ℝ := ((Finset.univ.filter (fun i => v i = true)).card : ℝ) with hk
      have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection (vertex v) (ℝ ∙ ones n)
      rw [Submodule.starProjection_singleton, norm_smul, mul_pow, CubeProjC2.inner_ones,
        CubeProjC2.norm_ones_sq, CubeProjC2.norm_vertex_sq] at hpy
      rw [CubeProjC2.norm_vertex_sq]
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hk1 : k ≤ k ^ 2 := by
        rw [hk]; exact_mod_cast Nat.le_self_pow (by norm_num) _
      have hnorm : ‖k / ((n : ℝ) : ℝ)‖ ^ 2 = k ^ 2 / (n : ℝ) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs, div_pow]
      simp only [RCLike.ofReal_real_eq_id, id] at hpy
      rw [← hk, hnorm] at hpy
      have hsplit : k ^ 2 / (n : ℝ) ^ 2 * n = k ^ 2 / n := by field_simp
      rw [hsplit] at hpy
      have : (1 - 1 / (n : ℝ)) * k - (k - k ^ 2 / n) = (k ^ 2 - k) / n := by field_simp; ring
      have h2 : 0 ≤ (k ^ 2 - k) / n := div_nonneg (by linarith) hn'.le
      linarith
