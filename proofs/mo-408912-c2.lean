import OMAStatements.S_mo_408912_c2
import Mathlib

namespace OMA.W408912c2

open Pointwise

/-- The lattice `ℤ + √2 ℤ` as an additive subgroup of `ℝ`. -/
def lat : AddSubgroup ℝ where
  carrier := {x : ℝ | ∃ m n : ℤ, x = m + Real.sqrt 2 * n}
  add_mem' := by
    rintro x y ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
    exact ⟨m₁ + m₂, n₁ + n₂, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by norm_num⟩
  neg_mem' := by
    rintro x ⟨m, n, rfl⟩
    exact ⟨-m, -n, by push_cast; ring⟩

lemma lat_not_cyclic : ¬ ∃ a : ℝ, lat = AddSubgroup.closure {a} := by
  rintro ⟨a, ha⟩
  have h1 : (1 : ℝ) ∈ lat := ⟨1, 0, by norm_num⟩
  have h2 : Real.sqrt 2 ∈ lat := ⟨0, 1, by norm_num⟩
  rw [ha, AddSubgroup.mem_closure_singleton] at h1 h2
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  rw [zsmul_eq_mul] at hk hl
  have hk0 : (k : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hk
    exact one_ne_zero hk.symm
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact one_ne_zero hk.symm
  refine irrational_sqrt_two ⟨((l : ℚ) / (k : ℚ)), ?_⟩
  push_cast
  rw [div_eq_iff (by exact_mod_cast hk0)]
  linear_combination (k : ℝ) * hl - (l : ℝ) * hk

lemma lat_dense : Dense (lat : Set ℝ) :=
  lat.dense_or_cyclic.resolve_right lat_not_cyclic

lemma lat_countable : (lat : Set ℝ).Countable := by
  have : (lat : Set ℝ) ⊆ Set.range (fun p : ℤ × ℤ => (p.1 : ℝ) + Real.sqrt 2 * p.2) := by
    rintro x ⟨m, n, rfl⟩
    exact ⟨(m, n), rfl⟩
  exact Set.Countable.mono this (Set.countable_range _)

lemma int_set_closed : IsClosed {x : ℝ | ∃ m : ℤ, x = m} := by
  have : {x : ℝ | ∃ m : ℤ, x = m} = Set.range ((↑) : ℤ → ℝ) := by
    ext x
    simp [eq_comm]
  rw [this]
  exact Real.isClosed_range_intCast

lemma sqrt_set_closed : IsClosed {x : ℝ | ∃ n : ℤ, x = Real.sqrt 2 * n} := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have himg : {x : ℝ | ∃ n : ℤ, x = Real.sqrt 2 * n}
      = (Homeomorph.mulLeft₀ (Real.sqrt 2) h2) '' {x : ℝ | ∃ m : ℤ, x = m} := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨(n : ℝ), ⟨n, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, rfl⟩
  rw [himg]
  exact (Homeomorph.mulLeft₀ (Real.sqrt 2) h2).isClosedMap _ int_set_closed

lemma sum_eq_lat : {x : ℝ | ∃ m : ℤ, x = m} + {x : ℝ | ∃ n : ℤ, x = Real.sqrt 2 * n}
    = (lat : Set ℝ) := by
  ext x
  constructor
  · rintro ⟨u, ⟨m, rfl⟩, v, ⟨n, rfl⟩, rfl⟩
    exact ⟨m, n, rfl⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨(m : ℝ), ⟨m, rfl⟩, Real.sqrt 2 * n, ⟨n, rfl⟩, rfl⟩

lemma sigma_compact_add {A B : Set ℝ} (hA : IsSigmaCompact A) (hB : IsSigmaCompact B) :
    IsSigmaCompact (A + B) := by
  obtain ⟨K, hK, hKA⟩ := hA
  obtain ⟨L, hL, hLB⟩ := hB
  have hprod : A ×ˢ B = ⋃ p : ℕ × ℕ, K p.1 ×ˢ L p.2 := by
    rw [← hKA, ← hLB]
    ext x
    simp only [Set.mem_prod, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact ⟨(i, j), hi, hj⟩
    · rintro ⟨p, hp1, hp2⟩
      exact ⟨⟨p.1, hp1⟩, ⟨p.2, hp2⟩⟩
  have hsc : IsSigmaCompact (A ×ˢ B) := by
    rw [hprod]
    exact isSigmaCompact_iUnion_of_isCompact _ (fun p => (hK p.1).prod (hL p.2))
  have himg := hsc.image (f := fun q : ℝ × ℝ => q.1 + q.2) continuous_add
  rwa [show (fun q : ℝ × ℝ => q.1 + q.2) '' (A ×ˢ B) = A + B from Set.image_uncurry_prod _ _ _]
    at himg

lemma main' :
    (∃ A B : Set ℝ, IsClosed A ∧ IsClosed B ∧ ¬ IsClosed (A + B)) ∧
    (∀ A B : Set ℝ, IsClosed A → IsCompact B → IsClosed (A + B)) ∧
    (∀ A B : Set ℝ, IsSigmaCompact A → IsSigmaCompact B →
      IsSigmaCompact (A + B) ∧ MeasurableSet (A + B)) := by
  refine ⟨⟨{x : ℝ | ∃ m : ℤ, x = m}, {x : ℝ | ∃ n : ℤ, x = Real.sqrt 2 * n},
    int_set_closed, sqrt_set_closed, ?_⟩, ?_, ?_⟩
  · intro hclosed
    rw [sum_eq_lat] at hclosed
    have huniv : (lat : Set ℝ) = Set.univ := by
      have := lat_dense.closure_eq
      rwa [hclosed.closure_eq] at this
    have : (Set.univ : Set ℝ).Countable := huniv ▸ lat_countable
    exact Cardinal.not_countable_real this
  · intro A B hA hB
    exact hA.add_right_of_isCompact hB
  · intro A B hA hB
    refine ⟨sigma_compact_add hA hB, ?_⟩
    obtain ⟨K, hK, hKAB⟩ := sigma_compact_add hA hB
    rw [← hKAB]
    exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

end OMA.W408912c2

theorem OMA.solution : type_of% @OMA.S_mo_408912_c2.main := by
  exact OMA.W408912c2.main'
