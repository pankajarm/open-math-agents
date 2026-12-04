import OMAStatements.S_arxiv_2007_08869
import Mathlib

namespace OMA.W273

open MvPolynomial

theorem two_le {V : Type*} {i j : V} (hij : i ≠ j) (n : V →₀ ℕ) :
    Finsupp.single i 1 + Finsupp.single j 1 ≤ n ↔ n i ≠ 0 ∧ n j ≠ 0 := by
  classical
  constructor
  · intro h
    have hi := h i
    have hj := h j
    simp [Finsupp.single_apply, hij, Ne.symm hij] at hi hj
    omega
  · rintro ⟨hi, hj⟩ k
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    by_cases hki : i = k
    · subst hki; simp [Ne.symm hij]; omega
    · by_cases hkj : j = k
      · subst hkj; simp [hki]; omega
      · simp [hki, hkj]

theorem edge_eq {V : Type*} (K : Type*) [Field K] (G : SimpleGraph V) (U : Set V) :
    OMA.S_arxiv_2007_08869.edgeIdeal K G U = Ideal.span ((fun s => monomial s (1 : K)) ''
      {m | ∃ i j, (G.Adj i j ∧ i ∈ U ∧ j ∈ U) ∧ m = Finsupp.single i 1 + Finsupp.single j 1}) := by
  unfold OMA.S_arxiv_2007_08869.edgeIdeal
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨i, j, h, rfl⟩
    exact ⟨_, ⟨i, j, h, rfl⟩, by simp [X, monomial_mul]⟩
  · rintro ⟨m, ⟨i, j, h, rfl⟩, rfl⟩
    exact ⟨i, j, h, by simp [X, monomial_mul]⟩

theorem nb_eq {V : Type*} (K : Type*) [Field K] (S : Set V) :
    Ideal.span (X '' S : Set (MvPolynomial V K)) = Ideal.span ((fun s => monomial s (1 : K)) ''
      ((fun i => Finsupp.single i 1) '' S)) := by
  rw [Set.image_image]; rfl

theorem aux.{u, v} : ∀ {V : Type u} (K : Type v) [Field K] (G : SimpleGraph V) (x : V)
    (b : MvPolynomial V K),
    b * X x ∈ OMA.S_arxiv_2007_08869.edgeIdeal K G Set.univ ↔
      b ∈ OMA.S_arxiv_2007_08869.edgeIdeal K G (insert x (G.neighborSet x))ᶜ ⊔
        Ideal.span (X '' G.neighborSet x) := by
  intro V K _ G x b
  classical
  rw [edge_eq, edge_eq, nb_eq, ← Ideal.span_union, ← Set.image_union,
    mem_ideal_span_monomial_image, mem_ideal_span_monomial_image, support_mul_X]
  simp only [Finset.mem_map, addRightEmbedding_apply, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  apply forall₂_congr
  intro m _
  simp only [Set.mem_univ, and_true, Set.mem_union, Set.mem_setOf_eq, Set.mem_image,
    exists_and_left]
  constructor
  · rintro ⟨si, ⟨i, j, hij, rfl⟩, hle⟩
    have hne : i ≠ j := G.ne_of_adj hij
    rw [two_le hne] at hle
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hle
    by_cases hix : x = i
    · subst hix
      refine ⟨_, Or.inr ⟨j, hij, rfl⟩, ?_⟩
      rw [Finsupp.single_le_iff]
      have := hle.2; simp [hne] at this; omega
    by_cases hjx : x = j
    · subst hjx
      refine ⟨_, Or.inr ⟨i, hij.symm, rfl⟩, ?_⟩
      rw [Finsupp.single_le_iff]
      have := hle.1; simp [hix] at this; omega
    have hmi : m i ≠ 0 := by have := hle.1; simpa [hix] using this
    have hmj : m j ≠ 0 := by have := hle.2; simpa [hjx] using this
    by_cases hai : G.Adj x i
    · exact ⟨_, Or.inr ⟨i, hai, rfl⟩, by rw [Finsupp.single_le_iff]; omega⟩
    by_cases haj : G.Adj x j
    · exact ⟨_, Or.inr ⟨j, haj, rfl⟩, by rw [Finsupp.single_le_iff]; omega⟩
    refine ⟨_, Or.inl ⟨i, j, ⟨hij, ?_, ?_⟩, rfl⟩, (two_le hne m).mpr ⟨hmi, hmj⟩⟩
    · simp [SimpleGraph.mem_neighborSet, hai, Ne.symm hix]
    · simp [SimpleGraph.mem_neighborSet, haj, Ne.symm hjx]
  · rintro ⟨si, hsi | ⟨y, hy, rfl⟩, hle⟩
    · obtain ⟨i, j, ⟨hij, _, _⟩, rfl⟩ := hsi
      exact ⟨_, ⟨i, j, hij, rfl⟩, le_trans hle le_self_add⟩
    · have hne : x ≠ y := G.ne_of_adj hy
      refine ⟨_, ⟨x, y, hy, rfl⟩, ?_⟩
      rw [two_le hne]
      rw [Finsupp.single_le_iff] at hle
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      simp [hne]
      omega

end OMA.W273

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_08869.main := OMA.W273.aux
