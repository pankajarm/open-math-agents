import OMAStatements.S_arxiv_2403_01531_c2
import Mathlib

namespace W2403_01531

open OMA.S_arxiv_2403_01531_c2

/-- On a star sphere the horizontal distance to the centre is at most one. -/
theorem near (k : ℤ) (p : ℝ × ℝ × ℝ × ℝ) (hp : p ∈ starSphere k) :
    (p.1 + 2 * (k : ℝ)) ^ 2 + p.2.1 ^ 2 + p.2.2.2 ≤ 1 := by
  obtain ⟨hh, he⟩ := hp
  have h0 : 0 ≤ (p.1 + 2 * (k : ℝ)) ^ 2 + p.2.1 ^ 2 + p.2.2.2 := by positivity
  nlinarith [sq_nonneg (p.2.2.1 - 4 * (k : ℝ) * p.2.1)]

theorem absx (k : ℤ) (p : ℝ × ℝ × ℝ × ℝ) (hp : p ∈ starSphere k) :
    |p.1 + 2 * (k : ℝ)| ≤ 1 := by
  have h := near k p hp
  have hh := hp.1
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg p.2.1, sq_nonneg (p.1 + 2 * (k : ℝ) + 1),
    sq_nonneg (p.1 + 2 * (k : ℝ) - 1)]

end W2403_01531

open OMA.S_arxiv_2403_01531_c2 W2403_01531 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_01531_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    ext ⟨x, y, t, h⟩
    simp only [Set.mem_image, starSphere, shift, Set.mem_setOf_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨x', y', t', h'⟩, ⟨hh, he⟩, rfl, rfl, rfl, rfl⟩
      refine ⟨hh, ?_⟩
      push_cast
      have e1 : x' - 2 + 2 * ((k : ℝ) + 1) = x' + 2 * (k : ℝ) := by ring
      have e2 : t' + 4 * y' - 4 * ((k : ℝ) + 1) * y' = t' - 4 * (k : ℝ) * y' := by ring
      rw [e1, e2]; exact he
    · rintro ⟨hh, he⟩
      refine ⟨⟨x + 2, y, t - 4 * y, h⟩, ⟨hh, ?_⟩, by ring, rfl, by ring, rfl⟩
      push_cast at he
      have e1 : x + 2 + 2 * (k : ℝ) = x + 2 * ((k : ℝ) + 1) := by ring
      have e2 : t - 4 * y - 4 * (k : ℝ) * y = t - 4 * ((k : ℝ) + 1) * y := by ring
      simp only
      rw [e1, e2]; exact he
  · intro j k hjk
    rw [Set.disjoint_left]
    intro p hpj hpk
    have a := absx j p hpj
    have b := absx k p hpk
    have hjk' : (2 : ℝ) ≤ |(j : ℝ) - k| := by exact_mod_cast hjk
    have : |2 * ((j : ℝ) - k)| ≤ 2 := by
      have e : 2 * ((j : ℝ) - k) = (p.1 + 2 * (j : ℝ)) - (p.1 + 2 * (k : ℝ)) := by ring
      rw [e]
      calc |(p.1 + 2 * (j : ℝ)) - (p.1 + 2 * (k : ℝ))|
          ≤ |p.1 + 2 * (j : ℝ)| + |p.1 + 2 * (k : ℝ)| := abs_sub _ _
        _ ≤ 2 := by linarith
    rw [abs_mul, abs_two] at this
    linarith
  · intro k
    ext ⟨x, y, t, h⟩
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h0, h1⟩
      have a := absx k _ h0
      have b := absx (k + 1) _ h1
      simp only at a b
      push_cast at b
      rw [abs_le] at a b
      have hx : x = -1 - 2 * (k : ℝ) := by linarith
      have n0 := near k _ h0
      simp only at n0
      have hh := h0.1
      simp only at hh
      rw [hx] at n0
      have hsq : (-1 - 2 * (k : ℝ) + 2 * (k : ℝ)) ^ 2 = 1 := by ring
      rw [hsq] at n0
      have hy : y = 0 := by nlinarith [sq_nonneg y]
      have hh0 : h = 0 := by nlinarith [sq_nonneg y]
      have he := h0.2
      simp only at he
      rw [hx, hy, hh0, hsq] at he
      have ht : t = 0 := by nlinarith [sq_nonneg t]
      exact ⟨hx, hy, ht, hh0⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨⟨le_refl _, ?_⟩, ⟨le_refl _, ?_⟩⟩ <;> push_cast <;> ring
