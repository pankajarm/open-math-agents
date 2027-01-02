import OMAStatements.S_mo_195122_c2
import Mathlib
-- The rpow product-rule derivative steps and the power identities e1 to e3 and their proofs are reused
-- from @pankajarm's merged proof of mo-195122 (PR #281650), adapted to the Gauss operator.

namespace OMAX195122c2

open OMA.S_mo_195122_c2

/-- Product rule twice, on a set of points. -/
lemma twist (S : Set ℝ) (f f' f'' u u' u'' : ℝ → ℝ)
    (hf : ∀ z ∈ S, HasDerivAt f (f' z) z) (hf' : ∀ z ∈ S, HasDerivAt f' (f'' z) z)
    (hu : ∀ z ∈ S, HasDerivAt u (u' z) z) (hu' : ∀ z ∈ S, HasDerivAt u' (u'' z) z) :
    (∀ z ∈ S, HasDerivAt (fun t => f t * u t) (f' z * u z + f z * u' z) z) ∧
    (∀ z ∈ S, HasDerivAt (fun t => f' t * u t + f t * u' t)
      (f'' z * u z + f' z * u' z + (f' z * u' z + f z * u'' z)) z) := by
  refine ⟨fun z hz => (hf z hz).mul (hu z hz), fun z hz => ?_⟩
  exact ((hf' z hz).mul (hu z hz)).add ((hf z hz).mul (hu' z hz))

theorem sol : type_of% @OMA.S_mo_195122_c2.main := by
  intro a b c u u' u'' hu hu'
  refine ⟨?_, ?_, ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring⟩⟩
  · -- twist at the singular point 0
    have hf : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t ^ (1 - c)) ((1 - c) * z ^ (1 - c - 1)) z :=
      fun z hz => Real.hasDerivAt_rpow_const (Or.inl hz.1.ne')
    have hf' : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (1 - c) * t ^ (1 - c - 1))
          ((1 - c) * ((1 - c - 1) * z ^ (1 - c - 1 - 1))) z :=
      fun z hz => (Real.hasDerivAt_rpow_const (Or.inl hz.1.ne')).const_mul (1 - c)
    obtain ⟨h1, h2⟩ := twist _ _ _ _ u u' u'' hf hf' hu hu'
    refine ⟨_, _, h1, h2, fun z hz => ?_⟩
    have hz0 : 0 < z := hz.1
    have e1 : z ^ (1 - c) = z * z ^ (-c) := by
      rw [show (1 : ℝ) - c = 1 + (-c) by ring, Real.rpow_add hz0, Real.rpow_one]
    have e2 : z ^ (1 - c - 1) = z ^ (-c) := by congr 1; ring
    have e3 : z ^ (1 - c - 1 - 1) = z ^ (-c) / z := by
      rw [Real.rpow_sub_one hz0.ne', e2]
    simp only [gaussOp]
    rw [e3, e2, e1]
    field_simp
    ring
  · -- twist at the singular point 1
    set p := c - a - b with hp
    have hf : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (1 - t) ^ p) (-1 * p * (1 - z) ^ (p - 1)) z := by
      intro z hz
      have h1z : (1 - z) ≠ 0 := by linarith [hz.2]
      exact ((hasDerivAt_id z).const_sub 1).rpow_const (Or.inl h1z)
    have hf' : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -1 * p * (1 - t) ^ (p - 1))
          (-1 * p * (-1 * (p - 1) * (1 - z) ^ (p - 1 - 1))) z := by
      intro z hz
      have h1z : (1 - z) ≠ 0 := by linarith [hz.2]
      exact (((hasDerivAt_id z).const_sub 1).rpow_const (Or.inl h1z)).const_mul (-1 * p)
    obtain ⟨h1, h2⟩ := twist _ _ _ _ u u' u'' hf hf' hu hu'
    refine ⟨_, _, h1, h2, fun z hz => ?_⟩
    have hw : 0 < 1 - z := by linarith [hz.2]
    have e2 : (1 - z) ^ (p - 1) = (1 - z) ^ p / (1 - z) := Real.rpow_sub_one hw.ne' p
    have e3 : (1 - z) ^ (p - 1 - 1) = (1 - z) ^ p / (1 - z) / (1 - z) := by
      rw [Real.rpow_sub_one hw.ne', e2]
    simp only [gaussOp]
    rw [e3, e2]
    have hw' : (1 - z) ≠ 0 := hw.ne'
    field_simp
    rw [hp]
    ring

end OMAX195122c2

theorem OMA.solution : type_of% @OMA.S_mo_195122_c2.main := OMAX195122c2.sol
