import OMAStatements.S_mo_235875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235875.main := by
  intro C
  classical
  have := C.countable
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat C.idx
  let p1 : C.idx → ℝ := fun i => if i ∈ {i | 1 < |C.pos i|} then (C.pos i)⁻¹ else C.pos i
  let p2 : C.idx → ℝ := fun i => if i ∈ (Set.univ : Set C.idx) then ((f i : ℝ) + 1)⁻¹ else p1 i
  let p3 : C.idx → ℝ := fun i => if i ∈ (Set.univ : Set C.idx) then (p2 i)⁻¹ else p2 i
  have h1 : OMA.S_mo_235875.DotEquiv C ⟨C.idx, C.countable, p1, C.weight⟩ := by
    refine OMA.S_mo_235875.DotEquiv.invertSubset C {i | 1 < |C.pos i|} ?_
    intro i hi h
    simp [h] at hi
    linarith
  have h2 : OMA.S_mo_235875.DotEquiv ⟨C.idx, C.countable, p1, C.weight⟩
      ⟨C.idx, C.countable, p2, C.weight⟩ := by
    refine OMA.S_mo_235875.DotEquiv.moveBounded ⟨C.idx, C.countable, p1, C.weight⟩ Set.univ
      (fun i => ((f i : ℝ) + 1)⁻¹) ⟨1, fun i _ => ⟨?_, ?_⟩⟩
    · show |p1 i| ≤ 1
      simp only [p1, Set.mem_setOf_eq]
      split_ifs with h
      · rw [abs_inv]
        exact inv_le_one_of_one_le₀ h.le
      · exact not_lt.mp h
    · rw [abs_of_nonneg (by positivity)]
      apply inv_le_one_of_one_le₀
      have : (0:ℝ) ≤ f i := Nat.cast_nonneg _
      linarith
  have h3 : OMA.S_mo_235875.DotEquiv ⟨C.idx, C.countable, p2, C.weight⟩
      ⟨C.idx, C.countable, p3, C.weight⟩ := by
    refine OMA.S_mo_235875.DotEquiv.invertSubset ⟨C.idx, C.countable, p2, C.weight⟩ Set.univ ?_
    intro i _
    show p2 i ≠ 0
    simp only [p2, Set.mem_univ, if_true]
    positivity
  have hp : ∀ i, p3 i = ((f i + 1 : ℕ) : ℝ) := by
    intro i
    simp [p3, p2]
  refine ⟨⟨C.idx, C.countable, p3, C.weight⟩, (h1.trans h2).trans h3, fun j => ⟨_, hp j⟩, ?_,
    Equiv.refl _, fun _ => rfl⟩
  intro a b h
  change p3 a = p3 b at h
  rw [hp, hp] at h
  exact hf (Nat.succ_injective (Nat.cast_injective h))
