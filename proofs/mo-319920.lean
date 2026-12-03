import OMAStatements.S_mo_319920
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319920.main := by
  letI : TopologicalSpace (ℕ → ℝ) := OMA.S_mo_319920.boxTopology
  intro hpc
  have hbox : ∀ x : ℕ → ℝ, IsOpen (Set.pi Set.univ (fun i => Set.Ioo (x i - 1) (x i + 1))) := by
    intro x
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    exact ⟨fun i => Set.Ioo (x i - 1) (x i + 1), fun i => isOpen_Ioo, rfl⟩
  let B : Set (ℕ → ℝ) := {x | ∃ M : ℝ, ∀ i, |x i| ≤ M}
  have hB : IsOpen B := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨M, hM⟩
    refine ⟨_, ?_, hbox x, ?_⟩
    · intro y hy
      refine ⟨M + 1, fun i => ?_⟩
      have h := hy i (Set.mem_univ i)
      have := hM i
      rw [abs_le] at this ⊢
      constructor <;> linarith [h.1, h.2, this.1, this.2]
    · intro i _
      constructor <;> linarith
  have hBc : IsOpen Bᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨_, ?_, hbox x, ?_⟩
    · rintro y hy ⟨M, hM⟩
      apply hx
      refine ⟨M + 1, fun i => ?_⟩
      have h := hy i (Set.mem_univ i)
      have := hM i
      rw [abs_le] at this ⊢
      constructor <;> linarith [h.1, h.2, this.1, this.2]
    · intro i _
      constructor <;> linarith
  have hcl : IsClopen B := ⟨⟨hBc⟩, hB⟩
  rcases isClopen_iff.mp hcl with h | h
  · have : (0 : ℕ → ℝ) ∈ B := ⟨0, fun i => by simp⟩
    rw [h] at this
    exact this
  · have : (fun n : ℕ => (n : ℝ)) ∈ B := by rw [h]; trivial
    obtain ⟨M, hM⟩ := this
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have := hM n
    rw [abs_of_nonneg (Nat.cast_nonneg n)] at this
    linarith
