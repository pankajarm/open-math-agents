import OMAStatements.S_mo_6309
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_6309.main := by
  refine ⟨?_, ?_⟩
  · intro X _ _ ι _ A hc hA x y
    classical
    funext i j
    have h : ∀ x, ∃ k : ℤ, (k : ℝ) = A x i j := by
      intro x
      obtain ⟨k, hk⟩ := hA x i (fun l => if l = j then 1 else 0)
      refine ⟨k, ?_⟩
      rw [← hk]
      simp
    choose g hg using h
    have hgc : Continuous g := by
      rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
      have : ((fun n : ℤ => (n : ℝ)) ∘ g) = fun x => A x i j := funext hg
      exact this ▸ hc i j
    rw [← hg x, ← hg y, PreconnectedSpace.constant ‹_› hgc]
  · intro a
    refine ⟨⟨?_, ?_⟩, (1, 0), ?_, ?_⟩
    · intro h
      obtain ⟨⟨m, hm⟩, _⟩ := h (0, 1) (0, 0) ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
      exact ⟨m, by simpa [OMA.S_mo_6309.shear] using hm⟩
    · rintro ⟨k, rfl⟩ x y ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
      refine ⟨⟨m + k * n, ?_⟩, ⟨n, hn⟩⟩
      simp only [OMA.S_mo_6309.shear]
      push_cast
      rw [← hm, ← hn]
      ring
    · simp
    · simp [OMA.S_mo_6309.shear]
