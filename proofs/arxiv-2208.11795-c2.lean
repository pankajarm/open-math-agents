import OMAStatements.S_arxiv_2208_11795_c2
import Mathlib

namespace WF04D

/-- A nearest-neighbour step out of `[-a, b]` lands on `-a-1` or `b+1`. -/
theorem exit_site (a b : ℕ) (x y : ℤ) (hx : x ∈ Finset.Icc (-(a : ℤ)) b)
    (hy : y ∉ Finset.Icc (-(a : ℤ)) b) (h : |y - x| = 1) :
    y = -(a : ℤ) - 1 ∨ y = (b : ℤ) + 1 := by
  rw [Finset.mem_Icc] at hx hy
  rcases abs_cases (y - x) with ⟨e, _⟩ | ⟨e, _⟩ <;> omega

theorem insert_left (a b : ℕ) :
    insert (-(a : ℤ) - 1) (Finset.Icc (-(a : ℤ)) b) = Finset.Icc (-((a + 1 : ℕ) : ℤ)) b := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_Icc]
  push_cast
  omega

theorem insert_right (a b : ℕ) :
    insert ((b : ℤ) + 1) (Finset.Icc (-(a : ℤ)) b) = Finset.Icc (-(a : ℤ)) ((b + 1 : ℕ) : ℤ) := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_Icc]
  push_cast
  omega

end WF04D

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11795_c2.main := by
  intro A w ⟨h0, hstep⟩ n
  induction n with
  | zero => exact ⟨0, 0, rfl, by rw [h0]; rfl⟩
  | succ n ih =>
    obtain ⟨a, b, hab, hA⟩ := ih
    obtain ⟨hw0, hnn, k, hk, hbefore, hnext⟩ := hstep n
    -- the exit time is positive since the path starts inside the cluster
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hk
      rw [hw0, hA, Finset.mem_Icc]
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hj := hbefore j (Nat.lt_succ_self j)
    rw [hA] at hj hk
    rcases WF04D.exit_site a b _ _ hj hk (hnn j) with e | e
    · refine ⟨a + 1, b, by omega, ?_⟩
      rw [hnext, e, hA, WF04D.insert_left]
    · refine ⟨a, b + 1, by omega, ?_⟩
      rw [hnext, e, hA, WF04D.insert_right]
