import OMAStatements.S_mo_212440
import Mathlib
-- Credit: @pankajarm

theorem OMA.x212440_mul (H : Type) [Ring H] (H_gr : ℕ × ℕ → AddSubgroup H)
    [SetLike.GradedMonoid H_gr] (i j : ℕ) (x y : H)
    (hx : x ∈ OMA.S_mo_212440.shiftedDiag H_gr i) (hy : y ∈ OMA.S_mo_212440.shiftedDiag H_gr j) :
    x * y ∈ OMA.S_mo_212440.shiftedDiag H_gr (i + j) := by
  unfold OMA.S_mo_212440.shiftedDiag at *
  refine AddSubgroup.iSup_induction _ (C := fun x => x * y ∈ ⨆ q : ℕ, H_gr (q, q + (i + j)))
    hx ?_ (by rw [zero_mul]; exact zero_mem _) (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb)
  intro q x hx
  refine AddSubgroup.iSup_induction _ (C := fun y => x * y ∈ ⨆ q : ℕ, H_gr (q, q + (i + j)))
    hy ?_ (by rw [mul_zero]; exact zero_mem _) (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb)
  intro r y hy
  have h := SetLike.GradedMul.mul_mem hx hy
  have he : ((q, q + i) + (r, r + j) : ℕ × ℕ) = (q + r, q + r + (i + j)) := by
    ext <;> simp; ring
  rw [he] at h
  exact AddSubgroup.mem_iSup_of_mem (q + r) h

theorem OMA.x212440_one (H : Type) [Ring H] (H_gr : ℕ × ℕ → AddSubgroup H)
    [SetLike.GradedMonoid H_gr] : (1 : H) ∈ OMA.S_mo_212440.shiftedDiag H_gr 0 := by
  unfold OMA.S_mo_212440.shiftedDiag
  exact AddSubgroup.mem_iSup_of_mem 0 (SetLike.GradedOne.one_mem)

theorem OMA.solution : type_of% @OMA.S_mo_212440.main := by
  intro H _ H_gr _
  refine ⟨OMA.x212440_mul H H_gr, ?_, ?_⟩
  · refine ⟨{ OMA.S_mo_212440.shiftedDiag H_gr 0 with
        mul_mem' := fun {a b} ha hb => by
          simpa using OMA.x212440_mul H H_gr 0 0 a b ha hb
        one_mem' := OMA.x212440_one H H_gr }, ?_⟩
    rfl
  · intro j a x ha hx
    exact ⟨by simpa using OMA.x212440_mul H H_gr 0 j a x ha hx,
      by simpa using OMA.x212440_mul H H_gr j 0 x a hx ha⟩
