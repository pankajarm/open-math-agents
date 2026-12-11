import OMAStatements.S_mo_337578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337578.main := by
  intro hs
  obtain ⟨s, hs⟩ := hs (fun n => Finsupp.single n 1)
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s.support
  have h := congrFun hs n
  have h2 := DFunLike.congr_fun h n
  simp only [OMA.S_mo_337578.componentComparison, Finsupp.mapRange_apply,
    Finsupp.single_eq_same] at h2
  rw [Finsupp.notMem_support_iff.mp hn] at h2
  simp at h2
