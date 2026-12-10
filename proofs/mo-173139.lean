import OMAStatements.S_mo_173139
import Mathlib

open OMA.S_mo_173139 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173139.main) := by
  intro h
  have hb : bruhatLE (Equiv.swap 1 2) (Equiv.swap 0 1 * Equiv.swap 1 2) := by
    unfold bruhatLE; decide
  obtain ⟨s, t, -, hst⟩ := h (Equiv.swap 1 2) (Equiv.swap 1 2) (Equiv.swap 0 1 * Equiv.swap 1 2) hb
  let f1 : Flag :=
    { p := fun i => if i = 0 then 1 else 0, l := fun i => if i = 1 then 1 else 0
      p_ne := by
        intro h; have := congrFun h 0; simp at this
      l_ne := by
        intro h; have := congrFun h 1; simp at this
      incident := Finset.sum_eq_zero (fun i _ => by fin_cases i <;> simp) }
  let f2 : Flag :=
    { p := fun i => if i = 1 then 1 else 0, l := fun i => if i = 0 then 1 else 0
      p_ne := by
        intro h; have := congrFun h 1; simp at this
      l_ne := by
        intro h; have := congrFun h 0; simp at this
      incident := Finset.sum_eq_zero (fun i _ => by fin_cases i <;> simp) }
  have hv : ∀ x : Flag, x.p 2 = 0 → x.l 2 = 0 →
      x ∈ richardson (Equiv.swap 1 2) (Equiv.swap 0 1 * Equiv.swap 1 2) := by
    intro x hp hl
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · fin_cases i
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
      · exact hp
    · fin_cases i
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
      · exact hl
  have m1 : translate (Equiv.swap 1 2) f1 ∈ richardson s t := by
    rw [← hst]; exact Set.mem_image_of_mem _ (hv f1 (by simp [f1]) (by simp [f1]))
  have m2 : translate (Equiv.swap 1 2) f2 ∈ richardson s t := by
    rw [← hst]; exact Set.mem_image_of_mem _ (hv f2 (by simp [f2]) (by simp [f2]))
  -- translate f1 has p = e0, l = e2; translate f2 has p = e2, l = e0
  have a1 := m1.1 0
  have a2 := m2.1 2
  have b1 := m1.2 2
  have b2 := m2.2 0
  simp [OMA.S_mo_173139.translate, f1, f2, Equiv.swap_apply_of_ne_of_ne] at a1 a2 b1 b2
  have hy : f2 ∈ richardson s t := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · exfalso
      revert a1 a2 hi
      generalize s 0 = a
      generalize t 0 = b
      revert a b i
      decide
    · exfalso
      revert b1 b2 hi
      generalize s 2 = a
      generalize t 2 = b
      revert a b i
      decide
  rw [← hst] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  have h1 := congrFun (congrArg Flag.p hxy) 1
  have h2 := hx.1 2 (Or.inr (by decide))
  simp [OMA.S_mo_173139.translate, f2] at h1
  rw [h2] at h1
  exact zero_ne_one h1
