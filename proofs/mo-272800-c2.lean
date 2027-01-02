import OMAStatements.S_mo_272800_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open OMA.S_mo_272800_c2

set_option maxHeartbeats 1250000 in
theorem OMA.solution : type_of% @OMA.S_mo_272800_c2.main := by
  classical
  constructor
  · intro P K I c B
    let E (p : P) (s : Finset (K × I)) := ∑ x ∈ s, energy c p x
    have regroup (U : Finset P) (T : P → Finset (K × I)) :
        (∑ x ∈ U.sigma T, energy c x.1 x.2) = ∑ p ∈ U, E p (T p) := by
      rw [Finset.sum_sigma]
    constructor
    · intro h
      have rect (U : Finset P) (T : P → Finset (K × I)) :
          ∑ p ∈ U, E p (T p) ≤ B := (regroup U T) ▸ h (U.sigma T)
      let m (p : P) := sSup (Set.range (E p))
      have lub (p : P) : IsLUB (Set.range (E p)) (m p) := by
        apply isLUB_csSup
        · exact ⟨_,∅,rfl⟩
        · refine ⟨B,?_⟩
          rintro _ ⟨s,rfl⟩
          simpa using rect {p} (fun _ => s)
      have promote (U : Finset P) (C : ℝ)
          (hU : ∀ T : P → Finset (K × I), ∑ p ∈ U, E p (T p) ≤ C) :
          ∑ p ∈ U, m p ≤ C := by
        induction U using Finset.induction_on generalizing C with
        | empty => simpa using hU (fun _ => ∅)
        | @insert a U ha ih =>
          rw [Finset.sum_insert ha,← le_sub_iff_add_le]
          apply (lub a).2
          rintro _ ⟨s,rfl⟩
          rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
          apply ih
          intro T
          let T' : P → Finset (K × I) := fun i => if i = a then s else T i
          have h0 := hU T'
          have h1 : ∑ i ∈ U, E i (T' i) = ∑ i ∈ U, E i (T i) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hne : i ≠ a := by rintro rfl; contradiction
            simp [T',hne]
          rw [Finset.sum_insert ha,h1,show T' a = s by simp [T']] at h0
          exact le_sub_iff_add_le.mpr (by rwa [add_comm])
      exact ⟨m,lub,fun U => promote U B (rect U)⟩
    · rintro ⟨m,lub,hU⟩ S
      let U := S.image Sigma.fst
      let T : P → Finset (K × I) := fun _ => S.image (fun x => x.2)
      have sub : S ⊆ U.sigma T := by
        intro x hx
        rw [Finset.mem_sigma]
        exact ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
      calc
        _ ≤ ∑ x ∈ U.sigma T, energy c x.1 x.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Complex.normSq_nonneg _)
        _ = ∑ p ∈ U, E p (T p) := regroup _ _
        _ ≤ ∑ p ∈ U, m p := Finset.sum_le_sum (fun p _ => (lub p).1 ⟨T p,rfl⟩)
        _ ≤ B := hU _
  · intro P K H _ G T disj gg tt comm
    constructor
    · intro p k x
      constructor
      · rintro ⟨hp,hk⟩
        exact ⟨x,by rw [hk,hp]⟩
      · rintro ⟨y,rfl⟩
        exact ⟨gg _ _,by rw [comm,tt]⟩
    · intro j hj p k x hp hk hn
      by_contra h
      apply hn
      rw [hj] at hk
      exact (by rw [hk,hp] : G p (G (j k) x) = x).symm.trans (disj _ _ _ h)
