import OMAStatements.S_mo_51672_c2
import Mathlib.Topology.Constructions
import Mathlib.Topology.Maps.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open OMA.S_mo_51672_c2

theorem OMA.solution : type_of% @OMA.S_mo_51672_c2.main := by
  intro I fi X tx Y ty d D p dense hc hcl hd
  classical
  have step (s : Finset I) : ∀ x : (i : I) → X i,
      (∀ i, i ∉ s → d i (x i) = 0) → x ∈ closure (fullLocus d) := by
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      exact subset_closure (show x ∈ fullLocus d from fun i => hx i (by simp))
    | @insert i s _ ih =>
      intro x hx
      have h : Set.MapsTo (Function.update x i) {t | d i t = 0}
          (closure (fullLocus d)) := by
        intro t ht
        apply ih
        intro j hj
        by_cases he : j = i
        · subst j
          simpa using (show d i t = 0 from ht)
        · rw [Function.update_of_ne he]
          exact hx j (by simp [he,hj])
      have cu : Continuous (Function.update x i) := continuous_const.update i continuous_id
      have hm := h.closure_left cu isClosed_closure (dense i (x i))
      simpa using hm
  have allD : Dense (fullLocus d) :=
    fun x => step Finset.univ x (fun i hi => (hi (Finset.mem_univ i)).elim)
  have eq : closure (p '' fullLocus d) = Set.range p := by
    rw [hcl.closure_image_eq_of_continuous hc, allD.closure_eq, Set.image_univ]
  refine ⟨eq, fun y => ?_⟩
  rw [eq]
  constructor
  · rintro ⟨⟨x,rfl⟩, hx⟩
    rw [hd] at hx
    have hn : ∃ i, d i (x i) ≠ 0 := by
      by_contra h
      have hz := Finset.sum_eq_zero (s := Finset.univ) (f := fun i => d i (x i))
        (fun i _ => Classical.byContradiction fun hi => h ⟨i,hi⟩)
      omega
    obtain ⟨i,hi⟩ := hn
    have he := Finset.add_sum_erase Finset.univ (fun j => d j (x j)) (Finset.mem_univ i)
    rw [hx] at he
    have hz : (∑ j ∈ Finset.univ.erase i, d j (x j)) = 0 := by omega
    refine ⟨x,rfl,i,by omega,fun j hj => ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  · rintro ⟨x,rfl,i,hi,hj⟩
    refine ⟨⟨x,rfl⟩,?_⟩
    rw [hd, Finset.sum_eq_single i (fun j _ hj' => hj j hj')
      (fun h => (h (Finset.mem_univ i)).elim), hi]
