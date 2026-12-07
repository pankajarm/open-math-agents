import OMAStatements.S_mo_364816
import Mathlib

namespace OMA.P364816

open OMA.S_mo_364816

theorem mem_tuples {α : Type} (values : List α) :
    ∀ (n : ℕ) (f : Fin n → α), (∀ i, f i ∈ values) → f ∈ tuples values n
  | 0, f, _ => by
    have : f = Fin.elim0 := funext fun i => Fin.elim0 i
    subst this
    simp [tuples]
  | n + 1, f, hf => by
    rw [tuples, List.mem_flatMap]
    refine ⟨f 0, hf 0, ?_⟩
    rw [List.mem_map]
    exact ⟨Fin.tail f, mem_tuples values n _ (fun i => hf _), Fin.cons_self_tail f⟩

theorem mem_candidates {n : ℕ} (R : Relation n) (t : Table n) :
    t ∈ candidates R ↔ Valid R t := by
  unfold candidates
  rw [List.mem_filter, decide_eq_true_iff]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨mem_tuples _ n t (fun i => mem_tuples _ n (t i) (fun j => ?_)), h⟩
    cases t i j <;> simp

theorem iso_symm {n : ℕ} (R : Relation n) (rd : Bool) (t u : Table n)
    (h : Isomorphic R rd t u) : Isomorphic R rd u t := by
  obtain ⟨σ, h1, h2⟩ := h
  refine ⟨σ.symm, fun a b => ?_, fun hr a b j m => ?_⟩
  · have := h1 (σ.symm a) (σ.symm b)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  · have := h2 hr (σ.symm a) (σ.symm b) (σ.symm j) (σ.symm m)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm

theorem iso_trans {n : ℕ} (R : Relation n) (rd : Bool) (t u v : Table n)
    (h : Isomorphic R rd t u) (h' : Isomorphic R rd u v) : Isomorphic R rd t v := by
  obtain ⟨σ, h1, h2⟩ := h
  obtain ⟨τ, h1', h2'⟩ := h'
  refine ⟨σ.trans τ, fun a b => ?_, fun hr a b j m => ?_⟩
  · rw [h1, h1']; rfl
  · rw [h2 hr, h2' hr]; rfl

theorem pred_eq {n : ℕ} (R : Relation n) (rd : Bool) (t u : Table n)
    (h : Isomorphic R rd t u) :
    (fun w => decide (Isomorphic R rd t w)) = (fun w => decide (Isomorphic R rd u w)) := by
  funext w
  apply decide_eq_decide.mpr
  exact ⟨fun h' => iso_trans R rd u t w (iso_symm R rd t u h) h',
    fun h' => iso_trans R rd t u w h h'⟩

end OMA.P364816

open OMA.S_mo_364816 OMA.P364816 in
theorem OMA.solution : type_of% @OMA.S_mo_364816.main := by
  intro n R rd
  simp only [enumerate]
  refine ⟨List.nodup_dedup _, ?_, ?_, ?_⟩
  · intro t ht
    rw [List.mem_dedup, List.mem_filter] at ht
    exact (mem_candidates R t).1 ht.1
  · intro t ht
    have htv := (mem_candidates R t).2 ht
    have hrefl : Isomorphic R rd t t := ⟨1, fun a b => rfl, fun _ a b j m => Iff.rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, (candidates R).find? (fun w => decide (Isomorphic R rd t w)) = some u := by
      apply Option.isSome_iff_exists.mp
      rw [List.find?_isSome]
      exact ⟨t, htv, decide_eq_true hrefl⟩
    have hs : (fun w => decide (Isomorphic R rd t w)) u = true := List.find?_some (p := fun w => decide (Isomorphic R rd t w)) hu
    have hiso : Isomorphic R rd t u := of_decide_eq_true hs
    have humem : u ∈ candidates R := List.mem_of_find?_eq_some hu
    refine ⟨u, ?_, hiso⟩
    rw [List.mem_dedup, List.mem_filter]
    refine ⟨humem, decide_eq_true ?_⟩
    rw [← pred_eq R rd t u hiso]
    exact hu
  · intro t ht u hu htu
    rw [List.mem_dedup, List.mem_filter] at ht hu
    have h1 := of_decide_eq_true ht.2
    have h2 := of_decide_eq_true hu.2
    rw [pred_eq R rd t u htu] at h1
    rw [h1] at h2
    exact Option.some_injective _ h2
