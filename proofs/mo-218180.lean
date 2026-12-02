import OMAStatements.S_mo_218180
import Mathlib

namespace OMA.W233

open OMA.S_mo_218180

theorem run_eq_of_not_mem {V : Type} [DecidableEq V] (t : QueryTree V) (v : V)
    (hv : v ∉ t.misses.1) : t.run v = t.misses.2 := by
  induction t with
  | answer u => rfl
  | query u hit miss _ ihm =>
    simp only [QueryTree.misses, List.mem_cons, not_or] at hv
    simp only [QueryTree.run, QueryTree.misses]
    rw [if_neg (fun h => hv.1 h.symm)]
    exact ihm hv.2

theorem coord {n : ℕ} (v w : Fin n → Bool) (i : Fin n) :
    |vertex w i - vertex v i| = if w i = v i then 0 else 2 := by
  unfold vertex
  cases hw : w i <;> cases hv : v i <;> norm_num

end OMA.W233

open OMA.S_mo_218180 in
theorem OMA.solution : type_of% @OMA.S_mo_218180.main := by
  intro n
  refine ⟨fun v => ⟨?_, fun w => ?_⟩, fun t ht => ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    unfold objective
    have e : a • x + b • y - vertex v = a • (x - vertex v) + b • (y - vertex v) := by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (vertex v i) * hab
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, smul_eq_mul,
      smul_eq_mul]
  · unfold objective
    split_ifs with h
    · subst h
      simp
    · apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
        rw [Pi.sub_apply, Real.norm_eq_abs, OMA.W233.coord]
        split_ifs <;> norm_num
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
        have h1 := norm_le_pi_norm (vertex w - vertex v) i
        rw [Pi.sub_apply, Real.norm_eq_abs, OMA.W233.coord, if_neg hi] at h1
        exact h1
  · classical
    have hsub : (Finset.univ : Finset (Fin n → Bool)) ⊆ insert t.misses.2 t.misses.1.toFinset := by
      intro v _
      by_cases hv : v ∈ t.misses.1
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.2 hv)
      · have := OMA.W233.run_eq_of_not_mem t v hv
        rw [ht v] at this
        rw [this]
        exact Finset.mem_insert_self _ _
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le t.misses.2 t.misses.1.toFinset
    have h3 := List.toFinset_card_le t.misses.1
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    omega
