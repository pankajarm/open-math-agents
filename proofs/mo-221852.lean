import OMAStatements.S_mo_221852
import Mathlib
-- Credit: @pankajarm

namespace OMA.X221852

open OMA.S_mo_221852

theorem cover_path {m n : ℕ} (S : Fin n → Finset (Fin m)) (C : Finset (Fin n))
    (hC : Cover S C) : ∃ p, Visits (groups S) p ∧ p.length - 1 = C.card := by
  refine ⟨none :: C.toList.map some, ⟨?_, ?_⟩, ?_⟩
  · refine List.nodup_cons.2 ⟨by simp, ?_⟩
    exact (Finset.nodup_toList C).map (Option.some_injective _)
  · intro g
    cases g with
    | none => exact ⟨none, by simp, by simp [groups]⟩
    | some i =>
      obtain ⟨j, hj, hij⟩ := hC i
      exact ⟨some j, by simp [hj], by simp [groups, hij]⟩
  · simp

theorem path_cover {m n : ℕ} (S : Fin n → Finset (Fin m)) (p : List (Option (Fin n)))
    (hp : Visits (groups S) p) : Cover S (decode p) ∧ (decode p).card ≤ p.length - 1 := by
  obtain ⟨hnd, hv⟩ := hp
  refine ⟨?_, ?_⟩
  · intro i
    obtain ⟨v, hvp, hvg⟩ := hv (some i)
    simp only [groups, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hvg
    obtain ⟨j, hj, rfl⟩ := hvg
    exact ⟨j, by simp [decode, hvp], hj⟩
  · obtain ⟨v, hvp, hvg⟩ := hv none
    simp only [groups, Finset.mem_singleton] at hvg
    subst hvg
    have hsub : insert none ((decode p).image some) ⊆ p.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | ⟨j, hj, rfl⟩
      · simpa using hvp
      · simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simpa using hj
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective _),
      List.toFinset_card_of_nodup hnd] at h1
    omega

end OMA.X221852

open OMA.S_mo_221852 in
theorem OMA.solution : type_of% @OMA.S_mo_221852.main := by
  intro m n S
  refine ⟨fun C hC => OMA.X221852.cover_path S C hC,
    fun p hp => OMA.X221852.path_cover S p hp, ?_⟩
  intro r p hp hopt
  refine ⟨(OMA.X221852.path_cover S p hp).1, fun C hC => ?_⟩
  obtain ⟨q, hq, hql⟩ := OMA.X221852.cover_path S C hC
  have := hopt q hq
  rw [hql] at this
  exact le_trans (OMA.X221852.path_cover S p hp).2 this
