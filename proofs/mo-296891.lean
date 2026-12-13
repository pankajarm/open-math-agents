import OMAStatements.S_mo_296891
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_296891

theorem no_invariant_compl (k : Type) [Field k] (U : Submodule k (k × k))
    (hc : IsCompl (weightSubspace k) U)
    (hi : ∀ (n : ℤ) (v : k × k), v ∈ U → unipotentAct k n v ∈ U) : False := by
  have htop : ((0 : k), (1 : k)) ∈ weightSubspace k ⊔ U := by
    rw [hc.sup_eq_top]; trivial
  obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.mp htop
  have hw2 : w.2 = 0 := hw
  have hu2 : u.2 = 1 := by
    have := congrArg Prod.snd hwu
    simpa [hw2] using this
  have h1 : unipotentAct k 1 u ∈ U := hi 1 u hu
  have hd : unipotentAct k 1 u - u ∈ U := U.sub_mem h1 hu
  have hval : unipotentAct k 1 u - u = ((1 : k), (0 : k)) := by
    show (u.1 + ((1 : ℤ) : k) * u.2, u.2) - u = _
    ext <;> simp [hu2]
  rw [hval] at hd
  have hW : ((1 : k), (0 : k)) ∈ weightSubspace k := (rfl : ((1 : k), (0 : k)).2 = 0)
  have hmem : ((1 : k), (0 : k)) ∈ weightSubspace k ⊓ U := ⟨hW, hd⟩
  rw [hc.inf_eq_bot, Submodule.mem_bot] at hmem
  have := congrArg Prod.fst hmem
  simp at this

end OMA.S_mo_296891

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296891.main) := by
  rintro ⟨k, _, U, hc, hi⟩
  exact OMA.S_mo_296891.no_invariant_compl k U hc hi
