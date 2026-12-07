import OMAStatements.S_mo_34949
import Mathlib

theorem OMA.S_mo_34949.hw_update {n : ℕ} (x : Fin n → Bool) (i : Fin n) (hi : x i = false) :
    OMA.S_mo_34949.hweight (Function.update x i true) = OMA.S_mo_34949.hweight x + 1 := by
  unfold OMA.S_mo_34949.hweight
  have : (Finset.univ.filter (fun j => Function.update x i true j = true)) =
      insert i (Finset.univ.filter (fun j => x j = true)) := by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [this, Finset.card_insert_of_notMem (by simp [hi])]

theorem OMA.S_mo_34949.hw_edge {n : ℕ} (x y : Fin n → Bool) (h : OMA.S_mo_34949.HypercubeEdge x y) :
    OMA.S_mo_34949.hweight y = OMA.S_mo_34949.hweight x + 1 := by
  obtain ⟨i, hi, rfl⟩ := h
  exact OMA.S_mo_34949.hw_update x i hi

theorem OMA.solution : type_of% @OMA.S_mo_34949.main := by
  rintro ⟨n, f, h1, h2, h3⟩
  have a := OMA.S_mo_34949.hw_edge _ _ h1
  have b := OMA.S_mo_34949.hw_edge _ _ h2
  have c := OMA.S_mo_34949.hw_edge _ _ h3
  omega
