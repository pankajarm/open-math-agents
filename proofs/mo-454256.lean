import OMAStatements.S_mo_454256
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_454256 in
theorem OMA.helper_454256_ends (w : List Piece) :
    (ends w).count true = (ends w).count false := by
  induction w with
  | nil => simp [ends]
  | cons p ps ih =>
    cases p with
    | circle => simpa [ends] using ih
    | interval b =>
      cases b <;> simp [ends, ih]

open OMA.S_mo_454256 in
theorem OMA.helper_454256_len (k : Nat) (q : List Bool)
    (h : OrientedBordism (List.replicate k true) q) : k ≤ q.length := by
  obtain ⟨w, hw⟩ := h
  have e := OMA.helper_454256_ends w
  rw [← hw.count_eq, ← hw.count_eq] at e
  simp [List.count_append, List.map_replicate, List.count_replicate] at e
  have := List.count_le_length (a := true) (l := q)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_454256.main := by
  intro k
  refine ⟨?_, OMA.helper_454256_len k, ?_⟩
  · intro i j h
    exact Fin.ext (congrArg Prod.fst h)
  · intro hk q hq ⟨f, hf⟩
    have hl := OMA.helper_454256_len k q hq
    have := hf ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
    simp [Fin.ext_iff] at this
