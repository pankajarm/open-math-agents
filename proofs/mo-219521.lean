import OMAStatements.S_mo_219521
import Mathlib
set_option maxRecDepth 100000 in
theorem OMA.S219_key : ∀ v : Fin 8 → Bool,
    ¬ ((Function.Injective fun i : Fin (2 ^ 1) => fun j : Fin 1 =>
          v ⟨(i.val + j.val) % 2 ^ 1, by omega⟩) ∧
       (Function.Injective fun i : Fin (2 ^ 2) => fun j : Fin 2 =>
          v ⟨(i.val + j.val) % 2 ^ 2, by omega⟩) ∧
       (Function.Injective fun i : Fin (2 ^ 3) => fun j : Fin 3 =>
          v ⟨(i.val + j.val) % 2 ^ 3, by omega⟩)) := by
  decide


set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_219521.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, h1, h2, h3⟩
    exact OMA.S219_key (fun i => b i.val) ⟨h1, h2, h3⟩
  · refine ⟨fun i => [false, true, true, false, false, false, false, true,
      false, false, true, true, true, true, false, true].getD i false, ?_, ?_, ?_⟩ <;>
    · unfold OMA.S_mo_219521.IsDeBruijn
      decide

