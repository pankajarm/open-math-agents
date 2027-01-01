import OMAStatements.S_mo_407382_c2
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_407382_c2

private theorem boundWeights {n : Nat} (w : Fin n → Int) :
    ∃ d : Nat, ∀ i, w i ≤ (d : Int) := by
  induction n with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih (fun j => w j.succ)
    refine ⟨d + (w 0).toNat, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · omega
    · have hj : w j.succ ≤ (d : Int) := hd j
      omega

private theorem ontoTest {n : Nat} (K : Type) [Field K] (w : Fin n → Int) :
    ontoAtZero K w ↔ ∀ i, 0 ≤ w i := by
  constructor
  · intro h i
    obtain ⟨a, b, _, ⟨d, hb⟩, glue, val⟩ := h (fun _ => 1)
    by_cases hi : 0 ≤ w i
    · exact hi
    · have hz : a i 0 = 0 := (glue i 0).trans (hb i _ (Or.inl (by omega)))
      exact False.elim (one_ne_zero ((val i).symm.trans hz))
  · intro hw v
    obtain ⟨d, hd⟩ := boundWeights w
    refine ⟨fun i k => if k = 0 then v i else 0,
            fun i k => if k = w i then v i else 0, ⟨0, ?_⟩, ⟨d, ?_⟩, ?_, ?_⟩
    · intro i k hk
      exact if_neg (by omega)
    · intro i k hk
      have hl := hw i
      have hu := hd i
      exact if_neg (by omega)
    · intro i k
      have eq : w i - k = w i ↔ k = 0 := by omega
      simp only [eq]
    · intro i
      exact if_pos rfl

theorem OMA.solution : type_of% @OMA.S_mo_407382_c2.main := by
  intro K _ n w
  refine ⟨ontoTest K w, ?_⟩
  rw [ontoTest, ontoTest]
  constructor
  · rintro ⟨h, g⟩ i
    have hp := h i
    have hn : -w i ≥ 0 := g i
    omega
  · intro hz
    constructor <;> intro i <;> simp [hz i]
