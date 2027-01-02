import OMAStatements.S_mo_320973_c2
import Mathlib.Algebra.Tropical.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul

open OMA.S_mo_320973_c2

private lemma triple {A : Type} [Semiring A] (x y z : A × A) :
    quasi (br x (br y z) + br y (br z x) + br z (br x y)) := by
  have assoc (a b c : A × A) : times (times a b) c = times a (times b c) := by
    apply Prod.ext <;> simp only [times, mul_add, add_mul, mul_assoc] <;> ac_rfl
  have left (a b c : A × A) : times (a + b) c = times a c + times b c := by
    apply Prod.ext <;> simp only [times, Prod.fst_add, Prod.snd_add, add_mul] <;> ac_rfl
  have right (a b c : A × A) : times a (b + c) = times a b + times a c := by
    apply Prod.ext <;> simp only [times, Prod.fst_add, Prod.snd_add, mul_add] <;> ac_rfl
  have negL (a b : A × A) : times a.swap b = (times a b).swap := by
    apply Prod.ext <;> simp only [times, Prod.fst_swap, Prod.snd_swap] <;> ac_rfl
  have negR (a b : A × A) : times a b.swap = (times a b).swap := rfl
  have negAdd (a b : A × A) : (a + b).swap = a.swap + b.swap := rfl
  refine ⟨times x (times y z) + times y (times z x) + times z (times x y) +
      times x (times z y) + times y (times x z) + times z (times y x), ?_⟩
  simp only [br, left, right, negL, negR, assoc, negAdd, Prod.swap_swap]
  ac_rfl

private lemma idem {n : ℕ} (A : Mat n) : A + A = A := by
  apply Matrix.ext
  intro i j
  exact Tropical.add_self (A i j)

theorem OMA.solution : type_of% @OMA.S_mo_320973_c2.main := by
  intro n
  constructor
  · refine ⟨(1, 0), ?_⟩
    intro h
    have h' := congrArg Prod.fst h
    simp [br, times] at h'
  · intro x y z r
    refine ⟨Prod.ext (idem x.1) (idem x.2), rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨times x x, rfl⟩, triple x y z⟩
    all_goals
      apply Prod.ext <;>
        simp only [br, times, Prod.fst_add, Prod.snd_add, Prod.fst_swap, Prod.snd_swap,
          Prod.smul_fst, Prod.smul_snd, mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm] <;>
        ac_rfl
