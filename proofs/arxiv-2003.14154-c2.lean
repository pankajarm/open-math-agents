import OMAStatements.S_arxiv_2003_14154_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2003_14154_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14154_c2.main := by
  intro W K _ n A B z t nz
  have criterion (P : GL n K) :
      sameC A B z t P ↔ (∀ w, (z w)^2 = (t w)^2) ∧ intertwines A B z t P := by
    constructor
    · intro h
      constructor
      · intro w
        obtain ⟨ε,sign,val,_⟩ := h w
        rw [val]
        rcases sign with eq|eq <;> rw [eq] <;> ring
      · intro w x
        obtain ⟨ε,sign,val,lin⟩ := h w
        have flip : ε*ε = 1 := by rcases sign with rfl|rfl <;> ring
        rw [map_smul, lin, smul_smul, ← mul_pow, val, mul_comm ε (z w), mul_assoc, flip, mul_one]
    · rintro ⟨sq,tw⟩ w
      have dif : (t w-z w)*(t w+z w) = 0 := by
        rw [mul_comm, ← sq_sub_sq, sq]
        ring
      obtain ⟨ε,sign,val⟩ : ∃ ε : K, (ε=1 ∨ ε= -1) ∧ t w = ε*z w := by
        rcases mul_eq_zero.mp dif with h|h
        · exact ⟨1,Or.inl rfl, by rw [one_mul, sub_eq_zero.mp h]⟩
        · exact ⟨-1,Or.inr rfl, by rw [neg_one_mul, eq_neg_of_add_eq_zero_left h]⟩
      refine ⟨ε,sign,val,?_⟩
      intro x
      have flip : ε*ε = 1 := by rcases sign with rfl|rfl <;> ring
      have eq := tw w x
      rw [map_smul, val] at eq
      have eq' := congrArg (fun v => (ε^(n-1)) • v) eq
      rw [smul_smul, smul_smul, ← mul_pow ε (ε*z w), ← mul_assoc, flip, one_mul] at eq'
      funext i
      apply mul_left_cancel₀ (pow_ne_zero (n-1) (nz w))
      have h := congrFun eq'.symm i
      simp only [Pi.smul_apply,smul_eq_mul] at h ⊢
      rw [h]
      ring
  refine ⟨criterion, ?_⟩
  intro same
  constructor
  · rintro ⟨P,h⟩
    exact ⟨P, ((criterion P).mp h).2⟩
  · rintro ⟨P,h⟩
    exact ⟨P, (criterion P).mpr ⟨same,h⟩⟩
