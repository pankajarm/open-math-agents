import OMAStatements.S_mo_271067_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open OMA.S_mo_271067_c2

variable {n : ℕ}

private abbrev Fix (s : Fin n → Fin n) := {i // s i = i}
private abbrev Lead (s : Fin n → Fin n) := {i // i < s i}
private abbrev Slots (s : Fin n → Fin n) := Fix s ⊕ (Lead s ⊕ Lead s)

private def readSlot (s : Fin n → Fin n) : Slots s → Fin n
  | .inl i => i.val
  | .inr (.inl i) => i.val
  | .inr (.inr i) => s i.val

private def swapSlot (s : Fin n → Fin n) : Slots s → Slots s
  | .inl i => .inl i
  | .inr (.inl i) => .inr (.inr i)
  | .inr (.inr i) => .inr (.inl i)

private theorem swapRead (s : Fin n → Fin n) (h : Function.Involutive s) :
    ∀ i, s (readSlot s i) = readSlot s (swapSlot s i) := by
  rintro (i | (i|i))
  · exact i.property
  · rfl
  · exact h i.val

private theorem slotBij (s : Fin n → Fin n) (h : Function.Involutive s) :
    Function.Bijective (readSlot s) := by
  constructor
  · have tr (i : Lead s) : s (s i.val) < s i.val := by rw [h]; exact i.property
    have faith (a b : Slots s) (he : readSlot s a = readSlot s b) :
        s (readSlot s a) = s (readSlot s b) := congrArg s he
    rintro (i|(i|i)) (j|(j|j)) he <;>
      have kt := faith _ _ he <;>
      have hi := i.property <;> have hj := j.property <;>
      simp only [readSlot, h _] at kt he
    all_goals first
      | exact congrArg Sum.inl (Subtype.ext he)
      | exact congrArg (fun z => Sum.inr (Sum.inl z)) (Subtype.ext he)
      | exact congrArg (fun z => Sum.inr (Sum.inr z)) (Subtype.ext kt)
      | omega
  · intro i
    rcases lt_trichotomy i (s i) with hi | hi | hi
    · exact ⟨.inr (.inl ⟨i, hi⟩),rfl⟩
    · exact ⟨.inl ⟨i,hi.symm⟩,rfl⟩
    · exact ⟨.inr (.inr ⟨s i, by rw [h]; exact hi⟩),h i⟩

private theorem fixedCount (s : Fin n → Fin n) :
    (Fintype.card (Fix s) : ℂ) = ∑ i, if s i = i then (1 : ℂ) else 0 := by
  rw [Fintype.card_subtype, ← Finset.sum_filter]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_271067_c2.main := by
  intro n T U p q hp hq row col link
  have hf : Fintype.card (Fix p) = Fintype.card (Fix q) := by
    apply Nat.cast_injective (R := ℂ)
    rw [fixedCount,fixedCount]
    calc
      _ = ∑ i, ∑ j, T (p i) j * U j i := by simp only [row]
      _ = ∑ j, ∑ i, U j i * T i (q j) := by
        rw [Finset.sum_comm]
        simp only [link,mul_comm]
      _ = _ := by
        simp only [col]
        simp [eq_comm]
  let A : Slots p ≃ Fin n := Equiv.ofBijective _ (slotBij p hp)
  let B : Slots q ≃ Fin n := Equiv.ofBijective _ (slotBij q hq)
  have hl : Fintype.card (Lead p) = Fintype.card (Lead q) := by
    have hh := Fintype.card_congr (A.trans B.symm)
    simp only [Slots,Fintype.card_sum] at hh
    omega
  let g := Fintype.equivOfCardEq hf
  let f := Fintype.equivOfCardEq hl
  let e : Slots p ≃ Slots q := Equiv.sumCongr g (Equiv.sumCongr f f)
  have hs (a : Slots p) : e (swapSlot p a) = swapSlot q (e a) := by
    rcases a with a|(a|a) <;> rfl
  let E := A.symm.trans (e.trans B)
  have hE (i : Fin n) : E (p i) = q (E i) := by
    obtain ⟨a,rfl⟩ := A.surjective i
    have ha : p (A a) = A (swapSlot p a) := swapRead p hp a
    rw [ha]
    simp only [E,Equiv.trans_apply,A.symm_apply_apply,hs]
    exact (swapRead q hq (e a)).symm
  refine ⟨E, fun i => ⟨hE i, ?_⟩⟩
  rw [← hE, E.injective.eq_iff]
