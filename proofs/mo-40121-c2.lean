import OMAStatements.S_mo_40121_c2
import Mathlib

namespace W40121
open OMA.S_mo_40121_c2

variable {M : Type*} {E : M → M → Prop} {zero : M} {succ : M → M}

theorem subSucc (hs : ∀ x z, E z (succ x) ↔ E z x ∨ z = x) (x : M) : Sub E x (succ x) :=
  fun z hz => (hs x z).2 (Or.inl hz)

theorem stepA (hs : ∀ x z, E z (succ x) ↔ E z x ∨ z = x) (x : M) (hA : InvA E x) :
    InvA E (succ x) := by
  intro y hy hsub
  rcases (hs x y).1 hy with h | rfl
  · exact hA y h (fun z hz => hsub z (subSucc hs x z hz))
  · have hyy : E y y := hsub y ((hs y y).2 (Or.inr rfl))
    exact hA y hyy (fun z hz => hz)

theorem stepB (hs : ∀ x z, E z (succ x) ↔ E z x ∨ z = x) (x : M) (hA : InvA E x)
    (hB : InvB E x) : InvB E (succ x) := by
  intro y z hy hsub hzy
  have hxz : Sub E x z := fun w hw => hsub w (subSucc hs x w hw)
  rcases (hs x y).1 hy with h | rfl
  · exact hB y z h hxz hzy
  · exact hA z hzy hxz

theorem natAB (h0 : ∀ z, ¬ E z zero) (hs : ∀ x z, E z (succ x) ↔ E z x ∨ z = x) (x : M)
    (hx : IsNat zero succ x) : InvA E x ∧ InvB E x := by
  induction hx with
  | zero => exact ⟨fun y hy => absurd hy (h0 y), fun y z hy => absurd hy (h0 y)⟩
  | succ _ ih => exact ⟨stepA hs _ ih.1, stepB hs _ ih.1 ih.2⟩

theorem witness : ∃ x : ZFSet.{0}, InvA (· ∈ ·) x ∧ InvB (· ∈ ·) x ∧
    ¬ (∀ y z, z ∈ y → y ∈ x → z ∈ x) := by
  have hne : ({∅} : ZFSet.{0}) ≠ ∅ := by
    intro h
    have : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) := ZFSet.mem_singleton.2 rfl
    rw [h] at this
    exact ZFSet.notMem_empty _ this
  refine ⟨{{∅}}, ?_, ?_, ?_⟩
  · intro y hy hsub
    have hy' : y = {∅} := ZFSet.mem_singleton.1 hy
    subst hy'
    have := hsub {∅} (ZFSet.mem_singleton.2 rfl)
    exact hne (ZFSet.mem_singleton.1 this)
  · intro y z hy hsub hzy
    have hy' : y = {∅} := ZFSet.mem_singleton.1 hy
    subst hy'
    have hz : z = ∅ := ZFSet.mem_singleton.1 hzy
    subst hz
    exact ZFSet.notMem_empty _ (hsub {∅} (ZFSet.mem_singleton.2 rfl))
  · intro h
    have := h {∅} ∅ (ZFSet.mem_singleton.2 rfl) (ZFSet.mem_singleton.2 rfl)
    exact hne (ZFSet.mem_singleton.1 this).symm

end W40121

open OMA.S_mo_40121_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_40121_c2.main := by
  refine ⟨?_, W40121.witness⟩
  intro M E zero succ h0 hs
  refine ⟨⟨fun y hy => absurd hy (h0 y), W40121.stepA hs, fun x hA hxx => hA x hxx (fun z hz => hz)⟩,
    ⟨fun y z hy => absurd hy (h0 y), W40121.stepB hs, fun x hB y h => hB y x h.2 (fun z hz => hz) h.1⟩,
    fun x hx hxx => (W40121.natAB h0 hs x hx).1 x hxx (fun z hz => hz),
    fun x y hx h => (W40121.natAB h0 hs x hx).2 y x h.2 (fun z hz => hz) h.1⟩
