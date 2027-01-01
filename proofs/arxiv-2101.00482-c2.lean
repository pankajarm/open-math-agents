import OMAStatements.S_arxiv_2101_00482_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2101_00482_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_00482_c2.main := by
  intro K _ u e r b two hu _ hb he
  have pos : 0 < e := by omega
  refine ⟨?_,?_,?_,?_⟩
  · intro d c hd
    have aux : ∀ i ∈ Finset.range e,
        (if (i+d) % e = i then c ^ ((i+d) / e) else 0) =
          (if d = 0 then 1 else if d = e then c else 0) := by
      intro i hi
      have l := Finset.mem_range.mp hi
      by_cases hz : d = 0
      · subst d
        simp [Nat.mod_eq_of_lt l,Nat.div_eq_of_lt l]
      by_cases h : d = e
      · subst d
        simp [Nat.add_div_right _ pos,Nat.mod_eq_of_lt l,Nat.div_eq_of_lt l,pos.ne']
      have ne : (i+d)%e ≠ i := by
        intro a
        have k : i ≡ i+d [MOD e] := by
          change i % e = (i+d) % e
          rw [Nat.mod_eq_of_lt l,a]
        have div : e ∣ d := by
          simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right i d)).mp k
        obtain ⟨m,rfl⟩ := div
        match m with
        | 0 => simp at hz
        | 1 => simp at h
        | m+2 =>
          have ge := Nat.mul_le_mul_left e (show 2 ≤ m+2 by omega)
          omega
      simp [ne,hz,h]
    unfold tracePower
    rw [Finset.sum_congr rfl aux]
    split_ifs <;> simp [nsmul_eq_mul]
  · let inv := fun v : K × K => ((v.1 + 2*v.2)/(2*u),(v.1 - 2*v.2)/(2*u))
    have left : Function.LeftInverse inv (changePair u) := by
      intro v
      apply Prod.ext <;> simp [inv,changePair] <;> field_simp <;> ring
    have right : Function.RightInverse inv (changePair u) := by
      intro v
      apply Prod.ext <;> simp [inv,changePair] <;> field_simp <;> ring
    exact ⟨left.injective,right.surjective⟩
  · exact ⟨fun _ _ h => mul_left_cancel₀ hu h,
      fun a => ⟨a/u,by field_simp⟩⟩
  · intro a v w
    have pair : ∀ z : K × K, 2*(changePair u z).1*(changePair u z).2 =
        u^2 * (z.1^2-z.2^2) := by
      intro z
      unfold changePair
      dsimp
      field_simp
      ring
    unfold specialized localForm
    simp only [Function.comp_apply,pair,mul_pow]
    rw [← Finset.mul_sum,← Finset.mul_sum,← mul_add]
    field_simp
    <;> ring
