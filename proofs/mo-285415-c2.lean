import OMAStatements.S_mo_285415_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

open OMA.S_mo_285415_c2

theorem OMA.solution : type_of% @OMA.S_mo_285415_c2.main := by
  intro M _ _ H T u w h0 hu hg hT ht
  have wt : ∀ (s : Finset ℕ) (c : ℕ → ℂ) (x : M) (a : ℂ),
      x = ∑ i ∈ s, c i • u i → x ≠ 0 → H x = a • x →
      ∃ j : ℕ, a = w - 2 * (j : ℂ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro c x a hx hn _
      exact (hn (by simpa using hx)).elim
    | @insert j s hj ih =>
      intro c x a hx hn hax
      let b := w - 2 * (j : ℂ)
      by_cases he : a = b
      · exact ⟨j,he⟩
      apply ih (fun i => (w - 2 * (i : ℂ) - b) * c i) ((a-b) • x) a
      · rw [sub_smul, ← hax, hx, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        simp only [map_smul,hu,smul_smul]
        rw [Finset.sum_insert hj]
        have eq : ∀ i, (c i * (w - 2 * (i : ℂ))) • u i - (b * c i) • u i =
            ((w - 2 * (i : ℂ) - b) * c i) • u i := by
          intro i
          rw [← sub_smul, mul_comm (c i), ← sub_mul]
        rw [eq j, show w - 2 * (j : ℂ) = b from rfl, sub_self, zero_mul, zero_smul, zero_add]
        exact Finset.sum_congr rfl (fun i _ => eq i)
      · intro h
        have h' := congrArg (fun y : M => (a-b)⁻¹ • y) h
        apply hn
        simpa only [inv_smul_smul₀ (sub_ne_zero.mpr he), smul_zero] using h'
      · rw [map_smul,hax,smul_comm (a-b) a]
  have dual : ∀ i, u i ≠ 0 → ∃ j : ℕ, w = (i : ℂ) + j := by
    intro i hi
    obtain ⟨s,c,hc⟩ := hg (T (u i))
    have hn : T (u i) ≠ 0 := fun e => hi (hT (e.trans (map_zero T).symm))
    have ha : H (T (u i)) = (-(w - 2 * (i : ℂ))) • T (u i) := by
      rw [ht,hu,map_smul,neg_smul]
    obtain ⟨j,hj⟩ := wt s c _ _ hc hn ha
    refine ⟨j,?_⟩
    linear_combination -hj / 2
  obtain ⟨N,hN⟩ := dual 0 h0
  simp only [Nat.cast_zero, zero_add] at hN
  have hz : ∀ i, N < i → u i = 0 := by
    intro i hni
    by_contra hn
    obtain ⟨j,hj⟩ := dual i hn
    rw [hN, ← Nat.cast_add] at hj
    have : N = i + j := Nat.cast_injective (R := ℂ) hj
    omega
  refine ⟨N,hN,hz,?_⟩
  intro x
  obtain ⟨s,c,hc⟩ := hg x
  refine ⟨fun i => if i ∈ s then c i else 0,?_⟩
  rw [hc, ← Finset.sum_filter_of_ne (s := s) (p := fun i => i < N+1)]
  · simp only [ite_smul,zero_smul,← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext
    simp [and_comm]
  · intro i _ hi
    by_contra h
    exact hi (by rw [hz i (by omega), smul_zero])
