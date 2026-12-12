import OMAStatements.S_oeis_a228803
import Mathlib

-- Credit: @pankajarm

namespace OMA.SolA228803
open OMA.S_oeis_a228803

theorem one_mem : IsDenominator 1 := by
  refine ⟨[1], by simp, by simp, ?_⟩
  simp [continuedFraction]

theorem pos_of_mem {d : ℕ} (h : IsDenominator d) : 0 < d := by
  obtain ⟨l, _, _, hl⟩ := h
  rw [← hl]; exact Rat.den_pos _

theorem not_both : ¬ (Set.range a = {d : ℕ | IsDenominator d} ∧ StrictMono a) := by
  rintro ⟨hr, hs⟩
  have hinf : ({d : ℕ | IsDenominator d}).Infinite := by
    have : (Set.range a).Infinite := Set.infinite_range_of_injective hs.injective
    rw [hr] at this; exact this
  have h1 : (1 : ℕ) ∈ Set.range a := by rw [hr]; exact one_mem
  obtain ⟨n, hn⟩ := h1
  have hlt : Nat.nth IsDenominator 0 < Nat.nth IsDenominator (n + 1) :=
    Nat.nth_strictMono hinf (Nat.succ_pos n)
  have h0 : 0 < Nat.nth IsDenominator 0 := pos_of_mem (Nat.nth_mem_of_infinite hinf 0)
  have : a n = Nat.nth IsDenominator (n + 1) := rfl
  omega

end OMA.SolA228803

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a228803.main) := OMA.SolA228803.not_both
