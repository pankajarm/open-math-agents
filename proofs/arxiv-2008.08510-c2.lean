import OMAStatements.S_arxiv_2008_08510_c2
import Mathlib

namespace AxA2008

open OMA.S_arxiv_2008_08510_c2

theorem expo_succ (d k : ℕ) : ∑ i ∈ Finset.range (k + 1), d ^ i = 1 + d * ∑ i ∈ Finset.range k, d ^ i := by
  rw [Finset.mul_sum, Finset.sum_range_succ', pow_zero]
  simp only [pow_succ]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem expo_ge (d k : ℕ) (hd : 1 ≤ d) : k ≤ ∑ i ∈ Finset.range k, d ^ i := by
  have : ∑ i ∈ Finset.range k, 1 ≤ ∑ i ∈ Finset.range k, d ^ i :=
    Finset.sum_le_sum (fun i _ => Nat.one_le_pow _ _ hd)
  simpa using this

theorem rec_of_inv {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} {s : ℕ → ℝ} (h : IsInvariant d ρ s) :
    ∀ k, s (k + 1) = ρ * s k ^ d := by
  obtain ⟨_, hlim, heq⟩ := h
  have hconst : ∀ k, s (k + 1) - ρ * s k ^ d = s 1 - ρ * s 0 ^ d := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      have e := heq (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at e
      linarith
  have hlim2 : Filter.Tendsto (fun k => s (k + 1) - ρ * s k ^ d) Filter.atTop (nhds 0) := by
    have a : Filter.Tendsto (fun k => s (k + 1)) Filter.atTop (nhds 0) :=
      hlim.comp (Filter.tendsto_add_atTop_nat 1)
    have b : Filter.Tendsto (fun k => ρ * s k ^ d) Filter.atTop (nhds (ρ * 0 ^ d)) :=
      (hlim.pow d).const_mul ρ
    rw [zero_pow (by omega), mul_zero] at b
    simpa using a.sub b
  have hc : s 1 - ρ * s 0 ^ d = 0 := by
    have : Filter.Tendsto (fun k => s (k + 1) - ρ * s k ^ d) Filter.atTop
        (nhds (s 1 - ρ * s 0 ^ d)) := by
      simp only [hconst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique this hlim2
  intro k
  have := hconst k
  linarith

theorem aux : type_of% @OMA.S_arxiv_2008_08510_c2.main := by
  intro d hd ρ h0 h1 s
  constructor
  · intro h k
    have hr := rec_of_inv hd h
    induction k with
    | zero => simpa using h.1
    | succ m ih =>
      rw [hr m, ih, ← pow_mul, expo_succ, pow_add, pow_one, mul_comm d]
  · intro hs
    have hr : ∀ k, s (k + 1) = ρ * s k ^ d := by
      intro k
      rw [hs, hs, expo_succ, pow_add, pow_one, ← pow_mul, mul_comm d]
    refine ⟨by simp [hs], ?_, ?_⟩
    · have hb : ∀ k, 0 ≤ s k ∧ s k ≤ ρ ^ k := by
        intro k
        rw [hs]
        exact ⟨by positivity, pow_le_pow_of_le_one h0.le h1.le (expo_ge d k hd)⟩
      exact squeeze_zero (fun k => (hb k).1) (fun k => (hb k).2)
        (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1)
    · intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [hr (j + 1), hr j]
      ring

end AxA2008

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08510_c2.main := AxA2008.aux
