import OMAStatements.S_mo_416078_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum

open OMA.S_mo_416078_c2

private theorem boundEigen (f : ℕ → ℂ) (h : eigen f) :
    ∃ N, ∀ n, N ≤ n → f n = 0 := by
  obtain ⟨a, ha⟩ := h
  have inj : Function.Injective weight := by
    intro i j e
    exact (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
      (Complex.ofReal_injective e)
  by_cases ex : ∃ i, weight i = a
  · obtain ⟨i, hi⟩ := ex
    refine ⟨i+1, ?_⟩
    intro n hn
    by_contra hne
    have he := inj ((mul_right_cancel₀ hne (ha n)).trans hi.symm)
    omega
  · refine ⟨0, ?_⟩
    intro n _
    by_contra hne
    exact ex ⟨n, mul_right_cancel₀ hne (ha n)⟩

private theorem boundList (L : List (ℕ → ℂ)) (h : ∀ g ∈ L, eigen g) :
    ∃ N, ∀ n, N ≤ n → (L.map (fun g => g n)).sum = 0 := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons g L ih =>
    obtain ⟨a, ha⟩ := boundEigen g (h g (by simp))
    obtain ⟨b, hb⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    refine ⟨a+b, ?_⟩
    intro n hn
    simp only [List.map_cons, List.sum_cons, ha n (by omega), hb n (by omega), add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_416078_c2.main := by
  have criterion (f : ℕ → ℂ) : finiteSum f ↔ ∃ N, ∀ n, N ≤ n → f n = 0 := by
    constructor
    · rintro ⟨L, h, he⟩
      obtain ⟨a, ha⟩ := boundList L h
      exact ⟨a, fun n hn => (he n).trans (ha n hn)⟩
    · rintro ⟨N, h⟩
      induction N generalizing f with
      | zero => exact ⟨[], by simp, fun n => by simpa using h n (Nat.zero_le n)⟩
      | succ N ih =>
        let g (n : ℕ) := if n = N then f N else 0
        let u (n : ℕ) := if n < N then f n else 0
        obtain ⟨L, hl, he⟩ := ih u (by intro n hn; simp [u, Nat.not_lt.mpr hn])
        refine ⟨g :: L, ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · refine ⟨weight N, ?_⟩
            intro n
            by_cases hn : n = N <;> simp [g, hn]
          · exact hl v hv
        · intro n
          rw [List.map_cons, List.sum_cons, ← he n]
          rcases lt_trichotomy n N with hn | rfl | hn
          · simp [g, u, hn, ne_of_lt hn]
          · simp [g, u]
          · simp [g, u, h n hn, ne_of_gt hn, not_lt.mpr (le_of_lt hn)]
  refine ⟨criterion, ?_⟩
  intro h
  obtain ⟨N, hn⟩ := (criterion _).mp h
  exact one_ne_zero (hn N le_rfl)
