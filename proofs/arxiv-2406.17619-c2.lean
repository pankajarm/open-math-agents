import OMAStatements.S_arxiv_2406_17619_c2
import Mathlib

namespace W03Polya

open Finset OMA.S_arxiv_2406_17619_c2

theorem step (ψ : ℕ → ℝ) (T v : ℕ) (h : v + 1 ≤ T) :
    tailMass ψ T v = (1 - ψ (v + 1)) * tailMass ψ T (v + 1) := by
  unfold tailMass
  rw [← prod_Ioc_consecutive _ (Nat.le_succ v) h, Nat.Ioc_succ_singleton, prod_singleton]

theorem endpt (S : ℕ → ℝ) (t : ℕ) (x : ℝ) (ht : 2 ≤ t) (h0 : S 0 = 0) (hx0 : 0 ≤ x)
    (hx : x < S (t - 1)) :
    1 ≤ endpoint S x ∧ endpoint S x < t ∧
      x ∈ Set.Ico (S (endpoint S x - 1)) (S (endpoint S x)) := by
  classical
  have hP : ∃ j : ℕ, x < S (j + 1) := ⟨t - 2, by rwa [show t - 2 + 1 = t - 1 by omega]⟩
  set j := Nat.find hP with hj
  have hj1 : x < S (j + 1) := Nat.find_spec hP
  have hjle : j ≤ t - 2 := Nat.find_min' hP (by rwa [show t - 2 + 1 = t - 1 by omega])
  have hj0 : S j ≤ x := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, h0]; exact hx0
    · have := Nat.find_min hP (show j - 1 < j by omega)
      rw [show j - 1 + 1 = j by omega] at this
      exact not_lt.mp this
  have hex : ∃ i : ℕ, x ∈ Set.Ico (S i) (S (i + 1)) := ⟨j, hj0, hj1⟩
  have hi : Nat.find hex ≤ j := Nat.find_min' hex ⟨hj0, hj1⟩
  have hspec := Nat.find_spec hex
  have he : endpoint S x = Nat.find hex + 1 := by
    unfold endpoint
    rw [dif_pos hex]
  rw [he, Nat.add_sub_cancel]
  exact ⟨by omega, by omega, hspec⟩

theorem all (T : ℕ) (ψ : ℕ → ℝ) (hT : 2 ≤ T) (h1 : ψ 1 = 1)
    (hψ : ∀ i, 1 < i → i ≤ T → 0 < ψ i ∧ ψ i < 1) :
    tailMass ψ T 0 = 0 ∧ tailMass ψ T T = 1 ∧
    (∀ v, 1 ≤ v → v < T → tailMass ψ T v < tailMass ψ T (v + 1)) ∧
    (∀ t, 2 ≤ t → t ≤ T → ∑ v ∈ Finset.Ico 1 t, ψ v * tailMass ψ T v = tailMass ψ T (t - 1)) ∧
    (∀ t x, 2 ≤ t → t ≤ T → 0 ≤ x → x < tailMass ψ T (t - 1) →
      1 ≤ endpoint (tailMass ψ T) x ∧ endpoint (tailMass ψ T) x < t ∧
      x ∈ Set.Ico (tailMass ψ T (endpoint (tailMass ψ T) x - 1))
        (tailMass ψ T (endpoint (tailMass ψ T) x))) := by
  have h0 : tailMass ψ T 0 = 0 := by
    rw [step ψ T 0 (by omega), zero_add, h1, sub_self, zero_mul]
  have hpos : ∀ v, 1 ≤ v → 0 < tailMass ψ T v := by
    intro v hv
    unfold tailMass
    apply prod_pos
    intro i hi
    rw [mem_Ioc] at hi
    have := (hψ i (by omega) hi.2).2
    linarith
  have hsum : ∀ k, k ≤ T → ∑ v ∈ Finset.Ico 1 (k + 1), ψ v * tailMass ψ T v = tailMass ψ T k := by
    intro k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hk
      rw [Finset.sum_Ico_succ_top (by omega), ih (by omega), step ψ T k hk]
      ring
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · unfold tailMass; simp
  · intro v hv hvT
    rw [step ψ T v (by omega)]
    have h2 := (hψ (v + 1) (by omega) (by omega)).1
    have h3 := hpos (v + 1) (by omega)
    nlinarith
  · intro t ht htT
    have := hsum (t - 1) (by omega)
    rwa [show t - 1 + 1 = t by omega] at this
  · intro t x ht htT hx0 hx
    exact endpt _ t x ht h0 hx0 hx

end W03Polya

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_17619_c2.main := by
  intro T ψ hT h1 hψ
  exact W03Polya.all T ψ hT h1 hψ
