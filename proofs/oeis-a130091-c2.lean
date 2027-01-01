import OMAStatements.S_oeis_a130091_c2
import Mathlib.Init

open OMA.S_oeis_a130091_c2

private theorem first (m : Nat) (h : special m) (hr : m % 36 = 6 ∨ m % 36 = 30) :
    False := by
  have a : 2 ∣ m ∧ ¬4 ∣ m := by omega
  have b : 3 ∣ m ∧ ¬9 ∣ m := by omega
  exact h.2 2 3 1 (by decide) (by decide) (by decide) (by decide) a b

private theorem force25 (m : Nat) (h : special m) (hp : 2 ∣ m ∧ ¬4 ∣ m) :
    5 ∣ m → 25 ∣ m := by
  intro hq
  apply Classical.byContradiction
  intro hf
  exact h.2 2 5 1 (by decide) (by decide) (by decide) (by decide) hp ⟨hq,hf⟩

private theorem force35 (m : Nat) (h : special m) (hp : 3 ∣ m ∧ ¬9 ∣ m) :
    5 ∣ m → 25 ∣ m := by
  intro hq
  apply Classical.byContradiction
  intro hf
  exact h.2 3 5 1 (by decide) (by decide) (by decide) (by decide) hp ⟨hq,hf⟩

private theorem mod36 (n : Nat) (h : ∀ i, i < 23 → special (n+i)) : n % 36 = 7 := by
  by_cases h₁ : n % 36 ≤ 6
  · exact False.elim (first _ (h (6-n%36) (by omega)) (by omega))
  by_cases h₂ : 30 < n % 36
  · exact False.elim (first _ (h (42-n%36) (by omega)) (by omega))
  by_cases h₃ : 7 < n % 36
  · exact False.elim (first _ (h (30-n%36) (by omega)) (by omega))
  omega

private theorem mod25 (n : Nat) (h : ∀ i, i < 23 → special (n+i)) (hn : n % 36 = 7) :
    (n+11) % 25 = 0 := by
  have casesMod : ∀ i : Fin 5, i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by decide
  have hall := casesMod ⟨n % 5,by omega⟩
  change n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 at hall
  rcases hall with r | r | r | r | r
  · have hres : n % 5 = 0 := by assumption
    have w5_5 := force35 (n+5) (h 5 (by decide)) (by omega) (by omega)
    have w5_15 := force25 (n+15) (h 15 (by decide)) (by omega) (by omega)
    omega
  · have hres : n % 5 = 1 := by assumption
    have w5_14 := force35 (n+14) (h 14 (by decide)) (by omega) (by omega)
    have w5_19 := force25 (n+19) (h 19 (by decide)) (by omega) (by omega)
    omega
  · have hres : n % 5 = 2 := by assumption
    have w5_3 := force25 (n+3) (h 3 (by decide)) (by omega) (by omega)
    have w5_8 := force35 (n+8) (h 8 (by decide)) (by omega) (by omega)
    omega
  · have hres : n % 5 = 3 := by assumption
    have w5_7 := force25 (n+7) (h 7 (by decide)) (by omega) (by omega)
    have w5_17 := force35 (n+17) (h 17 (by decide)) (by omega) (by omega)
    omega
  · have hres : n % 5 = 4 := by assumption
    have w5_11 := force25 (n+11) (h 11 (by decide)) (by omega) (by omega)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a130091_c2.main := by
  intro n h
  have hn := mod36 n h
  have h5 := mod25 n h hn
  exact ⟨by omega,h5⟩
