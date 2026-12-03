import OMAStatements.S_arxiv_2509_03998
import Mathlib

theorem OMA.aux2509 : ∀ (n : ℕ) (a b c : ℤ), a.natAbs ≤ n → Odd c → a ^ 2 * c = 2 * b ^ 2 → a = 0 := by
  intro n
  induction n with
  | zero => intro a b c ha _ _; omega
  | succ n ih =>
    intro a b c ha hc h
    have ha2 : Even a := by
      have : Even (a ^ 2 * c) := ⟨b ^ 2, by rw [h]; ring⟩
      rcases Int.even_mul.mp this with h1 | h1
      · exact (Int.even_pow.mp h1).1
      · exact absurd h1 (Int.not_even_iff_odd.mpr hc)
    obtain ⟨a', rfl⟩ := ha2
    have hb2 : Even b := by
      have : Even (b ^ 2) := ⟨a' ^ 2 * c, by nlinarith⟩
      exact (Int.even_pow.mp this).1
    obtain ⟨b', rfl⟩ := hb2
    have h' : a' ^ 2 * c = 2 * b' ^ 2 := by nlinarith
    have : a' = 0 := ih a' b' c (by omega) hc h'
    subst this; simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03998.main := by
  intro x y
  constructor
  · intro h
    have hx : x = 0 := OMA.aux2509 x.natAbs x y (2 * x + 1) le_rfl ⟨x, by ring⟩ h.symm
    subst hx
    refine ⟨rfl, ?_⟩
    have : y ^ 2 = 0 := by nlinarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  · rintro ⟨rfl, rfl⟩; norm_num
