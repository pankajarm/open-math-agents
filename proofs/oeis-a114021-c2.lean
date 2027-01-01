import OMAStatements.S_oeis_a114021_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a114021_c2

private def chain : Nat → List (Nat × Nat) → Bool
  | l, [] => decide (1000 < l)
  | l, (p,q)::xs =>
    decide (p.Prime ∧ q.Prime ∧ p ≤ q ∧ l < p*q ∧ (p*q-l)^2 < l) &&
    chain (p*q) xs

theorem OMA.solution : type_of% @OMA.S_oeis_a114021_c2.main := by
  constructor
  · rintro ⟨p,q,hp,hq,hpq,lo,hi⟩
    have ub : p*q < 106 := by
      by_contra h
      have t := Nat.pow_le_pow_left (show 10 ≤ p*q-96 by omega) 2
      omega
    have sp : p < 11 := by
      by_contra h
      have t := Nat.mul_le_mul (show 11 ≤ p by omega) (show 11 ≤ q by omega)
      omega
    have sq : q < 54 := by
      have := Nat.mul_le_mul_right q hp.two_le
      omega
    have tab : ∀ i : Fin 11, ∀ j : Fin 54, i.val.Prime → j.val.Prime →
        96 < i.val*j.val → 106 ≤ i.val*j.val := by decide +kernel
    exact Nat.not_le.mpr ub (tab ⟨p,sp⟩ ⟨q,sq⟩ hp hq lo)
  have sound : ∀ (xs : List (Nat × Nat)) (l : Nat), chain l xs = true →
      ∀ n, l ≤ n → n ≤ 1000 → hit n := by
    intro xs
    induction xs with
    | nil =>
      intro l h n hn hu
      simp [chain] at h
      omega
    | cons pair xs ih =>
      obtain ⟨p,q⟩ := pair
      intro l h n hl hu
      simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hn : n < p*q
      · obtain ⟨⟨hp,hq,hpq,_,hg⟩,_⟩ := h
        exact ⟨p,q,hp,hq,hpq,hn,Nat.lt_of_le_of_lt
          (Nat.pow_le_pow_left (Nat.sub_le_sub_left hl _) 2) (Nat.lt_of_lt_of_le hg hl)⟩
      exact ih _ h.2 _ (by omega) hu
  exact sound [(2,53),(5,23),(3,41),(2,67),(5,29),(5,31),(2,83),
      (2,89),(11,17),(2,97),(2,103),(3,73),(2,113),(3,79),
      (3,83),(2,131),(2,139),(3,97),(5,61),(3,107),(5,67),
      (2,173),(2,181),(3,127),(2,199),(3,139),(19,23),(2,227),
      (11,43),(17,29),(5,103),(3,179),(13,43),(7,83),(3,199),
      (2,307),(5,127),(5,131),(7,97),(19,37),(3,241),(7,107),
      (3,257),(2,397),(2,409),(3,281),(13,67),(29,31),(2,463),
      (5,191),(5,197),(3,337)] 97 (by decide +kernel)
