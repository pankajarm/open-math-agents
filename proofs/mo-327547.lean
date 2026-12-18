import OMAStatements.S_mo_327547

namespace OMA.S_mo_327547_Proof

open OMA.S_mo_327547

private lemma binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ a b : Nat, a < b → binom a b = 0 := by
      intro a
      induction a with
      | zero =>
        intro b hb
        cases b with
        | zero => omega
        | succ b => rfl
      | succ a ih =>
        intro b hb
        cases b with
        | zero => omega
        | succ b =>
          simp only [binom]
          rw [ih b (by omega), ih (b + 1) (by omega)]
    simp only [binom]
    rw [binom_self n, hgt n (n + 1) (Nat.lt_succ_self n)]

end OMA.S_mo_327547_Proof

theorem OMA.solution : type_of% @OMA.S_mo_327547.main := by
  open OMA.S_mo_327547 in
  refine ⟨?_, ?_, ?_⟩
  · intro A B
    refine ⟨?_, ?_, ?_⟩
    · simp only [weierDelta, weierC4, weierC6]; ring
    · simp only [weierC4, weierC6]; omega
    · simp only [weierC4, weierDelta]
      constructor
      · rintro ⟨h1, h2⟩
        have hA : A = 0 := by omega
        subst hA
        have hB2 : B ^ 2 = 0 := by
          have h3 : -432 * B ^ 2 = 0 := by
            calc
              -432 * B ^ 2 = -16 * (4 * 0 ^ 3 + 27 * B ^ 2) := by ring
              _ = 0 := h2
          omega
        exact ⟨rfl, (Int.mul_eq_zero.mp (by simpa [pow_two] using hB2)).elim id id⟩
      · rintro ⟨rfl, rfl⟩; simp
  · intro m x
    induction m with
    | zero => simp [gaSeries, gmSeries]
    | succ m ih =>
      rcases ih with ⟨ih1, ih2⟩
      constructor
      · simp only [gaSeries, ih1]; push_cast; ring
      · simp only [gmSeries]
        calc
          1 + (gmSeries m x + x + gmSeries m x * x) = (1 + gmSeries m x) * (1 + x) := by ring
          _ = (1 + x) ^ m * (1 + x) := by rw [ih2]
          _ = (1 + x) ^ (m + 1) := (pow_succ _ _).symm
  · intro p hp
    constructor
    · refine ⟨1, le_rfl, ?_⟩
      simp only [pow_one, gmPSeriesCoeff, show p ≠ 0 by omega, ↓reduceIte,
        OMA.S_mo_327547_Proof.binom_self]
      intro hdvd
      rcases hdvd with ⟨k, hk⟩
      have : (p : Int) ∣ 1 := ⟨k, hk⟩
      have hle : p ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd (by omega) this)
      omega
    · rintro ⟨k, hk, hndvd⟩
      apply hndvd
      simp only [gaPSeriesCoeff]
      split_ifs
      · exact dvd_refl _
      · exact dvd_zero _
