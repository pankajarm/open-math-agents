import OMAStatements.S_mo_356391
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

open OMA.S_mo_356391

namespace OMA_mo_356391

private lemma binom_eq_choose (n k : Nat) : binom n k = Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp [binom, Nat.choose_succ_succ, ih]

private lemma natSumInt_eq_zero (n : Nat) (f : Nat → Int) (hf : ∀ k < n, f k = 0) :
    natSumInt n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSumInt, ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)), hf k (Nat.lt_succ_self k),
      add_zero]

private lemma natSumInt_single (n a : Nat) (f : Nat → Int) (ha : a < n)
    (hf : ∀ k < n, k ≠ a → f k = 0) :
    natSumInt n f = f a := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [natSumInt]
    by_cases hka : k = a
    · subst hka
      rw [natSumInt_eq_zero k f (fun j hj => hf j (Nat.lt_succ_of_lt hj) (by omega)), zero_add]
    · rw [ih (by omega) (fun j hj hja => hf j (Nat.lt_succ_of_lt hj) hja),
        hf k (Nat.lt_succ_self k) hka, add_zero]

private lemma isPrime_to_natPrime {p : Nat} (hp : IsPrime p) : Nat.Prime p :=
  Nat.prime_def.mpr ⟨hp.1, hp.2⟩

private lemma not_dvd_choose_of_lt {p m k : Nat} (hp : Nat.Prime p) (hkm : k ≤ m) (hmp : m < p) :
    ¬ (p ∣ Nat.choose m k) := by
  intro hdvd
  have hfac : p ∣ Nat.factorial m := by
    have h := Nat.choose_mul_factorial_mul_factorial hkm
    rw [← h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  have hle : p ≤ m := hp.dvd_factorial.mp hfac
  omega

private lemma part1 (p : Nat) (hp : IsPrime p) (hp2 : p ≠ 2) :
    (p % 4 = 3 → hasseGaussian p % (p : Int) = 0) ∧
    (p % 4 = 1 → hasseGaussian p % (p : Int) ≠ 0) := by
  have hprime : Nat.Prime p := isPrime_to_natPrime hp
  have hp3 : 3 ≤ p := by have := hp.1; omega
  constructor
  · intro hmod
    unfold hasseGaussian
    have h0 : natSumInt ((p - 1) / 2 + 1)
        (fun k => if (p - 1) / 2 + 2 * k = p - 1 then signPow ((p - 1) / 2 - k) * (binom ((p - 1) / 2) k : Int) else 0) = 0 := by
      apply natSumInt_eq_zero
      intro k _
      have : (p - 1) / 2 + 2 * k ≠ p - 1 := by omega
      simp [this]
    rw [h0]; simp
  · intro hmod
    unfold hasseGaussian
    set m := (p - 1) / 2
    set q := m / 2
    have hmq : m + 2 * q = p - 1 := by omega
    have hsum : natSumInt (m + 1)
        (fun k => if m + 2 * k = p - 1 then signPow (m - k) * (binom m k : Int) else 0) =
        signPow (m - q) * (Nat.choose m q : Int) := by
      rw [natSumInt_single (m + 1) q _ (by omega)]
      · simp [hmq, binom_eq_choose]
      · intro k _ hne
        have : m + 2 * k ≠ p - 1 := by omega
        simp [this]
    rw [hsum]
    intro hdvd0
    have hdvdZ : (p : Int) ∣ signPow (m - q) * (Nat.choose m q : Int) :=
      Int.dvd_of_emod_eq_zero hdvd0
    have hdvdC : (p : Int) ∣ (Nat.choose m q : Int) := by
      unfold signPow at hdvdZ
      split_ifs at hdvdZ
      · simpa using hdvdZ
      · simpa using hdvdZ
    exact not_dvd_choose_of_lt hprime (by omega) (by omega) (Int.natCast_dvd_natCast.mp hdvdC)

private lemma part2 (p : Nat) (hp : IsPrime p) (hp5 : p ≥ 5) :
    (p % 3 = 2 → hasseEisenstein p % (p : Int) = 0) ∧
    (p % 3 = 1 → hasseEisenstein p % (p : Int) ≠ 0) := by
  have hprime : Nat.Prime p := isPrime_to_natPrime hp
  have hpodd : p % 2 = 1 := by
    rcases hprime.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  constructor
  · intro hmod
    unfold hasseEisenstein
    have h0 : natSumInt ((p - 1) / 2 + 1)
        (fun k => if 3 * k = p - 1 then (binom ((p - 1) / 2) k : Int) else 0) = 0 := by
      apply natSumInt_eq_zero
      intro k _
      have : 3 * k ≠ p - 1 := by omega
      simp [this]
    rw [h0]; simp
  · intro hmod
    unfold hasseEisenstein
    set m := (p - 1) / 2
    set q := (p - 1) / 3
    have hq : 3 * q = p - 1 := by omega
    have hsum : natSumInt (m + 1)
        (fun k => if 3 * k = p - 1 then (binom m k : Int) else 0) = (Nat.choose m q : Int) := by
      rw [natSumInt_single (m + 1) q _ (by omega)]
      · simp [hq, binom_eq_choose]
      · intro k _ hne
        have : 3 * k ≠ p - 1 := by omega
        simp [this]
    rw [hsum]
    intro hdvd0
    have hdvdZ : (p : Int) ∣ (Nat.choose m q : Int) := Int.dvd_of_emod_eq_zero hdvd0
    exact not_dvd_choose_of_lt hprime (by omega) (by omega) (Int.natCast_dvd_natCast.mp hdvdZ)

private lemma part3 (d : Nat) (D : CMFrobData d) (Φ : Fin (2 * d) → Bool)
    (hCM : IsCMType D Φ) (hinert : ∃ x k, iterFrob D k x = D.conj x) :
    ¬ IsOrdinary D Φ := by
  intro hord
  rcases hinert with ⟨x, k, hkx⟩
  have hiter : ∀ j : Nat, Φ (iterFrob D j x) = Φ x := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [iterFrob, hord, ih]
  have h1 := hiter k
  rw [hkx, hCM x] at h1
  cases hΦ : Φ x <;> simp [hΦ] at h1

private def witnessD : CMFrobData 2 where
  conj x := ⟨(x.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩
  frob x := ⟨match x.1 with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2, by
    fin_cases x <;> decide⟩
  conj_invol x := by fin_cases x <;> decide
  conj_ne x := by fin_cases x <;> decide
  frob_comm_conj x := by fin_cases x <;> decide

private lemma iterFrob_witnessD (k : Nat) (x : Fin 4) :
    iterFrob witnessD k x = if k % 2 = 0 then x else witnessD.frob x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterFrob, ih]
    have hff : ∀ y : Fin 4, witnessD.frob (witnessD.frob y) = y := by
      intro y; fin_cases y <;> decide
    split_ifs with h1 h2 h2
    · omega
    · rfl
    · rw [hff]
    · omega

private lemma part5 :
    ∃ D : CMFrobData 2,
      (∀ x k, iterFrob D k x ≠ D.conj x) ∧
      (∀ x, D.frob x ≠ x) ∧
      (∃ Φ₁, IsCMType D Φ₁ ∧ IsOrdinary D Φ₁) ∧
      (∃ Φ₂, IsCMType D Φ₂ ∧ ¬ IsOrdinary D Φ₂) := by
  refine ⟨witnessD, ?_, ?_, ?_, ?_⟩
  · intro x k
    rw [iterFrob_witnessD]
    split_ifs <;> fin_cases x <;> decide
  · intro x
    fin_cases x <;> decide
  · refine ⟨fun x => decide (x.1 < 2), ?_, ?_⟩
    · intro x; fin_cases x <;> decide
    · intro x; fin_cases x <;> decide
  · refine ⟨fun x => decide (x.1 = 0 ∨ x.1 = 3), ?_, ?_⟩
    · intro x; fin_cases x <;> decide
    · intro h
      have h0 := h ⟨0, by decide⟩
      simp [witnessD] at h0

end OMA_mo_356391

theorem OMA.solution : type_of% @OMA.S_mo_356391.main :=
  ⟨OMA_mo_356391.part1, OMA_mo_356391.part2, OMA_mo_356391.part3,
   fun _ _ _ hf x => by rw [hf x], OMA_mo_356391.part5⟩
