import OMAStatements.S_oeis_a207118_c2
import Mathlib

/-!
Part (i) reuses the proof on upstream main by @caa1982 (PR #25794), with renamed namespaces.
Part (ii) counts the arrays: removing the first row matches the chain recursion.
-/

open OMA.S_oeis_a207118_c2

namespace A207118c2

def Q (k : ℕ) : ℤ := (k : ℤ) ^ 3 + 6 * (k : ℤ) ^ 2 + 8 * k + 3

theorem c (m : ℕ) : chains m 0 = 1 ∧ chains m 3 = m + 1 ∧ chains m 4 = m + 1 ∧
    2 * chains m 5 = (m + 1) * (m + 2) ∧ 2 * chains m 6 = (m + 1) * (m + 2) ∧
    3 * chains m 7 = Q m := by
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [chains, show options 0 = [0] ∧ options 3 = [0, 3] ∧ options 4 = [0, 4] ∧
      options 5 = [0, 4, 5] ∧ options 6 = [0, 4, 6] ∧ options 7 = [0, 3, 4, 5, 6, 7] by decide,
      List.map, List.sum_cons, List.sum_nil, Q] at *
    push_cast at *
    obtain ⟨_, _, _, _, _, _⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem A (m : ℕ) (h : 0 < m) : (arrays m : ℚ) = Q ((m + 1) / 2) * Q (m / 2) / 9 := by
  simp only [arrays, if_neg h.ne', ← (c _).2.2.2.2.2]
  push_cast
  ring

theorem partI : (∀ k : ℕ, 0 < k → 576*arrays (2*k) = evenPoly (2*k)) ∧
    (∀ k : ℕ, 576*arrays (2*k+1) = oddPoly (2*k+1)) ∧
    (∀ n : ℕ, denTimesSeries n = numerator n) := by
  refine ⟨fun k _ => ?_, fun k => ?_, fun n => ?_⟩
  rotate_right
  rcases Nat.lt_or_ge n 13 with h | h
  · interval_cases n <;> decide +kernel
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 13 ∨ n = 2 * k + 14 := ⟨(n - 13) / 2, by omega⟩
  all_goals
    simp (disch := omega) only [denTimesSeries, delayed, numerator, evenPoly, oddPoly, if_pos, if_neg]
    qify
    simp (disch := omega) only [A,
      show ∀ a b, b ≤ a → 2 * k + a - b = 2 * k + (a - b) by omega,
      show ∀ a, 2 * k + a + 1 = 2 * k + (a + 1) by omega,
      show ∀ a, (2 * k + a) / 2 = k + a / 2 by omega, show 2 * k / 2 = k by omega,
      Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv, Q]
    push_cast
    ring

/-! ## Part (ii): the arrays -/

abbrev Row := Fin 3 → Fin 2

def code (r : Row) : ℕ := 4 * (r 0 : ℕ) + 2 * (r 1 : ℕ) + (r 2 : ℕ)

def RowOK (r : Row) : Prop := code r ≠ 1 ∧ code r ≠ 2

def Sub (r c : Row) : Prop := ∀ j, r j ≤ c j

instance : DecidablePred RowOK := fun r => by unfold RowOK; infer_instance
instance (r c : Row) : Decidable (Sub r c) := by unfold Sub; infer_instance

def S (n : ℕ) (c d : Row) : Type :=
  {A : Fin n → Row // (∀ i, RowOK (A i)) ∧
    (∀ (i : ℕ) (h : i + 2 < n), Sub (A ⟨i + 2, h⟩) (A ⟨i, by omega⟩)) ∧
    (∀ h : 0 < n, Sub (A ⟨0, h⟩) c) ∧ (∀ h : 1 < n, Sub (A ⟨1, h⟩) d)}

def Opt (c : Row) : Type := {b : Row // RowOK b ∧ Sub b c}

def peel (n : ℕ) (c d : Row) : S (n + 1) c d ≃ Σ b : Opt c, S n d b.1 where
  toFun A := ⟨⟨A.1 0, A.2.1 0, A.2.2.2.1 (Nat.succ_pos _)⟩,
    ⟨Fin.tail A.1, fun i => A.2.1 i.succ, fun i h => A.2.2.1 (i + 1) (by omega),
      fun h => A.2.2.2.2 (by omega), fun h => A.2.2.1 0 (by omega)⟩⟩
  invFun p := ⟨Fin.cons p.1.1 p.2.1, by
    obtain ⟨⟨b, hb1, hb2⟩, ⟨A, h1, h2, h3, h4⟩⟩ := p
    refine ⟨fun i => ?_, fun i h => ?_, fun _ => hb2, fun h => h3 (by omega)⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hb1
      · simpa using h1 i
    · rcases i with _ | i
      · exact h4 (by omega)
      · exact h2 i (by omega)⟩
  left_inv A := by
    apply Subtype.ext
    exact Fin.cons_self_tail A.1
  right_inv p := by
    obtain ⟨⟨b, hb⟩, ⟨A, hA⟩⟩ := p
    rfl

noncomputable instance (n : ℕ) (c d : Row) : Fintype (S n c d) := by
  unfold S; exact Fintype.ofFinite _
instance (c : Row) : Fintype (Opt c) := by unfold Opt; infer_instance

theorem code_inj : Function.Injective code := by
  unfold Function.Injective code; decide

theorem image_code (c : Row) :
    (Finset.univ.filter fun b : Row => RowOK b ∧ Sub b c).image code =
      (options (code c)).toFinset := by
  revert c; decide

theorem options_nodup (x : ℕ) : (options x).Nodup :=
  ((List.nodup_range).filter _).filter _

theorem sum_opt (c : Row) (f : ℕ → ℤ) :
    ∑ b : Opt c, f (code b.1) = ((options (code c)).map f).sum := by
  rw [← List.sum_toFinset f (options_nodup _), ← image_code c,
    Finset.sum_image (fun x _ y _ h => code_inj h)]
  exact (Finset.sum_subtype _ (fun b => by simp) (fun b => f (code b))).symm

theorem card_S (n : ℕ) : ∀ c d : Row,
    (Fintype.card (S n c d) : ℤ) = chains ((n + 1) / 2) (code c) * chains (n / 2) (code d) := by
  induction n with
  | zero =>
    intro c d
    have : Fintype.card (S 0 c d) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨Fin.elim0, fun i => i.elim0, fun i h => by omega, fun h => by omega,
        fun h => by omega⟩, fun A => Subtype.ext (funext fun i => i.elim0)⟩
    simp [this, chains]
  | succ n ih =>
    intro c d
    rw [Fintype.card_congr (peel n c d), Fintype.card_sigma]
    push_cast
    simp_rw [ih]
    rw [← Finset.mul_sum, sum_opt c (chains (n / 2)),
      show (n + 1 + 1) / 2 = n / 2 + 1 by omega, show (n + 1) / 2 = (n + 1) / 2 from rfl, chains]
    ring

theorem row_iff (r : Row) :
    (¬ (r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 1) ∧ ¬ (r 0 = 0 ∧ r 1 = 1 ∧ r 2 = 0)) ↔ RowOK r := by
  revert r; unfold RowOK code; decide

theorem col_iff (x y z : Fin 2) :
    (¬ (x = 0 ∧ y = 0 ∧ z = 1) ∧ ¬ (x = 0 ∧ y = 1 ∧ z = 1)) ↔ z ≤ x := by
  revert x y z; decide

def top : Row := fun _ => 1

theorem count_eq (n : ℕ) : count n = Fintype.card (S n top top) := by
  unfold count
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun A => ?_)
  unfold Good
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => (row_iff _).1 (h1 i), fun i h j => (col_iff _ _ _).1 (h2 i h j),
      fun _ j => Fin.le_last _, fun _ j => Fin.le_last _⟩
  · rintro ⟨h1, h2, -, -⟩
    exact ⟨fun i => (row_iff _).2 (h1 i), fun i h j => (col_iff _ (A ⟨i + 1, by omega⟩ j) _).2 (h2 i h j)⟩

theorem partII (n : ℕ) (hn : 0 < n) : (count n : ℤ) = arrays n := by
  rw [count_eq, card_S, arrays, if_neg hn.ne']
  rfl


theorem arrays_zero : arrays 0 = 0 := rfl

theorem gf_eq : gf = PowerSeries.mk fun n => arrays n := by
  ext n
  simp only [gf, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [arrays_zero]
  · rw [if_neg hn.ne', partII n hn]

open PowerSeries in
theorem coeff_shift (f : ℕ → ℤ) (k n : ℕ) :
    coeff n (mk f * X ^ k) = if k ≤ n then f (n - k) else 0 := by
  rw [coeff_mul_X_pow']
  simp

theorem coe_ofNat' (m : ℕ) [m.AtLeastTwo] :
    (((no_index (OfNat.ofNat m)) : Polynomial ℤ) : PowerSeries ℤ) = OfNat.ofNat m :=
  map_ofNat (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) m

open PowerSeries in
theorem partIII_gf :
    gf * ((1 - PowerSeries.X) ^ 7 * (1 + PowerSeries.X) ^ 5) =
      ((Polynomial.X * (6 + 24*Polynomial.X + 6*Polynomial.X^2 + Polynomial.X^3
        + 16*Polynomial.X^4 - 4*Polynomial.X^5 - 20*Polynomial.X^6 + 6*Polynomial.X^7
        + 10*Polynomial.X^8 - 4*Polynomial.X^9 - 2*Polynomial.X^10 + Polynomial.X^11) :
        Polynomial ℤ) : PowerSeries ℤ) := by
  rw [gf_eq]
  have hL : (mk fun n => arrays n) * ((1 - X) ^ 7 * (1 + X) ^ 5) =
      (mk fun n => arrays n) * X ^ 0 - PowerSeries.C (2:ℤ) * ((mk fun n => arrays n) * X ^ 1)
        - PowerSeries.C (4:ℤ) * ((mk fun n => arrays n) * X ^ 2)
        + PowerSeries.C (10:ℤ) * ((mk fun n => arrays n) * X ^ 3)
        + PowerSeries.C (5:ℤ) * ((mk fun n => arrays n) * X ^ 4)
        - PowerSeries.C (20:ℤ) * ((mk fun n => arrays n) * X ^ 5)
        + PowerSeries.C (20:ℤ) * ((mk fun n => arrays n) * X ^ 7)
        - PowerSeries.C (5:ℤ) * ((mk fun n => arrays n) * X ^ 8)
        - PowerSeries.C (10:ℤ) * ((mk fun n => arrays n) * X ^ 9)
        + PowerSeries.C (4:ℤ) * ((mk fun n => arrays n) * X ^ 10)
        + PowerSeries.C (2:ℤ) * ((mk fun n => arrays n) * X ^ 11)
        - (mk fun n => arrays n) * X ^ 12 := by
    simp only [map_ofNat]
    ring
  have hR : ((Polynomial.X * (6 + 24*Polynomial.X + 6*Polynomial.X^2 + Polynomial.X^3
        + 16*Polynomial.X^4 - 4*Polynomial.X^5 - 20*Polynomial.X^6 + 6*Polynomial.X^7
        + 10*Polynomial.X^8 - 4*Polynomial.X^9 - 2*Polynomial.X^10 + Polynomial.X^11) :
        Polynomial ℤ) : PowerSeries ℤ) =
      PowerSeries.C (6:ℤ) * X ^ 1 + PowerSeries.C (24:ℤ) * X ^ 2 + PowerSeries.C (6:ℤ) * X ^ 3
        + X ^ 4 + PowerSeries.C (16:ℤ) * X ^ 5 - PowerSeries.C (4:ℤ) * X ^ 6
        - PowerSeries.C (20:ℤ) * X ^ 7 + PowerSeries.C (6:ℤ) * X ^ 8
        + PowerSeries.C (10:ℤ) * X ^ 9 - PowerSeries.C (4:ℤ) * X ^ 10
        - PowerSeries.C (2:ℤ) * X ^ 11 + X ^ 12 := by
    simp only [map_ofNat, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub,
      Polynomial.coe_pow, Polynomial.coe_X, coe_ofNat']
    ring
  rw [hL, hR]
  ext n
  have key := partI.2.2 n
  simp only [denTimesSeries, delayed, numerator] at key
  simp only [map_add, map_sub, coeff_C_mul, coeff_shift, coeff_X_pow]
  rcases Nat.lt_or_ge n 13 with h | h
  · interval_cases n <;> simp_all
  · simp (disch := omega) only [if_pos, if_neg] at key ⊢
    linarith

end A207118c2

open A207118c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a207118_c2.main := by
  refine ⟨partI, partII, fun k hk => ?_, fun k => ?_, partIII_gf⟩
  · rw [partII _ (by omega)]; exact partI.1 k hk
  · rw [partII _ (by omega)]; exact partI.2.1 k
