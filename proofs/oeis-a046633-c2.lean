import OMAStatements.S_oeis_a046633_c2
import Mathlib

/-!
Proof of oeis-a046633-c2. Part (i) is the proof on upstream main (proofs/oeis-a046633.lean),
credited on the site to @Raimo33, copied below inside `OMA.solution` with only the statement
namespace renamed. Part (ii) is proved in the namespace `CubicC2` and shares nothing with that
copy: it runs the recursion a(n+3) = 4*5^(n+2) + a(n) on the residues themselves, using that
cubing is a bijection on the units modulo 5^(n+3), whose number is prime to 3, and that the cubic
residues divisible by 5 are 125 times those modulo 5^n. The divisibility 31 ∣ 5^(n+2) + 2*b(n) is
a step inside the copied theorem and so is reproved here for the arithmetic of that recursion.
-/


open OMA.S_oeis_a046633_c2 PowerSeries

namespace CubicC2

open OMA.S_oeis_a046633_c2

/-- The cubic residues modulo `5 ^ n`. -/
private def CR (n : ℕ) : Finset ℕ := cubicResidues (5 ^ n)

private lemma mem_CR {n r : ℕ} : r ∈ CR n ↔ ∃ k, k ^ 3 % 5 ^ n = r := by
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    refine Finset.mem_image.mpr ⟨k % 5 ^ n,
      Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    exact (Nat.pow_mod k 3 (5 ^ n)).symm

/-- Every residue prime to 5 is a cube modulo `5 ^ n`, since cubing is a bijection on the units. -/
private lemma unit_is_cube {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : ¬ (5 ∣ r)) :
    ∃ k, k ^ 3 % 5 ^ n = r % 5 ^ n := by
  have hpos : 0 < 5 ^ n := by positivity
  have : NeZero (5 ^ n) := ⟨by omega⟩
  have hp5 : Nat.Prime 5 := by norm_num
  have hcop : Nat.Coprime r (5 ^ n) :=
    Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((hp5.coprime_iff_not_dvd).mpr hr))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcard : (Nat.card (ZMod (5 ^ (m + 1)))ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp5 (by omega)]
    simp only [Nat.add_sub_cancel]
    exact Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (by decide)
  obtain ⟨w, hw⟩ := (powCoprime hcard).surjective (ZMod.unitOfCoprime r hcop)
  have hval : ((w : (ZMod (5 ^ (m + 1)))ˣ) : ZMod (5 ^ (m + 1))) ^ 3
      = (r : ZMod (5 ^ (m + 1))) := by
    have h := congrArg (Units.val) hw
    simpa [powCoprime, ZMod.coe_unitOfCoprime] using h
  refine ⟨(((w : (ZMod (5 ^ (m + 1)))ˣ) : ZMod (5 ^ (m + 1)))).val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast [ZMod.natCast_val, ZMod.cast_id]
  exact hval

/-- The multiples of 5 below `5 * M` number `M`. -/
private lemma card_dvd_filter (M : ℕ) :
    ((Finset.range (5 * M)).filter (fun r => 5 ∣ r)).card = M := by
  have himg : (Finset.range (5 * M)).filter (fun r => 5 ∣ r)
      = (Finset.range M).image (fun t => 5 * t) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hr, t, rfl⟩
      exact ⟨t, by omega, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by omega, ⟨t, rfl⟩⟩
  rw [himg, Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]

/-- The residues prime to 5 below `5 ^ (i+3)` number `4 * 5 ^ (i+2)`. -/
private lemma card_unit_part (i : ℕ) :
    ((Finset.range (5 ^ (i + 3))).filter (fun r => ¬ (5 ∣ r))).card = 4 * 5 ^ (i + 2) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.range (5 ^ (i + 3))) (p := fun r => 5 ∣ r)
  have hp : (5 : ℕ) ^ (i + 3) = 5 * 5 ^ (i + 2) := by ring
  rw [hp] at hsplit ⊢
  rw [card_dvd_filter, Finset.card_range] at hsplit
  omega

/-- The cubic residues mod `5 ^ (i+3)` are the residues prime to 5 together with 125 times the
cubic residues mod `5 ^ i`. -/
private lemma CR_split (i : ℕ) :
    CR (i + 3) = ((Finset.range (5 ^ (i + 3))).filter (fun r => ¬ (5 ∣ r)))
      ∪ (CR i).image (fun t => 125 * t) := by
  have hp : (5 : ℕ) ^ (i + 3) = 125 * 5 ^ i := by ring
  have hpos : 0 < 5 ^ i := by positivity
  have hp5 : Nat.Prime 5 := by norm_num
  ext r
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := mem_CR.mp h
    by_cases h5 : 5 ∣ r
    · right
      have hdm : k ^ 3 = 5 ^ (i + 3) * (k ^ 3 / 5 ^ (i + 3)) + r := by
        rw [← hk]; exact (Nat.div_add_mod _ _).symm
      have hk5 : (5 : ℕ) ∣ k ^ 3 := by
        rw [hdm]
        exact Nat.dvd_add (Dvd.dvd.mul_right (dvd_pow_self 5 (by omega)) _) h5
      obtain ⟨j, rfl⟩ := hp5.dvd_of_dvd_pow hk5
      refine ⟨j ^ 3 % 5 ^ i, mem_CR.mpr ⟨j, rfl⟩, ?_⟩
      rw [← hk, hp, show (5 * j) ^ 3 = 125 * j ^ 3 by ring, Nat.mul_mod_mul_left]
    · left
      refine ⟨?_, h5⟩
      rw [← hk]
      exact Nat.mod_lt _ (by positivity)
  · rintro (⟨hlt, h5⟩ | ⟨t, ht, rfl⟩)
    · obtain ⟨k, hk⟩ := unit_is_cube (n := i + 3) (by omega) h5
      exact mem_CR.mpr ⟨k, by rw [hk, Nat.mod_eq_of_lt hlt]⟩
    · obtain ⟨j, hj⟩ := mem_CR.mp ht
      refine mem_CR.mpr ⟨5 * j, ?_⟩
      rw [hp, show (5 * j) ^ 3 = 125 * j ^ 3 by ring, Nat.mul_mod_mul_left, hj]

/-- The closed form satisfies the same recursion as the count. -/
private lemma a_rec (i : ℕ) : a (i + 3) = 4 * 5 ^ (i + 2) + a i := by
  have hdvd : ∀ n : ℕ, 31 ∣ 5 ^ (n + 2) + 2 * b n := by
    intro n
    induction n with
    | zero => decide
    | succ k ih =>
      simp_all only [b, pow_succ]
      split_ifs at * <;> omega
  have hb : b (i + 3) = b i := by simp [b, Nat.add_mod_right]
  have hp : (5 : ℕ) ^ (i + 3 + 2) = 125 * 5 ^ (i + 2) := by ring
  obtain ⟨q, hq⟩ := hdvd i
  unfold a
  rw [hb, hp]
  omega

/-- (ii) The number of cubic residues mod `5 ^ n` is a(n). -/
theorem card_cubicResidues (n : ℕ) : (cubicResidues (5 ^ n)).card = a n := by
  show (CR n).card = a n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | (i + 3) =>
      have hdisj : Disjoint ((Finset.range (5 ^ (i + 3))).filter (fun r => ¬ (5 ∣ r)))
          ((CR i).image (fun t => 125 * t)) := by
        refine Finset.disjoint_left.mpr ?_
        intro x hx hx2
        obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hx2
        exact (Finset.mem_filter.mp hx).2 ⟨25 * t, by omega⟩
      rw [CR_split i, Finset.card_union_of_disjoint hdisj, card_unit_part i,
        Finset.card_image_of_injective _ (fun x y h => by omega), ih i (by omega), a_rec i]

end CubicC2

theorem OMA.solution : type_of% @OMA.S_oeis_a046633_c2.main := by
  refine ⟨?_, CubicC2.card_cubicResidues⟩
  have h n : 31 ∣ 5 ^ (n + 2) + 2 * b n := by
    induction n <;> simp_all [b, pow_succ]; split_ifs at * <;> omega
  have r m : (a (m + 4) : ℤ) - 5 * a (m + 3) - a (m + 1) + 5 * a m = 0 := by
    have := h m; simp only [a, b, pow_succ] at *; split_ifs at * <;> omega
  constructor
  · grind
  rw [show denominator = 1 - C 5 * X - X ^ 3 + C 5 * X ^ 4 by rw [denominator]; ring, numerator, generating]
  ext (_|_|_|_|n) <;> simp [sub_mul, add_mul, mul_assoc, coeff_X_pow_mul']
  iterate 4 norm_num [a, b]
  exact_mod_cast r n
