import OMAStatements.S_mo_291175
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OMA.S_mo_291175

private lemma isPrimeNat_iff_natPrime (p : Nat) : IsPrimeNat p ↔ Nat.Prime p := by
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨hp2, hdiv⟩
    refine ⟨hp2, ?_⟩
    intro m hm1 hmp hmd
    rcases hdiv m hmd with rfl | rfl <;> omega
  · rintro ⟨hp2, hdiv⟩
    refine ⟨hp2, ?_⟩
    intro d hd
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdp : d = p
      · exact Or.inr hdp
      · have hd0 : d ≠ 0 := by
          rintro rfl
          rcases hd with ⟨k, hk⟩
          omega
        have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hd
        exact absurd hd (hdiv d (by omega) (by omega))

private lemma natChoose_eq (n k : Nat) : natChoose n k = Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [natChoose, Nat.choose_succ_succ, ih]

private lemma prime_int_dvd_mul {p : Nat} (hp : Nat.Prime p) {a b : Int}
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ (a * b).natAbs := Int.natCast_dvd.mp h
  rw [Int.natAbs_mul] at hnat
  rcases hp.dvd_mul.mp hnat with ha | hb
  · exact Or.inl (Int.natCast_dvd.mpr ha)
  · exact Or.inr (Int.natCast_dvd.mpr hb)

private lemma mod_eq_iff_dvd (m : Nat) (a b : Int) :
    a % (m : Int) = b % (m : Int) ↔ (m : Int) ∣ (a - b) := by
  constructor
  · intro h
    have h1 : (a - b) % (m : Int) = 0 := by
      rw [Int.sub_emod, h, sub_self, Int.zero_emod]
    exact Int.dvd_of_emod_eq_zero h1
  · rintro ⟨k, hk⟩
    have ha : a = b + (m : Int) * k := by omega
    rw [ha, Int.add_mul_emod_self_left]

private lemma part1a :
    ∀ p : Nat, IsPrimeNat p →
      cyclotomicShiftCoeff p (p - 1) = 1 ∧
      (∀ j : Nat, j + 1 < p → p ∣ cyclotomicShiftCoeff p j) ∧
      cyclotomicShiftCoeff p 0 = p ∧
      ¬ (p * p ∣ cyclotomicShiftCoeff p 0) := by
  intro p hp
  have hp' : Nat.Prime p := (isPrimeNat_iff_natPrime p).mp hp
  have hp2 : 2 ≤ p := hp.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cyclotomicShiftCoeff
    rw [natChoose_eq, Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.choose_self]
  · intro j hj
    unfold cyclotomicShiftCoeff
    rw [natChoose_eq]
    exact hp'.dvd_choose_self (by omega) hj
  · unfold cyclotomicShiftCoeff
    rw [natChoose_eq, Nat.choose_one_right]
  · unfold cyclotomicShiftCoeff
    rw [natChoose_eq, Nat.choose_one_right]
    rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      omega
    have hle : p * p ≤ p * p * k := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith

private lemma part1b :
    ∀ p l : Nat, IsPrimeNat p → IsPrimeNat l → p ≠ l →
      ¬ (p ∣ l) ∧ ∃ u : Int, ((l : Int) * u) % (p : Int) = (1 : Int) % (p : Int) := by
  intro p l hp hl hne
  have hp' : Nat.Prime p := (isPrimeNat_iff_natPrime p).mp hp
  have hl' : Nat.Prime l := (isPrimeNat_iff_natPrime l).mp hl
  have hndvd : ¬ (p ∣ l) := by
    intro h
    rcases hl.2 p h with h1 | h2
    · exact absurd h1 (by have := hp.1; omega)
    · exact hne h2
  refine ⟨hndvd, ?_⟩
  have hcop : Nat.Coprime l p := (hp'.coprime_iff_not_dvd.mpr hndvd).symm
  have hgcd : (Nat.gcd l p : Int) = 1 := by
    exact_mod_cast hcop.gcd_eq_one
  refine ⟨Nat.gcdA l p, ?_⟩
  have hbez := Nat.gcd_eq_gcd_ab l p
  rw [hgcd] at hbez
  rw [mod_eq_iff_dvd]
  refine ⟨-(Nat.gcdB l p), ?_⟩
  linarith

private lemma part2 :
    ∀ p n : Nat, IsPrimeNat p → 1 ≤ n → 3 ≤ p ^ n →
      ((-1 : Int) * (-1 : Int)) % ((p ^ n : Nat) : Int) = (1 : Int) % ((p ^ n : Nat) : Int) ∧
      (-1 : Int) % ((p ^ n : Nat) : Int) ≠ (1 : Int) % ((p ^ n : Nat) : Int) ∧
      ∀ M : Mat2,
        mat2Det (p ^ n) M = (-1 : Int) % ((p ^ n : Nat) : Int) →
        mat2Mod (p ^ n) M ≠ mat2Id (p ^ n) := by
  intro p n _ _ hpn
  set m : Nat := p ^ n
  have hm3 : (3 : Int) ≤ (m : Int) := by exact_mod_cast hpn
  have hneg1_ne_1 : (-1 : Int) % (m : Int) ≠ (1 : Int) % (m : Int) := by
    intro h
    have hdvd : (m : Int) ∣ (-1 - 1 : Int) := (mod_eq_iff_dvd m (-1) 1).mp h
    rcases hdvd with ⟨k, hk⟩
    have : (m : Int) * k = -2 := by omega
    by_cases hk0 : k = 0
    · subst hk0; omega
    · by_cases hkpos : 0 < k
      · nlinarith
      · have hkneg : k ≤ -1 := by omega
        nlinarith
  refine ⟨by norm_num, hneg1_ne_1, ?_⟩
  intro M hdet hmod
  rcases M with ⟨a, b, c, d⟩
  simp only [mat2Mod, mat2Id, Prod.mk.injEq] at hmod
  rcases hmod with ⟨ha, hb, hc, hd⟩
  have hdet1 : mat2Det m (a, b, c, d) = (1 : Int) % (m : Int) := by
    simp only [mat2Det]
    rw [Int.sub_emod, Int.mul_emod a d, Int.mul_emod b c, ha, hb, hc, hd]
    rw [← Int.mul_emod, ← Int.mul_emod, ← Int.sub_emod]
    norm_num
  rw [hdet1] at hdet
  exact hneg1_ne_1 hdet.symm

private lemma part3a :
    ∀ p : Nat, IsPrimeNat p → 3 ≤ p → ∀ u : Int,
      u % (p : Int) ≠ (1 : Int) % (p : Int) →
      mat2Det p (ordInertiaMat p u) = u % (p : Int) ∧
      (∀ x y : Int,
        mat2Act p (ordInertiaMat p u) (x, y) = (x % (p : Int), y % (p : Int)) ↔
        (p : Int) ∣ x) ∧
      mat2Act p (ordInertiaMat p u) (0, 1) = ((0 : Int) % (p : Int), (1 : Int) % (p : Int)) ∧
      mat2Act p (ordInertiaMat p u) (1, 0) ≠ ((1 : Int) % (p : Int), (0 : Int) % (p : Int)) := by
  intro p hp hp3 u hu
  have hp' : Nat.Prime p := (isPrimeNat_iff_natPrime p).mp hp
  have hu_ndvd : ¬ ((p : Int) ∣ (u - 1)) := by
    intro h
    exact hu ((mod_eq_iff_dvd p u 1).mpr h)
  have hdet : mat2Det p (ordInertiaMat p u) = u % (p : Int) := by
    simp only [mat2Det, ordInertiaMat, mat2Mod]
    rw [Int.sub_emod, Int.mul_emod (u % (p : Int)), Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
    simp
  have hact_iff : ∀ x y : Int,
      mat2Act p (ordInertiaMat p u) (x, y) = (x % (p : Int), y % (p : Int)) ↔ (p : Int) ∣ x := by
    intro x y
    simp only [mat2Act, ordInertiaMat, mat2Mod, Prod.mk.injEq]
    have h1 : (u % (p : Int) * x + 0 % (p : Int) * y) % (p : Int) = (u * x) % (p : Int) := by
      simp [Int.mul_emod]
    have h2 : (0 % (p : Int) * x + 1 % (p : Int) * y) % (p : Int) = y % (p : Int) := by
      rw [Int.zero_emod, zero_mul, zero_add, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, one_mul]
    rw [h1, h2]
    simp only [and_true]
    rw [mod_eq_iff_dvd]
    have hfac : u * x - x = (u - 1) * x := by ring
    rw [hfac]
    constructor
    · intro h
      rcases prime_int_dvd_mul hp' h with h_u | h_x
      · exact absurd h_u hu_ndvd
      · exact h_x
    · intro hx
      exact dvd_mul_of_dvd_right hx (u - 1)
  refine ⟨hdet, hact_iff, ?_, ?_⟩
  · exact (hact_iff 0 1).mpr (dvd_zero _)
  · intro h
    have h1 : (p : Int) ∣ 1 := (hact_iff 1 0).mp h
    rcases h1 with ⟨k, hk⟩
    have : (3 : Int) ≤ (p : Int) := by exact_mod_cast hp3
    by_cases hk0 : k = 0
    · subst hk0; omega
    · by_cases hkpos : 0 < k
      · nlinarith
      · have hkneg : k ≤ -1 := by omega
        nlinarith

private lemma part3b :
    (∀ p : Nat, IsPrimeNat p → ∀ a b : Int,
      (∀ t : Int, ¬ ((p : Int) ∣ t * t - a * t + b)) →
      mat2Det p (ssInertiaMat p a b) = b % (p : Int) ∧
      ∀ x y : Int,
        mat2Act p (ssInertiaMat p a b) (x, y) = (x % (p : Int), y % (p : Int)) ↔
        ((p : Int) ∣ x ∧ (p : Int) ∣ y)) ∧
    ((∀ t : Int, ¬ ((3 : Int) ∣ t * t - 0 * t + 1)) ∧
     (∀ t : Int, ¬ ((5 : Int) ∣ t * t - 0 * t + 2)) ∧
     (∀ t : Int, ¬ ((7 : Int) ∣ t * t - 0 * t + 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp a b hirr
    have hp' : Nat.Prime p := (isPrimeNat_iff_natPrime p).mp hp
    refine ⟨?_, ?_⟩
    · simp only [mat2Det, ssInertiaMat, mat2Mod, Int.zero_emod, zero_mul]
      rw [Int.sub_emod, Int.mul_emod, Int.emod_emod, Int.emod_emod, ← Int.mul_emod,
          mul_one, ← Int.sub_emod, zero_sub, neg_neg]
    · intro x y
      simp only [mat2Act, ssInertiaMat, mat2Mod, Prod.mk.injEq]
      have h1 : (0 % (p : Int) * x + (-b) % (p : Int) * y) % (p : Int) = ((-b) * y) % (p : Int) := by
        rw [Int.zero_emod, zero_mul, zero_add, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have h2 : (1 % (p : Int) * x + a % (p : Int) * y) % (p : Int) = (x + a * y) % (p : Int) := by
        rw [Int.add_emod, Int.mul_emod (1 % (p : Int)), Int.emod_emod, ← Int.mul_emod,
            Int.mul_emod (a % (p : Int)), Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
        simp
      rw [h1, h2, mod_eq_iff_dvd, mod_eq_iff_dvd]
      constructor
      · rintro ⟨hx, hy⟩
        have hcomb : (p : Int) ∣ ((x + a * y - y) + ((-b) * y - x)) := Int.dvd_add hy hx
        have heq : (x + a * y - y) + ((-b) * y - x) = -(1 * 1 - a * 1 + b) * y := by ring
        rw [heq] at hcomb
        have hcomb' : (p : Int) ∣ (1 * 1 - a * 1 + b) * y := by
          have : (1 * 1 - a * 1 + b) * y = -(-(1 * 1 - a * 1 + b) * y) := by ring
          rw [this]
          exact Int.dvd_neg.mpr hcomb
        have hpy : (p : Int) ∣ y := by
          rcases prime_int_dvd_mul hp' hcomb' with h1 | hy'
          · exact absurd h1 (hirr 1)
          · exact hy'
        have hpx : (p : Int) ∣ x := by
          have hby : (p : Int) ∣ (-b) * y := dvd_mul_of_dvd_right hpy (-b)
          have hsub : (p : Int) ∣ ((-b) * y - ((-b) * y - x)) := Int.dvd_sub hby hx
          have : (-b) * y - ((-b) * y - x) = x := by ring
          rwa [this] at hsub
        exact ⟨hpx, hpy⟩
      · rintro ⟨hpx, hpy⟩
        refine ⟨?_, ?_⟩
        · exact Int.dvd_sub (dvd_mul_of_dvd_right hpy (-b)) hpx
        · have : x + a * y - y = x + (a - 1) * y := by ring
          rw [this]
          exact Int.dvd_add hpx (dvd_mul_of_dvd_right hpy (a - 1))
  · intro t ht
    have hmod : (t * t - 0 * t + 1) % 3 = 0 := Int.emod_eq_zero_of_dvd ht
    have hr : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    have hmul : (t * t - 0 * t + 1) % 3 = ((t % 3) * (t % 3) + 1) % 3 := by
      simp [Int.add_emod, Int.mul_emod]
    rw [hmul] at hmod
    rcases hr with h | h | h <;> rw [h] at hmod <;> omega
  · intro t ht
    have hmod : (t * t - 0 * t + 2) % 5 = 0 := Int.emod_eq_zero_of_dvd ht
    have hr : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    have hmul : (t * t - 0 * t + 2) % 5 = ((t % 5) * (t % 5) + 2) % 5 := by
      simp [Int.add_emod, Int.mul_emod]
    rw [hmul] at hmod
    rcases hr with h | h | h | h | h <;> rw [h] at hmod <;> omega
  · intro t ht
    have hmod : (t * t - 0 * t + 1) % 7 = 0 := Int.emod_eq_zero_of_dvd ht
    have hr : t % 7 = 0 ∨ t % 7 = 1 ∨ t % 7 = 2 ∨ t % 7 = 3 ∨ t % 7 = 4 ∨ t % 7 = 5 ∨ t % 7 = 6 := by omega
    have hmul : (t * t - 0 * t + 1) % 7 = ((t % 7) * (t % 7) + 1) % 7 := by
      simp [Int.add_emod, Int.mul_emod]
    rw [hmul] at hmod
    rcases hr with h | h | h | h | h | h | h <;> rw [h] at hmod <;> omega

private lemma part4 :
    ∀ p : Nat, IsPrimeNat p → ∀ a : Int,
      (∀ x : Int, frobPoly p a x % (p : Int) = (x * (x - a)) % (p : Int)) ∧
      (¬ ((p : Int) ∣ a) →
        (p : Int) ∣ frobPoly p a 0 ∧ (p : Int) ∣ frobPoly p a a ∧
        a % (p : Int) ≠ (0 : Int) % (p : Int) ∧
        ∀ x : Int, (p : Int) ∣ frobPoly p a x →
          (p : Int) ∣ x ∨ (p : Int) ∣ (x - a)) ∧
      ((p : Int) ∣ a →
        ∀ x : Int, (p : Int) ∣ frobPoly p a x ↔ (p : Int) ∣ x) := by
  intro p hp a
  have hp' : Nat.Prime p := (isPrimeNat_iff_natPrime p).mp hp
  have hmod : ∀ x : Int, frobPoly p a x % (p : Int) = (x * (x - a)) % (p : Int) := by
    intro x
    unfold frobPoly
    have : x * x - a * x + (p : Int) = x * (x - a) + (p : Int) := by ring
    rw [this, Int.add_emod_right]
  refine ⟨hmod, ?_, ?_⟩
  · intro hna
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold frobPoly; simp
    · unfold frobPoly; simp
    · intro h0
      exact hna (Int.dvd_of_emod_eq_zero (by simpa using h0))
    · intro x hx
      have h0 : (x * (x - a)) % (p : Int) = 0 := by
        rw [← hmod x]
        exact Int.emod_eq_zero_of_dvd hx
      exact prime_int_dvd_mul hp' (Int.dvd_of_emod_eq_zero h0)
  · intro ha x
    constructor
    · intro hx
      have h0 : (x * (x - a)) % (p : Int) = 0 := by
        rw [← hmod x]
        exact Int.emod_eq_zero_of_dvd hx
      rcases prime_int_dvd_mul hp' (Int.dvd_of_emod_eq_zero h0) with h1 | h2
      · exact h1
      · have : x = (x - a) + a := by ring
        rw [this]
        exact Int.dvd_add h2 ha
    · intro hx
      unfold frobPoly
      have : x * x - a * x + (p : Int) = x * (x - a) + (p : Int) := by ring
      rw [this]
      exact Int.dvd_add (dvd_mul_of_dvd_left hx (x - a)) (dvd_refl _)

private lemma part5 :
    ((¬ ((3 : Int) ∣ weierstrassD (-1) 0) ∧ ecFrobTrace 3 (-1) 0 = 0) ∧
     (¬ ((5 : Int) ∣ weierstrassD (-1) 0) ∧ ecFrobTrace 5 (-1) 0 = -2) ∧
     (¬ ((7 : Int) ∣ weierstrassD (-1) 0) ∧ ecFrobTrace 7 (-1) 0 = 0) ∧
     (¬ ((5 : Int) ∣ weierstrassD 0 1) ∧ ecFrobTrace 5 0 1 = 0) ∧
     (¬ ((7 : Int) ∣ weierstrassD 0 1) ∧ ecFrobTrace 7 0 1 = -4)) := by
  decide

end OMA.S_mo_291175

theorem OMA.solution : type_of% @OMA.S_mo_291175.main :=
  ⟨OMA.S_mo_291175.part1a,
   OMA.S_mo_291175.part1b,
   OMA.S_mo_291175.part2,
   OMA.S_mo_291175.part3a,
   OMA.S_mo_291175.part3b.1,
   OMA.S_mo_291175.part3b.2,
   OMA.S_mo_291175.part4,
   OMA.S_mo_291175.part5⟩
