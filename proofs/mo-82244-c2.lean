import OMAStatements.S_mo_82244_c2
import Mathlib

open OMA.S_mo_82244_c2

namespace Mersenne82244Helpers

private lemma two_ne_zero_mod {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hz : ((2 : ℤ) : ZMod p) = 0 := by push_cast; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have : p ∣ 2 := by exact_mod_cast hz
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)

private lemma ord2_pos {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : 0 < ord2 p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h := ZMod.pow_card_sub_one_eq_one (two_ne_zero_mod hp h2)
  have hfin : IsOfFinOrder (2 : ZMod p) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, ?_, h⟩
    have := hp.two_le
    omega
  exact orderOf_pos_iff.mpr hfin

private lemma dvd_mersenne_iff {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (n : ℕ) :
    ((p : ℤ) ∣ (2 : ℤ) ^ n - 1 ↔ ord2 p ∣ n) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]
  exact (orderOf_dvd_iff_pow_eq_one).symm

private lemma bigN_pos {S : Finset ℕ} (hS : OddPrimes S) : 0 < bigN S := by
  refine Finset.prod_pos ?_
  intro p hp
  exact (hS p hp).1.pos

private lemma bad_iff {S : Finset ℕ} (hS : OddPrimes S) (n : ℕ) :
    Bad S n ↔ ∃ p ∈ S, ord2 p ∣ n := by
  constructor
  · intro h
    rw [Bad] at h
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (n := Int.gcd ((2 : ℤ) ^ n - 1) (bigN S : ℤ))
      (by omega)
    have hqc : (q : ℤ) ∣ (Int.gcd ((2 : ℤ) ^ n - 1) (bigN S : ℤ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hqd
    have hqa : (q : ℤ) ∣ (2 : ℤ) ^ n - 1 := hqc.trans (Int.gcd_dvd_left _ _)
    have hqb : (q : ℤ) ∣ (bigN S : ℤ) := hqc.trans (Int.gcd_dvd_right _ _)
    have hqbn : q ∣ bigN S := by exact_mod_cast hqb
    obtain ⟨p, hpS, hqp⟩ := (hq.prime).exists_mem_finset_dvd hqbn
    have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hq (hS p hpS).1).mp hqp
    subst hqe
    exact ⟨q, hpS, (dvd_mersenne_iff (hS q hpS).1 (hS q hpS).2 n).mp hqa⟩
  · rintro ⟨p, hpS, hpd⟩
    have hpa : (p : ℤ) ∣ (2 : ℤ) ^ n - 1 :=
      (dvd_mersenne_iff (hS p hpS).1 (hS p hpS).2 n).mpr hpd
    have hpb : (p : ℤ) ∣ (bigN S : ℤ) := by
      have : p ∣ bigN S := Finset.dvd_prod_of_mem (fun x => x) hpS
      exact_mod_cast this
    have hpgn : p ∣ Int.gcd ((2 : ℤ) ^ n - 1) (bigN S : ℤ) := Int.dvd_gcd hpa hpb
    have hgne : Int.gcd ((2 : ℤ) ^ n - 1) (bigN S : ℤ) ≠ 0 := by
      intro h0
      have := Int.gcd_eq_zero_iff.mp h0
      have hb : (bigN S : ℤ) = 0 := this.2
      have := bigN_pos hS
      omega
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hgne) hpgn
    have := (hS p hpS).1.one_lt
    unfold Bad
    omega

private lemma ord2_dvd_modulus {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) : ord2 p ∣ modulus S :=
  Finset.dvd_lcm hp

private lemma bad_periodic {S : Finset ℕ} (hS : OddPrimes S) (n : ℕ) :
    Bad S (n + modulus S) ↔ Bad S n := by
  rw [bad_iff hS, bad_iff hS]
  constructor
  · rintro ⟨p, hpS, hpd⟩
    refine ⟨p, hpS, ?_⟩
    have hm : ord2 p ∣ modulus S := ord2_dvd_modulus hpS
    exact (Nat.dvd_add_left hm).mp hpd
  · rintro ⟨p, hpS, hpd⟩
    refine ⟨p, hpS, ?_⟩
    have hm : ord2 p ∣ modulus S := ord2_dvd_modulus hpS
    exact dvd_add hpd hm

/-- A predicate of period `m` has the same density on every window of length `m`. -/
private lemma count_shift (P : ℕ → Prop) [DecidablePred P] (m : ℕ)
    (hper : ∀ n, P (n + m) ↔ P n) : ∀ k x, P (x + k * m) ↔ P x := by
  intro k
  induction k with
  | zero => intro x; simp
  | succ k ih =>
      intro x
      have : x + (k + 1) * m = (x + k * m) + m := by ring
      rw [this, hper, ih]

private lemma count_period (P : ℕ → Prop) [DecidablePred P] (m : ℕ)
    (hper : ∀ n, P (n + m) ↔ P n) :
    ∀ k, ((Finset.range (k * m)).filter P).card = k * ((Finset.range m).filter P).card := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hsplit : Finset.range ((k + 1) * m)
          = Finset.range (k * m) ∪ Finset.Ico (k * m) (k * m + m) := by
        have h1 : (k + 1) * m = k * m + m := by ring
        rw [h1, Finset.range_eq_Ico, Finset.range_eq_Ico,
          Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _)]
      have hdisj : Disjoint ((Finset.range (k * m)).filter P)
          ((Finset.Ico (k * m) (k * m + m)).filter P) := by
        refine Finset.disjoint_left.mpr ?_
        intro a ha hb
        have h1 := (Finset.mem_filter.mp ha).1
        have h2 := (Finset.mem_filter.mp hb).1
        rw [Finset.mem_range] at h1
        rw [Finset.mem_Ico] at h2
        omega
      have hIco : ((Finset.Ico (k * m) (k * m + m)).filter P).card
          = ((Finset.range m).filter P).card := by
        refine Finset.card_nbij' (fun a => a - k * m) (fun b => b + k * m) ?_ ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ha ⊢
          refine ⟨by omega, ?_⟩
          have hx : a - k * m + k * m = a := by omega
          exact (count_shift P m hper k (a - k * m)).mp (by rw [hx]; exact ha.2)
        · intro b hb
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hb ⊢
          exact ⟨⟨by omega, by omega⟩, (count_shift P m hper k b).mpr hb.2⟩
        · intro a ha
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha
          show a - k * m + k * m = a
          omega
        · intro b _
          show b + k * m - k * m = b
          omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih, hIco]
      ring

private lemma modulus_pos {S : Finset ℕ} (hS : OddPrimes S) : 0 < modulus S := by
  rcases Nat.eq_zero_or_pos (modulus S) with h | h
  · exfalso
    obtain ⟨p, hpS, hp0⟩ := Finset.lcm_eq_zero_iff.mp h
    exact absurd hp0 (ord2_pos (hS p hpS).1 (hS p hpS).2).ne'
  · exact h

private lemma badCount_le {S : Finset ℕ} : badCount S ≤ modulus S := by
  unfold badCount
  calc ((Finset.range (modulus S)).filter (Bad S)).card ≤ (Finset.range (modulus S)).card :=
        Finset.card_filter_le _ _
    _ = modulus S := Finset.card_range _

private lemma goodFrac_mem {S : Finset ℕ} (hS : OddPrimes S) :
    0 ≤ goodFrac S ∧ goodFrac S ≤ 1 := by
  have hm : (0 : ℝ) < (modulus S : ℝ) := by exact_mod_cast modulus_pos hS
  have hle : (badCount S : ℝ) ≤ (modulus S : ℝ) := by exact_mod_cast badCount_le (S := S)
  have h0 : (0 : ℝ) ≤ (badCount S : ℝ) := Nat.cast_nonneg _
  constructor
  · unfold goodFrac
    rw [sub_nonneg, div_le_one hm]
    exact hle
  · unfold goodFrac
    have : 0 ≤ (badCount S : ℝ) / (modulus S : ℝ) := by positivity
    linarith

private lemma goodFrac_anti {S T : Finset ℕ} (hT : OddPrimes T) (hST : S ⊆ T) :
    goodFrac T ≤ goodFrac S := by
  have hS : OddPrimes S := fun p hp => hT p (hST hp)
  have hmS : 0 < modulus S := modulus_pos hS
  have hmT : 0 < modulus T := modulus_pos hT
  have hdvd : modulus S ∣ modulus T :=
    Finset.lcm_dvd (fun p hp => ord2_dvd_modulus (hST hp))
  obtain ⟨k, hk⟩ := hdvd
  -- the bad set of S is contained in that of T
  have hsub : ∀ n, Bad S n → Bad T n := by
    intro n hn
    rw [bad_iff hS] at hn
    rw [bad_iff hT]
    obtain ⟨p, hpS, hpd⟩ := hn
    exact ⟨p, hST hpS, hpd⟩
  have hcount : k * badCount S ≤ badCount T := by
    have h1 : ((Finset.range (k * modulus S)).filter (Bad S)).card = k * badCount S :=
      count_period (Bad S) (modulus S) (bad_periodic hS) k
    have h4 : modulus T = k * modulus S := by rw [hk]; ring
    have h2 : ((Finset.range (k * modulus S)).filter (Bad S)).card
        ≤ ((Finset.range (k * modulus S)).filter (Bad T)).card := by
      apply Finset.card_le_card
      intro a ha
      have h3 := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨h3.1, hsub a h3.2⟩
    calc k * badCount S = ((Finset.range (k * modulus S)).filter (Bad S)).card := h1.symm
      _ ≤ ((Finset.range (k * modulus S)).filter (Bad T)).card := h2
      _ = badCount T := by unfold badCount; rw [h4]
  have hmSr : (0 : ℝ) < (modulus S : ℝ) := by exact_mod_cast hmS
  have hmTr : (0 : ℝ) < (modulus T : ℝ) := by exact_mod_cast hmT
  have hkr : (modulus T : ℝ) = (modulus S : ℝ) * (k : ℝ) := by exact_mod_cast hk
  have hcr : (k : ℝ) * (badCount S : ℝ) ≤ (badCount T : ℝ) := by exact_mod_cast hcount
  unfold goodFrac
  rw [sub_le_sub_iff_left, div_le_div_iff₀ hmSr hmTr, hkr]
  nlinarith [hmSr, hcr, Nat.cast_nonneg (α := ℝ) (badCount S)]

private lemma ord2_three : ord2 3 = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : (2 : ZMod 3) ^ 2 = 1 := by decide
  have h2 : (2 : ZMod 3) ≠ 1 := by decide
  exact orderOf_eq_prime h1 h2

private lemma ord2_five : ord2 5 = 4 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : ¬ (2 : ZMod 5) ^ 2 ^ 1 = 1 := by decide
  have h2 : (2 : ZMod 5) ^ 2 ^ (1 + 1) = 1 := by decide
  have h3 := orderOf_eq_prime_pow h1 h2
  unfold ord2
  simpa using h3

private lemma oddPrimes35 : OddPrimes ({3, 5} : Finset ℕ) := by
  intro p hp
  fin_cases hp
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩

private lemma modulus35 : modulus ({3, 5} : Finset ℕ) = 4 := by
  unfold modulus
  rw [show ({3, 5} : Finset ℕ) = insert 3 {5} from rfl, Finset.lcm_insert,
    Finset.lcm_singleton, ord2_three, ord2_five]
  decide

private lemma bad35 (n : ℕ) : Bad ({3, 5} : Finset ℕ) n ↔ 2 ∣ n := by
  rw [bad_iff oddPrimes35]
  constructor
  · rintro ⟨p, hp, hpd⟩
    fin_cases hp
    · rwa [ord2_three] at hpd
    · rw [ord2_five] at hpd; omega
  · intro h
    exact ⟨3, by norm_num, by rw [ord2_three]; exact h⟩

private lemma badCount35 : badCount ({3, 5} : Finset ℕ) = 2 := by
  unfold badCount
  rw [modulus35]
  rw [Finset.filter_congr (fun n _ => by simpa using bad35 n)]
  decide

private lemma goodFrac35 : goodFrac ({3, 5} : Finset ℕ) = 1 / 2 := by
  unfold goodFrac
  rw [badCount35, modulus35]
  norm_num

end Mersenne82244Helpers

open Mersenne82244Helpers

theorem OMA.solution : type_of% @OMA.S_mo_82244_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p n hp h2
    exact dvd_mersenne_iff hp h2 n
  · intro S hS n
    exact bad_iff hS n
  · intro S hS n
    exact bad_periodic hS n
  · intro S hS k
    exact count_period (Bad S) (modulus S) (bad_periodic hS) k
  · intro S hS
    exact goodFrac_mem hS
  · intro S T hT hST
    exact goodFrac_anti hT hST
  · intro F hodd hchain
    refine ⟨⨅ k, goodFrac (F k), ?_⟩
    have hanti : Antitone fun k => goodFrac (F k) :=
      antitone_nat_of_succ_le fun k => goodFrac_anti (hodd (k + 1)) (hchain k)
    have hbdd : BddBelow (Set.range fun k => goodFrac (F k)) := by
      refine ⟨0, ?_⟩
      rintro x ⟨k, rfl⟩
      exact (goodFrac_mem (hodd k)).1
    exact tendsto_atTop_ciInf hanti hbdd
  · refine ⟨ord2_three, ord2_five, modulus35, badCount35, goodFrac35, ?_⟩
    rw [show ({3, 5} : Finset ℕ) = insert 3 {5} from rfl, Finset.prod_insert (by decide),
      Finset.prod_singleton, ord2_three, ord2_five]
    norm_num
