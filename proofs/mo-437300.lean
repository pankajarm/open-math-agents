import OMAStatements.S_mo_437300
import Mathlib.Tactic

namespace OMA.S_mo_437300

/-! ## Sums over `Fin m` -/

theorem W30_fis : ∀ {m : Nat} (f : Fin m → Int), finIntSum f = ∑ i, f i
  | 0, f => by simp [finIntSum]
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc, ← W30_fis (fun i : Fin m => f (Fin.castSucc i))]
    rfl

theorem W30_fis_zero {m : Nat} : finIntSum (fun _ : Fin m => (0 : Int)) = 0 := by
  rw [W30_fis]; simp

theorem W30_divsingle (n : Nat) (m : Fin (n + 1) → Int) (j : Fin (n + 1)) :
    divAn n m (singletonSubset n j) = m j := by
  unfold divAn singletonSubset
  rw [W30_fis]
  simp

/-! ## Part 1 -/

theorem W30_1a (n : Nat) (m : Fin (n + 1) → Int) (hm : IsRootLattice n m)
    (S : Fin (n + 1) → Bool) : picProjAn n (divAn n m) S = 0 := by
  unfold picProjAn
  simp only [W30_divsingle]
  unfold IsRootLattice at hm
  have e1 : divAn n m S = finIntSum (fun i : Fin n =>
      if S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then m ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) +
      (if S ⟨n, Nat.lt_succ_self n⟩ then m ⟨n, Nat.lt_succ_self n⟩ else 0) := rfl
  have e2 : finIntSum m = finIntSum (fun i : Fin n => m ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      m ⟨n, Nat.lt_succ_self n⟩ := rfl
  rw [e1]
  rw [e2] at hm
  cases S ⟨n, Nat.lt_succ_self n⟩ <;> (try simp) <;> linarith

def W30m (n : Nat) (a : (Fin (n + 1) → Bool) → Int) : Fin (n + 1) → Int :=
  fun j => if j.val < n then a (singletonSubset n j) else
    -(finIntSum (fun i : Fin n => a (singletonSubset n ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))

theorem W30_1b (n : Nat) (a : (Fin (n + 1) → Bool) → Int)
    (ha : ∀ S : Fin (n + 1) → Bool, IsPicBasisRay n S → picProjAn n a S = 0) :
    ∃ m : Fin (n + 1) → Int, IsRootLattice n m ∧
      ∀ S : Fin (n + 1) → Bool, IsRay n S → a S = divAn n m S := by
  have hmi : ∀ i : Fin n, W30m n a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
      a (singletonSubset n ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
    intro i; simp [W30m, i.isLt]
  have hml : W30m n a ⟨n, Nat.lt_succ_self n⟩ =
      -(finIntSum (fun i : Fin n => a (singletonSubset n ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))) := by
    simp [W30m]
  have hdiv : ∀ S, divAn n (W30m n a) S = finIntSum (fun i : Fin n =>
      if S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then
        a (singletonSubset n ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) else 0) -
      (if S ⟨n, Nat.lt_succ_self n⟩ then
        finIntSum (fun i : Fin n => a (singletonSubset n ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
       else 0) := by
    intro S
    show finIntSum (fun i : Fin n => if S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then
        W30m n a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) +
      (if S ⟨n, Nat.lt_succ_self n⟩ then W30m n a ⟨n, Nat.lt_succ_self n⟩ else 0) = _
    simp only [hmi, hml]
    cases S ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> ring
  refine ⟨W30m n a, ?_, fun S hS => ?_⟩
  · show finIntSum (fun i : Fin n => W30m n a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      W30m n a ⟨n, Nat.lt_succ_self n⟩ = 0
    simp only [hmi, hml]
    ring
  · by_cases hd : IsDroppedSingleton n S
    · obtain ⟨i, rfl⟩ := hd
      rw [W30_divsingle, hmi]
    · have h0 := ha S ⟨hS, hd⟩
      unfold picProjAn at h0
      rw [hdiv]
      linarith

theorem W30_sect_single (n : Nat) (b : (Fin (n + 1) → Bool) → Int) (i : Fin n) :
    picSectAn n b (singletonSubset n ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
  unfold picSectAn
  rw [if_pos]
  exact ⟨i, fun j => by simp [singletonSubset, Fin.ext_iff]⟩

theorem W30_1c (n : Nat) (b : (Fin (n + 1) → Bool) → Int) (S : Fin (n + 1) → Bool)
    (hS : IsPicBasisRay n S) : picProjAn n (picSectAn n b) S = b S := by
  unfold picProjAn
  simp only [W30_sect_single, ite_self, W30_fis_zero, sub_zero, add_zero]
  unfold picSectAn
  rw [if_neg]
  rintro ⟨i, hi⟩
  apply hS.2
  exact ⟨i, funext fun j => by rw [hi j]; simp [singletonSubset, Fin.ext_iff]⟩

theorem W30_bit (m : Nat) (mask : Nat) (i : Fin m) :
    bitSubset m mask i = Nat.testBit mask i.val := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rfl

theorem W30_1e (n : Nat) (mask : Nat) (hmask : mask < 2 ^ (n + 1)) :
    IsPicBasisRay n (bitSubset (n + 1) mask) ↔
      mask ≠ 0 ∧ mask ≠ 2 ^ (n + 1) - 1 ∧ ∀ i : Fin n, mask ≠ 2 ^ i.val := by
  have hb : ∀ k, n + 1 ≤ k → mask.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by norm_num) hk))
  have h1 : (∃ i : Fin (n + 1), bitSubset (n + 1) mask i = true) ↔ mask ≠ 0 := by
    constructor
    · rintro ⟨i, hi⟩ h0
      rw [W30_bit, h0, Nat.zero_testBit] at hi
      exact Bool.false_ne_true hi
    · intro h
      obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
      have hi' : i < n + 1 := by
        by_contra hc
        rw [hb i (by omega)] at hi
        exact Bool.false_ne_true hi
      exact ⟨⟨i, hi'⟩, by rw [W30_bit]; exact hi⟩
  have h2 : (∃ j : Fin (n + 1), bitSubset (n + 1) mask j = false) ↔ mask ≠ 2 ^ (n + 1) - 1 := by
    constructor
    · rintro ⟨j, hj⟩ h0
      rw [W30_bit, h0, Nat.testBit_two_pow_sub_one] at hj
      simp [j.isLt] at hj
    · intro h
      by_contra hc
      push_neg at hc
      apply h
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hk : k < n + 1
      · have := hc ⟨k, hk⟩
        rw [W30_bit] at this
        simpa [hk] using this
      · rw [hb k (by omega)]; simp [hk]
  have h3 : IsDroppedSingleton n (bitSubset (n + 1) mask) ↔ ∃ i : Fin n, mask = 2 ^ i.val := by
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, Nat.eq_of_testBit_eq fun k => ?_⟩
      rw [Nat.testBit_two_pow]
      by_cases hk : k < n + 1
      · have := congrFun hi ⟨k, hk⟩
        simp only [W30_bit, singletonSubset, Fin.mk.injEq] at this
        rw [this]
        simp [eq_comm]
      · rw [hb k (by omega)]
        have := i.isLt
        have : (i : Nat) ≠ k := by omega
        simp [this]
    · rintro ⟨i, hi⟩
      refine ⟨i, funext fun j => ?_⟩
      rw [W30_bit, hi, Nat.testBit_two_pow]
      simp [singletonSubset, Fin.ext_iff, eq_comm]
  unfold IsPicBasisRay IsRay
  rw [h1, h2, h3]
  simp only [not_exists, ne_eq, and_assoc]

theorem W30_1d (n : Nat) (hn : 1 ≤ n) : picRankCount n = 2 ^ (n + 1) - n - 2 := by
  have hpow : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hN : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  unfold picRankCount
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  have e : ((List.range (2 ^ (n + 1))).filter (fun mask => decide (mask ≠ 0 ∧
      mask ≠ 2 ^ (n + 1) - 1 ∧ ∀ i : Fin n, mask ≠ 2 ^ i.val))).toFinset =
      (Finset.range (2 ^ (n + 1))).filter (fun mask => mask ≠ 0 ∧ mask ≠ 2 ^ (n + 1) - 1 ∧
        ∀ i : Fin n, mask ≠ 2 ^ i.val) := by
    ext x; simp
  rw [e]
  have h2 : ((Finset.range (2 ^ (n + 1))).filter (fun mask => mask ≠ 0 ∧
      mask ≠ 2 ^ (n + 1) - 1 ∧ ∀ i : Fin n, mask ≠ 2 ^ i.val)).card +
      ((Finset.range (2 ^ (n + 1))).filter (fun mask => ¬ (mask ≠ 0 ∧
      mask ≠ 2 ^ (n + 1) - 1 ∧ ∀ i : Fin n, mask ≠ 2 ^ i.val))).card =
      (Finset.range (2 ^ (n + 1))).card :=
    Finset.card_filter_add_card_filter_not _
  have hE : (Finset.range (2 ^ (n + 1))).filter (fun mask => ¬ (mask ≠ 0 ∧
      mask ≠ 2 ^ (n + 1) - 1 ∧ ∀ i : Fin n, mask ≠ 2 ^ i.val)) =
      insert 0 (insert (2 ^ (n + 1) - 1) ((Finset.range n).image (fun i => 2 ^ i))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨_, hnot⟩
      by_cases h0 : x = 0
      · exact Or.inl h0
      by_cases h1 : x = 2 ^ (n + 1) - 1
      · exact Or.inr (Or.inl h1)
      have : ¬ ∀ i : Fin n, x ≠ 2 ^ i.val := fun h => hnot ⟨h0, h1, h⟩
      push_neg at this
      obtain ⟨i, hi⟩ := this
      exact Or.inr (Or.inr ⟨i.val, i.isLt, hi.symm⟩)
    · rintro (h | h | ⟨i, hi, h⟩)
      · subst h
        exact ⟨by positivity, fun h => h.1 rfl⟩
      · subst h
        exact ⟨by omega, fun h => h.2.1 rfl⟩
      · subst h
        refine ⟨?_, fun h => h.2.2 ⟨i, hi⟩ rfl⟩
        calc 2 ^ i < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hi
          _ < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hcard : (insert 0 (insert (2 ^ (n + 1) - 1)
      ((Finset.range n).image (fun i => 2 ^ i)))).card = n + 2 := by
    have hinj : Function.Injective (fun i : Nat => 2 ^ i) := Nat.pow_right_injective (le_refl 2)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_image_of_injective _ hinj, Finset.card_range]
    · simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro i hi h
      have : 2 ^ i < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hi
      omega
    · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists,
        not_and]
      refine ⟨by omega, fun i _ h => ?_⟩
      exact absurd h (by positivity)
  rw [hE, hcard, Finset.card_range] at h2
  omega

/-! ## Parts 2 and 3: expansions -/

theorem W30_inter (a b : Fin 6 → Int) : interA2 a b =
    0 + a 0 * (b 5 + b 1 - b 0) + a 1 * (b 0 + b 2 - b 1) + a 2 * (b 1 + b 3 - b 2) +
      a 3 * (b 2 + b 4 - b 3) + a 4 * (b 3 + b 5 - b 4) + a 5 * (b 4 + b 0 - b 5) := rfl

theorem W30_chi (a : Fin 6 → Int) : chiA2 a =
    1 + (0 + a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4 + a 4 * a 5 + a 5 * a 0) -
      (0 + a 0 * (a 0 - 1) / 2 + a 1 * (a 1 - 1) / 2 + a 2 * (a 2 - 1) / 2 +
        a 3 * (a 3 - 1) / 2 + a 4 * (a 4 - 1) / 2 + a 5 * (a 5 - 1) / 2) := rfl

theorem W30_dv (m : Int × Int) : divA2 m 0 = m.1 * 1 + m.2 * 0 ∧
    divA2 m 1 = m.1 * 1 + m.2 * 1 ∧ divA2 m 2 = m.1 * 0 + m.2 * 1 ∧
    divA2 m 3 = m.1 * (-1) + m.2 * 0 ∧ divA2 m 4 = m.1 * (-1) + m.2 * (-1) ∧
    divA2 m 5 = m.1 * 0 + m.2 * (-1) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem W30_half (x : Int) : 2 * (x * (x - 1) / 2) = x * (x - 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_pred_self x).two_dvd

theorem W30_2b (m : Int × Int) (b : Fin 6 → Int) :
    interA2 (divA2 m) b = 0 ∧ interA2 b (divA2 m) = 0 := by
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := W30_dv m
  rw [W30_inter, W30_inter, d0, d1, d2, d3, d4, d5]
  constructor <;> ring

theorem W30_3a (a : Fin 6 → Int) : 2 * chiA2 a = 2 + interA2 a (divAdd a antiCanonA2) := by
  rw [W30_chi, W30_inter]
  simp only [divAdd, antiCanonA2]
  have e0 := W30_half (a 0)
  have e1 := W30_half (a 1)
  have e2 := W30_half (a 2)
  have e3 := W30_half (a 3)
  have e4 := W30_half (a 4)
  have e5 := W30_half (a 5)
  linear_combination -e0 - e1 - e2 - e3 - e4 - e5

theorem W30_3b1 (a : Fin 6 → Int) (m : Int × Int) :
    chiA2 (divAdd a (divA2 m)) = chiA2 a := by
  have h1 := W30_3a (divAdd a (divA2 m))
  have h2 := W30_3a a
  have h3 : interA2 (divAdd a (divA2 m)) (divAdd (divAdd a (divA2 m)) antiCanonA2) =
      interA2 a (divAdd a antiCanonA2) := by
    obtain ⟨d0, d1, d2, d3, d4, d5⟩ := W30_dv m
    rw [W30_inter, W30_inter]
    simp only [divAdd, antiCanonA2, d0, d1, d2, d3, d4, d5]
    ring
  linarith

theorem W30_3b2 (a : Fin 6 → Int) : chiA2 (divSub canonA2 a) = chiA2 a := by
  have h1 := W30_3a (divSub canonA2 a)
  have h2 := W30_3a a
  have h3 : interA2 (divSub canonA2 a) (divAdd (divSub canonA2 a) antiCanonA2) =
      interA2 a (divAdd a antiCanonA2) := by
    rw [W30_inter, W30_inter]
    simp only [divAdd, divSub, antiCanonA2, canonA2]
    ring
  linarith

/-! ## Sums over `0, ..., n - 1` -/

theorem W30_nis_const (c : Int) : ∀ n : Nat, natIntSum n (fun _ => c) = (n : Int) * c
  | 0 => by simp [natIntSum]
  | n + 1 => by
    rw [show natIntSum (n + 1) (fun _ => c) = natIntSum n (fun _ => c) + c from rfl,
      W30_nis_const c n]
    push_cast; ring

theorem W30_nis_lin (c d : Int) : ∀ n : Nat,
    2 * natIntSum n (fun t => c + d * (t : Int)) =
      2 * (n : Int) * c + d * (n : Int) * ((n : Int) - 1)
  | 0 => by simp [natIntSum]
  | n + 1 => by
    rw [show natIntSum (n + 1) (fun t => c + d * (t : Int)) =
      natIntSum n (fun t => c + d * (t : Int)) + (c + d * (n : Int)) from rfl,
      mul_add, W30_nis_lin c d n]
    push_cast; ring

theorem W30_nis_add (F G : Nat → Int) : ∀ n : Nat,
    natIntSum n (fun t => F t + G t) = natIntSum n F + natIntSum n G
  | 0 => by simp [natIntSum]
  | n + 1 => by
    show natIntSum n (fun t => F t + G t) + (F n + G n) =
      natIntSum n F + F n + (natIntSum n G + G n)
    rw [W30_nis_add F G n]; ring

theorem W30_nis_congr (F G : Nat → Int) : ∀ n : Nat,
    (∀ t < n, F t = G t) → natIntSum n F = natIntSum n G
  | 0, _ => rfl
  | n + 1, h => by
    show natIntSum n F + F n = natIntSum n G + G n
    rw [W30_nis_congr F G n (fun t ht => h t (Nat.lt_succ_of_lt ht)), h n (Nat.lt_succ_self n)]

theorem W30_nis_append (F : Nat → Int) (m : Nat) : ∀ n : Nat,
    natIntSum (m + n) F = natIntSum m F + natIntSum n (fun t => F (m + t))
  | 0 => by simp [natIntSum]
  | n + 1 => by
    show natIntSum (m + n) F + F (m + n) =
      natIntSum m F + (natIntSum n (fun t => F (m + t)) + F (m + n))
    rw [W30_nis_append F m n]; ring

theorem W30_minDec (p q : Int) (W K : Nat) (hK : (K : Int) = q - p) (hKW : K + 1 ≤ W) :
    2 * natIntSum W (fun t => min p (q - (t : Int))) =
      2 * p * ((K : Int) + 1) + 2 * ((W : Int) - K - 1) * (p - 1) -
        ((W : Int) - K - 1) * ((W : Int) - K - 2) := by
  obtain ⟨L, rfl⟩ : ∃ L, W = (K + 1) + L := ⟨W - (K + 1), by omega⟩
  rw [W30_nis_append]
  have h1 : natIntSum (K + 1) (fun t : Nat => min p (q - (t : Int))) =
      natIntSum (K + 1) (fun _ => p) :=
    W30_nis_congr _ _ _ (fun t ht => by
      show min p (q - (t : Int)) = p
      have : (t : Int) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp ht
      omega)
  have h2 : natIntSum L (fun t : Nat => min p (q - ((K + 1 + t : Nat) : Int))) =
      natIntSum L (fun t => (p - 1) + (-1) * (t : Int)) :=
    W30_nis_congr _ _ _ (fun t _ => by
      show min p (q - ((K + 1 + t : Nat) : Int)) = (p - 1) + (-1) * (t : Int)
      push_cast; omega)
  rw [h1, h2, mul_add, W30_nis_const, W30_nis_lin]
  push_cast
  ring

theorem W30_minInc (p q : Int) (W K : Nat) (hK : (K : Int) = p - q) (hKW : K + 1 ≤ W) :
    2 * natIntSum W (fun t => min p (q + (t : Int))) =
      2 * ((K : Int) + 1) * q + (K : Int) * ((K : Int) + 1) + 2 * ((W : Int) - K - 1) * p := by
  obtain ⟨L, rfl⟩ : ∃ L, W = (K + 1) + L := ⟨W - (K + 1), by omega⟩
  rw [W30_nis_append]
  have h1 : natIntSum (K + 1) (fun t : Nat => min p (q + (t : Int))) =
      natIntSum (K + 1) (fun t => q + 1 * (t : Int)) :=
    W30_nis_congr _ _ _ (fun t ht => by
      show min p (q + (t : Int)) = q + 1 * (t : Int)
      have : (t : Int) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp ht
      omega)
  have h2 : natIntSum L (fun t : Nat => min p (q + ((K + 1 + t : Nat) : Int))) =
      natIntSum L (fun _ => p) :=
    W30_nis_congr _ _ _ (fun t _ => by
      show min p (q + ((K + 1 + t : Nat) : Int)) = p
      push_cast; omega)
  rw [h1, h2, mul_add, W30_nis_lin, W30_nis_const]
  push_cast
  ring

theorem W30_3c_aux (a0 a1 a2 a3 a4 a5 : Int) (n0 : a0 ≤ a5 + a1) (n1 : a1 ≤ a0 + a2)
    (n2 : a2 ≤ a1 + a3) (n3 : a3 ≤ a2 + a4) (n4 : a4 ≤ a3 + a5) (n5 : a5 ≤ a4 + a0) :
    natIntSum ((a3 - -a0 + 1).toNat) (fun t =>
      if max (-a2) (-a1 - (-a0 + (t : Int))) ≤ min a5 (a4 - (-a0 + (t : Int))) then
        min a5 (a4 - (-a0 + (t : Int))) - max (-a2) (-a1 - (-a0 + (t : Int))) + 1 else 0) =
    1 + (0 + a0 * a1 + a1 * a2 + a2 * a3 + a3 * a4 + a4 * a5 + a5 * a0) -
      (0 + a0 * (a0 - 1) / 2 + a1 * (a1 - 1) / 2 + a2 * (a2 - 1) / 2 +
        a3 * (a3 - 1) / 2 + a4 * (a4 - 1) / 2 + a5 * (a5 - 1) / 2) := by
  set W := (a3 - -a0 + 1).toNat with hWdef
  have hW : (W : Int) = a0 + a3 + 1 := by
    rw [hWdef, Int.toNat_of_nonneg (by omega)]; ring
  refine (W30_nis_congr _ (fun t : Nat => (min a5 (a4 + a0 - (t : Int)) +
    min a2 (a1 - a0 + (t : Int))) + 1) W ?_).trans ?_
  · intro t ht
    have ht' : (t : Int) < W := by exact_mod_cast ht
    rw [hW] at ht'
    split_ifs with h <;> omega
  · rw [W30_nis_add, W30_nis_add, W30_nis_const]
    have hK1 : ((a4 + a0 - a5).toNat : Int) = a4 + a0 - a5 := Int.toNat_of_nonneg (by omega)
    have hK2 : ((a2 - (a1 - a0)).toNat : Int) = a2 - (a1 - a0) := Int.toNat_of_nonneg (by omega)
    have s1 := W30_minDec a5 (a4 + a0) W (a4 + a0 - a5).toNat hK1 (by omega)
    have s2 := W30_minInc a2 (a1 - a0) W (a2 - (a1 - a0)).toNat hK2 (by omega)
    rw [hK1, hW] at s1
    rw [hK2, hW] at s2
    rw [hW]
    have e0 := W30_half a0
    have e1 := W30_half a1
    have e2 := W30_half a2
    have e3 := W30_half a3
    have e4 := W30_half a4
    have e5 := W30_half a5
    apply mul_left_cancel₀ (show (2 : Int) ≠ 0 by norm_num)
    linear_combination s1 + s2 + e0 + e1 + e2 + e3 + e4 + e5

theorem W30_3c (a : Fin 6 → Int) (ha : IsNefA2 a) : polytopeLatticeCount a = chiA2 a := by
  have n0 : a 0 ≤ a 5 + a 1 := ha 0
  have n1 : a 1 ≤ a 0 + a 2 := ha 1
  have n2 : a 2 ≤ a 1 + a 3 := ha 2
  have n3 : a 3 ≤ a 2 + a 4 := ha 3
  have n4 : a 4 ≤ a 3 + a 5 := ha 4
  have n5 : a 5 ≤ a 4 + a 0 := ha 5
  rw [W30_chi]
  exact W30_3c_aux (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) n0 n1 n2 n3 n4 n5

end OMA.S_mo_437300

theorem OMA.solution : type_of% @OMA.S_mo_437300.main := by
  refine ⟨fun n hn => ⟨OMA.S_mo_437300.W30_1a n, OMA.S_mo_437300.W30_1b n,
    OMA.S_mo_437300.W30_1c n, OMA.S_mo_437300.W30_1d n hn, OMA.S_mo_437300.W30_1e n⟩, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, OMA.S_mo_437300.W30_2b, by decide, by decide,
      by decide, ⟨(-2, 1), by decide⟩, by decide⟩
  · exact ⟨OMA.S_mo_437300.W30_3a, OMA.S_mo_437300.W30_3b1, OMA.S_mo_437300.W30_3b2,
      OMA.S_mo_437300.W30_3c, by decide, by decide⟩
