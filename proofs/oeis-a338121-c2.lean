import OMAStatements.S_oeis_a338121_c2
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

open OMA.S_oeis_a338121_c2

private def marked : List Nat → Nat
  | [] => 0
  | x :: xs => (1 <<< x) ||| marked xs

private def excluded : Nat → Nat
  | 0 => 1 ||| (1 <<< 6)
  | k + 1 => excluded k ||| (excluded k <<< (8*2^k))

private def full : Nat := (1 <<< 32768) - 1

private theorem certificate :
    ((reachable 3 182 ||| excluded 12) &&& full) = (full ^^^ marked listed) := by
  decide +kernel

private theorem hitGather (f : Nat → Nat) (k n : Nat) :
    (gather f k).testBit n = true ↔ ∃ i, i < k ∧ (f i).testBit n = true := by
  induction k with
  | zero => simp [gather]
  | succ k ih =>
    rw [gather, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases e : i = k
      · exact .inr (e ▸ h)
      · exact .inl ⟨i, by omega, h⟩

private theorem hitTwo (Z n : Nat) :
    (twoSquares Z).testBit n = true ↔
      ∃ z w : Nat, z < Z ∧ w < Z ∧ z^2 + w^2 = n := by
  simp only [twoSquares, hitGather, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨z,hz,h, w,hw,hw',e⟩
    exact ⟨z,w,hz,hw,by omega⟩
  · rintro ⟨z,w,hz,hw,e⟩
    exact ⟨z,hz,by omega,w,hw,by omega,by omega⟩

private theorem splitPair (x y h : Nat) (e : x + y = 2*h) :
    ∃ t : Nat, t ≤ h ∧ x^2 + y^2 = 2*h^2 + 2*t^2 := by
  rcases Nat.le_total x y with a | a
  · refine ⟨h-x, by omega, ?_⟩
    have he : h = x + (h-x) := by omega
    have hy : y = x + 2*(h-x) := by omega
    rw [hy]
    conv => rhs; lhs; rw [he]
    ring
  · refine ⟨h-y, by omega, ?_⟩
    have he : h = y + (h-y) := by omega
    have hx : x = y + 2*(h-y) := by omega
    rw [hx]
    conv => rhs; lhs; rw [he]
    ring

private theorem test (K Z n : Nat) (hk : n < 8 * 16^K) (hz : n < Z^2) :
    SunRepresentation n ↔ (reachable K Z).testBit n = true := by
  simp only [reachable, hitGather, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, hitTwo]
  constructor
  · rintro ⟨k,x,y,z,w,hk',he,hn⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.pow_succ] at he
    let h := 2 * 4^j
    obtain ⟨t,ht,et⟩ := splitPair x y h (by unfold h; omega)
    have hj : j < K := by
      by_contra hc
      have hle := Nat.pow_le_pow_right (by decide : 0 < 16) (show K ≤ j by omega)
      have eq : 2*h^2 = 8*16^j := by
        unfold h
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm j 2, Nat.pow_mul, ← Nat.mul_assoc]
      omega
    have zs : z < Z := by
      by_contra hc
      have := Nat.pow_le_pow_left (show Z ≤ z by omega) 2
      omega
    have ws : w < Z := by
      by_contra hc
      have := Nat.pow_le_pow_left (show Z ≤ w by omega) 2
      omega
    refine ⟨j,hj,t,?_,?_,z,w,zs,ws,?_⟩ <;> unfold h at * <;> omega
  · rintro ⟨j,_,t,ht,lo,z,w,_,_,e⟩
    let h := 2 * 4^j
    change t < h + 1 at ht
    change n ≥ 2*h^2 + 2*t^2 at lo
    change z^2 + w^2 = n - (2*h^2 + 2*t^2) at e
    refine ⟨j+1,h+t,h-t,z,w,by omega,?_,?_⟩
    · rw [Nat.pow_succ]
      unfold h at *
      omega
    · have pair : (h+t)^2 + (h-t)^2 = 2*h^2 + 2*t^2 := by
        obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show t ≤ h by omega)
        rw [hv, Nat.add_sub_cancel_left]
        ring
      omega

private theorem markedHit (l : List Nat) (n : Nat) :
    (marked l).testBit n = true ↔ n ∈ l := by
  induction l with
  | nil => simp [marked]
  | cons i l ih =>
    simp only [marked, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero,
      ih, List.mem_cons]
    exact or_congr (by omega) Iff.rfl

private theorem excludedHit (k n : Nat) :
    (excluded k).testBit n = true ↔ n < 8*2^k ∧ (n % 8 = 0 ∨ n % 8 = 6) := by
  induction k generalizing n with
  | zero =>
    simp only [excluded, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero,
      Nat.pow_zero]
    omega
  | succ k ih =>
    simp only [excluded, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.pow_succ]
    omega

private theorem fullHit (k n : Nat) (h : n < k) :
    ((1 <<< k) - 1 : Nat).testBit n = true := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact h

theorem OMA.solution : type_of% @OMA.S_oeis_a338121_c2.main := by
  refine ⟨test, ?_⟩
  intro n hn
  have he := congrArg (fun v : Nat => v.testBit n) certificate
  have hf : full.testBit n = true := fullHit _ _ hn
  change ((_ ||| _) &&& full : Nat).testBit n = (full ^^^ marked listed).testBit n at he
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hf] at he
  have hx := excludedHit 12 n
  have hl : n < 8*2^12 := hn
  rw [and_iff_right hl] at hx
  rw [Exception, test 3 182 n hn (by omega), ← markedHit]
  cases a : (reachable 3 182).testBit n <;> cases b : (excluded 12).testBit n <;>
    cases c : (marked listed).testBit n <;> simp [a,b,c] at he hx ⊢ <;> omega
