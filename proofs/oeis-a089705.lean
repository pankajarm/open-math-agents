import OMAStatements.S_oeis_a089705
import Mathlib

namespace OMA.W221

def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, n => 1 % n
  | f + 1, a, e, n =>
    if e = 0 then 1 % n else
    if e % 2 = 0 then pmf f (a * a % n) (e / 2) n
    else pmf f (a * a % n) (e / 2) n * a % n

theorem pmf_eq (f : ℕ) : ∀ a e n : ℕ, e < 2 ^ f → pmf f a e n = a ^ e % n := by
  induction f with
  | zero => intro a e n he; simp at he; subst he; simp [pmf]
  | succ f ih =>
    intro a e n he
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    simp only [pmf]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih _ _ _ he2, ← sq, ← Nat.pow_mod, ← pow_mul]
      congr 2; omega
    · rw [ih _ _ _ he2, ← sq, ← Nat.pow_mod, ← pow_mul, Nat.mod_mul_mod, ← pow_succ]
      congr 2; omega

theorem zpow_eq (p a e : ℕ) (he : e < 2 ^ 64) :
    ((a : ZMod p)) ^ e = ((pmf 64 a e p : ℕ) : ZMod p) := by
  rw [pmf_eq _ _ _ _ he, ZMod.natCast_mod, Nat.cast_pow]

theorem lucas_aux (p a : ℕ) (L : List ℕ) (hp : 2 ≤ p) (hb : p - 1 < 2 ^ 64)
    (hprod : p - 1 = L.prod) (hL : ∀ q ∈ L, q.Prime)
    (h1 : pmf 64 a (p - 1) p = 1)
    (hall : ∀ q ∈ L, pmf 64 a ((p - 1) / q) p ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [zpow_eq _ _ _ hb, h1, Nat.cast_one]
  · intro q hq hdvd
    have hqL : q ∈ L := by
      rw [hprod] at hdvd
      obtain ⟨b, hbL, hqb⟩ := (Nat.Prime.prime hq).dvd_prod_iff.1 hdvd
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hL b hbL)).1 hqb]
    have hlt : (p - 1) / q < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hb
    rw [zpow_eq _ _ _ hlt]
    intro heq
    have h2 : ((pmf 64 a ((p - 1) / q) p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [heq, Nat.cast_one]
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    have hlt2 : pmf 64 a ((p - 1) / q) p < p := by
      rw [pmf_eq _ _ _ _ hlt]; exact Nat.mod_lt _ (by omega)
    rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt (by omega)] at h2
    exact hall q hqL h2

theorem primeF : Nat.Prime 4986181921411 := by
  apply lucas_aux 4986181921411 10 [2, 3, 3, 5, 31, 59, 191, 158591] (by norm_num) (by norm_num)
    (by norm_num)
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel

theorem primeM : Nat.Prime 2020002020002024321 := by
  apply lucas_aux 2020002020002024321 19 [2, 2, 2, 2, 2, 2, 2, 3, 5, 211, 4986181921411]
    (by norm_num) (by norm_num) (by norm_num)
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact primeF | norm_num
  · decide +kernel
  · decide +kernel

theorem divstep (x M k : ℕ) (hk : 1 ≤ k) (h : M / 10 ^ k ≤ x / 10 ^ k)
    (hd : M / 10 ^ (k - 1) % 10 ≤ x / 10 ^ (k - 1) % 10) :
    M / 10 ^ (k - 1) ≤ x / 10 ^ (k - 1) := by
  have e : ∀ y : ℕ, y / 10 ^ (k - 1) = 10 * (y / 10 ^ k) + y / 10 ^ (k - 1) % 10 := by
    intro y
    have : y / 10 ^ k = y / 10 ^ (k - 1) / 10 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]; congr 2; omega
    rw [this]; omega
  rw [e x, e M]; omega

end OMA.W221

open OMA.S_oeis_a089705 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a089705.main) := by
  intro H
  have hM : IsLeast {x : ℕ | OMA.S_oeis_a089705.admissible 19 x} 2020002020002024321 := by
    constructor
    · refine ⟨by norm_num, by norm_num, OMA.W221.primeM, by decide, ?_⟩
      intro k h1 h2
      interval_cases k <;> decide
    · intro x hx
      obtain ⟨hx1, hx2, hxp, hxd1, hxd⟩ := hx
      by_contra hlt
      rw [not_le] at hlt
      have hdig : ∀ k, 5 ≤ k → k ≤ 19 →
          2020002020002024321 / 10 ^ (k - 1) % 10 ≤ x / 10 ^ (k - 1) % 10 := by
        intro k h1 h2
        have := hxd k (by omega) h2
        unfold OMA.S_oeis_a089705.digit at this
        interval_cases k <;> norm_num at this ⊢ <;> omega
      have chain : ∀ j, j ≤ 15 →
          2020002020002024321 / 10 ^ (19 - j) ≤ x / 10 ^ (19 - j) := by
        intro j hj
        induction j with
        | zero =>
          have : x / 10 ^ 19 = 0 := Nat.div_eq_of_lt hx2
          rw [this]; norm_num
        | succ j ih =>
          have h := OMA.W221.divstep x 2020002020002024321 (19 - j) (by omega) (ih (by omega))
            (hdig (19 - j) (by omega) (by omega))
          have e : 19 - j - 1 = 19 - (j + 1) := by omega
          rwa [e] at h
      have c4 := chain 15 (by norm_num)
      norm_num at c4
      have c4' : x / 10000 ≤ 202000202000202 := by
        have := Nat.div_le_div_right (c := 10000) hlt.le
        norm_num at this; exact this
      have h2 := hxd 2 (by norm_num) (by norm_num)
      have h3 := hxd 3 (by norm_num) (by norm_num)
      have h4 := hxd 4 (by norm_num) (by norm_num)
      unfold OMA.S_oeis_a089705.digit at h2 h3 h4 hxd1
      norm_num at h2 h3 h4 hxd1
      have key : x = 2020002020002020221 ∨ x = 2020002020002020231 ∨
          x = 2020002020002020251 ∨ x = 2020002020002020271 ∨
          x = 2020002020002020321 ∨ x = 2020002020002020331 ∨
          x = 2020002020002020351 ∨ x = 2020002020002020371 ∨
          x = 2020002020002020521 ∨ x = 2020002020002020531 ∨
          x = 2020002020002020551 ∨ x = 2020002020002020571 ∨
          x = 2020002020002020721 ∨ x = 2020002020002020731 ∨
          x = 2020002020002020751 ∨ x = 2020002020002020771 ∨
          x = 2020002020002024221 ∨ x = 2020002020002024231 ∨
          x = 2020002020002024251 ∨ x = 2020002020002024271 := by
        omega
      have np : ∀ a b : ℕ, a ≠ 1 → b ≠ 1 → x = a * b → False := by
        intro a b ha hb hx; rw [hx] at hxp; exact Nat.not_prime_mul ha hb hxp
      rcases key with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact np 3930613 513915264617 (by norm_num) (by norm_num) (by rw [h])
      · exact np 3 673334006667340077 (by norm_num) (by norm_num) (by rw [h])
      · exact np 89 22696651910135059 (by norm_num) (by norm_num) (by rw [h])
      · exact np 7 288571717143145753 (by norm_num) (by norm_num) (by rw [h])
      · exact np 3 673334006667340107 (by norm_num) (by norm_num) (by rw [h])
      · exact np 59584003 33901750777 (by norm_num) (by norm_num) (by rw [h])
      · exact np 3 673334006667340117 (by norm_num) (by norm_num) (by rw [h])
      · exact np 17 118823648235412963 (by norm_num) (by norm_num) (by rw [h])
      · exact np 695888059 2902768619 (by norm_num) (by norm_num) (by rw [h])
      · exact np 3 673334006667340177 (by norm_num) (by norm_num) (by rw [h])
      · exact np 7 288571717143145793 (by norm_num) (by norm_num) (by rw [h])
      · exact np 11 183636547272910961 (by norm_num) (by norm_num) (by rw [h])
      · exact np 20228267 99860359763 (by norm_num) (by norm_num) (by rw [h])
      · exact np 79 25569645822810389 (by norm_num) (by norm_num) (by rw [h])
      · exact np 73 27671260547972887 (by norm_num) (by norm_num) (by rw [h])
      · exact np 3 673334006667340257 (by norm_num) (by norm_num) (by rw [h])
      · exact np 3 673334006667341407 (by norm_num) (by norm_num) (by rw [h])
      · exact np 887 2277341623452113 (by norm_num) (by norm_num) (by rw [h])
      · exact np 3 673334006667341417 (by norm_num) (by norm_num) (by rw [h])
      · exact np 47 42978766383021793 (by norm_num) (by norm_num) (by rw [h])
  have := H 19 2020002020002024321 (by norm_num) hM 4 (by norm_num) (by norm_num)
    (by norm_num)
  revert this
  decide
