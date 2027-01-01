import OMAStatements.S_oeis_a213892_c2
import Mathlib

/-
Proof of oeis-a213892-c2, adapted from the proof of oeis-a213896-c2 by the same project.

Part 1 (generic, in `OMA.P_oeis_a213892_c2`, the same as in the proof of oeis-a213896-c2): for U(0) = 0,
U(1) = 1, U(k+2) = c U(k+1) + U(k) with c >= 1, if n >= 2, n | U(n+1) and n divides no U(i+1) with i < n,
then n is prime. Steps: the addition formula and gcd(U(a), U(a+1)) = 1 give that the k with m | U(k) are
closed under differences and gcd; for a prime p, the matrix M = [[c,1],[1,0]] has 2M = c + S with
S^2 = c^2 + 4, and Frobenius in char p gives p | U(p-1), U(p) or U(p+1) (U(p) when p divides c^2 + 4,
here 13); p^j | U(s) implies p^(j+1) | U(s p); so n | U(T) with T = prod p^(k_p - 1) * 2 prod g_p, hence
n + 1 | T, hence n + 1 | 2 prod g_p, which is too small when n is composite. This is Lehmer's argument,
as cited by M. Jeremie Lafitte (Levitas) on A213892 (Aug 23 2026).
Part 2 (question 2): the merged proof of the earlier edition oeis-a213892 in
lefttosolve2/open-math-agents (pull request 181568, @BillyBlaz), with its `open` lines renamed to this
edition and its final theorem renamed q2.
Part 3 (the reading h(n) + 1 = least k >= 1 with n | U(k), for every n >= 2, the lemma `rank`): the
continued fraction lemmas of the merged proof of oeis-a213896 (first accepted in pull request 88902,
@RoaringRagnar), as reused in the proof of oeis-a213896-c2, with the digit 7 replaced by 3.
-/

namespace OMA.P_oeis_a213892_c2

/-- `U c`: `U 0 = 0`, `U 1 = 1`, `U (k+2) = c U (k+1) + U k`. -/
def U (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => c * U c (n + 1) + U c n

variable {c : ℕ}

theorem U_succ_succ (k : ℕ) : U c (k + 2) = c * U c (k + 1) + U c k := rfl

theorem U_add (a b : ℕ) : U c (a + b + 1) = U c (a + 1) * U c (b + 1) + U c a * U c b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    match b, ih with
    | 0, _ => simp [U]
    | 1, _ => simp [U]; ring
    | b + 2, ih =>
      have h1 := ih (b + 1) (by omega)
      have h0 := ih b (by omega)
      rw [show a + (b + 2) + 1 = (a + b + 1) + 2 by ring, U_succ_succ,
        show a + b + 1 + 1 = a + (b + 1) + 1 by ring, h1, h0,
        show b + 2 + 1 = (b + 1) + 2 by ring, U_succ_succ (b + 1), U_succ_succ b]
      ring

theorem U_coprime (a : ℕ) : Nat.Coprime (U c (a + 1)) (U c a) := by
  induction a with
  | zero => simp [U]
  | succ a ih =>
    rw [U_succ_succ, Nat.coprime_mul_right_add_left]
    exact ih.symm

theorem shift {m a : ℕ} (h : m ∣ U c a) (k : ℕ) : m ∣ U c (a + k) ↔ m ∣ U c k := by
  rcases k with _ | b
  · simpa [U] using h
  rw [show a + (b + 1) = a + b + 1 by ring, U_add]
  have cop : Nat.Coprime m (U c (a + 1)) :=
    Nat.Coprime.symm ((U_coprime a).coprime_dvd_right h)
  rw [(Nat.dvd_add_left (dvd_mul_of_dvd_left h _)), cop.dvd_mul_left]

theorem dvd_mul' {m a : ℕ} (h : m ∣ U c a) (j : ℕ) : m ∣ U c (a * j) := by
  induction j with
  | zero => simp [U]
  | succ j ih =>
    rw [Nat.mul_succ, add_comm, shift h]
    exact ih

theorem dvd_gcd' {m a b : ℕ} (ha : m ∣ U c a) (hb : m ∣ U c b) : m ∣ U c (Nat.gcd a b) := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simpa using hb
  | H1 a b hpos ih =>
    rw [Nat.gcd_rec]
    apply ih _ ha
    have e : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
    rw [e] at hb
    exact (shift (dvd_mul' ha (b / a)) (b % a)).1 hb

theorem U_pos (hc : 1 ≤ c) (k : ℕ) (hk : 1 ≤ k) : 0 < U c k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => omega
    | 1, _ => simp [U]
    | k + 2, ih =>
      rw [U_succ_succ]
      have := ih (k + 1) (by omega) (by omega)
      have : 0 < c * U c (k + 1) := Nat.mul_pos (by omega) this
      omega


section Frob
open Matrix

theorem Mpow (R : Type*) [CommSemiring R] (k : ℕ) :
    (!![(c : R), 1; 1, 0]) ^ (k + 1) =
      !![((U c (k + 2) : ℕ) : R), (U c (k + 1) : ℕ); (U c (k + 1) : ℕ), (U c k : ℕ)] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [U]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [U_succ_succ]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem prime_odd (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    p ∣ U c (p - 1) ∨ p ∣ U c p ∨ p ∣ U c (p + 1) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)
  obtain ⟨q, hq⟩ : ∃ q, p = 2 * q + 1 := by
    rcases hp.out.eq_two_or_odd' with h | ⟨q, h⟩
    · exact absurd h hp2
    · exact ⟨q, by omega⟩
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![(c : ZMod p), 1; 1, 0] with hM
  set S : Matrix (Fin 2) (Fin 2) (ZMod p) := !![(c : ZMod p), 2; 2, -(c : ZMod p)] with hS
  set D : ZMod p := (c : ZMod p) ^ 2 + 4 with hD
  have hSS : S * S = D • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hS, hD] <;> ring
  have h2M : (2 : ZMod p) • M = (c : ZMod p) • 1 + S := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hS, hM] <;> ring
  have hcomm : Commute ((c : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) S :=
    (Commute.one_left S).smul_left _
  have hSp : S ^ p = D ^ q • S := by
    have : S ^ p = S ^ (2 * q + 1) := by rw [← hq]
    rw [this, pow_succ, pow_mul, sq, hSS, smul_pow, one_pow]
    simp
  have key : (2 : ZMod p) • M ^ p = (c : ZMod p) • 1 + D ^ q • S := by
    have e1 : ((2 : ZMod p) • M) ^ p = (2 : ZMod p) ^ p • M ^ p := smul_pow _ _ _
    rw [ZMod.pow_card] at e1
    rw [← e1, h2M, add_pow_char_of_commute (p := p) (h := hcomm), hSp, smul_pow, one_pow, ZMod.pow_card]
  have hMp : M ^ p = !![((U c (p + 1) : ℕ) : ZMod p), (U c p : ℕ); (U c p : ℕ), (U c (p - 1) : ℕ)] := by
    have := Mpow (c := c) (ZMod p) (p - 1)
    rw [show p - 1 + 1 = p by omega, show p - 1 + 2 = p + 1 by omega] at this
    exact this
  rw [hMp] at key
  have e01 := congrFun (congrFun key 0) 1
  have e00 := congrFun (congrFun key 0) 0
  have e11 := congrFun (congrFun key 1) 1
  simp [hS] at e01 e00 e11
  -- e01 : 2 * U p = D^q * 2, e00 : 2 * U (p+1) = c + D^q * c, e11 : 2 * U (p-1) = c - D^q c
  simp only [← ZMod.natCast_eq_zero_iff]
  by_cases hD0 : D = 0
  · right; left
    have hq0 : q ≠ 0 := by
      rintro rfl
      simp at hq
      exact hp.out.ne_one hq
    rw [hD0, zero_pow hq0, zero_mul] at e01
    exact (mul_eq_zero.1 e01).resolve_left h2
  have he : (D ^ q) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← show p - 1 = 2 * q by omega]
    exact ZMod.pow_card_sub_one_eq_one hD0
  rw [sq, mul_self_eq_one_iff] at he
  rcases he with he | he
  · left
    rw [he, one_mul, add_neg_cancel] at e11
    exact (mul_eq_zero.1 e11).resolve_left h2
  · right; right
    rw [he, neg_one_mul, add_neg_cancel] at e00
    exact (mul_eq_zero.1 e00).resolve_left h2

theorem prime_app (hc : 1 ≤ c) (p : ℕ) (hp : p.Prime) :
    p ∣ U c (p - 1) ∨ p ∣ U c p ∨ p ∣ U c (p + 1) := by
  by_cases hp2 : p = 2
  · subst hp2
    rcases Nat.even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
    · right; left; simp [U]; subst hr; exact ⟨r, by ring⟩
    · right; right
      show 2 ∣ c * (c * 1 + 0) + 1
      subst hr; exact ⟨2 * r * r + 2 * r + 1, by ring⟩
  · have := Fact.mk hp
    exact prime_odd p hp2

end Frob


theorem Mpow01 (i : ℕ) : ((!![c, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) ^ i) 0 1 = U c i := by
  rcases i with _ | i
  · simp [U]
  · have := Mpow (c := c) ℕ i
    simp only [Nat.cast_id] at this
    rw [this]; simp

theorem Mpow_lin (s : ℕ) : (!![c, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) ^ (s + 1) =
    U c (s + 1) • !![c, 1; 1, 0] + U c s • (1 : Matrix (Fin 2) (Fin 2) ℕ) := by
  have := Mpow (c := c) ℕ s
  simp only [Nat.cast_id] at this
  rw [this]
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [U_succ_succ, mul_comm]

theorem lift {p j s : ℕ} (_hp : p.Prime) (hj : 1 ≤ j) (h : p ^ j ∣ U c (s + 1)) :
    p ^ (j + 1) ∣ U c ((s + 1) * p) := by
  set M : Matrix (Fin 2) (Fin 2) ℕ := !![c, 1; 1, 0] with hM
  have hcomm : Commute (U c (s + 1) • M) (U c s • (1 : Matrix (Fin 2) (Fin 2) ℕ)) :=
    ((Commute.one_right M).smul_left _).smul_right _
  have e : M ^ ((s + 1) * p) = ∑ i ∈ Finset.range (p + 1),
      (p.choose i * (U c (s + 1) ^ i * U c s ^ (p - i))) • M ^ i := by
    rw [pow_mul, Mpow_lin, hcomm.add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← nsmul_eq_mul', smul_pow, smul_pow, one_pow, Matrix.smul_mul, Matrix.mul_smul, mul_one,
      smul_smul, smul_smul, mul_assoc]
  have e01 := congrFun (congrFun e 0) 1
  simp only [hM, Mpow01, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at e01
  rw [e01]
  apply Finset.dvd_sum
  intro i hi
  rcases i with _ | _ | i
  · rw [show U c 0 = 0 from rfl]; simp
  · simp only [Nat.choose_one_right, pow_one, zero_add]
    rw [pow_succ']
    exact Dvd.dvd.mul_right (mul_dvd_mul (dvd_refl p) (Dvd.dvd.mul_right h _)) _
  · have h2 : p ^ (j + 1) ∣ U c (s + 1) ^ (i + 2) := by
      rw [pow_succ]
      calc p ^ (j + 1) ∣ p ^ (2 * j) := pow_dvd_pow p (by omega)
        _ = (p ^ j) ^ 2 := by ring
        _ ∣ U c (s + 1) ^ 2 := pow_dvd_pow_of_dvd h 2
        _ ∣ U c (s + 1) ^ (i + 1) * U c (s + 1) := by
          rw [← pow_succ]; exact pow_dvd_pow _ (by omega)
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.dvd.mul_right h2 _) _) _

theorem lift_iter {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (h : p ∣ U c t) (j : ℕ) :
    p ^ (j + 1) ∣ U c (t * p ^ j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    obtain ⟨s, hs⟩ : ∃ s, t * p ^ j = s + 1 :=
      ⟨t * p ^ j - 1, by have := Nat.mul_pos (by omega : 0 < t) (pow_pos hp.pos j); omega⟩
    rw [hs] at ih
    have := lift hp (by omega) ih
    rwa [← hs, mul_assoc, ← pow_succ] at this


theorem pow_ineq (s : ℕ) (hs : 2 ≤ s) : 2 ^ (s + 1) ≤ 3 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih => rw [pow_succ, pow_succ 3]; omega

theorem pow_ineq' (s : ℕ) : 2 ^ (s + 1) ≤ 2 * 3 ^ s := by
  rw [pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by norm_num) s)

theorem prime_of_rank (hc : 1 ≤ c) {n : ℕ} (hn : 2 ≤ n) (h1 : n ∣ U c (n + 1))
    (h2 : ∀ i, i < n → ¬ n ∣ U c (i + 1)) : n.Prime := by
  by_contra hnp
  set P := n.primeFactors with hP
  have hn0 : n ≠ 0 := by omega
  have U1 : U c 1 = 1 := rfl
  have cop1 : ∀ p ∈ P, Nat.Coprime (n + 1) p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpp).2 fun h => ?_)
    have := (Nat.dvd_add_right hpn).1 h
    exact hpp.one_lt.ne' (Nat.dvd_one.1 this)
  -- Step A: the index of apparition of each prime factor is p - 1 or p + 1.
  have A : ∀ p ∈ P, ∃ t, p ∣ U c t ∧ (t = p - 1 ∨ t = p + 1) ∧ 2 ≤ t := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have p2 := hpp.two_le
    rcases prime_app hc p hpp with h | h | h
    · refine ⟨p - 1, h, .inl rfl, ?_⟩
      by_contra hlt
      have : p - 1 = 1 := by omega
      rw [this, U1] at h
      exact hpp.one_lt.ne' (Nat.dvd_one.1 h)
    · exfalso
      have hg := dvd_gcd' h (dvd_trans hpn h1)
      rw [Nat.Coprime.gcd_eq_one (cop1 p hp).symm, U1] at hg
      exact hpp.one_lt.ne' (Nat.dvd_one.1 hg)
    · exact ⟨p + 1, h, .inr rfl, by omega⟩
  choose! t ht using A
  set g : ℕ → ℕ := fun p => if p = 2 then 3 else t p / 2 with hg
  set H := ∏ p ∈ P, g p with hH
  set G := 2 * H with hG
  set E := ∏ p ∈ P, p ^ (n.factorization p - 1) with hE
  set T := E * G with hT
  have gpos : ∀ p ∈ P, 0 < g p := by
    intro p hp
    have := (ht p hp).2.2
    simp only [hg]; split_ifs <;> omega
  have Hpos : 0 < H := Finset.prod_pos gpos
  have Epos : 0 < E := Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have Tpos : 0 < T := Nat.mul_pos Epos (by omega)
  -- Step B
  have B : ∀ p ∈ P, t p ∣ G := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨_, ht1, ht2⟩ := ht p hp
    have hgd : g p ∣ H := Finset.dvd_prod_of_mem g hp
    by_cases h2p : p = 2
    · have : t p = g p := by simp only [hg, h2p, if_true]; subst h2p; omega
      rw [this]; exact Dvd.dvd.mul_left hgd 2
    · rcases hpp.eq_two_or_odd' with h | ⟨r, hr⟩
      · exact absurd h h2p
      have : t p = 2 * g p := by simp only [hg, h2p, if_false]; omega
      rw [this]; exact mul_dvd_mul_left 2 hgd
  -- Step C
  have C : ∀ p ∈ P, p ^ n.factorization p ∣ U c T := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hk : 1 ≤ n.factorization p :=
      hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have l := lift_iter hpp (by have := (ht p hp).2.2; omega) (ht p hp).1 (n.factorization p - 1)
    rw [show n.factorization p - 1 + 1 = n.factorization p by omega] at l
    obtain ⟨j, hj⟩ : t p * p ^ (n.factorization p - 1) ∣ T := by
      rw [hT, mul_comm E]
      exact mul_dvd_mul (B p hp) (Finset.dvd_prod_of_mem (fun q => q ^ (n.factorization q - 1)) hp)
    rw [hj]
    exact dvd_mul' l j
  -- Step D
  have hUT : U c T ≠ 0 := (U_pos hc T (by omega)).ne'
  have D : n ∣ U c T := by
    refine (Nat.factorization_prime_le_iff_dvd hn0 hUT).1 fun p hp => ?_
    by_cases hpP : p ∈ P
    · exact (hp.pow_dvd_iff_le_factorization hUT).1 (C p hpP)
    · have : n.factorization p = 0 := by
        rw [hP, Nat.mem_primeFactors] at hpP
        exact Nat.factorization_eq_zero_of_not_dvd fun h => hpP ⟨hp, h, hn0⟩
      omega
  -- Step E
  have Ediv : n + 1 ∣ T := by
    have hgc := dvd_gcd' D h1
    have hle : Nat.gcd T (n + 1) ≤ n + 1 := Nat.gcd_le_right _ (by omega)
    have hpos : 0 < Nat.gcd T (n + 1) := Nat.gcd_pos_of_pos_left _ Tpos
    have heq : Nat.gcd T (n + 1) = n + 1 := by
      by_contra hne
      exact h2 (Nat.gcd T (n + 1) - 1) (by omega)
        (by rw [show Nat.gcd T (n + 1) - 1 + 1 = Nat.gcd T (n + 1) by omega]; exact hgc)
    rw [← heq]; exact Nat.gcd_dvd_left _ _
  -- Step F
  have copE : Nat.Coprime (n + 1) E :=
    Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow_right _ (cop1 p hp)
  have Fdiv : n + 1 ∣ G := copE.dvd_of_dvd_mul_left Ediv
  -- Step G: size
  set O := P.erase 2 with hO
  have X : 3 ^ O.card * ∏ p ∈ O, g p ≤ 2 ^ O.card * ∏ p ∈ O, p := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hpP := Finset.mem_of_mem_erase hp
    have hpp := Nat.prime_of_mem_primeFactors hpP
    have := (ht p hpP).2.1
    have p3 : 3 ≤ p := by have := hpp.two_le; omega
    simp only [hg, hp2, if_false]
    omega
  have prodO_dvd : ∏ p ∈ O, p ∣ n :=
    dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 P))
      (Nat.prod_primeFactors_dvd n)
  by_cases h2P : 2 ∈ P
  · have hH3 : H = 3 * ∏ p ∈ O, g p := by
      rw [hH, ← Finset.mul_prod_erase P g h2P, show g 2 = 3 by simp [hg]]
    have hPO : ∏ p ∈ P, p = 2 * ∏ p ∈ O, p := (Finset.mul_prod_erase P (fun p => p) h2P).symm
    have cop2 : Nat.Coprime (n + 1) 2 := cop1 2 h2P
    have Hdiv : n + 1 ∣ H := cop2.dvd_of_dvd_mul_left Fdiv
    have Hle := Nat.le_of_dvd Hpos Hdiv
    have nle : 2 * ∏ p ∈ O, p ≤ n := by
      rw [← hPO]; exact Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
    rcases Nat.eq_zero_or_pos O.card with h0 | h0
    · rw [Finset.card_eq_zero] at h0
      rw [hH3, h0, Finset.prod_empty] at Hle
      have : n = 2 := by omega
      exact hnp (this ▸ Nat.prime_two)
    · obtain ⟨s, hs⟩ : ∃ s, O.card = s + 1 := ⟨O.card - 1, by omega⟩
      rw [hs] at X
      have := pow_ineq' s
      have key : 3 ^ s * (3 * ∏ p ∈ O, g p) ≤ 3 ^ s * (2 * ∏ p ∈ O, p) := by
        calc 3 ^ s * (3 * ∏ p ∈ O, g p) = 3 ^ (s + 1) * ∏ p ∈ O, g p := by ring
          _ ≤ 2 ^ (s + 1) * ∏ p ∈ O, p := X
          _ ≤ 2 * 3 ^ s * ∏ p ∈ O, p := Nat.mul_le_mul_right _ this
          _ = 3 ^ s * (2 * ∏ p ∈ O, p) := by ring
      have := Nat.le_of_mul_le_mul_left key (by positivity)
      omega
  · have hOP : O = P := Finset.erase_eq_of_notMem h2P
    have Gle := Nat.le_of_dvd (by omega) Fdiv
    have nle : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
    rw [hOP] at X
    rcases Nat.lt_or_ge P.card 2 with hc2 | hc2
    · rcases Nat.lt_or_ge P.card 1 with hc1 | hc1
      · have : P = ∅ := Finset.card_eq_zero.1 (by omega)
        rw [hP, Nat.primeFactors_eq_empty] at this
        omega
      obtain ⟨p, hp1⟩ := Finset.card_eq_one.1 (by omega : P.card = 1)
      have hpP : p ∈ P := by rw [hp1]; exact Finset.mem_singleton_self p
      have hpp := Nat.prime_of_mem_primeFactors hpP
      have hp2 : p ≠ 2 := fun h => h2P (h ▸ hpP)
      have hnk : n = p ^ n.primeFactorsList.length := by
        apply Nat.eq_prime_pow_of_unique_prime_dvd hn0
        intro d hd hdn
        have : d ∈ P := Nat.mem_primeFactors.2 ⟨hd, hdn, hn0⟩
        rw [hp1] at this; exact Finset.mem_singleton.1 this
      have hk2 : 2 ≤ n.primeFactorsList.length := by
        rcases Nat.lt_or_ge (n.primeFactorsList.length) 2 with h | h
        · exfalso
          interval_cases hk : n.primeFactorsList.length
          · rw [pow_zero] at hnk; omega
          · rw [pow_one] at hnk; exact hnp (hnk ▸ hpp)
        · exact h
      have hp2n : p ^ 2 ≤ n := by
        rw [hnk]; exact Nat.pow_le_pow_right hpp.pos hk2
      have hGp : G = 2 * g p := by rw [hG, hH, hp1, Finset.prod_singleton]
      have := (ht p hpP).2.1
      have : 2 * g p ≤ p + 1 := by simp only [hg, hp2, if_false]; omega
      have : p + 1 ≤ p ^ 2 := by nlinarith [hpp.two_le]
      omega
    · obtain ⟨s, hs⟩ : ∃ s, P.card = s + 2 := ⟨P.card - 2, by omega⟩
      have := pow_ineq (s + 2) (by omega)
      have key : 3 ^ (s + 2) * (2 * ∏ p ∈ P, g p) ≤ 3 ^ (s + 2) * ∏ p ∈ P, p := by
        calc 3 ^ (s + 2) * (2 * ∏ p ∈ P, g p) = 2 * (3 ^ (s + 2) * ∏ p ∈ P, g p) := by ring
          _ ≤ 2 * (2 ^ (s + 2) * ∏ p ∈ P, p) := by rw [hs] at X; exact Nat.mul_le_mul_left 2 X
          _ = 2 ^ (s + 2 + 1) * ∏ p ∈ P, p := by ring
          _ ≤ 3 ^ (s + 2) * ∏ p ∈ P, p := Nat.mul_le_mul_right _ this
      have := Nat.le_of_mul_le_mul_left key (by positivity)
      omega

end OMA.P_oeis_a213892_c2

-- Part 2: the merged proof of oeis-a213892 (credited above).

namespace OMAH

open OMA.S_oeis_a213892_c2

theorem F_ss (a b n : ℕ) : F a b (n + 2) = 3 * F a b (n + 1) + F a b n := by
  rw [F]

theorem F_lin (a b : ℕ) (n : ℕ) :
    F a b n = a * F 1 0 n + b * F 0 1 n ∧
      F a b (n + 1) = a * F 1 0 (n + 1) + b * F 0 1 (n + 1) := by
  induction n with
  | zero => simp [F]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    show F a b (k + 2) = a * F 1 0 (k + 2) + b * F 0 1 (k + 2)
    rw [F_ss a b k, F_ss 1 0 k, F_ss 0 1 k, ih.1, ih.2]
    ring

theorem C_shift (n : ℕ) : F 1 0 (n + 1) = F 0 1 n ∧ F 1 0 (n + 2) = F 0 1 (n + 1) := by
  induction n with
  | zero => simp [F]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    show F 1 0 (k + 3) = F 0 1 (k + 2)
    rw [F_ss 1 0 (k + 1), F_ss 0 1 k, ih.2, ih.1]

theorem BC (n : ℕ) : F 0 1 (n + 1) = 3 * F 0 1 n + F 1 0 n := by
  rcases n with _ | k
  · simp [F]
  · show F 0 1 (k + 2) = 3 * F 0 1 (k + 1) + F 1 0 (k + 1)
    rw [F_ss, (C_shift k).1]

theorem Bpos (j : ℕ) : 1 ≤ F 0 1 (j + 1) := by
  induction j with
  | zero => simp [F]
  | succ k ih =>
    show 1 ≤ F 0 1 (k + 2)
    rw [F_ss]
    omega

theorem cassini (k : ℕ) :
    ((F 0 1 (k + 2) : ℤ) * (F 0 1 k : ℤ) - (F 0 1 (k + 1) : ℤ) ^ 2 = 1) ∨
      ((F 0 1 (k + 2) : ℤ) * (F 0 1 k : ℤ) - (F 0 1 (k + 1) : ℤ) ^ 2 = -1) := by
  induction k with
  | zero => right; simp [F]
  | succ k ih =>
    have e : (F 0 1 (k + 3) : ℤ) = 3 * (F 0 1 (k + 2) : ℤ) + (F 0 1 (k + 1) : ℤ) := by
      rw [F_ss 0 1 (k + 1)]; push_cast; ring
    have e2 : (F 0 1 (k + 2) : ℤ) = 3 * (F 0 1 (k + 1) : ℤ) + (F 0 1 k : ℤ) := by
      rw [F_ss 0 1 k]; push_cast; ring
    show ((F 0 1 (k + 3) : ℤ) * (F 0 1 (k + 1) : ℤ) - (F 0 1 (k + 2) : ℤ) ^ 2 = 1) ∨
      ((F 0 1 (k + 3) : ℤ) * (F 0 1 (k + 1) : ℤ) - (F 0 1 (k + 2) : ℤ) ^ 2 = -1)
    rcases ih with h1 | h1
    · right
      linear_combination (F 0 1 (k + 1) : ℤ) * e - (F 0 1 (k + 2) : ℤ) * e2 - h1
    · left
      linear_combination (F 0 1 (k + 1) : ℤ) * e - (F 0 1 (k + 2) : ℤ) * e2 - h1

section zm

variable (p : ℕ) [Fact p.Prime]

def bz (n : ℕ) : ZMod p := (F 0 1 n : ZMod p)

def cz (n : ℕ) : ZMod p := (F 1 0 n : ZMod p)

theorem bz_ss (n : ℕ) : bz p (n + 2) = 3 * bz p (n + 1) + bz p n := by
  unfold bz; rw [F_ss]; push_cast; ring

theorem bz_zero : bz p 0 = 0 := by simp [bz, F]

theorem bz_one : bz p 1 = 1 := by simp [bz, F]

theorem cz_eq (n : ℕ) : cz p n = bz p (n + 1) - 3 * bz p n := by
  unfold cz bz; rw [BC n]; push_cast; ring

theorem cz_succ (n : ℕ) : cz p (n + 1) = bz p n := by
  unfold cz bz; rw [(C_shift n).1]

theorem F_cast (a b n : ℕ) : (F a b n : ZMod p) = a * cz p n + b * bz p n := by
  unfold cz bz
  calc (F a b n : ZMod p) = ((a * F 1 0 n + b * F 0 1 n : ℕ) : ZMod p) := by
        rw [← (F_lin a b n).1]
    _ = _ := by push_cast; ring

theorem back0 : ∀ k, bz p k = 0 → bz p (k + 1) = 0 → False := by
  intro k
  induction k with
  | zero =>
    intro _ h1
    rw [bz_one] at h1
    exact one_ne_zero h1
  | succ k ih =>
    intro h1 h2
    have h2' : bz p (k + 2) = 0 := h2
    have r := bz_ss p k
    apply ih _ h1
    linear_combination h2' - r - 3 * h1

theorem backP (t : ℕ) (μ : ZMod p) :
    ∀ k, bz p (k + t) = μ * bz p k → bz p (k + t + 1) = μ * bz p (k + 1) → bz p t = 0 := by
  intro k
  induction k with
  | zero =>
    intro h1 _
    rw [Nat.zero_add] at h1
    rw [h1, bz_zero, mul_zero]
  | succ k ih =>
    intro h1 h2
    have e1 : k + 1 + t = k + t + 1 := by omega
    have e2 : k + 1 + t + 1 = k + t + 2 := by omega
    rw [e1] at h1
    rw [e2] at h2
    have h2' : bz p (k + t + 2) = μ * bz p (k + 2) := h2
    have r1 := bz_ss p (k + t)
    have r2 := bz_ss p k
    refine ih ?_ h1
    linear_combination h2' - r1 + μ * r2 - 3 * h1

theorem per (π : ℕ) (hπ : bz p π = 0) :
    ∀ n, bz p (n + π) = bz p (π + 1) * bz p n ∧
      bz p (n + π + 1) = bz p (π + 1) * bz p (n + 1) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [Nat.zero_add, hπ, bz_zero, mul_zero]
    · rw [Nat.zero_add, Nat.zero_add, bz_one, mul_one]
  | succ n ih =>
    have e1 : n + 1 + π = n + π + 1 := by omega
    rw [e1]
    refine ⟨ih.2, ?_⟩
    have r1 := bz_ss p (n + π)
    have r2 := bz_ss p n
    show bz p (n + π + 2) = bz p (π + 1) * bz p (n + 2)
    linear_combination r1 + 3 * ih.2 + ih.1 - bz p (π + 1) * r2

theorem perq (π : ℕ) (hπ : bz p π = 0) :
    ∀ q n, bz p (n + q * π) = bz p (π + 1) ^ q * bz p n := by
  intro q
  induction q with
  | zero => intro n; simp
  | succ q ih =>
    intro n
    have e : n + (q + 1) * π = (n + q * π) + π := by ring
    rw [e, (per p π hπ _).1, ih, pow_succ]
    ring

noncomputable def psi (n : ℕ) : Option (ZMod p) :=
  if bz p n = 0 then none else some (-(cz p n) / bz p n)

theorem psi_inj (π : ℕ) (hmin : ∀ t, 1 ≤ t → t < π → bz p t ≠ 0) :
    ∀ k l, k < l → l < π → psi p k = psi p l → False := by
  intro k l hkl hl he
  have hbl : bz p l ≠ 0 := hmin l (by omega) hl
  rcases k with _ | k
  · unfold psi at he
    rw [if_pos (bz_zero p), if_neg hbl] at he
    cases he
  · have hbk : bz p (k + 1) ≠ 0 := hmin (k + 1) (by omega) (by omega)
    unfold psi at he
    rw [if_neg hbk, if_neg hbl] at he
    have he' := Option.some.inj he
    obtain ⟨t, rfl⟩ : ∃ t, l = k + t + 1 := ⟨l - k - 1, by omega⟩
    have ht : 1 ≤ t := by omega
    rw [div_eq_div_iff hbk hbl, cz_succ, cz_succ] at he'
    apply hmin t ht (by omega)
    apply backP p t (bz p (k + t + 1) / bz p (k + 1)) k
    · rw [div_mul_eq_mul_div, eq_div_iff hbk]
      linear_combination he'
    · rw [div_mul_cancel₀ _ hbk]

theorem psi_inj' (π : ℕ) (hmin : ∀ t, 1 ≤ t → t < π → bz p t ≠ 0) :
    Function.Injective (fun r : Fin π => psi p r.val) := by
  intro r1 r2 he
  by_contra hne
  have hne' : r1.val ≠ r2.val := fun h0 => hne (Fin.ext h0)
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact psi_inj p π hmin _ _ hlt r2.isLt he
  · exact psi_inj p π hmin _ _ hlt r1.isLt he.symm

theorem psi_surj (π : ℕ) (hπ1 : 1 ≤ π) (hπ : bz p π = 0)
    (H : ∀ f1 f2 : ℕ, 1 ≤ f1 → 1 ≤ f2 → ∃ n : ℕ, p ∣ F f1 f2 n) :
    ∀ x : Option (ZMod p), ∃ r, r < π ∧ psi p r = x := by
  intro x
  rcases x with _ | ρ
  · exact ⟨0, by omega, by unfold psi; rw [if_pos (bz_zero p)]⟩
  · have hpp := (Fact.out : p.Prime).pos
    obtain ⟨n, hn⟩ := H 1 (ρ.val + p) le_rfl (by omega)
    have h0 : ((F 1 (ρ.val + p) n : ℕ) : ZMod p) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod p) p _).2 hn
    rw [F_cast] at h0
    have hρ : ((ρ.val + p : ℕ) : ZMod p) = ρ := by
      push_cast
      rw [ZMod.natCast_zmod_val, CharP.cast_eq_zero, add_zero]
    rw [hρ, Nat.cast_one, one_mul] at h0
    have hμ0 : bz p (π + 1) ≠ 0 := fun h1 => back0 p π hπ h1
    have hn' : n % π + n / π * π = n := by
      have := Nat.mod_add_div n π
      linarith [mul_comm π (n / π)]
    have hn'' : n % π + 1 + n / π * π = n + 1 := by linarith
    have b1 : bz p n = bz p (π + 1) ^ (n / π) * bz p (n % π) := by
      have := perq p π hπ (n / π) (n % π)
      rwa [hn'] at this
    have b2 : bz p (n + 1) = bz p (π + 1) ^ (n / π) * bz p (n % π + 1) := by
      have := perq p π hπ (n / π) (n % π + 1)
      rwa [hn''] at this
    have c0 : cz p n = bz p (π + 1) ^ (n / π) * cz p (n % π) := by
      rw [cz_eq, cz_eq, b1, b2]; ring
    have hr : n % π < π := Nat.mod_lt _ (by omega)
    have hpow : bz p (π + 1) ^ (n / π) ≠ 0 := pow_ne_zero _ hμ0
    have h1 : cz p (n % π) + ρ * bz p (n % π) = 0 := by
      have h2 : bz p (π + 1) ^ (n / π) * (cz p (n % π) + ρ * bz p (n % π)) = 0 := by
        rw [c0, b1] at h0
        linear_combination h0
      exact (mul_eq_zero.1 h2).resolve_left hpow
    have hbr : bz p (n % π) ≠ 0 := by
      intro hb
      rw [hb, mul_zero, add_zero, cz_eq, hb] at h1
      apply back0 p (n % π) hb
      linear_combination h1
    refine ⟨n % π, hr, ?_⟩
    unfold psi
    rw [if_neg hbr]
    congr 1
    rw [div_eq_iff hbr]
    linear_combination (-1 : ZMod p) * h1

theorem dyn :
    (∀ f1 f2 : ℕ, 1 ≤ f1 → 1 ≤ f2 → ∃ n : ℕ, p ∣ F f1 f2 n) ↔
      ((∀ j, 1 ≤ j → j ≤ p → ¬ p ∣ F 0 1 j) ∧ p ∣ F 0 1 (p + 1)) := by
  constructor
  · intro H
    have hex : ∃ j, 1 ≤ j ∧ bz p j = 0 := by
      obtain ⟨n, hn⟩ := H 1 3 le_rfl (by norm_num)
      refine ⟨n + 1, by omega, ?_⟩
      have h0 : ((F 1 3 n : ℕ) : ZMod p) = 0 :=
        (CharP.cast_eq_zero_iff (ZMod p) p _).2 hn
      rw [F_cast, cz_eq] at h0
      push_cast at h0
      linear_combination h0
    classical
    obtain ⟨π, hπe⟩ : ∃ π, π = Nat.find hex := ⟨_, rfl⟩
    have hsp := Nat.find_spec hex
    rw [← hπe] at hsp
    obtain ⟨hπ1, hπ⟩ := hsp
    have hmin : ∀ t, 1 ≤ t → t < π → bz p t ≠ 0 := by
      intro t ht1 ht hb
      rw [hπe] at ht
      exact Nat.find_min hex ht ⟨ht1, hb⟩
    have hinj := psi_inj' p π hmin
    have hsurj : Function.Surjective (fun r : Fin π => psi p r.val) := by
      intro x
      obtain ⟨r, hr, hx⟩ := psi_surj p π hπ1 hπ H x
      exact ⟨⟨r, hr⟩, hx⟩
    have c1 := Fintype.card_le_of_injective _ hinj
    have c2 := Fintype.card_le_of_surjective _ hsurj
    rw [Fintype.card_option, ZMod.card, Fintype.card_fin] at c1 c2
    have hπp : π = p + 1 := by omega
    rw [hπp] at hmin hπ
    refine ⟨fun j hj1 hjp hd => hmin j hj1 (by omega)
      ((CharP.cast_eq_zero_iff (ZMod p) p _).2 hd), ?_⟩
    exact (CharP.cast_eq_zero_iff (ZMod p) p _).1 hπ
  · rintro ⟨hR1, hR2⟩ f1 f2 _ _
    have hmin : ∀ t, 1 ≤ t → t < p + 1 → bz p t ≠ 0 := fun t h1 h2 hb =>
      hR1 t h1 (by omega) ((CharP.cast_eq_zero_iff (ZMod p) p _).1 hb)
    have hinj := psi_inj' p (p + 1) hmin
    have hbij := (Fintype.bijective_iff_injective_and_card _).2
      ⟨hinj, by rw [Fintype.card_option, ZMod.card, Fintype.card_fin]⟩
    by_cases hf1 : (f1 : ZMod p) = 0
    · refine ⟨0, ?_⟩
      have h3 := (CharP.cast_eq_zero_iff (ZMod p) p _).1 hf1
      simpa [F] using h3
    · obtain ⟨r, hr⟩ := hbij.2 (some ((f2 : ZMod p) / f1))
      have hr' : psi p r.val = some ((f2 : ZMod p) / f1) := hr
      have hbr : bz p r.val ≠ 0 := by
        intro hb
        unfold psi at hr'
        rw [if_pos hb] at hr'
        cases hr'
      unfold psi at hr'
      rw [if_neg hbr] at hr'
      have e := Option.some.inj hr'
      rw [div_eq_div_iff hbr hf1] at e
      refine ⟨r.val, (CharP.cast_eq_zero_iff (ZMod p) p _).1 ?_⟩
      rw [F_cast]
      linear_combination (-1 : ZMod p) * e

end zm

theorem cfList_succ (f : ℕ) (q : ℚ) :
    cfList (f + 1) q =
      if q = ((⌊q⌋ : ℤ) : ℚ) then [⌊q⌋] else ⌊q⌋ :: cfList f (1 / (q - ⌊q⌋)) := by
  rw [cfList]

theorem floor_div (a b : ℤ) (hb : 0 < b) : ⌊(a : ℚ) / (b : ℚ)⌋ = a / b := by
  rw [Int.floor_eq_iff]
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  constructor
  · rw [le_div_iff₀ hb']
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  · rw [div_lt_iff₀ hb']
    exact_mod_cast Int.lt_ediv_add_one_mul_self a hb

theorem ediv_eq_of (x c e : ℤ) (hc : 0 < c) (h1 : e * c ≤ x) (h2 : x < (e + 1) * c) :
    x / c = e := by
  apply le_antisymm
  · have h3 := Int.ediv_lt_of_lt_mul hc h2
    omega
  · exact (Int.le_ediv_iff_mul_le hc).2 h1

theorem head_cf (f : ℕ) (a b : ℤ) (hb : 0 < b) :
    (cfList (f + 1) ((a : ℚ) / (b : ℚ))).headD 0 = a / b := by
  rw [cfList_succ]
  split_ifs <;> simp [floor_div a b hb]

theorem L : ∀ (f : ℕ) (a b c d dflt : ℤ), 2 ≤ b → b ≤ a → b ≤ (f : ℤ) → 0 < c → 2 * c ≤ a →
    0 ≤ d → (a * d - b * c = 1 ∨ a * d - b * c = -1) →
    (cfList f ((a : ℚ) / (b : ℚ))).getLastD dflt = (a - 1) / c := by
  intro f
  induction f with
  | zero =>
    intro a b c d dflt hb _ hf
    have hf0 : b ≤ 0 := by simpa using hf
    omega
  | succ f ih =>
    intro a b c d dflt hb hba hf hc hca hd hdet
    have hf' : b ≤ (f : ℤ) + 1 := by push_cast at hf; exact hf
    have hb0 : 0 < b := by omega
    obtain ⟨k, hk⟩ : ∃ k, k = a / b := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = a % b := ⟨_, rfl⟩
    have hak : a = b * k + r := by
      rw [hk, hr]
      have h1 := Int.mul_ediv_add_emod a b
      linarith
    have hr0 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg a (by omega)
    have hrb : r < b := by rw [hr]; exact Int.emod_lt_of_pos a hb0
    have hk1 : 1 ≤ k := by rw [hk]; exact (Int.le_ediv_iff_mul_le hb0).2 (by omega)
    have hrne : r ≠ 0 := by
      intro h0
      have h1 : b ∣ a * d - b * c := by
        rw [hak, h0]; exact ⟨k * d - c, by ring⟩
      rcases hdet with h2 | h2 <;> rw [h2] at h1
      · have h3 := Int.le_of_dvd one_pos h1; omega
      · have h3 := Int.le_of_dvd one_pos ((dvd_neg).1 h1); omega
    have hr1 : 1 ≤ r := by omega
    have hd1 : 1 ≤ d := by
      by_contra hcon
      have hd0 : d = 0 := by omega
      have h1 : b * 1 ≤ b * c := mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [hd0] at hdet
      rcases hdet with h2 | h2 <;> nlinarith
    have h2d : 2 * d ≤ b := by
      by_contra hcon
      have h1 : b + 1 ≤ 2 * d := by omega
      have h2 : a * (b + 1) ≤ a * (2 * d) := mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 : b * (2 * c) ≤ b * a := mul_le_mul_of_nonneg_left hca (by omega)
      have ha2 : a ≤ 2 := by rcases hdet with h4 | h4 <;> nlinarith
      have ha : a = 2 := by omega
      have hb2 : b = 2 := by omega
      rw [ha, hb2] at hdet
      omega
    have hkd : k * d ≤ c := by
      by_contra hcon
      have h1 : c + 1 ≤ k * d := by omega
      have h2 : b * (c + 1) ≤ b * (k * d) := mul_le_mul_of_nonneg_left h1 (by omega)
      have h3 : 1 * 1 ≤ r * d := mul_le_mul hr1 hd1 (by omega) (by omega)
      rw [hak] at hdet
      rcases hdet with h4 | h4 <;> nlinarith
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb0.ne'
    have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hrne
    have haq : (a : ℚ) = b * k + r := by exact_mod_cast hak
    have hq : (a : ℚ) / (b : ℚ) ≠ ((⌊(a : ℚ) / (b : ℚ)⌋ : ℤ) : ℚ) := by
      rw [floor_div a b hb0, ← hk]
      intro h0
      rw [div_eq_iff hbq] at h0
      have h0' : a = k * b := by exact_mod_cast h0
      have : r = 0 := by linarith [mul_comm k b]
      exact hrne this
    have e0 : (1 : ℚ) / ((a : ℚ) / (b : ℚ) - ((k : ℤ) : ℚ)) = (b : ℚ) / (r : ℚ) := by
      have e1 : (a : ℚ) / (b : ℚ) - ((k : ℤ) : ℚ) = (r : ℚ) / (b : ℚ) := by
        rw [eq_div_iff hbq, sub_mul, div_mul_cancel₀ _ hbq, haq]; ring
      rw [e1, one_div_div]
    have hstep : cfList (f + 1) ((a : ℚ) / (b : ℚ)) = k :: cfList f ((b : ℚ) / (r : ℚ)) := by
      rw [cfList_succ, if_neg hq, floor_div a b hb0, ← hk, e0]
    rw [hstep]
    by_cases hr1' : r = 1
    · rcases f with _ | f'
      · simp at hf'; omega
      · have hlast : cfList (f' + 1) ((b : ℚ) / (r : ℚ)) = [b] := by
          rw [hr1', cfList_succ]; simp
        rw [hlast]
        have hll : List.getLastD [k, b] dflt = b := rfl
        rw [hll]
        have hg : b * (c - k * d) = d - 1 ∨ b * (c - k * d) = d + 1 := by
          rw [hak, hr1'] at hdet
          rcases hdet with h2 | h2
          · left; linarith
          · right; linarith
        have hg0 : 0 ≤ c - k * d := by omega
        have hdc : d = 1 ∧ c = k := by
          by_cases hz : c - k * d = 0
          · rw [hz, mul_zero] at hg
            have hd' : d = 1 := by omega
            refine ⟨hd', ?_⟩
            rw [hd', mul_one] at hz
            omega
          · exfalso
            have hz1 : 1 ≤ c - k * d := by omega
            have h3 : b * 1 ≤ b * (c - k * d) := mul_le_mul_of_nonneg_left hz1 (by omega)
            have hd' : d = 1 := by rcases hg with h2 | h2 <;> omega
            have hb2 : b = 2 := by rcases hg with h2 | h2 <;> omega
            have hz2 : 1 ≤ c - k := by rw [hd', mul_one] at hz1; exact hz1
            have ha' : a = 2 * k + 1 := by rw [hak, hb2, hr1']
            rw [ha', hd', hb2] at hdet
            omega
        obtain ⟨hd', hc'⟩ := hdc
        symm
        apply ediv_eq_of _ _ _ hc
        · rw [hak, hr1', hc']; linarith
        · rw [hak, hr1', hc']; nlinarith
    · have hr2 : 2 ≤ r := by omega
      have hih := ih b r d (c - k * d) k hr2 hrb.le (by omega) (by omega) h2d (by omega)
        (by
          rw [hak] at hdet
          rcases hdet with h2 | h2
          · right; linarith
          · left; linarith)
      rw [List.getLastD_cons, hih]
      symm
      apply ediv_eq_of _ _ _ hc
      · have he1 : (b - 1) / d * d ≤ b - 1 := Int.ediv_mul_le _ (by omega)
        have h1 : (b - 1) / d * d * c ≤ (b - 1) * c := mul_le_mul_of_nonneg_right he1 hc.le
        have hdc : d ≤ c := by
          have h2 : 1 * d ≤ k * d := mul_le_mul_of_nonneg_right hk1 hd
          omega
        have h5 : (b - 1) / d * c * d ≤ (a - 1) * d := by
          rcases hdet with h2 | h2
          · nlinarith
          · have hne : c ≠ d := by
              intro hcd
              rw [hcd] at h2
              have h6 : 0 ≤ (a - b) * d := mul_nonneg (by omega) hd
              nlinarith
            have h7 : d + 1 ≤ c := by omega
            nlinarith
        exact le_of_mul_le_mul_right h5 (by omega)
      · have he2 : b - 1 < ((b - 1) / d + 1) * d := Int.lt_ediv_add_one_mul_self _ (by omega)
        have h8 : a * d ≤ ((b - 1) / d + 1) * c * d := by
          by_cases hlt : b < ((b - 1) / d + 1) * d
          · have h9 : (b + 1) * c ≤ ((b - 1) / d + 1) * d * c :=
              mul_le_mul_of_nonneg_right (by omega) hc.le
            rcases hdet with h2 | h2 <;> nlinarith
          · have heq : b = ((b - 1) / d + 1) * d := by omega
            rcases hdet with h2 | h2
            · exfalso
              have h10 : d * (a - ((b - 1) / d + 1) * c) = 1 := by
                have h11 : b * c = ((b - 1) / d + 1) * d * c := by rw [← heq]
                linarith
              have hd' : d = 1 := Int.eq_one_of_mul_eq_one_right hd h10
              rw [hd', mul_one] at h2
              rw [hak] at h2
              by_cases hck : c ≤ k
              · have h12 : b * c ≤ b * k := mul_le_mul_of_nonneg_left hck (by omega)
                omega
              · have h12 : b * (k + 1) ≤ b * c := mul_le_mul_of_nonneg_left (by omega) (by omega)
                have h13 : b * (k + 1) = b * k + b := by ring
                omega
            · have h11 : b * c = ((b - 1) / d + 1) * d * c := by rw [← heq]
              nlinarith
        have h14 : a ≤ ((b - 1) / d + 1) * c := le_of_mul_le_mul_right h8 (by omega)
        omega

theorem L' (a b c d dflt : ℤ) (hb : 2 ≤ b) (hba : b ≤ a) (hc : 0 < c) (hca : 2 * c ≤ a)
    (hd : 0 ≤ d) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (cfList (((a : ℚ) / (b : ℚ)).den + 1) ((a : ℚ) / (b : ℚ))).getLastD dflt = (a - 1) / c := by
  have hden : ((((a : ℚ) / (b : ℚ)).den : ℕ) : ℤ) = b := by
    have hco : IsCoprime a b := by
      rcases hdet with h1 | h1
      · exact ⟨d, -c, by linear_combination h1⟩
      · exact ⟨-d, c, by linear_combination (-1 : ℤ) * h1⟩
    exact Rat.den_div_eq_of_coprime (by omega) (Int.isCoprime_iff_gcd_eq_one.1 hco)
  exact L _ a b c d dflt hb hba (by push_cast; omega) hc hca hd hdet

theorem cfVal_cons_ne (x : ℕ) (l : List ℕ) (hl : l ≠ []) :
    cfVal (x :: l) = (x : ℚ) + 1 / cfVal l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons y t => rw [cfVal]

theorem cfVal_rep (n : ℕ) (hn : 1 ≤ n) : ∀ j, cfVal (List.replicate j 3 ++ [n]) =
    ((n : ℚ) * (F 0 1 (j + 1) : ℚ) + (F 0 1 j : ℚ)) /
      ((n : ℚ) * (F 0 1 j : ℚ) + (F 1 0 j : ℚ)) := by
  intro j
  induction j with
  | zero => simp [cfVal, F]
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, cfVal_cons_ne _ _ (by simp), ih]
    have hD : (n : ℚ) * (F 0 1 (j + 1) : ℚ) + (F 0 1 j : ℚ) ≠ 0 := by
      have h1 : (1 : ℚ) ≤ (F 0 1 (j + 1) : ℚ) := by exact_mod_cast Bpos j
      have h2 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      have h3 : (0 : ℚ) ≤ (F 0 1 j : ℚ) := by positivity
      nlinarith
    have eC : (F 1 0 (j + 1) : ℚ) = (F 0 1 j : ℚ) := by rw [(C_shift j).1]
    have e2 : (F 0 1 (j + 2) : ℚ) = 3 * (F 0 1 (j + 1) : ℚ) + (F 0 1 j : ℚ) := by
      rw [F_ss]; push_cast; ring
    have e3 : (F 0 1 (j + 1) : ℚ) = 3 * (F 0 1 j : ℚ) + (F 1 0 j : ℚ) := by
      rw [BC j]; push_cast; ring
    show ((3 : ℕ) : ℚ) + 1 / (((n : ℚ) * (F 0 1 (j + 1) : ℚ) + (F 0 1 j : ℚ)) /
        ((n : ℚ) * (F 0 1 j : ℚ) + (F 1 0 j : ℚ))) =
      ((n : ℚ) * (F 0 1 (j + 2) : ℚ) + (F 0 1 (j + 1) : ℚ)) /
        ((n : ℚ) * (F 0 1 (j + 1) : ℚ) + (F 1 0 (j + 1) : ℚ))
    rw [eC, e2, one_div_div, eq_div_iff hD, add_mul, div_mul_cancel₀ _ hD]
    push_cast
    rw [e3]
    ring

theorem cfVal_full (n k : ℕ) (hn : 1 ≤ n) :
    (n : ℚ) * cfVal (n :: List.replicate (k + 1) 3 ++ [n]) =
      ((((n : ℤ) * ((n : ℤ) ^ 2 * (F 0 1 (k + 2) : ℤ) + 2 * (n : ℤ) * (F 0 1 (k + 1) : ℤ)
        + (F 0 1 k : ℤ)) : ℤ)) : ℚ) /
      ((((n : ℤ) * (F 0 1 (k + 2) : ℤ) + (F 0 1 (k + 1) : ℤ) : ℤ)) : ℚ) := by
  rw [List.cons_append, cfVal_cons_ne _ _ (by simp), cfVal_rep n hn (k + 1), (C_shift k).1]
  have hD : (n : ℚ) * (F 0 1 (k + 2) : ℚ) + (F 0 1 (k + 1) : ℚ) ≠ 0 := by
    have h1 : (1 : ℚ) ≤ (F 0 1 (k + 2) : ℚ) := by exact_mod_cast Bpos (k + 1)
    have h2 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have h3 : (0 : ℚ) ≤ (F 0 1 (k + 1) : ℚ) := by positivity
    nlinarith
  show (n : ℚ) * ((n : ℚ) + 1 / (((n : ℚ) * (F 0 1 (k + 2) : ℚ) + (F 0 1 (k + 1) : ℚ)) /
      ((n : ℚ) * (F 0 1 (k + 1) : ℚ) + (F 0 1 k : ℚ)))) = _
  push_cast
  rw [one_div_div, eq_div_iff hD, mul_assoc, add_mul, div_mul_cancel₀ _ hD]
  ring

theorem K (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) (hv : ¬ p ∣ F 0 1 m) :
    ((prodCF p m).headD 0 = (prodCF p m).getLastD 0) ↔ p ∣ F 0 1 (m + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = (p : ℤ) := ⟨_, rfl⟩
  have hn2 : (2 : ℤ) ≤ n := by rw [hn]; exact_mod_cast hp.two_le
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = (F 0 1 k : ℤ) := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v : ℤ, v = (F 0 1 (k + 1) : ℤ) := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w : ℤ, w = (F 0 1 (k + 2) : ℤ) := ⟨_, rfl⟩
  have hw : w = 3 * v + u := by rw [hw', hv', hu, F_ss]; push_cast; ring
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hv1 : 1 ≤ v := by rw [hv']; exact_mod_cast Bpos k
  have hcas : w * u - v ^ 2 = 1 ∨ w * u - v ^ 2 = -1 := by
    rw [hw', hv', hu]; exact cassini k
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = n ^ 2 * w + 2 * n * v + u := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = n * w + v := ⟨_, rfl⟩
  have hq : (p : ℚ) * cfVal (p :: List.replicate (k + 1) 3 ++ [p]) =
      ((n * P : ℤ) : ℚ) / ((Q : ℤ) : ℚ) := by
    rw [cfVal_full p k hp.one_le, hP, hQ, hn, hu, hv', hw']
  have hprod : prodCF p (k + 1) =
      cfList ((((n * P : ℤ) : ℚ) / ((Q : ℤ) : ℚ)).den + 1) (((n * P : ℤ) : ℚ) / ((Q : ℤ) : ℚ)) := by
    simp only [prodCF, hq]
  have hw3 : 3 ≤ w := by omega
  have hnw : 2 * 3 ≤ n * w := mul_le_mul hn2 hw3 (by omega) (by omega)
  have hQ2 : 2 ≤ Q := by omega
  have hQ0 : 0 < Q := by omega
  have hnv : 2 * 1 ≤ n * v := mul_le_mul hn2 hv1 (by omega) (by omega)
  have hPQ : P = n * Q + (n * v + u) := by rw [hP, hQ]; ring
  have haQ : n * Q + 2 ≤ P := by omega
  have hnQ : 2 * Q ≤ n * Q := mul_le_mul_of_nonneg_right hn2 hQ0.le
  have hP0 : 0 ≤ P := by omega
  have hnP : 2 * P ≤ n * P := mul_le_mul_of_nonneg_right hn2 hP0
  have hnnQ : n * (n * Q) ≤ n * P := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hdetP : P * w - Q * Q = w * u - v ^ 2 := by rw [hP, hQ]; ring
  have hba : Q ≤ n * P := by omega
  rw [hprod, head_cf _ _ _ hQ0]
  constructor
  · intro hE
    by_contra hnd
    have : Fact p.Prime := ⟨hp⟩
    have hvz : (F 0 1 (k + 1) : ZMod p) ≠ 0 := fun h0 =>
      hv ((CharP.cast_eq_zero_iff (ZMod p) p _).1 h0)
    obtain ⟨x, hxe⟩ : ∃ x : ZMod p,
        x = -(F 0 1 (k + 2) : ZMod p) * ((F 0 1 (k + 1) : ZMod p))⁻¹ := ⟨_, rfl⟩
    have hx : ((x.val * F 0 1 (k + 1) + F 0 1 (k + 2) : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, hxe, mul_assoc, inv_mul_cancel₀ hvz]
      ring
    obtain ⟨t0, ht0⟩ := (CharP.cast_eq_zero_iff (ZMod p) p _).1 hx
    have hsl : x.val < p := ZMod.val_lt x
    have hs0 : x.val ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at ht0
      exact hnd ⟨t0, ht0⟩
    obtain ⟨s, hs⟩ : ∃ s : ℤ, s = (x.val : ℤ) := ⟨_, rfl⟩
    have hs1 : 1 ≤ s := by
      rw [hs]
      have : 1 ≤ x.val := by omega
      exact_mod_cast this
    have hs2 : s ≤ n - 1 := by
      have : s < n := by rw [hs, hn]; exact_mod_cast hsl
      omega
    have hst0 : s * v + w = n * (t0 : ℤ) := by
      rw [hs, hv', hw', hn]; exact_mod_cast ht0
    obtain ⟨t, ht⟩ : ∃ t : ℤ, t = s * w + (t0 : ℤ) := ⟨_, rfl⟩
    have hst : s * Q + w = n * t := by rw [hQ, ht]; linear_combination hst0
    have htn : 0 ≤ t := by
      rw [ht]
      exact add_nonneg (mul_nonneg (by omega) (by omega)) (Int.natCast_nonneg _)
    have hdet1 : n * P * t - Q * (Q + s * P) = w * u - v ^ 2 := by
      have h1 : n * P * t - Q * (Q + s * P) = P * (n * t - s * Q) - Q * Q := by ring
      have h2 : n * t - s * Q = w := by linarith
      rw [h1, h2, hdetP]
    have hsP : 1 * P ≤ s * P := mul_le_mul_of_nonneg_right hs1 hP0
    by_cases hc1 : 2 * (Q + s * P) ≤ n * P
    · have hl := L' (n * P) Q (Q + s * P) t 0 hQ2 hba (by omega) hc1 htn
        (by rw [hdet1]; exact hcas)
      rw [hl] at hE
      have h3 : n * P ≤ n * (Q + s * P) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h1 : (n * P - 1) / (Q + s * P) < n :=
        Int.ediv_lt_of_lt_mul (by omega) (by omega)
      have h4 : n * Q ≤ n * P := mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : n ≤ n * P / Q := (Int.le_ediv_iff_mul_le hQ0).2 h4
      omega
    · have hsQ : s * Q ≤ (n - 1) * Q := mul_le_mul_of_nonneg_right hs2 hQ0.le
      have hwQ : w ≤ Q := by
        have h1 : 2 * w ≤ n * w := mul_le_mul_of_nonneg_right hn2 (by omega)
        omega
      have htQ : t ≤ Q := by
        by_contra hcon
        have h3 : n * (Q + 1) ≤ n * t := mul_le_mul_of_nonneg_left (by omega) (by omega)
        linarith
      have hnsP : 1 * P ≤ (n - s) * P := mul_le_mul_of_nonneg_right (by omega) hP0
      have hc2 : P - Q ≤ n * P - (Q + s * P) := by linarith
      have hc2pos : 0 < n * P - (Q + s * P) := by omega
      have hl := L' (n * P) Q (n * P - (Q + s * P)) (Q - t) 0 hQ2 hba hc2pos (by omega)
        (by omega)
        (by
          have h1 : n * P * (Q - t) - Q * (n * P - (Q + s * P)) =
              -(n * P * t - Q * (Q + s * P)) := by ring
          rw [h1, hdet1]
          rcases hcas with h2 | h2
          · right; omega
          · left; omega)
      rw [hl] at hE
      have hn1P : 1 * P ≤ (n - 1) * P := mul_le_mul_of_nonneg_right (by omega) hP0
      have hA : P ≤ n * (P - Q) := by linarith
      have hB : n * P ≤ n * (n * (P - Q)) := mul_le_mul_of_nonneg_left hA (by omega)
      have hC : n ^ 2 * (P - Q) ≤ n ^ 2 * (n * P - (Q + s * P)) :=
        mul_le_mul_of_nonneg_left hc2 (by positivity)
      have h1 : (n * P - 1) / (n * P - (Q + s * P)) < n ^ 2 :=
        Int.ediv_lt_of_lt_mul hc2pos (by linarith)
      have h2 : n ^ 2 ≤ n * P / Q := (Int.le_ediv_iff_mul_le hQ0).2 (by linarith)
      omega
  · intro hd
    obtain ⟨s0, hs0⟩ := hd
    have hws : w = n * (s0 : ℤ) := by rw [hw', hn]; exact_mod_cast hs0
    have hdet2 : n * P * (s0 : ℤ) - Q * Q = 1 ∨ n * P * (s0 : ℤ) - Q * Q = -1 := by
      have h1 : n * P * (s0 : ℤ) - Q * Q = P * w - Q * Q := by rw [hws]; ring
      rw [h1, hdetP]; exact hcas
    rw [L' (n * P) Q Q (s0 : ℤ) 0 hQ2 hba hQ0 (by omega) (Int.natCast_nonneg _) hdet2]
    symm
    apply ediv_eq_of _ _ _ hQ0
    · have h1 := Int.ediv_mul_le (n * P) hQ0.ne'
      have h2 : n * P / Q * Q ≠ n * P := by
        intro he
        obtain ⟨g, hg⟩ : ∃ g, n * P = g * Q := ⟨_, he.symm⟩
        have hdv : Q ∣ n * P * (s0 : ℤ) - Q * Q := ⟨g * (s0 : ℤ) - Q, by rw [hg]; ring⟩
        rcases hdet2 with h3 | h3 <;> rw [h3] at hdv
        · have h4 := Int.le_of_dvd one_pos hdv; omega
        · have h4 := Int.le_of_dvd one_pos ((dvd_neg).1 hdv); omega
      exact Int.le_sub_one_of_lt (lt_of_le_of_ne h1 h2)
    · have h1 := Int.lt_ediv_add_one_mul_self (n * P) hQ0
      omega

def SS (p : ℕ) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ (prodCF p m).headD 0 = (prodCF p m).getLastD 0}

theorem isTerm_iff (p : ℕ) : IsTerm p ↔ (2 ≤ p ∧ sInf (SS p) = p) := Iff.rfl

end OMAH

open OMA.S_oeis_a213892_c2 OMAH in
private theorem q2 : ∀ p : ℕ, p.Prime →
      (IsTerm p ↔ ∀ f1 f2 : ℕ, 1 ≤ f1 → 1 ≤ f2 → ∃ n : ℕ, p ∣ F f1 f2 n) := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  refine Iff.trans ?_ (dyn p).symm
  rw [isTerm_iff]
  constructor
  · rintro ⟨_, hh⟩
    have hne : (SS p).Nonempty := by
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty] at hE
      rw [hE, Nat.sInf_empty] at hh
      have := hp.pos
      omega
    have hmem : p ∈ SS p := by
      have h1 := Nat.sInf_mem hne
      rwa [hh] at h1
    have hmin : ∀ m, m ∈ SS p → p ≤ m := by
      intro m hm
      have h1 := Nat.sInf_le hm
      rwa [hh] at h1
    have claim : ∀ j, 1 ≤ j → j ≤ p → ¬ p ∣ F 0 1 j := by
      intro j
      induction j with
      | zero => intro h1; omega
      | succ j ih =>
        intro _ hj
        rcases j with _ | k
        · intro hd
          have h1 : F 0 1 1 = 1 := by simp [F]
          have h2 : p ∣ 1 := by rw [← h1]; exact hd
          have h3 := Nat.le_of_dvd one_pos h2
          have h4 := hp.two_le
          omega
        · intro hd
          have h1 := (K p (k + 1) hp (by omega) (ih (by omega) (by omega))).2 hd
          have h2 := hmin (k + 1) ⟨by omega, h1⟩
          omega
    refine ⟨claim, ?_⟩
    exact (K p p hp hp.pos (claim p hp.pos le_rfl)).1 hmem.2
  · rintro ⟨hR1, hR2⟩
    refine ⟨hp.two_le, ?_⟩
    have hmem : p ∈ SS p := ⟨hp.pos, (K p p hp hp.pos (hR1 p hp.pos le_rfl)).2 hR2⟩
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨p, hmem⟩
    intro m hm
    by_contra hlt
    have h1 := (K p m hp hm.1 (hR1 m hm.1 (by omega))).1 hm.2
    exact hR1 (m + 1) (by omega) (by omega) h1

-- Part 3: continued fraction lemmas of the proof of oeis-a213896 (credited above), digit 3.

open OMA.S_oeis_a213892_c2

private def qs : ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ => []
  | f+1,a,b => if b=0 then [] else a/b :: qs f b (a%b)

-- Read the convergent just before the last one, retaining bounds on both
-- its numerator and the sum of its numerator and denominator.
private lemma ends (f a b : ℕ) (ha : b < a) (hb : 0 < b) (hf : b < f)
    (hc : a.Coprime b) :
    ∃ x y t : ℕ, (qs f a b).head? = some (a/b) ∧ (qs f a b).getLast? = some t ∧
    2 ≤ t ∧ (a*y+1 = b*x ∨ b*x+1 = a*y) ∧
    t*x ≤ a ∧ a ≤ (t+1)*x ∧ t*(x+y) ≤ a+b ∧ a+b ≤ (t+1)*(x+y) := by
  induction f generalizing a b with
  | zero => omega
  | succ f ih =>
    rw [qs,if_neg hb.ne']
    by_cases hr : a%b=0
    · have : b=1 := hc.symm.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero hr)
      subst b
      refine ⟨1,0,a,?_⟩
      cases f <;> simp [qs,hr] <;> omega
    have hm := Nat.mod_lt a hb
    have cop : b.Coprime (a%b) := by
      rw [Nat.Coprime,Nat.gcd_comm,← Nat.gcd_rec b a,Nat.gcd_comm]
      exact hc
    obtain ⟨x,y,t,_,e,ht,h,l,u,l',u'⟩ := ih b (a%b) hm (by omega) (by omega) cop
    refine ⟨a/b*x+y,x,t,rfl,List.mem_getLast?_cons e,ht,?_⟩
    obtain ⟨q,hq⟩ : ∃ q,a/b=q+1 := ⟨a/b-1,by have := Nat.div_pos ha.le hb; omega⟩
    have j := Nat.mod_add_div a b
    rw [hq] at j ⊢
    refine ⟨?_,?_,?_,?_,?_⟩
    · rcases h with h|h
      · right; nlinarith only [h,congrArg (· * x) j]
      left; nlinarith only [h,congrArg (· * x) j]
    · nlinarith only [j,l',Nat.mul_le_mul_left q l]
    · nlinarith only [j,u',Nat.mul_le_mul_left q u]
    · nlinarith only [j,l',Nat.mul_le_mul_left (q+1) l]
    · nlinarith only [j,u',Nat.mul_le_mul_left (q+1) u]

private lemma ratEuclid (f a b : ℕ) (hb : 0 < b) :
    cfList f ((a:ℚ)/b) = (qs f a b).map Nat.cast := by
  induction f generalizing a b with
  | zero => rfl
  | succ f ih =>
    have h : (a:ℚ)/b-(a/b:ℕ) = (a%b:ℕ)/(b:ℚ) := by
      have d : ((a%b:ℕ):ℚ) + b * ((a/b:ℕ):ℚ) = a := by exact_mod_cast Nat.mod_add_div a b
      field_simp
      linarith
    rw [cfList,Rat.floor_natCast_div_natCast,← Int.natCast_ediv,qs,if_neg hb.ne']
    simp only [Int.cast_natCast,← sub_eq_zero (a:=(a:ℚ)/b) (b:=((a/b:ℕ):ℚ))]
    simp only [List.map_cons,h,div_eq_zero_iff,
      Nat.cast_eq_zero,hb.ne',or_false,one_div_div]
    split
    · next e => rw [e]; cases f <;> simp [qs]
    · next e => rw [ih _ _ (Nat.pos_of_ne_zero e)]

private def MatchQ (A B : ℕ) :=
  (qs (B+1) A B).head? = (qs (B+1) A B).getLast?

private lemma readQ (A B : ℕ) (ha : B < A) (hb : 0 < B) (cop : A.Coprime B) :
    let l := cfList (((A:ℚ)/B).den+1) ((A:ℚ)/B)
    l.headD 0 = l.getLastD 0 ↔ MatchQ A B := by
  let q : ℚ := ⟨A,B,hb.ne',by simpa using cop⟩
  have e : (A:ℚ)/B=q := by simpa [q] using Rat.num_div_den q
  have d : ((A:ℚ)/B).den=B := by rw [e]
  obtain ⟨_,_,t,u,v,_⟩ := ends (B+1) A B ha hb (by omega) cop
  dsimp only [MatchQ]
  rw [d,ratEuclid _ _ _ hb,show (0:ℤ) = (↑(0:ℕ):ℤ) by rfl,List.headD_map,
    List.getLastD_map,Int.natCast_inj]
  simp [u,v]

-- Two small signed inverses agree up to reflection.
private lemma mirror {M x y b : ℕ} (hx : x < M) (hy : y < M) (pos : 0 < y)
    (e : (b:ZMod M)*x=1 ∨ (b:ZMod M)*x = -1)
    (d : (b:ZMod M)*y=1 ∨ (b:ZMod M)*y = -1) :
    x=y ∨ x+y=M := by
  have z : (x:ZMod M)=y ∨ (x:ZMod M)+y=0 := by grind
  rcases z with z|z
  · rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at z
    exact .inl z
  rw [← Nat.cast_add,ZMod.natCast_eq_zero_iff] at z
  obtain ⟨a,ha⟩ := z
  right
  rcases a with _|_|a <;> nlinarith

private lemma invMod {A B x y M : ℕ} (d : M ∣ A)
    (h : A*y+1 = B*x ∨ B*x+1 = A*y) :
    (B:ZMod M)*x = 1 ∨ (B:ZMod M)*x = -1 := by
  have z := (ZMod.natCast_eq_zero_iff A M).2 d
  have h' := Or.imp (congrArg (Nat.cast (R:=ZMod M))) (congrArg (Nat.cast (R:=ZMod M))) h
  push_cast at h'
  grind

private lemma gap {n K F G H Q R P : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ K) (hG : 0 < G)
    (hH : H ≤ G) (f : F = K*G+H) (q : Q = n*F+G) (r : R = n*G+H) (p : P = n*Q+R) :
    R < Q ∧ (n*R < Q ∨ P < n*n*R) := by
  have h : F ≥ G+G+H := by nlinarith
  have rg : 0 < R := by nlinarith
  constructor
  · nlinarith [Nat.mul_le_mul_left n h]
  by_cases c : n ≤ K
  · left
    have e : n*G+H ≤ F := by nlinarith
    nlinarith [Nat.mul_le_mul_left n e]
  right
  have e : F + G ≤ R := by nlinarith
  have u : 2*Q+R ≤ 2*n*R := by nlinarith [Nat.mul_le_mul_left n e]
  nlinarith [Nat.mul_le_mul_left n u]

private lemma cp {a b c : ℕ} (e : a*c+1=b*b ∨ b*b+1=a*c) : a.Coprime b := by
  have u : a.gcd b ∣ a*c := (Nat.gcd_dvd_left _ _).mul_right _
  have v : a.gcd b ∣ b*b := (Nat.gcd_dvd_right _ _).mul_right _
  apply Nat.dvd_one.mp
  rcases e with e|e
  · simpa [← e] using Nat.dvd_sub v u
  simpa [← e] using Nat.dvd_sub u v

-- A matching last quotient forces the reflected inverse to be Q itself.
private lemma criterion {n P Q F R B g j : ℕ} (hn : 2 ≤ n)
    (hB : 2 ≤ B) (hg : 0 < g) (hj : 0 < j) (hr : 0 < R) (hr' : R < Q)
    (gap : n*R < Q ∨ P < n*n*R) (p : P = n*Q+R)
    (d : P*F+1=Q*Q ∨ Q*Q+1=P*F)
    (e : n=g*j) (q : Q=g*B) (cop : (j*P).Coprime B) :
    MatchQ (j*P) B ↔ n ∣ F := by
  have hP : 2*Q < P := by have := Nat.mul_le_mul_right Q hn; omega
  have lb : n*n*B < j*P := by
    calc
      _ = j*(n*Q) := by rw [q,e]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) hj
  have hA : B < j*P := by have := Nat.mul_le_mul_right B (show 1 ≤ n*n from Nat.mul_pos (by omega) (by omega));omega
  obtain ⟨x,y,t,u,v,ht,sign,l,r,_⟩ := ends (B+1) (j*P) B hA (by omega) (by omega) cop
  rw [MatchQ,u,v,Option.some.injEq]
  have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl;simp at r;omega)
  constructor
  · intro h
    have l' : n*n ≤ t := by rw [← h]; exact (Nat.le_div_iff_mul_le (by omega)).2 lb.le
    have nx : n*g*x ≤ P := by
      apply Nat.le_of_mul_le_mul_left _ hj
      calc
        _ = n*n*x := by rw [e];ring
        _ ≤ _ := le_trans (Nat.mul_le_mul_right _ l') l
    have nx' : n*x ≤ P :=
      le_trans (Nat.mul_le_mul_right x (Nat.le_mul_of_pos_right n hg)) nx
    have ix := le_trans (Nat.mul_le_mul_right x hn) nx'
    have gp : g*Q < P := by
      have := Nat.mul_le_mul_right Q (show g ≤ n by rw [e];exact Nat.le_mul_of_pos_right g hj)
      omega
    have eg : P*F+1=B*(g*Q) ∨ B*(g*Q)+1=P*F := by rwa [show B*(g*Q)=Q*Q by rw [q];ring]
    rcases mirror (by omega : x<P) gp (Nat.mul_pos hg (by omega))
        (invMod (dvd_mul_left P j) sign) (invMod (dvd_refl P) eg) with w|w
    · have g1 : g=1 := by
        by_contra! z
        have eq : 2*Q ≤ x := by rw [w];exact Nat.mul_le_mul_right Q (by omega)
        linarith only [nx',p,hr',hn,hP,Nat.mul_le_mul_left n eq,Nat.mul_le_mul_right Q hn]
      subst g
      simp only [one_mul] at q w e
      subst j; subst x; subst B
      refine ⟨y,?_⟩
      rcases lt_trichotomy F (n*y) with ht'|ht'|ht'
      · have := Nat.mul_le_mul_left P (show F+1 ≤ n*y from ht')
        rcases d with d|d <;> rcases sign with s|s <;> linarith only [d,s,this,hP,hr,hr']
      · exact ht'
      have := Nat.mul_le_mul_left P (show n*y+1 ≤ F from ht')
      rcases d with d|d <;> rcases sign with s|s <;> linarith only [d,s,this,hP,hr,hr']
    have j1 : j=1 := by
      by_contra! z
      have : 2*g ≤ n := by rw [mul_comm,e];exact Nat.mul_le_mul_left g (by omega)
      linarith only [Nat.mul_le_mul_right Q this,w,p,ix,hr]
    subst j
    simp at e l r h
    subst g
    have xr : x=R := by omega
    subst x
    rcases gap with a|a
    · have tb : t*B ≤ P := by rw [← h]; exact Nat.div_mul_le_self _ _
      have tu : t ≤ n*n := by
        by_contra! z
        have z' := Nat.mul_le_mul_right B (show n*n+1 ≤ t from z)
        have hR : R < B := Nat.lt_of_mul_lt_mul_left (show n*R < n*B by omega)
        linarith only [congrArg (n*·) q,tb,z',hR,p]
      linarith only [Nat.mul_lt_mul_of_pos_left a (by omega : 0 < n),Nat.mul_le_mul_right R tu,r,p]
    exact False.elim (by linarith only [l,a,Nat.mul_le_mul_right R l'])
  rintro ⟨z,hz⟩
  have co : F.Coprime Q := cp (a:=F) (c:=P) (by rwa [mul_comm F P])
  have g1 : g=1 := (co.of_dvd_left (by rw [hz,e];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).eq_one_of_dvd ⟨B,q⟩
  subst g
  simp only [one_mul] at e q
  subst j; subst B
  have u' : n*P*z+1=Q*Q ∨ Q*Q+1=n*P*z := by rwa [show n*P*z=P*F by rw [hz];ring]
  have s := invMod (dvd_refl (n*P)) sign
  have w := invMod (dvd_refl (n*P)) u'
  have xq : x=Q := by
    have hx2 := le_trans (Nat.mul_le_mul_right x ht) l
    rcases mirror (by omega : x<n*P) hA (by omega) s w with eq|eq
    · exact eq
    have := Nat.le_mul_of_pos_left P (by omega : 0 < n)
    omega
  subst x
  apply Nat.div_eq_of_lt_le
  · exact l
  refine lt_of_le_of_ne r ?_
  intro eq
  have := cop.symm.eq_one_of_dvd (show Q ∣ n*P by rw [eq];exact dvd_mul_left _ _)
  omega

private abbrev U := F 0 1

private lemma un (m : ℕ) : U (m+2)=3*U (m+1)+U m := rfl

private lemma up (m : ℕ) : U m < U (m+1) := by
  induction m with
  | zero => decide
  | succ m ih => rw [un]; omega

private lemma cassini (m : ℕ) :
    U (m+2)*U m+1=U (m+1)*U (m+1) ∨ U (m+1)*U (m+1)+1=U (m+2)*U m := by
  induction m with
  | zero => exact .inl rfl
  | succ m ih =>
    rw [un (m+1)]
    have e := congrArg (· * U (m+2)) (un m)
    rcases ih with h|h
    · right;linarith only [h,e]
    left;linarith only [h,e]

private def L (n m : ℕ) := n*U (m+1)+U m

private lemma peel {l : List ℕ} (x : ℕ) (h : l ≠ []) :
    cfVal (x::l) = x + 1 / cfVal l := by
  cases l <;> simp_all [cfVal]

private lemma tail (n m : ℕ) (hn : 2 ≤ n) :
    cfVal (List.replicate (m+1) 3 ++ [n]) = (L n (m+1):ℚ)/L n m := by
  induction m with
  | zero =>
    simp [cfVal,L,U,F]
    field_simp
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,peel _ (by simp),ih,one_div_div]
    have z : 0 < L n (m+1) := by unfold L;have := up m;omega
    have e : L n (m+2) = 3 * L n (m+1)+L n m := by
      unfold L
      rw [un (m+1)]
      linear_combination (norm := ring) un m
    rw [e]
    push_cast
    field_simp

private lemma pal (n m : ℕ) (hn : 2 ≤ n) :
    (prodCF n (m+1)).headD 0 = (prodCF n (m+1)).getLastD 0 ↔ n ∣ U (m+2) := by
  let Q := L n (m+1)
  let R := L n m
  let P := n*Q+R
  let g := n.gcd Q
  let j := n/g
  let B := Q/g
  have hm := up m
  have ht := up (m+1)
  have r : 0 < R := Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) _
  have u : n < Q := by
    unfold Q L
    have := Nat.le_mul_of_pos_right n (show 0 < U (m+1+1) by omega)
    omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have nj : n=g*j := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n Q)).symm
  have qb : Q=g*B := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n Q)).symm
  have hj : 0 < j := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero] at nj
    omega
  have hb : 2 ≤ B := by
    by_contra! z
    have := Nat.mul_le_mul_left g (show B ≤ j by omega)
    omega
  have d : P*U (m+2)+1=Q*Q ∨ Q*Q+1=P*U (m+2) := by
    unfold P Q R L
    rcases cassini m with c|c
    · left;linarith only [c]
    right;linarith only [c]
  have co : (j*P).Coprime B :=
    (Nat.coprime_div_gcd_div_gcd hg).mul_left ((cp d).of_dvd_right ⟨g,by rw [mul_comm];exact qb⟩)
  obtain ⟨s,w⟩ := gap hn (by decide : 2 ≤ 3) (show 0 < U (m+1) by omega)
    hm.le (un m) (rfl : Q = _) (rfl : R = _) (rfl : P = _)
  have ha : B < j*P := by
    have := Nat.le_mul_of_pos_left P hj
    have := Nat.le_mul_of_pos_left B hg
    unfold P at *
    nlinarith
  have e : (n:ℚ) * cfVal (n :: List.replicate (m+1) 3 ++ [n]) = (↑(j*P):ℚ)/B := by
    rw [List.cons_append,peel _ (by simp),tail n m hn,one_div_div]
    change (n:ℚ) * (n+(R:ℚ)/Q) = _
    have q0 : 0 < Q := by omega
    push_cast
    field_simp
    have a : n*(n*Q+R)*B = Q*j*P := by change n*P*B = _;rw [nj,qb];ring
    exact_mod_cast a
  unfold prodCF
  rw [e]
  refine (readQ _ _ ha (by omega) co).trans ?_
  exact criterion hn hb hg hj r s w rfl d nj qb co

-- The determinant vanishes precisely when the difference of indices is a zero.
private lemma cross (n i d : ℕ) :
    n ∣ U d ↔ (U i:ZMod n)*U (i+d+1) = U (i+d)*(U (i+1):ZMod n) := by
  rw [← ZMod.natCast_eq_zero_iff]
  induction i with
  | zero => simp [show U 0=0 by rfl,show U 1=1 by rfl,eq_comm]
  | succ i ih =>
    rw [ih,Nat.succ_add,un i,un (i+d)]
    push_cast
    constructor <;> intro e <;> linear_combination -e

private lemma rank (n : ℕ) (hn : 2 ≤ n) :
    n ∣ U (h n+1) ∧ ∀ i, i < h n → ¬ n ∣ U (i+1) := by
  let S := {m : ℕ | 1 ≤ m ∧ (prodCF n m).headD 0 = (prodCF n m).getLastD 0}
  have mem (i : ℕ) : i ∈ S ↔ n ∣ U (i+1) := by
    cases i with
    | zero => simp [S,show U 1=1 by rfl,Nat.dvd_one,show n≠1 by omega]
    | succ i => simpa [S] using pal n i hn
  let : NeZero n := ⟨by omega⟩
  let f := fun i => ((U i:ZMod n),(U (i+1):ZMod n))
  have loop (i j : ℕ) (lt : i<j) (e : f i=f j) : S.Nonempty := by
    obtain ⟨d,rfl⟩ : ∃ d,j=i+(d+1) := ⟨j-i-1,by omega⟩
    refine ⟨d,(mem d).2 ((cross n i (d+1)).2 ?_)⟩
    exact congrArg₂ (·*·) (congrArg Prod.fst e) (congrArg Prod.snd e.symm)
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have ne' : S.Nonempty := (lt_or_gt_of_ne ne).elim (fun u => loop i j u e) (fun u => loop j i u e.symm)
  exact ⟨(mem _).1 (Nat.sInf_mem ne'),fun i hi z => hi.not_ge (Nat.sInf_le ((mem i).2 z))⟩


private theorem U_eq (k : ℕ) : F 0 1 k = OMA.P_oeis_a213892_c2.U 3 k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | k + 2, ih =>
      show 3 * F 0 1 (k + 1) + F 0 1 k = 3 * OMA.P_oeis_a213892_c2.U 3 (k + 1) + OMA.P_oeis_a213892_c2.U 3 k
      rw [ih (k + 1) (by omega), ih k (by omega)]

private theorem q1 : ∀ n : ℕ, IsTerm n → n.Prime := by
  rintro n ⟨hn, hh⟩
  obtain ⟨u, v⟩ := rank n hn
  rw [hh] at u v
  refine OMA.P_oeis_a213892_c2.prime_of_rank (c := 3) (by norm_num) hn ?_ ?_
  · rw [← U_eq]; exact u
  · intro i hi; rw [← U_eq]; exact v i hi

theorem OMA.solution : type_of% @OMA.S_oeis_a213892_c2.main := ⟨q1, q2⟩
