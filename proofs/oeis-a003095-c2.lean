import OMAStatements.S_oeis_a003095_c2

/-! Peter Bala's period conjectures, first proved here in #10759.
Builds on shortenings #58003 and #153274. David L. Harden also used the
difference of squares in his proof linked from the OEIS entry.
The argument below gives the exact first return criterion at every index
for every positive shift, simultaneously for all powers of two and five. -/

open OMA.S_oeis_a003095_c2

namespace Orbit

private lemma increasing : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  change a n < a n ^ 2 + 1
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (a n)]

private lemma residues (n : ℕ) :
    a n % 8 = (if n = 0 then 0 else if n = 1 then 1 else if n%2 = 0 then 2 else 5) ∧
    a n % 25 = (if n = 0 then 0 else if n%3 = 0 then 5 else n%3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h,g⟩ := ih
    constructor
    · change (a n ^ 2 + 1) % 8 = _
      rw [Nat.add_mod, Nat.pow_mod, h]
      split_ifs <;> omega
    · change (a n ^ 2 + 1) % 25 = _
      rw [Nat.add_mod, Nat.pow_mod, g]
      have : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
      rcases this with h|h|h <;> simp [h] <;> split_ifs <;> omega

private abbrev Bases (p d : ℕ) := (p = 2 ∧ d = 2) ∨ (p = 5 ∧ d = 3)

def precision (p n : ℕ) := if p = 2 then 1+n+(n-1)/2 else 1+(n+2)/3

private lemma prime {p d} (h : Bases p d) : Nat.Prime p := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

private lemma order {p x e : ℕ} (hp : Nat.Prime p)
    (lo : p^e ∣ x) (hi : ¬ p^(e+1) ∣ x) : x.factorization p = e := by
  have hx : x ≠ 0 := fun h => hi (h ▸ dvd_zero _)
  rw [hp.pow_dvd_iff_le_factorization hx] at lo hi
  omega

private lemma exactOrder {p d q : ℕ} (h : Bases p d) (hq : 0 < q) (hd : d ∣ q) (n : ℕ) :
    (a (n+q) - a n).factorization p = precision p n := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, a, Nat.sub_zero]
    obtain ⟨h₂,h₅⟩ := residues q
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change (a q).factorization 2 = 1
      apply order (by decide) <;> norm_num1 <;> split_ifs at h₂ <;> omega
    · change (a q).factorization 5 = 1
      apply order (by decide) <;> norm_num1 <;> split_ifs at h₅ <;> omega
  | succ n ih =>
    have lt := increasing (show n < n+q by omega)
    let x := a (n+q) + a n
    have step : a (n+1+q) - a (n+1) = (a (n+q) - a n)*x := by
      rw [show n+1+q = (n+q)+1 by omega]
      change (a (n+q)^2+1) - (a n^2+1) = _ * (a (n+q)+a n)
      rw [Nat.add_sub_add_right, Nat.sq_sub_sq, mul_comm]
    rw [step, Nat.factorization_mul (by omega) (show x ≠ 0 by dsimp [x]; omega),
      Finsupp.add_apply, ih]
    let e := if p=2 then (if n=0 ∨ n%2=1 then 1 else 2) else (if n%3=0 then 1 else 0)
    have val : x.factorization p = e := by
      clear step ih lt
      dsimp [x,e]
      obtain ⟨h₂,h₅⟩ := residues n
      obtain ⟨g₂,g₅⟩ := residues (n+q)
      have nz : n+q ≠ 0 := by omega
      have same : (n+q)%d = n%d := by simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [if_neg nz, same] at g₂
        clear h₅ g₅
        apply order (by decide)
        all_goals split_ifs at * <;> norm_num1 <;> omega
      · rw [if_neg nz, same] at g₅
        clear h₂ g₂
        apply order (by decide)
        all_goals
          rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with r|r|r <;>
            simp [r] at h₅ g₅ ⊢ <;> split_ifs at h₅ <;> omega
    rw [val]
    dsimp [e, precision]
    split_ifs <;> omega

theorem collision {p d q k : ℕ} (h : Bases p d) (hq : 0 < q) (hk : 0 < k) (n : ℕ) :
    a (n+q) ≡ a n [MOD p^k] ↔ d ∣ q ∧ k ≤ precision p n := by
  have lt := increasing (show n<n+q by omega)
  by_cases hd : d ∣ q
  · rw [and_iff_right hd, Nat.ModEq.comm, Nat.modEq_iff_dvd' lt.le,
      (prime h).pow_dvd_iff_le_factorization (by omega), exactOrder h hq hd]
  · simp only [hd, false_and, iff_false]
    intro he
    have eq := he.of_dvd (dvd_pow_self p hk.ne')
    obtain ⟨h₂,h₅⟩ := residues n
    obtain ⟨g₂,g₅⟩ := residues (n+q)
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change _ % 2 = _ % 2 at eq
      clear h₅ g₅
      split_ifs at * <;> omega
    · change _ % 5 = _ % 5 at eq
      clear h₂ g₂
      split_ifs at * <;> omega

/-- First index on the cycle modulo the product of positive powers of two and five. -/
def start (i j : ℕ) := max (if i ≤ 1 then 0 else (2*i+1)/3) (3*j-5)

theorem mixedCollision {i j q : ℕ} (hi : 0 < i) (hj : 0 < j) (hq : 0 < q) (n : ℕ) :
    a (n+q) ≡ a n [MOD 2^i*5^j] ↔ 6 ∣ q ∧ start i j ≤ n := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 5).pow _ _),
    collision (Or.inl ⟨rfl,rfl⟩) hq hi, collision (Or.inr ⟨rfl,rfl⟩) hq hj]
  simp only [start, max_le_iff, precision, if_true, show ¬ (5:ℕ)=2 by decide, if_false]
  split_ifs <;> omega

private lemma twoSix (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : HasEventualPeriod (2^i*5^j) 6 := by
  constructor
  · exact ⟨start i j, fun n hn => (mixedCollision hi hj (by decide) n).2 ⟨dvd_refl _,hn⟩⟩
  · rintro q hq h6 ⟨n,hn⟩
    have := ((mixedCollision hi hj hq n).1 (hn n le_rfl)).1
    omega

end Orbit


namespace Orbit

open Orbit in
theorem partOne : ∀ k : ℕ, 0 < k →
    HasEventualPeriod (2 ^ k) 2 ∧ HasEventualPeriod (10 ^ k) 6 ∧
      HasEventualPeriod (20 ^ k) 6 := by
  intro k hk
  refine ⟨⟨⟨k, fun n hn => (collision (Or.inl ⟨rfl,rfl⟩) (by decide : 0 < 2) hk n).2
    ⟨dvd_refl _, by simp [precision]; omega⟩⟩, ?_⟩, ?_, ?_⟩
  · rintro q hq h2 ⟨n,hn⟩
    have := ((collision (Or.inl ⟨rfl,rfl⟩) hq hk n).1 (hn n le_rfl)).1
    omega
  · simpa [← mul_pow] using twoSix k k hk hk
  · simpa [pow_mul, ← mul_pow] using twoSix (2*k) k (by omega) hk

/-! Conjecture 4. Six steps past index 3k-5 fix the residue modulo 10^k (mixedCollision),
and 6 * (k / 2) + 1 is past that index. -/

lemma stepSix (k n i : ℕ) (hi : 1 ≤ i) (hn : k / 2 ≤ n) :
    a (6 * (n + 1) + i) % 10 ^ k = a (6 * n + i) % 10 ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.mod_one]
  have h := (mixedCollision hk hk (by decide : 0 < 6) (6 * n + i)).2
    ⟨dvd_refl _, by simp only [start]; split_ifs <;> omega⟩
  rw [← mul_pow] at h
  have e : 6 * (n + 1) + i = 6 * n + i + 6 := by ring
  rw [e]; exact h

lemma stable (k i : ℕ) (hi : 1 ≤ i) (n : ℕ) (hn : k / 2 ≤ n) :
    a (6 * n + i) % 10 ^ k = a (6 * (k / 2) + i) % 10 ^ k := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [stepSix k n i hi hn, ih]

/-- The residue of `a` modulo `M`, computed step by step. -/
def itMod (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (itMod M n ^ 2 + 1) % M

lemma sqmod (x M : ℕ) : ((x % M) ^ 2 + 1) % M = (x ^ 2 + 1) % M := by
  rw [Nat.add_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.add_mod]

lemma a_mod (M n : ℕ) : a n % M = itMod M n := by
  induction n with
  | zero => simp [a, itMod]
  | succ n ih =>
    change (a n ^ 2 + 1) % M = (itMod M n ^ 2 + 1) % M
    rw [← ih, sqmod]

/-- The cycle: the `j`-th number has first `k` digits `a (6 * (k / 2) + j + 1) mod 10 ^ k`. -/
def cyc (j : Fin 6) : TenAdic where
  r k := a (6 * (k / 2) + (j.val + 1)) % 10 ^ k
  lt k := Nat.mod_lt _ (by positivity)
  compat k := by
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (Nat.le_succ k))]
    exact stable k _ (by omega) _ (by omega)

lemma cyc_isCycle : IsCycle cyc := by
  intro j k
  simp only [cyc]
  rw [sqmod]
  have h1 : (a (6 * (k / 2) + (j.val + 1)) ^ 2 + 1) = a (6 * (k / 2) + (j.val + 2)) := rfl
  rw [h1]
  fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · show a (6 * (k / 2) + 7) % 10 ^ k = a (6 * (k / 2) + 1) % 10 ^ k
    have := stepSix k (k / 2) 1 le_rfl le_rfl
    rw [show 6 * (k / 2 + 1) + 1 = 6 * (k / 2) + 7 by ring] at this
    exact this

lemma cyc_suffix (j : Fin 6) : (cyc j).r 10 = suffix j := by
  simp only [cyc]
  rw [a_mod]
  fin_cases j <;> decide

/-! Uniqueness: a 10-adic fixed point of six steps of x ↦ x ^ 2 + 1 is fixed by its last
digit, since six steps multiply a difference by a product divisible by 10. -/

lemma r_mod (x : TenAdic) (k t : ℕ) : x.r (k + t) % 10 ^ k = x.r k := by
  induction t with
  | zero => exact Nat.mod_eq_of_lt (x.lt k)
  | succ t ih =>
    rw [← ih, ← x.compat (k + t), Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (Nat.le_add_right k t))]
    rfl

/-- One step `t ↦ t ^ 2 + 1` on the integers. -/
def F (t : ℤ) : ℤ := t ^ 2 + 1

lemma F_modEq {m u v : ℤ} (h : u ≡ v [ZMOD m]) (s : ℕ) : F^[s] u ≡ F^[s] v [ZMOD m] := by
  induction s with
  | zero => exact h
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ih.pow 2).add_right 1

lemma cycle_fix (y : Fin 6 → TenAdic) (hy : IsCycle y) (j : Fin 6) (K : ℕ) :
    ((y j).r K : ℤ) ≡ F^[6] ((y j).r K) [ZMOD 10 ^ K] := by
  have step : ∀ t : Fin 6, ((y (t + 1)).r K : ℤ) ≡ F ((y t).r K) [ZMOD 10 ^ K] := by
    intro t
    rw [← hy t K]
    have := Int.emod_emod_of_dvd ((((y t).r K : ℕ) : ℤ) ^ 2 + 1) (dvd_refl ((10 : ℤ) ^ K))
    unfold Int.ModEq F
    push_cast
    exact this
  have gen : ∀ s : ℕ, ((y ((fun t : Fin 6 => t + 1)^[s] j)).r K : ℤ) ≡
      F^[s] ((y j).r K) [ZMOD 10 ^ K] := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (step _).trans ((ih.pow 2).add_right 1)
  have := gen 6
  have e : (fun t : Fin 6 => t + 1)^[6] j = j := by fin_cases j <;> rfl
  rw [e] at this
  exact this

lemma F_diff (u v : ℤ) (s : ℕ) :
    F^[s] u - F^[s] v = (u - v) * ∏ t ∈ Finset.range s, (F^[t] u + F^[t] v) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Finset.prod_range_succ,
      ← mul_assoc, ← ih]
    unfold F; ring

lemma prod_ten : ∀ w : ZMod 10,
    ∏ t ∈ Finset.range 6, ((fun z : ZMod 10 => z ^ 2 + 1)^[t] w +
      (fun z : ZMod 10 => z ^ 2 + 1)^[t] w) = 0 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  decide

lemma cast_iter (u : ℤ) (t : ℕ) :
    ((F^[t] u : ℤ) : ZMod 10) = (fun z : ZMod 10 => z ^ 2 + 1)^[t] (u : ZMod 10) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    unfold F; push_cast; ring

lemma ten_dvd_prod (u v : ℤ) (h : u ≡ v [ZMOD 10]) :
    (10 : ℤ) ∣ ∏ t ∈ Finset.range 6, (F^[t] u + F^[t] v) := by
  rw [show (10 : ℤ) = ((10 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hv : (v : ZMod 10) = (u : ZMod 10) := ((ZMod.intCast_eq_intCast_iff _ _ _).2 h).symm
  simp only [cast_iter, hv]
  exact prod_ten _

lemma contract (u v : ℤ) (K : ℕ) (hK : 1 ≤ K) (h1 : u ≡ v [ZMOD 10])
    (hu : u ≡ F^[6] u [ZMOD 10 ^ K]) (hv : v ≡ F^[6] v [ZMOD 10 ^ K]) :
    u ≡ v [ZMOD 10 ^ K] := by
  have key : ∀ j, 1 ≤ j → j ≤ K → (10 : ℤ) ^ j ∣ u - v := by
    intro j hj hjK
    induction j, hj using Nat.le_induction with
    | base => simpa using Int.ModEq.dvd h1.symm
    | succ j hj ih =>
      have d := ih (by omega)
      have hd : (10 : ℤ) ^ (j + 1) ∣ F^[6] u - F^[6] v := by
        rw [F_diff, pow_succ]
        exact mul_dvd_mul d (ten_dvd_prod u v h1)
      have hm : (10 : ℤ) ^ (j + 1) ∣ (u - v) - (F^[6] u - F^[6] v) := by
        have : (10 : ℤ) ^ K ∣ (u - v) - (F^[6] u - F^[6] v) := by
          have a1 := (Int.ModEq.dvd hu.symm)
          have a2 := (Int.ModEq.dvd hv.symm)
          have := dvd_sub a1 a2
          rw [show u - F^[6] u - (v - F^[6] v) = (u - v) - (F^[6] u - F^[6] v) by ring] at this
          exact this
        exact (pow_dvd_pow 10 hjK).trans this
      have := dvd_add hm hd
      rwa [sub_add_cancel] at this
  exact ((Int.modEq_iff_dvd).2 (key K hK le_rfl)).symm

lemma tenAdic_ext {u v : TenAdic} (h : ∀ k, u.r k = v.r k) : u = v := by
  cases u; cases v; congr; funext k; exact h k

lemma unique (x y : Fin 6 → TenAdic) (hx : IsCycle x) (hy : IsCycle y) (i j : Fin 6)
    (h : (y i).r 10 = (x j).r 10) : y i = x j := by
  apply tenAdic_ext
  intro K
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have := (y i).lt 0; have := (x j).lt 0; simp only [pow_zero] at *; omega
  have h1 : ∀ z : TenAdic, z.r K % 10 = z.r 10 % 10 := by
    intro z
    have e1 : z.r K % 10 = z.r 1 := by
      have := r_mod z 1 (K - 1)
      rwa [show 1 + (K - 1) = K by omega, pow_one] at this
    have e2 : z.r 10 % 10 = z.r 1 := by simpa using r_mod z 1 9
    rw [e1, e2]
  have c1 : ((y i).r K : ℤ) ≡ ((x j).r K : ℤ) [ZMOD 10] := by
    have := h1 (y i); rw [h, ← h1 (x j)] at this
    have := congrArg (fun n : ℕ => (n : ℤ)) this
    unfold Int.ModEq
    push_cast at this
    exact this
  have := contract _ _ K hK c1 (cycle_fix y hy i K) (cycle_fix x hx j K)
  have e := Int.ModEq.eq this
  have l1 := (y i).lt K; have l2 := (x j).lt K
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l1),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l2)] at e
  exact_mod_cast e

end Orbit

open Orbit in
theorem OMA.solution : type_of% @OMA.S_oeis_a003095_c2.main := by
  refine ⟨partOne, ?_, cyc, cyc_isCycle, cyc_suffix, ?_, ?_⟩
  · intro k _ i hi _ n m hn hm
    rw [stable k i hi n hn, stable k i hi m hm]
  · intro j y hy h
    exact unique cyc y cyc_isCycle hy 0 j (by rw [h, cyc_suffix])
  · intro k _ j n hn
    exact stable k _ (by omega) n hn
