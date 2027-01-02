import OMAStatements.S_oeis_a396795_c2
import Mathlib

/-!
# A396795: existence, uniqueness and the mod 5 property of the iteration series

Part (i) is the proof on upstream main of the former edition (first proved in PR #37927 by
@Volkopat; the file on main is a later rewrite), copied with renamed namespaces into
`ParentA396795C2`. Part (ii) works exactly instead of modulo 25. The coefficient of x^j in an
iterate depends only on a(0), ..., a(j); at the top index n an r-fold iterate moves by
r (a(n) - a'(n)), so the coefficient of x^(n+1) in the product of the second and third
iterates moves by 5 (a(n) - a'(n)). This gives uniqueness over the rationals. For existence,
`sol` solves the coefficient recursion in the integers, and the former proof's congruences
`copies` and `times` show that the quantity divided by 5 at each step is divisible by 25.
-/
namespace ParentA396795C2
open OMA.S_oeis_a396795_c2 Finset

variable {a g : ℕ → ℤ} {p : ℤ} {n : ℕ}

-- Below degree n the series is the identity modulo p.
def Tangent (p : ℤ) (n : ℕ) (f : ℕ → ℤ) :=
  f 0 = 0 ∧ f 1 = 1 ∧ ∀ i, 2 ≤ i → i < n → p ∣ f i

lemma one (g : ℕ → ℤ) (m) : powSeq g 1 m = g m := by
  rw [powSeq,sum_range_succ]
  have u : ∑ i ∈ range m, g i * powSeq g 0 (m-i) = 0 := by
    refine sum_eq_zero fun i h => ?_
    rw [mem_range] at h
    simp [powSeq,show m-i ≠ 0 by omega]
  rw [u]; simp [powSeq]

lemma diagonal (h : Tangent p n g) (k m : ℕ) (l : m ≤ k) :
    powSeq g k m = if m=k then 1 else 0 := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [powSeq]
    cases m with
    | zero => simp [h.1]
    | succ m =>
      rw [sum_eq_single_of_mem 1 (by simp),h.2.1,one_mul,Nat.add_sub_cancel,ih _ (by omega)]
      · simp
      intro i hi e
      rw [mem_range] at hi
      by_cases t : i=0
      · simp [t,h.1]
      rw [ih _ (by omega),if_neg (by omega),mul_zero]

lemma off (h : Tangent p n g) (k m : ℕ) (l : k < m) (u : m ≤ n)
    (q : k=1 → m < n) : p ∣ powSeq g k m := by
  induction k generalizing m with
  | zero => simp [powSeq,show m≠0 by omega]
  | succ k ih =>
    rw [powSeq]
    apply Finset.dvd_sum
    intro i hi
    rw [mem_range] at hi
    by_cases e : i=0
    · simp [e,h.1]
    by_cases b : i=1
    · exact dvd_mul_of_dvd_right (ih _ (by omega) (by omega) (by omega)) _
    by_cases c : i=m
    · rw [c,Nat.sub_self,diagonal h k _ (by omega)]
      split
      · exact dvd_mul_of_dvd_left (h.2.2 _ (by omega) (by omega)) _
      simp
    exact dvd_mul_of_dvd_left (h.2.2 _ (by omega) (by omega)) _

-- Only the linear and top terms survive modulo p².
lemma ends (f : ℕ → ℤ) (hn : 2 ≤ n) (h : ∀ i, i < n → i≠1 → p*p ∣ f i) :
    (∑ i ∈ range (n+1), f i) ≡ f 1 + f n [ZMOD p*p] := by
  rw [sum_range_succ]
  exact (Int.sum_modEq_single (by simp [show 1<n by omega])
    (fun i hi e => Int.modEq_zero_iff_dvd.mpr (h i (mem_range.mp hi) e))).add_right _

lemma addComp (f : Tangent p n a) (h : Tangent p n g) (m : ℕ) (l : 2 ≤ m) (u : m ≤ n) :
    comp a g m ≡ g m + a m [ZMOD p*p] := by
  have e := ends (p:=p) (fun k => a k * powSeq g k m) l (by
    intro i hi t
    by_cases z : i=0
    · simp [z,f.1]
    exact mul_dvd_mul (f.2.2 i (by omega) (by omega)) (off h i m hi u (by omega)))
  simpa [comp,one,diagonal h m m le_rfl,f.2.1] using e

lemma copies (f : Tangent p n a) (hn : 2 ≤ n) (k : ℕ) :
    Tangent p n (iterComp a k) ∧ iterComp a k n ≡ (k:ℤ)*a n [ZMOD p*p] := by
  induction k with
  | zero =>
    simp [Tangent,iterComp,show n≠1 by omega]
    intro i l u
    simp [show i≠1 by omega]
  | succ k ih =>
    obtain ⟨g,e⟩ := ih
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · simp [iterComp,comp,f.1]
    · simp [iterComp,comp,sum_range_succ,f.1,f.2.1,one,g.2.1]
    · intro i l u
      rw [iterComp]
      exact ((addComp f g i l u.le).of_dvd (dvd_mul_right p p)).dvd_iff.mpr
        (dvd_add (g.2.2 _ l u) (f.2.2 _ l u))
    rw [iterComp,Nat.cast_succ,add_mul,one_mul]
    exact (addComp f g n hn le_rfl).trans (e.add_right _)

lemma times (f : Tangent p n a) (g' : Tangent p n g) (hn : 2 ≤ n) :
    mulSeq a g (n+1) ≡ g n + a n [ZMOD p*p] := by
  rw [mulSeq,sum_range_succ,Nat.sub_self,g'.1,mul_zero,add_zero]
  have e := ends (p:=p) (fun i => a i*g (n+1-i)) hn (by
    intro i hi t
    by_cases z : i=0
    · simp [z,f.1]
    exact mul_dvd_mul (f.2.2 i (by omega) hi) (g'.2.2 _ (by omega) (by omega)))
  simpa [f.2.1,g'.2.1] using e

theorem parent_part : ∀ a : ℕ → ℤ, a 0 = 0 → a 1 = 1 →
      (∀ n : ℕ, mulSeq (iterComp a 2) (iterComp a 3) n =
        (if n = 2 then 1 else 0) + (if n = 3 then 25 else 0)) →
      ∀ n : ℕ, 2 ≤ n → a n ≡ 0 [ZMOD 5] := by
  intro a h₀ h₁ h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have f : Tangent 5 n a :=
      ⟨h₀,h₁,fun i l u => Int.modEq_zero_iff_dvd.mp (ih i u l)⟩
    obtain ⟨g,e⟩ := copies f hn 2
    obtain ⟨j,t⟩ := copies f hn 3
    have r := (times g j hn).trans (t.add e)
    rw [h,if_neg (by omega)] at r
    unfold Int.ModEq at r ⊢
    split at r <;> norm_num at r <;> omega

end ParentA396795C2

namespace SeriesA396795C2
open OMA.S_oeis_a396795_c2 Finset

section Ring
variable {R : Type*} [CommRing R]

lemma pow_loc {g g' : ℕ → R} {N : ℕ} (h : ∀ i ≤ N, g i = g' i) :
    ∀ k j, j ≤ N → powSeq g k j = powSeq g' k j := by
  intro k
  induction k with
  | zero => intro j _; rfl
  | succ k ih =>
    intro j hj
    simp only [powSeq]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [h i (by omega), ih (j - i) (by omega)]

lemma comp_loc {f f' g g' : ℕ → R} {N : ℕ} (hf : ∀ i ≤ N, f i = f' i)
    (hg : ∀ i ≤ N, g i = g' i) (j : ℕ) (hj : j ≤ N) : comp f g j = comp f' g' j := by
  unfold comp
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [hf k (by omega), pow_loc hg k j hj]

lemma iter_loc {f f' : ℕ → R} {N : ℕ} (hf : ∀ i ≤ N, f i = f' i) :
    ∀ r j, j ≤ N → iterComp f r j = iterComp f' r j := by
  intro r
  induction r with
  | zero => intro j _; rfl
  | succ r ih =>
    intro j hj
    simp only [iterComp]
    exact comp_loc hf (fun i hi => ih i hi) j hj

lemma pow_zero_lt {g : ℕ → R} (h0 : g 0 = 0) : ∀ k j, j < k → powSeq g k j = 0 := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    simp only [powSeq]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    by_cases e : i = 0
    · simp [e, h0]
    · rw [ih (j - i) (by omega), mul_zero]

lemma pow_one' (g : ℕ → R) (j : ℕ) : powSeq g 1 j = g j := by
  simp only [powSeq]
  rw [sum_eq_single j]
  · simp
  · intro i hi e
    rw [mem_range] at hi
    simp [show j - i ≠ 0 by omega]
  · simp

lemma pow_diag {g : ℕ → R} (h0 : g 0 = 0) (h1 : g 1 = 1) : ∀ k, powSeq g k k = 1 := by
  intro k
  induction k with
  | zero => simp [powSeq]
  | succ k ih =>
    simp only [powSeq]
    rw [sum_eq_single 1]
    · simp [h1, ih]
    · intro i hi e
      rw [mem_range] at hi
      by_cases z : i = 0
      · simp [z, h0]
      · rw [pow_zero_lt h0 k (k + 1 - i) (by omega), mul_zero]
    · intro h
      simp at h

lemma pow_top {g g' : ℕ → R} {n : ℕ} (h : ∀ i < n, g i = g' i) (h0 : g 0 = 0)
    (h0' : g' 0 = 0) (k : ℕ) (hk : 2 ≤ k) : powSeq g k n = powSeq g' k n := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [powSeq]
  rw [sum_range_succ, sum_range_succ, Nat.sub_self, pow_zero_lt h0 k 0 (by omega),
    pow_zero_lt h0' k 0 (by omega), mul_zero, mul_zero]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  by_cases z : i = 0
  · simp [z, h0, h0']
  · rw [h i hi, pow_loc (N := n - 1) (fun j hj => h j (by omega)) k (n - i) (by omega)]

lemma iter_zero {f : ℕ → R} (h0 : f 0 = 0) : ∀ r, iterComp f r 0 = 0 := by
  intro r
  cases r with
  | zero => simp [iterComp]
  | succ r => simp [iterComp, comp, h0]

lemma iter_one (f : ℕ → R) : ∀ r, iterComp f r 1 = f 1 ^ r := by
  intro r
  induction r with
  | zero => simp [iterComp]
  | succ r ih =>
    simp only [iterComp, comp, sum_range_succ, sum_range_zero, zero_add, pow_one', ih]
    simp [powSeq, pow_succ, mul_comm]

lemma iter_top {f f' : ℕ → R} {n : ℕ} (hn : 2 ≤ n) (h : ∀ i < n, f i = f' i)
    (h0 : f 0 = 0) (h0' : f' 0 = 0) (h1 : f 1 = 1) (h1' : f' 1 = 1) :
    ∀ r : ℕ, iterComp f r n - iterComp f' r n = (r : R) * (f n - f' n) := by
  intro r
  induction r with
  | zero => simp [iterComp, show n ≠ 1 by omega]
  | succ r ih =>
    have hG : ∀ i < n, iterComp f r i = iterComp f' r i := fun i hi =>
      iter_loc (N := n - 1) (fun j hj => h j (by omega)) r i (by omega)
    have G0 : iterComp f r 0 = 0 := iter_zero h0 r
    have G0' : iterComp f' r 0 = 0 := iter_zero h0' r
    have G1 : iterComp f r 1 = 1 := by simp [iter_one, h1]
    have G1' : iterComp f' r 1 = 1 := by simp [iter_one, h1']
    have key : ∀ k ∈ range n, f k * powSeq (iterComp f r) k n - f' k * powSeq (iterComp f' r) k n
        = if k = 1 then (r : R) * (f n - f' n) else 0 := by
      intro k hk
      rw [mem_range] at hk
      by_cases k1 : k = 1
      · subst k1
        rw [if_pos rfl, pow_one', pow_one', h1, h1', one_mul, one_mul, ih]
      rw [if_neg k1]
      by_cases k0 : k = 0
      · subst k0
        simp [powSeq, show n ≠ 0 by omega]
      rw [h k hk, pow_top hG G0 G0' k (by omega), sub_self]
    have hs : ∑ k ∈ range n, f k * powSeq (iterComp f r) k n -
        ∑ k ∈ range n, f' k * powSeq (iterComp f' r) k n = (r : R) * (f n - f' n) := by
      rw [← sum_sub_distrib, sum_congr rfl key, sum_ite_eq']
      simp [show 1 < n by omega]
    simp only [iterComp, comp]
    rw [sum_range_succ, sum_range_succ, pow_diag G0 G1, pow_diag G0' G1']
    push_cast
    linear_combination hs

lemma mul_top {u u' v v' : ℕ → R} {n : ℕ} (hn : 2 ≤ n) (hu : ∀ i < n, u i = u' i)
    (hv : ∀ i < n, v i = v' i) (u0 : u 0 = 0) (u0' : u' 0 = 0) (v0 : v 0 = 0)
    (v0' : v' 0 = 0) (u1 : u 1 = 1) (u1' : u' 1 = 1) (v1 : v 1 = 1) (v1' : v' 1 = 1) :
    mulSeq u v (n + 1) - mulSeq u' v' (n + 1) = (u n - u' n) + (v n - v' n) := by
  unfold mulSeq
  rw [← sum_sub_distrib, sum_eq_add 1 n (by omega)]
  · rw [show n + 1 - 1 = n by omega, show n + 1 - n = 1 by omega, u1, u1', v1, v1']
    ring
  · intro c hc hne
    rw [mem_range] at hc
    by_cases c0 : c = 0
    · simp [c0, u0, u0']
    by_cases cn : c = n + 1
    · simp [cn, v0, v0']
    rw [hu c (by omega), hv (n + 1 - c) (by omega), sub_self]
  · intro h; simp at h
  · intro h; simp at h

lemma pow_map {S : Type*} [CommRing S] (φ : R →+* S) (g : ℕ → R) :
    ∀ k j, powSeq (fun i => φ (g i)) k j = φ (powSeq g k j) := by
  intro k
  induction k with
  | zero => intro j; simp only [powSeq]; split_ifs <;> simp
  | succ k ih => intro j; simp [powSeq, map_sum, map_mul, ih]

lemma iter_map {S : Type*} [CommRing S] (φ : R →+* S) (f : ℕ → R) :
    ∀ r j, iterComp (fun i => φ (f i)) r j = φ (iterComp f r j) := by
  intro r
  induction r with
  | zero => intro j; simp only [iterComp]; split_ifs <;> simp
  | succ r ih =>
    intro j
    have e : iterComp (fun i => φ (f i)) r = fun i => φ (iterComp f r i) := funext (ih ·)
    simp only [iterComp, comp, e, pow_map, map_sum, map_mul]

lemma mul_map {S : Type*} [CommRing S] (φ : R →+* S) (u v : ℕ → R) (j : ℕ) :
    mulSeq (fun i => φ (u i)) (fun i => φ (v i)) j = φ (mulSeq u v j) := by
  simp [mulSeq, map_sum, map_mul]

end Ring

/-- Right-hand side x^2 + 25 x^3. -/
def rhs (n : ℕ) : ℤ := (if n = 2 then 1 else 0) + (if n = 3 then 25 else 0)

/-- The coefficient recursion: a(n) is fixed by the coefficient of x^(n+1). -/
def sol (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n = 1 then 1 else
    (rhs (n + 1) - mulSeq (iterComp (fun i => if _h : i < n then sol i else 0) 2)
      (iterComp (fun i => if _h : i < n then sol i else 0) 3) (n + 1)) / 5
termination_by n

/-- Truncation of `sol` below `n`. -/
def tr (n : ℕ) : ℕ → ℤ := fun i => if i < n then sol i else 0

/-- The quantity divided by 5 at step n. -/
def D (n : ℕ) : ℤ := rhs (n + 1) - mulSeq (iterComp (tr n) 2) (iterComp (tr n) 3) (n + 1)

lemma sol_eq (n : ℕ) : sol n = if n = 0 then 0 else if n = 1 then 1 else D n / 5 := by
  rw [sol]
  simp only [dite_eq_ite]
  rfl

lemma sol0 : sol 0 = 0 := by rw [sol_eq]; simp

lemma sol1 : sol 1 = 1 := by rw [sol_eq]; simp

lemma sol_n {n : ℕ} (hn : 2 ≤ n) : sol n = D n / 5 := by
  rw [sol_eq, if_neg (by omega), if_neg (by omega)]

lemma tr_lt {n i : ℕ} (h : i < n) : tr n i = sol i := by simp [tr, h]

lemma tr_self (n : ℕ) : tr n n = 0 := by simp [tr]

lemma tr0 {n : ℕ} (hn : 2 ≤ n) : tr n 0 = 0 := by rw [tr_lt (by omega), sol0]

lemma tr1 {n : ℕ} (hn : 2 ≤ n) : tr n 1 = 1 := by rw [tr_lt (by omega), sol1]

lemma M_diff {n : ℕ} (hn : 2 ≤ n) :
    mulSeq (iterComp sol 2) (iterComp sol 3) (n + 1) =
      mulSeq (iterComp (tr n) 2) (iterComp (tr n) 3) (n + 1) + 5 * sol n := by
  have ag : ∀ i < n, sol i = tr n i := fun i hi => (tr_lt hi).symm
  have agl : ∀ i ≤ n - 1, sol i = tr n i := fun i hi => ag i (by omega)
  have hu : ∀ r, ∀ i < n, iterComp sol r i = iterComp (tr n) r i := fun r i hi =>
    iter_loc agl r i (by omega)
  have t2 := iter_top hn ag sol0 (tr0 hn) sol1 (tr1 hn) 2
  have t3 := iter_top hn ag sol0 (tr0 hn) sol1 (tr1 hn) 3
  have m := mul_top hn (hu 2) (hu 3) (iter_zero sol0 2) (iter_zero (tr0 hn) 2)
    (iter_zero sol0 3) (iter_zero (tr0 hn) 3) (by simp [iter_one, sol1])
    (by simp [iter_one, tr1 hn]) (by simp [iter_one, sol1]) (by simp [iter_one, tr1 hn])
  rw [tr_self] at t2 t3
  push_cast at t2 t3
  linear_combination m + t2 + t3

lemma key25 : ∀ n, 2 ≤ n → 25 ∣ D n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have f : ParentA396795C2.Tangent 5 n (tr n) := by
      refine ⟨tr0 hn, tr1 hn, fun i h2 hi => ?_⟩
      rw [tr_lt hi, sol_n h2]
      obtain ⟨c, hc⟩ := ih i hi h2
      rw [hc]
      exact ⟨c, by omega⟩
    obtain ⟨g, e⟩ := ParentA396795C2.copies f hn 2
    obtain ⟨j, t⟩ := ParentA396795C2.copies f hn 3
    have r := (ParentA396795C2.times g j hn).trans (t.add e)
    rw [tr_self] at r
    have r' := r.dvd
    simp only [mul_zero, add_zero, zero_sub] at r'
    have hr : 25 ∣ rhs (n + 1) := by
      unfold rhs
      split_ifs <;> omega
    unfold D
    have h25 : (5 : ℤ) * 5 = 25 := by norm_num
    rw [h25, dvd_neg] at r'
    exact dvd_sub hr r'

lemma sol_all (m : ℕ) : mulSeq (iterComp sol 2) (iterComp sol 3) m = rhs m := by
  rcases Nat.lt_or_ge m 3 with hm | hm
  · interval_cases m <;>
      simp [mulSeq, sum_range_succ, iter_zero sol0, iter_one, sol1, rhs]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 2 ≤ n := by omega
  rw [M_diff hn, sol_n hn, Int.mul_ediv_cancel' (dvd_trans ⟨5, by norm_num⟩ (key25 n hn))]
  unfold D
  ring

lemma uniq (b : ℕ → ℚ) (b0 : b 0 = 0)
    (hb : ∀ n : ℕ, mulSeq (iterComp b 2) (iterComp b 3) n =
      (if n = 2 then 1 else 0) + (if n = 3 then 25 else 0)) :
    ∀ n : ℕ, b n = (sol n : ℚ) := by
  set c : ℕ → ℚ := fun i => (sol i : ℚ) with hc
  have c0 : c 0 = 0 := by simp [hc, sol0]
  have c1 : c 1 = 1 := by simp [hc, sol1]
  have hcq : ∀ m, mulSeq (iterComp c 2) (iterComp c 3) m =
      (if m = 2 then 1 else 0) + (if m = 3 then 25 else 0) := by
    intro m
    have e2 : iterComp c 2 = fun i => (Int.castRingHom ℚ) (iterComp sol 2 i) :=
      funext (iter_map (Int.castRingHom ℚ) sol 2)
    have e3 : iterComp c 3 = fun i => (Int.castRingHom ℚ) (iterComp sol 3 i) :=
      funext (iter_map (Int.castRingHom ℚ) sol 3)
    rw [e2, e3, mul_map, sol_all]
    simp only [rhs, eq_intCast]
    split_ifs <;> norm_num
  have b1 : b 1 = 1 := by
    have h2 := hb 2
    simp [mulSeq, sum_range_succ, iter_zero b0, iter_one] at h2
    have h5 : b 1 ^ 5 = 1 ^ 5 := by rw [one_pow, ← h2]; ring
    exact (Odd.pow_inj (by decide : Odd 5)).mp h5
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [b0]; exact c0.symm
      · rw [b1]; exact c1.symm
    have ag : ∀ i < n, b i = c i := ih
    have agl : ∀ i ≤ n - 1, b i = c i := fun i hi => ag i (by omega)
    have hu : ∀ r, ∀ i < n, iterComp b r i = iterComp c r i := fun r i hi =>
      iter_loc agl r i (by omega)
    have t2 := iter_top hn ag b0 c0 b1 c1 2
    have t3 := iter_top hn ag b0 c0 b1 c1 3
    have m := mul_top hn (hu 2) (hu 3) (iter_zero b0 2) (iter_zero c0 2)
      (iter_zero b0 3) (iter_zero c0 3) (by simp [iter_one, b1])
      (by simp [iter_one, c1]) (by simp [iter_one, b1]) (by simp [iter_one, c1])
    rw [hb, hcq, sub_self] at m
    push_cast at t2 t3
    have : b n - c n = 0 := by linear_combination (-(t2 + t3 + m)) / 5
    have := sub_eq_zero.mp this
    simpa [hc] using this

end SeriesA396795C2

open SeriesA396795C2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a396795_c2.main := by
  refine ⟨ParentA396795C2.parent_part, sol, sol0, sol1, fun n => ?_, uniq⟩
  rw [sol_all]
  rfl
