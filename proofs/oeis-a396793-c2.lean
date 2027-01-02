import OMAStatements.S_oeis_a396793_c2
import Mathlib

/-!
Proof of the A396793 edition.
(i) is the merged parent proof (credited on the site to @Volkopat, PR #46812 of
lefttosolve2/open-math-agents, the latest credit record), copied verbatim inside the namespace
`A396793c2Proof` (only its `open` line names the edition's namespace, its import lines are
dropped, and its final theorem is stated as `parent_main`). Its lemmas `copies` and `times`
(modulo p*p, the series is the identity below degree n) are reused below for the divisibility
step of (ii).
(ii) existence and (iii) uniqueness are this edition's own, in `A396793c2Claim`: the exact locality
lemma `E_diff` (coefficient n+1 of A(x) * A(A(x)) is 3*a(n) plus a function of a(0..n-1)) gives
the recursion a(n) = (c(n+1) - E(truncation)) / 3, and the parent's congruences show that the
numerator is divisible by 9, so the recursion stays in the integers.
-/

namespace A396793c2Proof

open OMA.S_oeis_a396793_c2 Finset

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

theorem parent_main :
    ∀ a : ℕ → ℤ, a 0 = 0 → a 1 = 1 →
      (∀ n : ℕ, mulSeq (iterComp a 1) (iterComp a 2) n =
        (if n = 2 then 1 else 0) + (if n = 3 then 9 else 0)) →
      ∀ n : ℕ, 2 ≤ n → a n ≡ 0 [ZMOD 3] := by
  intro a h₀ h₁ h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have f : Tangent 3 n a :=
      ⟨h₀,h₁,fun i l u => Int.modEq_zero_iff_dvd.mp (ih i u l)⟩
    obtain ⟨g,e⟩ := copies f hn 1
    obtain ⟨j,t⟩ := copies f hn 2
    have r := (times g j hn).trans (t.add e)
    rw [h,if_neg (by omega)] at r
    unfold Int.ModEq at r ⊢
    split at r <;> norm_num at r <;> omega

end A396793c2Proof

namespace A396793c2Claim

open OMA.S_oeis_a396793_c2 Finset

/-- Sequences starting 0, 1. -/
def Start (f : ℕ → ℤ) : Prop := f 0 = 0 ∧ f 1 = 1

theorem powSeq_agree (g g' : ℕ → ℤ) (N : ℕ) (h : ∀ i < N, g i = g' i) :
    ∀ k m, m < N → powSeq g k m = powSeq g' k m := by
  intro k
  induction k with
  | zero => intro m _; rfl
  | succ k ih =>
    intro m hm
    simp only [powSeq]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [h i (by omega), ih (m - i) (by omega)]

theorem powSeq_zero_arg (g : ℕ → ℤ) (hg : g 0 = 0) (k : ℕ) :
    powSeq g k 0 = if k = 0 then 1 else 0 := by
  cases k with
  | zero => rfl
  | succ k => simp [powSeq, hg]

theorem powSeq_diag (g : ℕ → ℤ) (hg : Start g) (k : ℕ) : powSeq g k k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [powSeq]
    rw [sum_eq_single 1]
    · rw [hg.2, one_mul, show k + 1 - 1 = k by omega, ih]
    · intro i hi hne
      rw [mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hg.1, zero_mul]
      · -- degree k + 1 - i < k, so the power has no coefficient there
        have : powSeq g k (k + 1 - i) = 0 := by
          clear ih
          have key : ∀ k m, m < k → powSeq g k m = 0 := by
            intro k
            induction k with
            | zero => intro m hm; omega
            | succ k ih2 =>
              intro m hm
              simp only [powSeq]
              refine sum_eq_zero fun j hj => ?_
              rw [mem_range] at hj
              rcases Nat.eq_zero_or_pos j with rfl | hj0
              · rw [hg.1, zero_mul]
              · rw [ih2 (m - j) (by omega), mul_zero]
          exact key k (k + 1 - i) (by omega)
        rw [this, mul_zero]
    · intro h; simp at h

theorem powSeq_lt (g : ℕ → ℤ) (hg : g 0 = 0) : ∀ k m, m < k → powSeq g k m = 0 := by
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k ih2 =>
    intro m hm
    simp only [powSeq]
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hg, zero_mul]
    · rw [ih2 (m - j) (by omega), mul_zero]

/-- At degree N, the k-th power sees g N only for k = 1. -/
theorem powSeq_diff (g g' : ℕ → ℤ) (hg : Start g) (hg' : Start g') (N : ℕ) (hN : 2 ≤ N)
    (h : ∀ i < N, g i = g' i) (k : ℕ) :
    powSeq g k N - powSeq g' k N = if k = 1 then g N - g' N else 0 := by
  cases k with
  | zero => simp [powSeq, show N ≠ 0 by omega]
  | succ k =>
    simp only [powSeq, ← sum_sub_distrib]
    rw [sum_range_succ, Nat.sub_self, powSeq_zero_arg g hg.1, powSeq_zero_arg g' hg'.1]
    rw [sum_eq_zero]
    · split_ifs with h1 h2 h2 <;> simp_all
    · intro i hi
      rw [mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hg.1, hg'.1]; ring
      · rw [h i hi, powSeq_agree g g' N h k (N - i) (by omega)]; ring

theorem comp_agree (f f' g g' : ℕ → ℤ) (N : ℕ) (hf : ∀ i < N, f i = f' i)
    (hg : ∀ i < N, g i = g' i) (m : ℕ) (hm : m < N) : comp f g m = comp f' g' m := by
  simp only [comp]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [hf k (by omega), powSeq_agree g g' N hg k m hm]

theorem comp_diff (f f' g g' : ℕ → ℤ) (hf : Start f) (_hf' : Start f') (hg : Start g)
    (hg' : Start g') (N : ℕ) (hN : 2 ≤ N) (hfN : ∀ i < N, f i = f' i)
    (hgN : ∀ i < N, g i = g' i) :
    comp f g N - comp f' g' N = (g N - g' N) + (f N - f' N) := by
  simp only [comp, ← sum_sub_distrib]
  rw [sum_range_succ, powSeq_diag g hg, powSeq_diag g' hg']
  have : ∀ k ∈ range N, f k * powSeq g k N - f' k * powSeq g' k N =
      f k * (if k = 1 then g N - g' N else 0) := by
    intro k hk
    rw [mem_range] at hk
    rw [← hfN k hk, ← powSeq_diff g g' hg hg' N hN hgN k]; ring
  rw [sum_congr rfl this, sum_eq_single 1]
  · simp [hf.2]
  · intro b _ hb; simp [hb]
  · intro h; simp at h; omega

theorem iterComp_start (f : ℕ → ℤ) (hf : Start f) (r : ℕ) : Start (iterComp f r) := by
  induction r with
  | zero => exact ⟨by simp [iterComp], by simp [iterComp]⟩
  | succ r ih =>
    refine ⟨?_, ?_⟩
    · simp [iterComp, comp, hf.1]
    · simp [iterComp, comp, sum_range_succ, hf.1, hf.2, powSeq, ih.2]

theorem iterComp_agree (f f' : ℕ → ℤ) (N : ℕ) (h : ∀ i < N, f i = f' i) (r : ℕ) :
    ∀ m < N, iterComp f r m = iterComp f' r m := by
  induction r with
  | zero => intro m _; rfl
  | succ r ih =>
    intro m hm
    exact comp_agree f f' _ _ N h ih m hm

theorem iterComp_diff (f f' : ℕ → ℤ) (hf : Start f) (hf' : Start f') (N : ℕ) (hN : 2 ≤ N)
    (h : ∀ i < N, f i = f' i) (r : ℕ) :
    iterComp f r N - iterComp f' r N = (r : ℤ) * (f N - f' N) := by
  induction r with
  | zero => simp [iterComp]
  | succ r ih =>
    show comp f (iterComp f r) N - comp f' (iterComp f' r) N = _
    rw [comp_diff f f' _ _ hf hf' (iterComp_start f hf r) (iterComp_start f' hf' r) N hN h
      (iterComp_agree f f' N h r), ih]
    push_cast; ring

/-- The coefficient of x^(N+1) in A(x) * A(A(x)). -/
def E (f : ℕ → ℤ) (N : ℕ) : ℤ := mulSeq (iterComp f 1) (iterComp f 2) (N + 1)

/-- Locality: coefficient N+1 is 3 * a(N) plus a function of a(0), ..., a(N-1). -/
theorem E_diff (f f' : ℕ → ℤ) (hf : Start f) (hf' : Start f') (N : ℕ) (hN : 2 ≤ N)
    (h : ∀ i < N, f i = f' i) : E f N - E f' N = 3 * (f N - f' N) := by
  have s1 := iterComp_start f hf 1
  have s1' := iterComp_start f' hf' 1
  have s2 := iterComp_start f hf 2
  have s2' := iterComp_start f' hf' 2
  have a1 := iterComp_agree f f' N h 1
  have a2 := iterComp_agree f f' N h 2
  have d1 := iterComp_diff f f' hf hf' N hN h 1
  have d2 := iterComp_diff f f' hf hf' N hN h 2
  simp only [E, mulSeq, ← sum_sub_distrib]
  rw [sum_range_succ, Nat.sub_self, s2.1, s2'.1, mul_zero, mul_zero, sub_zero, add_zero]
  have m1 : 1 ∈ range (N + 1) := by simp; omega
  have mN : N ∈ (range (N + 1)).erase 1 := by simp; omega
  rw [← add_sum_erase _ _ m1, ← add_sum_erase _ _ mN, sum_eq_zero]
  · rw [show N + 1 - 1 = N by omega, show N + 1 - N = 1 by omega, s1.2, s1'.2, s2.2, s2'.2]
    have e1 : iterComp f 1 N - iterComp f' 1 N = f N - f' N := by rw [d1]; ring
    have e2 : iterComp f 2 N - iterComp f' 2 N = 2 * (f N - f' N) := by rw [d2]; push_cast; ring
    linear_combination e2 + e1
  · intro i hi
    simp only [mem_erase, mem_range] at hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [s1.1, s1'.1]; ring
    · rw [a1 i (by omega), a2 (N + 1 - i) (by omega)]; ring

/-- The right side x^2 + 9 x^3. -/
def cc (n : ℕ) : ℤ := (if n = 2 then 1 else 0) + (if n = 3 then 9 else 0)

/-- The recursive solution. -/
def sol (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n = 1 then 1 else
    (cc (n + 1) - E (fun i => if i < n then sol i else 0) n) / 3
termination_by n
decreasing_by all_goals omega

def tr (n : ℕ) : ℕ → ℤ := fun i => if i < n then sol i else 0

theorem sol_eq (n : ℕ) (hn : 2 ≤ n) : sol n = (cc (n + 1) - E (tr n) n) / 3 := by
  rw [sol, if_neg (by omega), if_neg (by omega)]; rfl

theorem sol0 : sol 0 = 0 := by rw [sol]; simp
theorem sol1 : sol 1 = 1 := by rw [sol]; simp

theorem tr_start (n : ℕ) (hn : 2 ≤ n) : Start (tr n) :=
  ⟨by simp [tr, show 0 < n by omega, sol0], by simp [tr, show 1 < n by omega, sol1]⟩

theorem tr_agree (n : ℕ) : ∀ i < n, sol i = tr n i := fun i hi => by simp [tr, hi]

theorem sol_start : Start sol := ⟨sol0, sol1⟩

/-- Main step: 9 divides the numerator, the solution's terms are 0 mod 3 from index 2, and the
equation holds at degree n + 1. -/
theorem step (n : ℕ) (hn : 2 ≤ n) (ih : ∀ i, 2 ≤ i → i < n → (3 : ℤ) ∣ sol i) :
    (9 : ℤ) ∣ cc (n + 1) - E (tr n) n := by
  have T : A396793c2Proof.Tangent 3 n (tr n) :=
    ⟨(tr_start n hn).1, (tr_start n hn).2, fun i l u => by
      rw [← tr_agree n i u]; exact ih i l u⟩
  obtain ⟨g, e⟩ := A396793c2Proof.copies T hn 1
  obtain ⟨j, t⟩ := A396793c2Proof.copies T hn 2
  have r := (A396793c2Proof.times g j hn).trans (t.add e)
  have h0 : tr n n = 0 := by simp [tr]
  rw [h0] at r
  have hE : (9 : ℤ) ∣ E (tr n) n := by
    have := (Int.ModEq.dvd r.symm)
    simp only [E]
    have h9 : ((3 : ℤ) * 3) = 9 := by norm_num
    rw [h9] at this
    simpa using this
  have hc : (9 : ℤ) ∣ cc (n + 1) := by
    simp only [cc]
    split_ifs with h2 h3 h3
    · omega
    · omega
    · norm_num
    · norm_num
  exact dvd_sub hc hE

theorem sol_mod3 : ∀ n, 2 ≤ n → (3 : ℤ) ∣ sol n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h9 := step n hn (fun i l u => ih i u l)
    rw [sol_eq n hn]
    obtain ⟨c, hc⟩ := h9
    rw [hc, show (9 : ℤ) * c = 3 * (3 * c) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
    exact dvd_mul_right 3 c

theorem sol_rec (n : ℕ) (hn : 2 ≤ n) : E sol n = cc (n + 1) := by
  have hd := E_diff sol (tr n) sol_start (tr_start n hn) n hn (tr_agree n)
  have h0 : tr n n = 0 := by simp [tr]
  rw [h0, sub_zero] at hd
  have h9 := step n hn (fun i l _ => sol_mod3 i l)
  have hs := sol_eq n hn
  obtain ⟨c, hc⟩ := h9
  rw [hc, show (9 : ℤ) * c = 3 * (3 * c) by ring, Int.mul_ediv_cancel_left _ (by norm_num)] at hs
  linear_combination hd + 3 * hs - hc

theorem exists_sol : sol 0 = 0 ∧ sol 1 = 1 ∧ ∀ n : ℕ, mulSeq (iterComp sol 1) (iterComp sol 2) n =
    (if n = 2 then 1 else 0) + (if n = 3 then 9 else 0) := by
  refine ⟨sol0, sol1, fun n => ?_⟩
  have s1 := iterComp_start sol sol_start 1
  have s2 := iterComp_start sol sol_start 2
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n
    · simp [mulSeq, s1.1]
    · simp [mulSeq, sum_range_succ, s1.1, s2.1]
    · simp [mulSeq, sum_range_succ, s1.1, s1.2, s2.1, s2.2]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact sol_rec m (by omega)

theorem unique (a a' : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (h : ∀ n : ℕ, mulSeq (iterComp a 1) (iterComp a 2) n =
      (if n = 2 then 1 else 0) + (if n = 3 then 9 else 0))
    (h0' : a' 0 = 0) (h1' : a' 1 = 1)
    (h' : ∀ n : ℕ, mulSeq (iterComp a' 1) (iterComp a' 2) n =
      (if n = 2 then 1 else 0) + (if n = 3 then 9 else 0)) : a = a' := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [h0, h0']
      · rw [h1, h1']
    · have d := E_diff a a' ⟨h0, h1⟩ ⟨h0', h1'⟩ n hn ih
      have e : E a n = E a' n := by simp only [E]; rw [h, h']
      linarith

end A396793c2Claim

theorem OMA.solution : type_of% @OMA.S_oeis_a396793_c2.main :=
  ⟨A396793c2Proof.parent_main, ⟨_, A396793c2Claim.exists_sol⟩, A396793c2Claim.unique⟩
