import OMAStatements.S_mo_392180
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Positivity

namespace OMA.S_mo_392180

private lemma sumInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih]; ring

private lemma sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih]; ring

private lemma sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih]; ring

private lemma sumInt_const (n : Nat) (c : Int) :
    sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih, Nat.cast_succ]; ring

private lemma sumInt_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

private lemma sumInt_le (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    sumInt n f ≤ sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

private lemma sumInt_dvd (n : Nat) (d : Int) (f : Nat → Int) (h : ∀ i, i < n → d ∣ f i) :
    d ∣ sumInt n f := by
  induction n with
  | zero => exact dvd_zero d
  | succ n ih =>
    simp only [sumInt]
    exact Int.dvd_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

private lemma sumInt_shift (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = f 0 + sumInt n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    change sumInt (n + 1) f + f (n + 1) = f 0 + (sumInt n (fun i => f (i + 1)) + f (n + 1))
    rw [ih]
    ring

private lemma sumInt_comm (m n : Nat) (f : Nat → Nat → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
    sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumInt]
    symm
    rw [sumInt_congr n _ (fun _ => 0) (fun _ _ => rfl), sumInt_const]
    ring
  | succ m ih =>
    simp only [sumInt]
    rw [ih, ← sumInt_add]

private lemma sumInt_comp_swapAdj (p k : Nat) (hk : k + 1 < p) (b : Nat → Int) (g : Int → Int) :
    sumInt p (fun i => g (swapAdj k b i)) = sumInt p (fun i => g (b i)) := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases hkp : k + 1 < p
    · simp only [sumInt]
      rw [ih hkp]
      have hne1 : p ≠ k := by omega
      have hne2 : p ≠ k + 1 := by omega
      simp only [swapAdj, hne1, hne2, ite_false]
    · have hp : p = k + 1 := by omega
      subst hp
      simp only [sumInt]
      have h1 : sumInt k (fun i => g (swapAdj k b i)) = sumInt k (fun i => g (b i)) := by
        apply sumInt_congr
        intro i hi
        have hne1 : i ≠ k := by omega
        have hne2 : i ≠ k + 1 := by omega
        simp [swapAdj, hne1, hne2]
      rw [h1]
      simp only [swapAdj, ite_true]
      have hne : k + 1 ≠ k := by omega
      simp only [hne, ite_false]
      ring

private lemma sumInt_lin_swapAdj (p k : Nat) (hk : k + 1 < p) (b : Nat → Int) :
    sumInt p (fun i => 2 * (i : Int) * swapAdj k b i) =
    sumInt p (fun i => 2 * (i : Int) * b i) - 2 * (b (k + 1) - b k) := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases hkp : k + 1 < p
    · simp only [sumInt]
      rw [ih hkp]
      have hne1 : p ≠ k := by omega
      have hne2 : p ≠ k + 1 := by omega
      simp only [swapAdj, hne1, hne2, ite_false]
      ring
    · have hp : p = k + 1 := by omega
      subst hp
      simp only [sumInt]
      have h1 : sumInt k (fun i => 2 * (i : Int) * swapAdj k b i) =
          sumInt k (fun i => 2 * (i : Int) * b i) := by
        apply sumInt_congr
        intro i hi
        have hne1 : i ≠ k := by omega
        have hne2 : i ≠ k + 1 := by omega
        simp [swapAdj, hne1, hne2]
      rw [h1]
      simp only [swapAdj, ite_true]
      have hne : k + 1 ≠ k := by omega
      simp only [hne, ite_false, Nat.cast_succ]
      ring

private lemma twiceCoreSize_eq_beta (p : Nat) (b : Nat → Int) :
    twiceCoreSize p b = betaTwiceCoreSize p b := by
  induction p with
  | zero => simp [twiceCoreSize, betaTwiceCoreSize, sumInt]
  | succ p ih =>
    unfold twiceCoreSize betaTwiceCoreSize at ih ⊢
    simp only [sumInt]
    rw [ih]
    have hinner : sumInt p (fun i => (b p - b i) * (b p - b i + 1)) =
        (p : Int) * (b p * b p + b p) - 2 * b p * sumInt p b +
        sumInt p (fun i => b i * (b i - 1)) := by
      have hcongr : sumInt p (fun i => (b p - b i) * (b p - b i + 1)) =
          sumInt p (fun i => ((b p * b p + b p) - 2 * b p * b i) + b i * (b i - 1)) := by
        apply sumInt_congr; intro i _; ring
      rw [hcongr, sumInt_add, sumInt_sub, sumInt_const, sumInt_mul_left]
    rw [hinner]
    have hbeta : sumInt p (fun i => 2 * (i : Int) * b i + ((p + 1 : Nat) : Int) * b i * (b i - 1)) =
        sumInt p (fun i => 2 * (i : Int) * b i + (p : Int) * b i * (b i - 1)) +
        sumInt p (fun i => b i * (b i - 1)) := by
      rw [← sumInt_add]
      apply sumInt_congr; intro i _; push_cast; ring
    rw [hbeta]
    push_cast
    ring

private lemma mul_succ_nonneg (x : Int) : 0 ≤ x * (x + 1) := by
  by_cases hx : 0 ≤ x
  · nlinarith
  · have : x ≤ -1 := by omega
    nlinarith

private lemma two_dvd_mul_succ (x : Int) : (2 : Int) ∣ x * (x + 1) := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h0 | h1
  · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h0) (x + 1)
  · have h2 : (x + 1) % 2 = 0 := by omega
    exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h2) x

private lemma part1a :
    ∀ (p : Nat) (b : Nat → Int),
      twiceCoreSize p b = betaTwiceCoreSize p b ∧
      0 ≤ twiceCoreSize p b ∧
      2 * (coreSize p b : Int) = twiceCoreSize p b := by
  intro p b
  have hnonneg : 0 ≤ twiceCoreSize p b := by
    unfold twiceCoreSize
    apply sumInt_nonneg; intro j _
    apply sumInt_nonneg; intro i _
    exact mul_succ_nonneg (b j - b i)
  have hdvd : (2 : Int) ∣ twiceCoreSize p b := by
    unfold twiceCoreSize
    apply sumInt_dvd; intro j _
    apply sumInt_dvd; intro i _
    exact two_dvd_mul_succ (b j - b i)
  refine ⟨twiceCoreSize_eq_beta p b, hnonneg, ?_⟩
  unfold coreSize
  rcases hdvd with ⟨k, hk⟩
  rw [hk]
  have hk0 : 0 ≤ k := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  rw [hdiv]
  omega

private lemma twiceCoreSize_cyclicShift (p : Nat) (b : Nat → Int) (hp : 1 ≤ p) :
    twiceCoreSize p (cyclicShift p b) = twiceCoreSize p b := by
  rw [twiceCoreSize_eq_beta, twiceCoreSize_eq_beta]
  unfold betaTwiceCoreSize
  cases p with
  | zero => omega
  | succ m =>
    have hN : sumInt (m + 1) (cyclicShift (m + 1) b) = sumInt (m + 1) b + 1 := by
      rw [sumInt_shift]
      simp only [cyclicShift, Nat.add_sub_cancel, sumInt]
      ring
    have hS : sumInt (m + 1) (fun i => 2 * (i : Int) * cyclicShift (m + 1) b i +
          ((m + 1 : Nat) : Int) * cyclicShift (m + 1) b i * (cyclicShift (m + 1) b i - 1)) =
        sumInt (m + 1) (fun i => 2 * (i : Int) * b i + ((m + 1 : Nat) : Int) * b i * (b i - 1)) +
        2 * sumInt (m + 1) b := by
      rw [sumInt_shift]
      simp only [cyclicShift, Nat.add_sub_cancel, Nat.cast_zero, mul_zero, zero_mul, zero_add]
      have hrest : sumInt m (fun i => 2 * ((i + 1 : Nat) : Int) * b i +
            ((m + 1 : Nat) : Int) * b i * (b i - 1)) =
          sumInt m (fun i => 2 * (i : Int) * b i + ((m + 1 : Nat) : Int) * b i * (b i - 1)) +
          2 * sumInt m b := by
        rw [← sumInt_mul_left, ← sumInt_add]
        apply sumInt_congr; intro i _; push_cast; ring
      rw [hrest]
      simp only [sumInt]
      push_cast
      ring
    rw [hN, hS]
    ring

private lemma part1b :
    ∀ (p : Nat) (b : Nat → Int), 1 ≤ p →
      coreSize p (cyclicShift p b) = coreSize p b := by
  intro p b hp
  unfold coreSize
  rw [twiceCoreSize_cyclicShift p b hp]

private lemma part1c :
    ∀ (p k : Nat) (b : Nat → Int), k + 1 < p →
      twiceCoreSize p (swapAdj k b) = twiceCoreSize p b - 2 * (b (k + 1) - b k) := by
  intro p k b hk
  rw [twiceCoreSize_eq_beta, twiceCoreSize_eq_beta]
  unfold betaTwiceCoreSize
  have hN : sumInt p (swapAdj k b) = sumInt p b :=
    sumInt_comp_swapAdj p k hk b id
  have hQ : sumInt p (fun i => (p : Int) * swapAdj k b i * (swapAdj k b i - 1)) =
      sumInt p (fun i => (p : Int) * b i * (b i - 1)) :=
    sumInt_comp_swapAdj p k hk b (fun x => (p : Int) * x * (x - 1))
  have hL := sumInt_lin_swapAdj p k hk b
  rw [sumInt_add, sumInt_add, hN, hQ, hL]
  ring

private lemma maxScopesCore_isReduced (p w : Nat) (hp : 1 ≤ p) (hw : 1 ≤ w) :
    IsScopesReduced p w (maxScopesCore w) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    simp only [maxScopesCore, Nat.cast_succ]
    have : ((w - 1 : Nat) : Int) = (w : Int) - 1 := by omega
    rw [this]; ring_nf; omega
  · simp only [maxScopesCore, Nat.cast_zero, zero_mul]
    have : (0 : Int) ≤ ((p - 1 : Nat) : Int) * ((w - 1 : Nat) : Int) := by positivity
    omega

private lemma maxScopesCore_twiceCoreSize (p w : Nat) (hw : 1 ≤ w) :
    12 * twiceCoreSize p (maxScopesCore w) =
      (p : Int) * ((p : Int) ^ 2 - 1) * ((w - 1 : Nat) : Int) *
        ((p : Int) * ((w - 1 : Nat) : Int) + 2) := by
  set d : Int := ((w - 1 : Nat) : Int)
  have hsum1 : ∀ n : Nat, 2 * sumInt n (fun i => (i : Int)) = (n : Int) * ((n : Int) - 1) := by
    intro n; induction n with
    | zero => simp [sumInt]
    | succ n ih => simp only [sumInt, Nat.cast_succ]; linarith
  have hsum2 : ∀ n : Nat, 6 * sumInt n (fun i => (i : Int) ^ 2) =
      (n : Int) * ((n : Int) - 1) * (2 * (n : Int) - 1) := by
    intro n; induction n with
    | zero => simp [sumInt]
    | succ n ih => simp only [sumInt, Nat.cast_succ]; linarith
  have hsum3 : ∀ n : Nat, 4 * sumInt n (fun i => (i : Int) ^ 3) =
      (n : Int) ^ 2 * ((n : Int) - 1) ^ 2 := by
    intro n; induction n with
    | zero => simp [sumInt]
    | succ n ih => simp only [sumInt, Nat.cast_succ]; linarith
  rw [twiceCoreSize_eq_beta]
  unfold betaTwiceCoreSize
  have hN : sumInt p (maxScopesCore w) = d * sumInt p (fun i => (i : Int)) := by
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro i _; simp [maxScopesCore, d]; ring
  have hS : sumInt p (fun i => 2 * (i : Int) * maxScopesCore w i +
        (p : Int) * maxScopesCore w i * (maxScopesCore w i - 1)) =
      (2 * d + (p : Int) * d ^ 2) * sumInt p (fun i => (i : Int) ^ 2) -
      (p : Int) * d * sumInt p (fun i => (i : Int)) := by
    rw [← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_sub]
    apply sumInt_congr; intro i _; simp [maxScopesCore, d]; ring
  rw [hN, hS]
  have s1 := hsum1 p
  have s2 := hsum2 p
  have hmul : 12 * ((2 * d + (p : Int) * d ^ 2) * sumInt p (fun i => (i : Int) ^ 2) -
      (p : Int) * d * sumInt p (fun i => (i : Int)) -
      d * sumInt p (fun i => (i : Int)) * (d * sumInt p (fun i => (i : Int)) - 1)) =
      2 * (2 * d + (p : Int) * d ^ 2) * (6 * sumInt p (fun i => (i : Int) ^ 2)) -
      6 * (p : Int) * d * (2 * sumInt p (fun i => (i : Int))) -
      3 * d ^ 2 * (2 * sumInt p (fun i => (i : Int))) ^ 2 +
      6 * d * (2 * sumInt p (fun i => (i : Int))) := by ring
  rw [hmul, s1, s2]
  ring

private lemma cauchy_schwarz_int (n : Nat) (u x : Nat → Int) (hu : ∀ r, r < n → 0 ≤ u r) :
    (sumInt n (fun r => u r * x r)) ^ 2 ≤
    sumInt n u * sumInt n (fun r => u r * (x r) ^ 2) := by
  have hdiff : sumInt n u * sumInt n (fun r => u r * (x r) ^ 2) -
      (sumInt n (fun r => u r * x r)) ^ 2 =
      sumInt n (fun r => sumInt n (fun s => u r * u s * (x r - x s) * x r)) := by
    have h1 : sumInt n (fun r => sumInt n (fun s => u r * u s * (x r - x s) * x r)) =
        sumInt n (fun r => (u r * (x r) ^ 2) * sumInt n u - (u r * x r) * sumInt n (fun s => u s * x s)) := by
      apply sumInt_congr; intro r _
      rw [← sumInt_mul_left, ← sumInt_mul_left, ← sumInt_sub]
      apply sumInt_congr; intro s _; ring
    rw [h1, sumInt_sub]
    have hA : sumInt n (fun r => u r * (x r) ^ 2 * sumInt n u) =
        sumInt n u * sumInt n (fun r => u r * (x r) ^ 2) := by
      rw [← sumInt_mul_left]; apply sumInt_congr; intro r _; ring
    have hB : sumInt n (fun r => u r * x r * sumInt n (fun s => u s * x s)) =
        (sumInt n (fun r => u r * x r)) ^ 2 := by
      have : (sumInt n (fun r => u r * x r)) ^ 2 =
          sumInt n (fun s => u s * x s) * sumInt n (fun r => u r * x r) := by ring
      rw [this, ← sumInt_mul_left]; apply sumInt_congr; intro r _; ring
    rw [hA, hB]
  have hsym : 2 * sumInt n (fun r => sumInt n (fun s => u r * u s * (x r - x s) * x r)) =
      sumInt n (fun r => sumInt n (fun s => u r * u s * (x r - x s) ^ 2)) := by
    have hswap : sumInt n (fun r => sumInt n (fun s => u r * u s * (x r - x s) * x r)) =
        sumInt n (fun r => sumInt n (fun s => u s * u r * (x s - x r) * x s)) := by
      rw [sumInt_comm]
    have h2 : 2 * sumInt n (fun r => sumInt n (fun s => u r * u s * (x r - x s) * x r)) =
        sumInt n (fun r => sumInt n (fun s => u r * u s * (x r - x s) * x r)) +
        sumInt n (fun r => sumInt n (fun s => u s * u r * (x s - x r) * x s)) := by
      rw [← hswap]; ring
    rw [h2, ← sumInt_add]
    apply sumInt_congr; intro r _
    rw [← sumInt_add]
    apply sumInt_congr; intro s _; ring
  have hnonneg : 0 ≤ sumInt n (fun r => sumInt n (fun s => u r * u s * (x r - x s) ^ 2)) := by
    apply sumInt_nonneg; intro r hr
    apply sumInt_nonneg; intro s hs
    have hr0 := hu r hr
    have hs0 := hu s hs
    positivity
  linarith

private def iterShift (p : Nat) : Nat → (Nat → Int) → (Nat → Int)
  | 0, b => b
  | r + 1, b => cyclicShift p (iterShift p r b)

private lemma twiceCoreSize_iterShift (p r : Nat) (b : Nat → Int) (hp : 1 ≤ p) :
    twiceCoreSize p (iterShift p r b) = twiceCoreSize p b := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [iterShift]
    rw [twiceCoreSize_cyclicShift p _ hp, ih]

private lemma scopes_reduced_coreSize_le (p w : Nat) (b : Nat → Int)
    (hp : 1 ≤ p) (hw : 1 ≤ w) (hred : IsScopesReduced p w b) :
    twiceCoreSize p b ≤ twiceCoreSize p (maxScopesCore w) := by
  set d : Int := ((w - 1 : Nat) : Int)
  set M : Int := (p : Int) * d + 1
  have hMpos : 0 < M := by positivity
  -- Define u r = d - gap r >= 0
  let u : Nat → Int := fun r =>
    if r + 1 < p then d - (b (r + 1) - b r)
    else d - (b 0 - (b (p - 1) + 1))
  have hu_nonneg : ∀ r, r < p → 0 ≤ u r := by
    intro r hr
    simp only [u]
    split_ifs with hr1
    · have := hred.1 r hr1; omega
    · have := hred.2; omega
  have hsum_u : sumInt p u = M := by
    -- Telescope sumInt (p - 1) (fun r => b (r + 1) - b r) = b (p - 1) - b 0
    have htele : ∀ m : Nat, sumInt m (fun r => b (r + 1) - b r) = b m - b 0 := by
      intro m; induction m with
      | zero => simp [sumInt]
      | succ m ih => simp only [sumInt, ih]; ring
    cases p with
    | zero => omega
    | succ m =>
      simp only [sumInt]
      have h1 : sumInt m u = sumInt m (fun r => d - (b (r + 1) - b r)) := by
        apply sumInt_congr; intro r hr
        simp only [u, if_pos (by omega : r + 1 < m + 1)]
      have h2 : u m = d - (b 0 - (b m + 1)) := by
        simp only [u, if_neg (by omega : ¬ (m + 1 < m + 1)), Nat.add_sub_cancel]
      rw [h1, h2, sumInt_sub, sumInt_const, htele]
      simp only [M, Nat.cast_succ]
      ring
  -- For each r < p, define vertex abacus v r = iterShift p (r + 1) (maxScopesCore w)
  -- Its jump is at index r: v r (r + 1) - v r r = d - M (for r + 1 < p)
  have hval : ∀ (s : Nat) (hs : s ≤ p) (k : Nat) (hk : k < p),
      iterShift p s (maxScopesCore w) k =
        if k < s then ((k + p - s : Nat) : Int) * d + 1
        else ((k - s : Nat) : Int) * d := by
    intro s
    induction s with
    | zero => intro _ k _; simp [iterShift, maxScopesCore, d]
    | succ s ih =>
      intro hs k hk
      simp only [iterShift]
      cases k with
      | zero =>
        simp only [cyclicShift, Nat.zero_lt_succ, ite_true]
        rw [ih (by omega) (p - 1) (by omega)]
        have hnot : ¬ (p - 1 < s) := by omega
        rw [if_neg hnot]
        have : p - 1 - s = 0 + p - (s + 1) := by omega
        rw [this]
      | succ k =>
        simp only [cyclicShift]
        rw [ih (by omega) k (by omega)]
        by_cases hks : k < s
        · have hks1 : k + 1 < s + 1 := by omega
          rw [if_pos hks, if_pos hks1]
          have : k + p - s = k + 1 + p - (s + 1) := by omega
          rw [this]
        · have hks1 : ¬ (k + 1 < s + 1) := by omega
          rw [if_neg hks, if_neg hks1]
          have : k - s = k + 1 - (s + 1) := by omega
          rw [this]
  have hv_diff : ∀ (r i j : Nat), r < p → i < j → j < p →
      iterShift p (r + 1) (maxScopesCore w) j - iterShift p (r + 1) (maxScopesCore w) i =
        ((j - i : Nat) : Int) * d - (if i ≤ r ∧ r < j then M else 0) := by
    intro r i j hr hij hj
    rw [hval (r + 1) (by omega) j hj, hval (r + 1) (by omega) i (by omega)]
    by_cases hjlt : j < r + 1
    · have hilt : i < r + 1 := by omega
      have hnot : ¬ (i ≤ r ∧ r < j) := by omega
      rw [if_pos hjlt, if_pos hilt, if_neg hnot]
      have hcast : ((j + p - (r + 1) : Nat) : Int) - ((i + p - (r + 1) : Nat) : Int) = ((j - i : Nat) : Int) := by omega
      nlinarith
    · by_cases hilt : i < r + 1
      · have hyes : i ≤ r ∧ r < j := by omega
        rw [if_neg hjlt, if_pos hilt, if_pos hyes]
        have hcast : ((j - (r + 1) : Nat) : Int) - ((i + p - (r + 1) : Nat) : Int) =
            ((j - i : Nat) : Int) - (p : Int) := by omega
        simp only [M]
        nlinarith
      · have hnot : ¬ (i ≤ r ∧ r < j) := by omega
        rw [if_neg hjlt, if_neg hilt, if_neg hnot]
        have hcast : ((j - (r + 1) : Nat) : Int) - ((i - (r + 1) : Nat) : Int) = ((j - i : Nat) : Int) := by omega
        nlinarith
  -- Key convex combination identity: M * (b j - b i) = sum_{r < p} u r * (v r j - v r i)
  have hconv : ∀ (i j : Nat), i < j → j < p →
      M * (b j - b i) =
        sumInt p (fun r => u r * (iterShift p (r + 1) (maxScopesCore w) j -
                                  iterShift p (r + 1) (maxScopesCore w) i)) := by
    intro i j hij hj
    have h1 : sumInt p (fun r => u r * (iterShift p (r + 1) (maxScopesCore w) j -
                                        iterShift p (r + 1) (maxScopesCore w) i)) =
        sumInt p (fun r => u r * (((j - i : Nat) : Int) * d) -
                           u r * (if i ≤ r ∧ r < j then M else 0)) := by
      apply sumInt_congr; intro r hr
      rw [hv_diff r i j hr hij hj]; ring
    rw [h1, sumInt_sub]
    have hA : sumInt p (fun r => u r * (((j - i : Nat) : Int) * d)) = M * (((j - i : Nat) : Int) * d) := by
      have : sumInt p (fun r => u r * (((j - i : Nat) : Int) * d)) =
          (((j - i : Nat) : Int) * d) * sumInt p u := by
        rw [← sumInt_mul_left]; apply sumInt_congr; intro r _; ring
      rw [this, hsum_u]; ring
    have hB : sumInt p (fun r => u r * (if i ≤ r ∧ r < j then M else 0)) =
        M * (((j - i : Nat) : Int) * d - (b j - b i)) := by
      have hseg : ∀ m : Nat, m ≤ p →
          sumInt m (fun r => if i ≤ r ∧ r < j then u r else 0) =
            if i < m then
              ((min m j - i : Nat) : Int) * d - (b (min m j) - b i)
            else 0 := by
        intro m
        induction m with
        | zero => intro _; simp [sumInt]
        | succ m ih =>
          intro hm
          simp only [sumInt]
          rw [ih (by omega)]
          by_cases him : i < m
          · have him1 : i < m + 1 := by omega
            rw [if_pos him, if_pos him1]
            by_cases hmj : m < j
            · have hyes : i ≤ m ∧ m < j := by omega
              rw [if_pos hyes]
              have hm1p : m + 1 < p := by omega
              have hum : u m = d - (b (m + 1) - b m) := by simp [u, hm1p]
              rw [hum]
              have hmin1 : min m j = m := Nat.min_eq_left (by omega)
              have hmin2 : min (m + 1) j = m + 1 := Nat.min_eq_left (by omega)
              rw [hmin1, hmin2]
              have hcast : ((m + 1 - i : Nat) : Int) = ((m - i : Nat) : Int) + 1 := by omega
              rw [hcast]; ring
            · have hnot : ¬ (i ≤ m ∧ m < j) := by omega
              rw [if_neg hnot]
              have hmin1 : min m j = j := Nat.min_eq_right (by omega)
              have hmin2 : min (m + 1) j = j := Nat.min_eq_right (by omega)
              rw [hmin1, hmin2]; ring
          · by_cases him1 : i < m + 1
            · have heq : m = i := by omega
              subst heq
              rw [if_neg him, if_pos him1]
              have hyes : m ≤ m ∧ m < j := by omega
              rw [if_pos hyes]
              have hm1p : m + 1 < p := by omega
              have hum : u m = d - (b (m + 1) - b m) := by simp [u, hm1p]
              rw [hum]
              have hmin2 : min (m + 1) j = m + 1 := Nat.min_eq_left (by omega)
              rw [hmin2]
              have hcast : ((m + 1 - m : Nat) : Int) = 1 := by omega
              rw [hcast]; ring
            · have hnot : ¬ (i ≤ m ∧ m < j) := by omega
              rw [if_neg him, if_neg him1, if_neg hnot]; ring
      have hsegp := hseg p (le_refl p)
      have hip : i < p := by omega
      have hminp : min p j = j := Nat.min_eq_right (by omega)
      rw [if_pos hip, hminp] at hsegp
      have hmulM : sumInt p (fun r => u r * (if i ≤ r ∧ r < j then M else 0)) =
          M * sumInt p (fun r => if i ≤ r ∧ r < j then u r else 0) := by
        rw [← sumInt_mul_left]
        apply sumInt_congr; intro r _
        split_ifs <;> ring
      rw [hmulM, hsegp]
    rw [hA, hB]
    ring
  -- Apply Cauchy-Schwarz to each pair (i, j) with i < j < p
  have hpair : ∀ (i j : Nat), i < j → j < p →
      M * M * ((b j - b i) * (b j - b i + 1)) ≤
        M * sumInt p (fun r => u r *
          ((iterShift p (r + 1) (maxScopesCore w) j - iterShift p (r + 1) (maxScopesCore w) i) *
           (iterShift p (r + 1) (maxScopesCore w) j - iterShift p (r + 1) (maxScopesCore w) i + 1))) := by
    intro i j hij hj
    let x : Nat → Int := fun r =>
      iterShift p (r + 1) (maxScopesCore w) j - iterShift p (r + 1) (maxScopesCore w) i
    have hcs := cauchy_schwarz_int p u x hu_nonneg
    rw [hsum_u] at hcs
    have hc := hconv i j hij hj
    have hsq : M * M * ((b j - b i) * (b j - b i + 1)) =
        (sumInt p (fun r => u r * x r)) ^ 2 + M * sumInt p (fun r => u r * x r) := by
      have : M * M * ((b j - b i) * (b j - b i + 1)) =
          (M * (b j - b i)) ^ 2 + M * (M * (b j - b i)) := by ring
      rw [this, hc]
    have hrhs : M * sumInt p (fun r => u r * (x r * (x r + 1))) =
        M * sumInt p (fun r => u r * (x r) ^ 2) + M * sumInt p (fun r => u r * x r) := by
      rw [← mul_add, ← sumInt_add]
      congr 1
      apply sumInt_congr; intro r _; ring
    rw [hsq, hrhs]
    linarith
  -- Sum over all 0 <= i < j < p
  have htotal : M * M * twiceCoreSize p b ≤
      M * sumInt p (fun r => u r * twiceCoreSize p (iterShift p (r + 1) (maxScopesCore w))) := by
    unfold twiceCoreSize
    rw [← sumInt_mul_left]
    have h1 : sumInt p (fun j => M * M * sumInt j (fun i => (b j - b i) * (b j - b i + 1))) =
        sumInt p (fun j => sumInt j (fun i => M * M * ((b j - b i) * (b j - b i + 1)))) := by
      apply sumInt_congr; intro j _; rw [← sumInt_mul_left]
    rw [h1]
    have h2 : sumInt p (fun j => sumInt j (fun i => M * M * ((b j - b i) * (b j - b i + 1)))) ≤
        sumInt p (fun j => sumInt j (fun i =>
          M * sumInt p (fun r => u r *
            ((iterShift p (r + 1) (maxScopesCore w) j - iterShift p (r + 1) (maxScopesCore w) i) *
             (iterShift p (r + 1) (maxScopesCore w) j - iterShift p (r + 1) (maxScopesCore w) i + 1))))) := by
      apply sumInt_le; intro j hj
      apply sumInt_le; intro i hi
      exact hpair i j hi hj
    have h3 : sumInt p (fun j => sumInt j (fun i =>
          M * sumInt p (fun r => u r *
            ((iterShift p (r + 1) (maxScopesCore w) j - iterShift p (r + 1) (maxScopesCore w) i) *
             (iterShift p (r + 1) (maxScopesCore w) j - iterShift p (r + 1) (maxScopesCore w) i + 1))))) =
        M * sumInt p (fun r => u r * sumInt p (fun j => sumInt j (fun i =>
          (iterShift p (r + 1) (maxScopesCore w) j - iterShift p (r + 1) (maxScopesCore w) i) *
          (iterShift p (r + 1) (maxScopesCore w) j - iterShift p (r + 1) (maxScopesCore w) i + 1)))) := by
      let F : Nat → Nat → Nat → Int := fun r j i =>
        (iterShift p (r + 1) (maxScopesCore w) j - iterShift p (r + 1) (maxScopesCore w) i) *
        (iterShift p (r + 1) (maxScopesCore w) j - iterShift p (r + 1) (maxScopesCore w) i + 1)
      change sumInt p (fun j => sumInt j (fun i => M * sumInt p (fun r => u r * F r j i))) =
        M * sumInt p (fun r => u r * sumInt p (fun j => sumInt j (fun i => F r j i)))
      calc
        sumInt p (fun j => sumInt j (fun i => M * sumInt p (fun r => u r * F r j i)))
            = sumInt p (fun j => M * sumInt j (fun i => sumInt p (fun r => u r * F r j i))) := by
              apply sumInt_congr; intro j _; rw [sumInt_mul_left]
        _ = M * sumInt p (fun j => sumInt j (fun i => sumInt p (fun r => u r * F r j i))) := by
              rw [sumInt_mul_left]
        _ = M * sumInt p (fun j => sumInt p (fun r => sumInt j (fun i => u r * F r j i))) := by
              congr 1; apply sumInt_congr; intro j _; rw [sumInt_comm j p]
        _ = M * sumInt p (fun r => sumInt p (fun j => sumInt j (fun i => u r * F r j i))) := by
              congr 1; rw [sumInt_comm p p]
        _ = M * sumInt p (fun r => u r * sumInt p (fun j => sumInt j (fun i => F r j i))) := by
              congr 1; apply sumInt_congr; intro r _
              rw [← sumInt_mul_left]
              apply sumInt_congr; intro j _; rw [← sumInt_mul_left]
    linarith
  have hconst : sumInt p (fun r => u r * twiceCoreSize p (iterShift p (r + 1) (maxScopesCore w))) =
      M * twiceCoreSize p (maxScopesCore w) := by
    have h1 : sumInt p (fun r => u r * twiceCoreSize p (iterShift p (r + 1) (maxScopesCore w))) =
        twiceCoreSize p (maxScopesCore w) * sumInt p u := by
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro r _
      rw [twiceCoreSize_iterShift p (r + 1) (maxScopesCore w) hp]
      ring
    rw [h1, hsum_u]; ring
  rw [hconst] at htotal
  nlinarith

private lemma part2a :
    ∀ (p w : Nat) (b : Nat → Int), 1 ≤ p → 1 ≤ w →
      ∃ b', ScopesReduces p w b b' ∧ IsScopesReduced p w b' ∧
        coreSize p b' ≤ coreSize p b ∧
        24 * (coreSize p b' : Int) ≤
          (p : Int) * ((p : Int) ^ 2 - 1) * ((w - 1 : Nat) : Int) *
            ((p : Int) * ((w - 1 : Nat) : Int) + 2) ∧
        coreSize p b' + p * w ≤ scopesBlockBound p w := by
  intro p w b hp hw
  -- First prove termination by strong induction on coreSize p b
  have hterm : ∀ (c : Nat) (b : Nat → Int), coreSize p b = c →
      ∃ b', ScopesReduces p w b b' ∧ IsScopesReduced p w b' ∧ coreSize p b' ≤ coreSize p b := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro b hc
      by_cases hred : IsScopesReduced p w b
      · exact ⟨b, ScopesReduces.refl b, hred, le_refl _⟩
      · simp only [IsScopesReduced, not_and_or, not_forall, not_lt] at hred
        rcases hred with ⟨k, hk, hgap⟩ | hwrap
        · let b1 := swapAdj k b
          have hred1 : ScopesReduces p w b b1 := ScopesReduces.swap b k hk hgap
          have hlt : coreSize p b1 < c := by
            have h2 := (part1a p b).2.2
            have h2' := (part1a p b1).2.2
            have hdec := part1c p k b hk
            rw [hdec] at h2'
            omega
          rcases ih (coreSize p b1) hlt b1 rfl with ⟨b', hred2, hred_b', hle⟩
          exact ⟨b', ScopesReduces.trans hred1 hred2, hred_b', by omega⟩
        · have hp2 : 2 ≤ p := by
            by_contra h
            have hp1 : p = 1 := by omega
            subst hp1
            simp at hwrap
            omega
          let b1 := cyclicShift p b
          let b2 := swapAdj 0 b1
          have hgap1 : (w : Int) ≤ b1 1 - b1 0 := by
            simp only [b1, cyclicShift]; exact hwrap
          have hred1 : ScopesReduces p w b b2 :=
            ScopesReduces.trans (ScopesReduces.shift b) (ScopesReduces.swap b1 0 (by omega) hgap1)
          have hlt : coreSize p b2 < c := by
            have h2 := (part1a p b1).2.2
            have h2' := (part1a p b2).2.2
            have hdec := part1c p 0 b1 (by omega)
            simp only [Nat.zero_add] at hdec
            have hsh := part1b p b hp
            rw [hdec] at h2'
            change coreSize p b1 = coreSize p b at hsh
            omega
          rcases ih (coreSize p b2) hlt b2 rfl with ⟨b', hred2, hred_b', hle⟩
          exact ⟨b', ScopesReduces.trans hred1 hred2, hred_b', by omega⟩
  rcases hterm (coreSize p b) b rfl with ⟨b', hred, hisred, hle⟩
  have htw_le := scopes_reduced_coreSize_le p w b' hp hw hisred
  have hmax := maxScopesCore_twiceCoreSize p w hw
  have h2b' := (part1a p b').2.2
  have h2m := (part1a p (maxScopesCore w)).2.2
  refine ⟨b', hred, hisred, hle, ?_, ?_⟩
  · linarith
  · unfold scopesBlockBound
    have : coreSize p b' ≤ coreSize p (maxScopesCore w) := by omega
    omega

private lemma part2b :
    ∀ (p w : Nat), 1 ≤ p → 1 ≤ w →
      IsScopesReduced p w (maxScopesCore w) ∧
      24 * (coreSize p (maxScopesCore w) : Int) =
        (p : Int) * ((p : Int) ^ 2 - 1) * ((w - 1 : Nat) : Int) *
          ((p : Int) * ((w - 1 : Nat) : Int) + 2) := by
  intro p w hp hw
  refine ⟨maxScopesCore_isReduced p w hp hw, ?_⟩
  have h1 := maxScopesCore_twiceCoreSize p w hw
  have h2 := (part1a p (maxScopesCore w)).2.2
  linarith

private lemma sumNat_le_of_mem (n k : Nat) (hk : k < n) (f : Nat → Nat) :
    f k ≤ sumNat n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumNat]
    by_cases hkn : k < n
    · have := ih hkn; omega
    · have : k = n := by omega
      subst this; omega

private lemma fact_mono {a b : Nat} (h : a ≤ b) : fact a ≤ fact b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · have := ih hab
      simp only [fact]
      exact Nat.le_trans this (Nat.le_mul_of_pos_left _ (Nat.succ_pos b))
    · have : a = b + 1 := by omega
      subst this; exact le_refl _

private lemma part3 :
    (∀ (n : Nat) (M : BlockDecompModel n) (i j : Nat),
      i < M.numSpecht → j < M.numSimple →
        M.decompMat i j ≤ M.spechtDim i ∧
        M.decompMat i j * M.decompMat i j ≤ fact n) ∧
    (∀ (p w n' : Nat) (b : Nat → Int) (M : BlockDecompModel n'),
      1 ≤ p → 1 ≤ w → IsScopesReduced p w b → n' = coreSize p b + p * w →
        ∀ i j, i < M.numSpecht → j < M.numSimple →
          M.decompMat i j * M.decompMat i j ≤ fact (scopesBlockBound p w)) := by
  have h3a : ∀ (n : Nat) (M : BlockDecompModel n) (i j : Nat),
      i < M.numSpecht → j < M.numSimple →
        M.decompMat i j ≤ M.spechtDim i ∧
        M.decompMat i j * M.decompMat i j ≤ fact n := by
    intro n M i j hi hj
    have hle : M.decompMat i j ≤ M.spechtDim i := by
      rw [M.dim_eq i hi]
      have h1 : M.decompMat i j ≤ M.decompMat i j * M.simpleDim j :=
        Nat.le_mul_of_pos_right _ (M.simpleDim_pos j hj)
      have h2 := sumNat_le_of_mem M.numSimple j hj (fun s => M.decompMat i s * M.simpleDim s)
      omega
    refine ⟨hle, ?_⟩
    have hsq1 : M.decompMat i j * M.decompMat i j ≤ M.spechtDim i * M.spechtDim i :=
      Nat.mul_le_mul hle hle
    have hsq2 := sumNat_le_of_mem M.numSpecht i hi (fun r => M.spechtDim r * M.spechtDim r)
    exact Nat.le_trans hsq1 (Nat.le_trans hsq2 M.sum_sq_le)
  refine ⟨h3a, ?_⟩
  intro p w n' b M hp hw hred hn' i j hi hj
  have hle_core : coreSize p b ≤ coreSize p (maxScopesCore w) := by
    have h1 := scopes_reduced_coreSize_le p w b hp hw hred
    have h2 := (part1a p b).2.2
    have h3 := (part1a p (maxScopesCore w)).2.2
    omega
  have hle_n : n' ≤ scopesBlockBound p w := by
    unfold scopesBlockBound; omega
  exact Nat.le_trans (h3a n' M i j hi hj).2 (fact_mono hle_n)

private lemma binom_pos (n k : Nat) (hk : k ≤ n) : 1 ≤ binom n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; exact le_refl 1
  | succ n ih =>
    cases k with
    | zero => exact le_refl 1
    | succ k =>
      simp only [binom]
      have := ih k (by omega)
      omega

private lemma binom_gt_zero (n k : Nat) (hk : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [binom, ih k (by omega), ih (k + 1) (by omega)]

private lemma sumNat_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma sumNat_zero (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, ih]

private lemma sumNat_single (n a : Nat) (ha : a < n) (f : Nat → Nat) :
    sumNat n (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumNat]
    by_cases han : a = n
    · subst han
      have h0 : sumNat a (fun i => if i = a then f i else 0) = 0 := by
        rw [sumNat_congr a _ (fun _ => 0)]
        · exact sumNat_zero a
        · intro i hi; rw [if_neg (by omega)]
      rw [h0]; simp
    · have halt : a < n := by omega
      have hne : n ≠ a := fun h => han h.symm
      rw [if_neg hne, ih halt]; omega

private lemma sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih]; omega

private lemma sumNat_mul_left (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => simp only [sumNat, ih, Nat.mul_add]

private lemma sumNat_le (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    simp only [sumNat]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

private lemma sumNat_binom_sq_le_fact (n : Nat) (hn : 1 ≤ n) :
    sumNat (n + 1) (fun r => binom n r * binom n r) ≤ fact (n + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        have hih := ih (by omega)
        -- sum_{r=0}^{n+3} C(n+3, r)^2 <= 4 * sum_{r=0}^{n+2} C(n+2, r)^2 <= 4 * (n+3)! <= (n+4)!
        set m := n + 2
        have hbound : sumNat (m + 2) (fun r => binom (m + 1) r * binom (m + 1) r) ≤
            4 * sumNat (m + 1) (fun r => binom m r * binom m r) := by
          have hshift : sumNat (m + 2) (fun r => binom (m + 1) r * binom (m + 1) r) =
              1 + sumNat (m + 1) (fun r => binom (m + 1) (r + 1) * binom (m + 1) (r + 1)) := by
            have hgen : ∀ k (f : Nat → Nat), sumNat (k + 1) f = f 0 + sumNat k (fun r => f (r + 1)) := by
              intro k f; induction k with
              | zero => simp [sumNat]
              | succ k ihk =>
                change sumNat (k + 1) f + f (k + 1) = f 0 + (sumNat k (fun r => f (r + 1)) + f (k + 1))
                rw [ihk]; omega
            rw [hgen (m + 1) (fun r => binom (m + 1) r * binom (m + 1) r)]
            simp [binom]
          rw [hshift]
          have hstep : sumNat (m + 1) (fun r => binom (m + 1) (r + 1) * binom (m + 1) (r + 1)) ≤
              sumNat (m + 1) (fun r => 2 * (binom m r * binom m r) + 2 * (binom m (r + 1) * binom m (r + 1))) := by
            apply sumNat_le; intro r _
            simp only [binom]
            set a := binom m r
            set b := binom m (r + 1)
            have : (a + b) * (a + b) ≤ 2 * (a * a) + 2 * (b * b) := by
              have hsq : 0 ≤ ((a : Int) - (b : Int)) ^ 2 := sq_nonneg _
              zify; nlinarith
            exact this
          have hsum_shift : sumNat (m + 1) (fun r => binom m (r + 1) * binom m (r + 1)) + 1 =
              sumNat (m + 1) (fun r => binom m r * binom m r) := by
            have hgen : ∀ k (f : Nat → Nat), sumNat (k + 1) f = f 0 + sumNat k (fun r => f (r + 1)) := by
              intro k f; induction k with
              | zero => simp [sumNat]
              | succ k ihk =>
                change sumNat (k + 1) f + f (k + 1) = f 0 + (sumNat k (fun r => f (r + 1)) + f (k + 1))
                rw [ihk]; omega
            have h1 := hgen (m + 1) (fun r => binom m r * binom m r)
            change sumNat (m + 1) (fun r => binom m r * binom m r) + binom m (m + 1) * binom m (m + 1) =
              binom m 0 * binom m 0 + sumNat (m + 1) (fun r => binom m (r + 1) * binom m (r + 1)) at h1
            rw [binom_gt_zero m (m + 1) (by omega), mul_zero, add_zero] at h1
            simp only [binom, mul_one] at h1
            omega
          rw [sumNat_add, sumNat_mul_left, sumNat_mul_left] at hstep
          omega
        have h4 : 4 * fact (m + 1) ≤ fact (m + 2) := by
          simp only [fact]
          exact Nat.mul_le_mul_right _ (by omega)
        exact Nat.le_trans hbound (Nat.le_trans (Nat.mul_le_mul_left 4 hih) h4)

private lemma part4 :
    (weightZeroModel.decompMat 0 0 = 1) ∧
    (∀ (p : Nat), 2 ≤ p →
      scopesBlockBound p 1 = p ∧
      (∃ M : BlockDecompModel p,
        M.numSpecht = p ∧ M.numSimple = p - 1 ∧
        (∀ r, r < p → M.spechtDim r = binom (p - 1) r) ∧
        (∀ s, s < p - 1 → M.simpleDim s = binom (p - 2) s) ∧
        (∀ r s, M.decompMat r s = weightOneDecomp r s) ∧
        (∀ r s, M.decompMat r s ≤ 1) ∧
        M.decompMat 0 0 = 1)) ∧
    (scopesBlockBound 2 2 = 5 ∧
      (∀ b : Nat → Int, IsScopesReduced 2 2 b → coreSize 2 b ≤ 1) ∧
      (∃ M4 : BlockDecompModel 4,
        M4.numSpecht = 5 ∧ M4.numSimple = 2 ∧
        M4.spechtDim = s4SpechtDim ∧ M4.simpleDim = s4SimpleDim ∧ M4.decompMat = s4Decomp ∧
        (∀ i j, i < 5 → j < 2 → M4.decompMat i j ≤ 1)) ∧
      (∃ M5 : BlockDecompModel 5,
        M5.numSpecht = 5 ∧ M5.numSimple = 2 ∧
        M5.spechtDim = s5SpechtDim ∧ M5.simpleDim = s5SimpleDim ∧ M5.decompMat = s5Decomp ∧
        (∀ i j, i < 5 → j < 2 → M5.decompMat i j ≤ 2) ∧
        M5.decompMat 2 0 = 2)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro p hp
    refine ⟨?_, ?_⟩
    · unfold scopesBlockBound
      have h0 : coreSize p (maxScopesCore 1) = 0 := by
        have h1 := maxScopesCore_twiceCoreSize p 1 (le_refl 1)
        have h2 := (part1a p (maxScopesCore 1)).2.2
        simp at h1; omega
      omega
    · refine ⟨{
        numSpecht := p
        numSimple := p - 1
        spechtDim := fun r => binom (p - 1) r
        simpleDim := fun s => binom (p - 2) s
        decompMat := weightOneDecomp
        simpleDim_pos := fun s hs => binom_pos (p - 2) s (by omega)
        dim_eq := fun r hr => by
          cases r with
          | zero =>
            have hcongr : sumNat (p - 1) (fun s => weightOneDecomp 0 s * binom (p - 2) s) =
                sumNat (p - 1) (fun s => if s = 0 then binom (p - 2) s else 0) := by
              apply sumNat_congr; intro s _
              simp only [weightOneDecomp]
              by_cases hs0 : s = 0
              · subst hs0; simp
              · rw [if_neg (by omega), zero_mul, if_neg hs0]
            rw [hcongr, sumNat_single (p - 1) 0 (by omega)]
            simp [binom]
          | succ r =>
            by_cases hr1 : r + 1 < p - 1
            · have hcongr : sumNat (p - 1) (fun s => weightOneDecomp (r + 1) s * binom (p - 2) s) =
                  sumNat (p - 1) (fun s => (if s = r then binom (p - 2) s else 0) +
                                           (if s = r + 1 then binom (p - 2) s else 0)) := by
                apply sumNat_congr; intro s _
                simp only [weightOneDecomp]
                by_cases h1 : s = r
                · subst h1; simp
                · by_cases h2 : s = r + 1
                  · subst h2; simp
                  · rw [if_neg (by omega), zero_mul, if_neg h1, if_neg h2, add_zero]
              rw [hcongr, sumNat_add, sumNat_single (p - 1) r (by omega),
                  sumNat_single (p - 1) (r + 1) (by omega)]
              have hp1 : p - 1 = (p - 2) + 1 := by omega
              rw [hp1]; rfl
            · have hreq : r = p - 2 := by omega
              subst hreq
              have hcongr : sumNat (p - 1) (fun s => weightOneDecomp (p - 2 + 1) s * binom (p - 2) s) =
                  sumNat (p - 1) (fun s => if s = p - 2 then binom (p - 2) s else 0) := by
                apply sumNat_congr; intro s hs
                simp only [weightOneDecomp]
                by_cases h1 : s = p - 2
                · subst h1; simp
                · rw [if_neg (by omega), zero_mul, if_neg h1]
              rw [hcongr, sumNat_single (p - 1) (p - 2) (by omega)]
              have hp1 : p - 1 = (p - 2) + 1 := by omega
              rw [hp1]
              simp [binom, binom_gt_zero (p - 2) (p - 2 + 1) (by omega)]
        sum_sq_le := by
          have h := sumNat_binom_sq_le_fact (p - 1) (by omega)
          have hp1 : p - 1 + 1 = p := by omega
          rw [hp1] at h
          exact h
      }, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, rfl⟩
      intro r s; simp only [weightOneDecomp]; split_ifs <;> omega
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · intro b hred
      have h1 := scopes_reduced_coreSize_le 2 2 b (by omega) (by omega) hred
      have h2 := maxScopesCore_twiceCoreSize 2 2 (by omega)
      have h3 := (part1a 2 b).2.2
      omega
    · refine ⟨{
        numSpecht := 5
        numSimple := 2
        spechtDim := s4SpechtDim
        simpleDim := s4SimpleDim
        decompMat := s4Decomp
        simpleDim_pos := fun j hj => by
          interval_cases j <;> decide
        dim_eq := fun i hi => by
          interval_cases i <;> decide
        sum_sq_le := by decide
      }, rfl, rfl, rfl, rfl, rfl, ?_⟩
      intro i j hi hj
      interval_cases i <;> interval_cases j <;> decide
    · refine ⟨{
        numSpecht := 5
        numSimple := 2
        spechtDim := s5SpechtDim
        simpleDim := s5SimpleDim
        decompMat := s5Decomp
        simpleDim_pos := fun j hj => by
          interval_cases j <;> decide
        dim_eq := fun i hi => by
          interval_cases i <;> decide
        sum_sq_le := by decide
      }, rfl, rfl, rfl, rfl, rfl, ?_, by decide⟩
      intro i j hi hj
      interval_cases i <;> interval_cases j <;> decide

end OMA.S_mo_392180

theorem OMA.solution : type_of% @OMA.S_mo_392180.main :=
  ⟨OMA.S_mo_392180.part1a,
   OMA.S_mo_392180.part1b,
   OMA.S_mo_392180.part1c,
   OMA.S_mo_392180.part2a,
   OMA.S_mo_392180.part2b,
   OMA.S_mo_392180.part3.1,
   OMA.S_mo_392180.part3.2,
   OMA.S_mo_392180.part4.1,
   OMA.S_mo_392180.part4.2.1,
   OMA.S_mo_392180.part4.2.2⟩
