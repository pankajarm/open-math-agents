import OMAStatements.S_oeis_a293452_c2

/-!
Proof of the corrected formula for the one-row toroidal sandpile.

Write cnt(j) for the number of topplings of site j in a legal run. After the run the height of a
nonsink site j is 4 - 2 cnt(j) + cnt(j-1) + cnt(j+1), with cnt(0) = cnt(n) = 0.

1. Least action. If v satisfies v(j-1) + v(j+1) + 1 <= 2 v(j) for 0 < j < n, then cnt <= v for
   every legal run: at the first toppling that would exceed v(j), the height of j is at most 3.
2. The vector w with 2 w(j) = j(n-j), plus min(j, n-j) when n is even, satisfies this.
3. A completed run has all heights below 4, so its cnt satisfies the same inequality, and every
   such vector with zero ends is at least w: the numbers 2 cnt(j) - j(n-j) have nonincreasing
   steps, which are odd when n is even.
4. So every completed run has cnt = w, and its length is the sum of w, which is A023855(n-1).
5. Legal runs have length at most the sum of w, so a legal run of greatest length exists and is
   completed.
-/

namespace OMA.P_oeis_a293452_c2

open OMA.S_oeis_a293452_c2

/-! ### Arithmetic of the toppling vector -/

/-- twice the toppling count at site j -/
def W (n j : ℕ) : ℕ := j * (n - j) + (if n % 2 = 0 then min j (n - j) else 0)

theorem W_even (n j : ℕ) (h : j ≤ n) : W n j % 2 = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = j + d := ⟨n - j, by omega⟩
  unfold W
  rw [Nat.add_sub_cancel_left]
  have hj : j % 2 = 0 ∨ j % 2 = 1 := Nat.mod_two_eq_zero_or_one j
  have hd : d % 2 = 0 ∨ d % 2 = 1 := Nat.mod_two_eq_zero_or_one d
  by_cases hp : (j + d) % 2 = 0
  · rw [if_pos hp]
    have hm : min j d % 2 = j % 2 := by
      rcases le_total j d with h1 | h1
      · rw [min_eq_left h1]
      · rw [min_eq_right h1]; omega
    rw [Nat.add_mod, Nat.mul_mod, hm]
    rcases hj with hj | hj <;> rcases hd with hd | hd <;> simp [hj, hd] <;> omega
  · rw [if_neg hp, add_zero, Nat.mul_mod]
    rcases hj with hj | hj <;> rcases hd with hd | hd <;> simp [hj, hd] <;> omega

/-- the toppling count at site j -/
def w (n j : ℕ) : ℕ := W n j / 2

theorem two_w (n j : ℕ) (h : j ≤ n) : 2 * w n j = W n j := by
  have := W_even n j h
  unfold w
  omega

theorem W_zero (n : ℕ) : W n 0 = 0 := by simp [W]

theorem W_self (n : ℕ) : W n n = 0 := by simp [W]

theorem W_stab (n j : ℕ) (h1 : 1 ≤ j) (h2 : j < n) :
    W n (j - 1) + W n (j + 1) + 2 ≤ 2 * W n j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, n = k + 1 + (e + 1) := ⟨n - (k + 1) - 1, by omega⟩
  unfold W
  have e1 : k + 1 + (e + 1) - (k + 1 - 1) = e + 2 := by omega
  have e2 : k + 1 + (e + 1) - (k + 1 + 1) = e := by omega
  have e3 : k + 1 + (e + 1) - (k + 1) = e + 1 := by omega
  have e4 : k + 1 - 1 = k := by omega
  rw [e1, e2, e3, e4]
  have hp : k * (e + 2) + (k + 1 + 1) * e + 2 = 2 * ((k + 1) * (e + 1)) := by ring
  have hm : min k (e + 2) + min (k + 1 + 1) e ≤ 2 * min (k + 1) (e + 1) := by
    simp only [Nat.min_def]
    split_ifs <;> omega
  by_cases hpar : (k + 1 + (e + 1)) % 2 = 0
  · simp only [if_pos hpar]
    linarith
  · simp only [if_neg hpar]
    linarith

theorem w_stab (n j : ℕ) (h1 : 1 ≤ j) (h2 : j < n) :
    w n (j - 1) + w n (j + 1) + 1 ≤ 2 * w n j := by
  have a := two_w n (j - 1) (by omega)
  have b := two_w n (j + 1) (by omega)
  have c := two_w n j (by omega)
  have d := W_stab n j h1 h2
  omega

theorem w_zero (n : ℕ) : w n 0 = 0 := by simp [w, W_zero]

theorem w_self (n : ℕ) : w n n = 0 := by simp [w, W_self]

/-- Every stabilizing vector dominates w. -/
theorem min_stab (n : ℕ) (u : ℕ → ℕ) (h0 : u 0 = 0) (hn : u n = 0)
    (hs : ∀ j, 1 ≤ j → j < n → u (j - 1) + u (j + 1) + 1 ≤ 2 * u j) :
    ∀ j, j ≤ n → W n j ≤ 2 * u j := by
  let g : ℕ → ℤ := fun j => 2 * (u j : ℤ) - (j : ℤ) * ((n : ℤ) - j)
  let s : ℕ → ℤ := fun j => 2 * (u (j + 1) : ℤ) - 2 * (u j : ℤ) - n + 2 * j + 1
  have hgs : ∀ j, g (j + 1) = g j + s j := by
    intro j
    simp only [g, s]
    push_cast
    ring
  have hstep : ∀ k, k + 1 < n → s (k + 1) ≤ s k := by
    intro k hk
    have := hs (k + 1) (by omega) hk
    have e : k + 1 - 1 = k := by omega
    rw [e] at this
    simp only [s]
    push_cast
    have h' : (u k : ℤ) + u (k + 1 + 1) + 1 ≤ 2 * u (k + 1) := by exact_mod_cast this
    linarith
  have hmono : ∀ i j, i ≤ j → j < n → s j ≤ s i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_refl _
    | succ j hj ih =>
      intro hjn
      exact le_trans (hstep j hjn) (ih (by omega))
  have g0 : g 0 = 0 := by simp [g, h0]
  have gn : g n = 0 := by simp [g, hn]
  have lemA : ∀ (a : ℤ) (j : ℕ), (∀ i, i < j → a ≤ s i) → a * j ≤ g j := by
    intro a j
    induction j with
    | zero => intro _; simp [g0]
    | succ j ih =>
      intro h
      have h1 := ih (fun i hi => h i (by omega))
      have h2 := h j (by omega)
      rw [hgs j]
      push_cast
      linarith
  have lemB : ∀ (a : ℤ) (t : ℕ), t ≤ n → (∀ i, n - t ≤ i → i < n → s i ≤ -a) →
      a * t ≤ g (n - t) := by
    intro a t
    induction t with
    | zero => intro _ _; simp [gn]
    | succ t ih =>
      intro ht h
      have h1 := ih (by omega) (fun i hi hin => h i (by omega) hin)
      have h2 := h (n - (t + 1)) (le_refl _) (by omega)
      have e : n - t = (n - (t + 1)) + 1 := by omega
      rw [e, hgs] at h1
      push_cast
      linarith
  intro j hj
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · subst hj0; simp [W_zero]
  rcases Nat.lt_or_ge j n with hjn | hjn
  swap
  · have : j = n := by omega
    subst this; simp [W_self]
  obtain ⟨d, rfl⟩ : ∃ d, n = j + d := ⟨n - j, by omega⟩
  have hgj : g j = 2 * (u j : ℤ) - (j : ℤ) * d := by
    simp only [g]; push_cast; ring
  have hjd : j + d - d = j := by omega
  unfold W
  rw [Nat.add_sub_cancel_left]
  by_cases hp : (j + d) % 2 = 0
  · rw [if_pos hp]
    have hodd : 1 ≤ s j ∨ s j ≤ -1 := by
      simp only [s]
      push_cast
      omega
    rcases hodd with h1 | h1
    · have := lemA 1 j (fun i hi => le_trans h1 (hmono i j (by omega) hjn))
      rw [hgj] at this
      have hm := Nat.min_le_left j d
      have h3 : ((j * d + min j d : ℕ) : ℤ) ≤ ((2 * u j : ℕ) : ℤ) := by
        push_cast
        have : ((min j d : ℕ) : ℤ) ≤ j := by exact_mod_cast hm
        push_cast at this
        linarith
      exact_mod_cast h3
    · have := lemB 1 d (by omega) (fun i hi hin => by
        have := hmono j i (by omega) hin
        linarith)
      rw [hjd, hgj] at this
      have hm := Nat.min_le_right j d
      have h3 : ((j * d + min j d : ℕ) : ℤ) ≤ ((2 * u j : ℕ) : ℤ) := by
        push_cast
        have : ((min j d : ℕ) : ℤ) ≤ d := by exact_mod_cast hm
        push_cast at this
        linarith
      exact_mod_cast h3
  · rw [if_neg hp, add_zero]
    have hodd : 0 ≤ s j ∨ s j ≤ -1 := by omega
    rcases hodd with h1 | h1
    · have := lemA 0 j (fun i hi => le_trans h1 (hmono i j (by omega) hjn))
      rw [hgj] at this
      have h3 : ((j * d : ℕ) : ℤ) ≤ ((2 * u j : ℕ) : ℤ) := by
        push_cast
        linarith
      exact_mod_cast h3
    · have := lemB 1 d (by omega) (fun i hi hin => by
        have := hmono j i (by omega) hin
        linarith)
      rw [hjd, hgj] at this
      have h3 : ((j * d : ℕ) : ℤ) ≤ ((2 * u j : ℕ) : ℤ) := by
        push_cast
        have : (0 : ℤ) ≤ d := by positivity
        linarith
      exact_mod_cast h3


/-! ### Sums -/

theorem P1 (c : ℤ) (m : ℕ) :
    6 * ∑ j ∈ Finset.range m, (j : ℤ) * (c - j) = 3 * c * m * (m - 1) - m * (m - 1) * (2 * m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem P2 (c : ℤ) (m : ℕ) :
    2 * ∑ j ∈ Finset.range m, (c - (j : ℤ)) = 2 * m * c - m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem P3 (m : ℕ) : 2 * ∑ j ∈ Finset.range m, (j : ℤ) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem P4 (c : ℤ) (m : ℕ) :
    6 * ∑ j ∈ Finset.range m, ((j : ℤ) + 1) * (c - j) =
      3 * (c + 1) * (m + 1) * m - (m + 1) * m * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem sum_w_even (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k), w (2 * k) j = ∑ j ∈ Finset.range k, (j + 1) * (2 * k - 1 - j) := by
  have hA : (2 : ℤ) * ((∑ j ∈ Finset.range (2 * k), w (2 * k) j : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (2 * k), (j : ℤ) * (2 * k - j) +
        ∑ j ∈ Finset.range (2 * k), ((min j (2 * k - j) : ℕ) : ℤ) := by
    rw [← Finset.sum_add_distrib]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ 2 * k := le_of_lt (Finset.mem_range.mp hj)
    have h1 := two_w (2 * k) j hj'
    have h2 : W (2 * k) j = j * (2 * k - j) + min j (2 * k - j) := by
      unfold W
      rw [if_pos (by omega)]
    rw [h2] at h1
    have h3 : ((2 * w (2 * k) j : ℕ) : ℤ) = ((j * (2 * k - j) + min j (2 * k - j) : ℕ) : ℤ) := by
      rw [h1]
    rw [Nat.cast_add, Nat.cast_mul j, Nat.cast_sub hj'] at h3
    push_cast at h3
    push_cast
    linarith
  have hC : (2 : ℤ) * ∑ j ∈ Finset.range (2 * k), ((min j (2 * k - j) : ℕ) : ℤ) = 2 * (k : ℤ) ^ 2 := by
    rw [two_mul k, Finset.sum_range_add]
    have e1 : ∑ j ∈ Finset.range k, ((min j (k + k - j) : ℕ) : ℤ) = ∑ j ∈ Finset.range k, (j : ℤ) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have := Finset.mem_range.mp hj
      rw [min_eq_left (by omega)]
    have e2 : ∑ x ∈ Finset.range k, ((min (k + x) (k + k - (k + x)) : ℕ) : ℤ) =
        ∑ x ∈ Finset.range k, ((k : ℤ) - x) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have := Finset.mem_range.mp hx
      rw [min_eq_right (by omega)]
      have e : k + k - (k + x) = k - x := by omega
      rw [e, Nat.cast_sub (by omega)]
    rw [e1, e2, mul_add, P3, P2]
    ring
  have hD : ((∑ j ∈ Finset.range k, (j + 1) * (2 * k - 1 - j) : ℕ) : ℤ) =
      ∑ j ∈ Finset.range k, ((j : ℤ) + 1) * ((2 * (k : ℤ) - 1) - j) := by
    push_cast
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have := Finset.mem_range.mp hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hB := P1 (2 * (k : ℤ)) (2 * k)
  have hE := P4 (2 * (k : ℤ) - 1) k
  have key : (12 : ℤ) * ((∑ j ∈ Finset.range (2 * k), w (2 * k) j : ℕ) : ℤ) =
      12 * ((∑ j ∈ Finset.range k, (j + 1) * (2 * k - 1 - j) : ℕ) : ℤ) := by
    rw [hD]
    push_cast at hB hA hC ⊢
    linear_combination 6 * hA + hB + 3 * hC - 2 * hE
  have : ((∑ j ∈ Finset.range (2 * k), w (2 * k) j : ℕ) : ℤ) =
      ((∑ j ∈ Finset.range k, (j + 1) * (2 * k - 1 - j) : ℕ) : ℤ) := by linarith
  exact_mod_cast this

theorem sum_w_odd (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k + 1), w (2 * k + 1) j = ∑ j ∈ Finset.range k, (j + 1) * (2 * k - j) := by
  have hA : (2 : ℤ) * ((∑ j ∈ Finset.range (2 * k + 1), w (2 * k + 1) j : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (2 * k + 1), (j : ℤ) * (2 * k + 1 - j) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ 2 * k + 1 := le_of_lt (Finset.mem_range.mp hj)
    have h1 := two_w (2 * k + 1) j hj'
    have h2 : W (2 * k + 1) j = j * (2 * k + 1 - j) := by
      unfold W
      rw [if_neg (by omega), add_zero]
    rw [h2] at h1
    have h3 : ((2 * w (2 * k + 1) j : ℕ) : ℤ) = ((j * (2 * k + 1 - j) : ℕ) : ℤ) := by
      rw [h1]
    rw [Nat.cast_mul j, Nat.cast_sub hj'] at h3
    push_cast at h3
    linarith
  have hD : ((∑ j ∈ Finset.range k, (j + 1) * (2 * k - j) : ℕ) : ℤ) =
      ∑ j ∈ Finset.range k, ((j : ℤ) + 1) * (2 * (k : ℤ) - j) := by
    push_cast
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have := Finset.mem_range.mp hj
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hB := P1 (2 * (k : ℤ) + 1) (2 * k + 1)
  have hE := P4 (2 * (k : ℤ)) k
  have key : (12 : ℤ) * ((∑ j ∈ Finset.range (2 * k + 1), w (2 * k + 1) j : ℕ) : ℤ) =
      12 * ((∑ j ∈ Finset.range k, (j + 1) * (2 * k - j) : ℕ) : ℤ) := by
    rw [hD]
    push_cast at hB hA ⊢
    linear_combination 6 * hA + hB - 2 * hE
  have : ((∑ j ∈ Finset.range (2 * k + 1), w (2 * k + 1) j : ℕ) : ℤ) =
      ((∑ j ∈ Finset.range k, (j + 1) * (2 * k - j) : ℕ) : ℤ) := by linarith
  exact_mod_cast this


/-! ### Runs -/

/-- The configuration after a list of topplings. -/
def run {n : ℕ} : Heights n → List (Fin n) → Heights n
  | c, [] => c
  | c, i :: r => run (topple c i) r

/-- Every toppling in the list is legal. -/
def legal {n : ℕ} : Heights n → List (Fin n) → Prop
  | _, [] => True
  | c, i :: r => i.val ≠ 0 ∧ 4 ≤ c i ∧ legal (topple c i) r

theorem completes_iff {n : ℕ} (c : Heights n) (L : List (Fin n)) :
    completes c L ↔ legal c L ∧ ∀ j, run c L j < 4 := by
  induction L generalizing c with
  | nil => simp [completes, legal, run]
  | cons i r ih =>
    simp only [completes, legal, run, ih]
    tauto

theorem run_append {n : ℕ} (c : Heights n) (L M : List (Fin n)) :
    run c (L ++ M) = run (run c L) M := by
  induction L generalizing c with
  | nil => simp [run]
  | cons i r ih => simp [run, ih]

theorem legal_append {n : ℕ} (c : Heights n) (L M : List (Fin n)) :
    legal c (L ++ M) ↔ legal c L ∧ legal (run c L) M := by
  induction L generalizing c with
  | nil => simp [legal, run]
  | cons i r ih =>
    simp only [List.cons_append, legal, run, ih]
    tauto

theorem run_sink {n : ℕ} (j : Fin n) (hj : j.val = 0) (c : Heights n) (hc : c j = 0)
    (L : List (Fin n)) : run c L j = 0 := by
  induction L generalizing c with
  | nil => simpa [run] using hc
  | cons i r ih =>
    simp only [run]
    apply ih
    simp [topple, hj]

/-- The number of topplings of the site with value k. -/
def cnt {n : ℕ} (L : List (Fin n)) (k : ℕ) : ℕ := (L.map Fin.val).count k

theorem cnt_nil {n : ℕ} (k : ℕ) : cnt ([] : List (Fin n)) k = 0 := by simp [cnt]

theorem cnt_snoc {n : ℕ} (L : List (Fin n)) (i : Fin n) (k : ℕ) :
    cnt (L ++ [i]) k = cnt L k + (if i.val = k then 1 else 0) := by
  simp [cnt, List.count_cons]

theorem cnt_cons {n : ℕ} (L : List (Fin n)) (i : Fin n) (k : ℕ) :
    cnt (i :: L) k = cnt L k + (if i.val = k then 1 else 0) := by
  simp [cnt, List.count_cons]

theorem cnt_ge {n : ℕ} (L : List (Fin n)) (k : ℕ) (hk : n ≤ k) : cnt L k = 0 := by
  unfold cnt
  apply List.count_eq_zero_of_not_mem
  intro hmem
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem
  have := i.isLt
  omega

theorem len_eq {n : ℕ} (L : List (Fin n)) :
    L.length = ∑ j ∈ Finset.range n, cnt L j := by
  induction L with
  | nil => simp [cnt_nil]
  | cons i r ih =>
    simp only [cnt_cons, Finset.sum_add_distrib, List.length_cons, ← ih]
    rw [Finset.sum_ite_eq (Finset.range n) i.val (fun _ => 1),
      if_pos (Finset.mem_range.mpr i.isLt)]

theorem topple_apply {n : ℕ} (c : Heights n) (i j : Fin n) (hi : i.val ≠ 0) (hj : j.val ≠ 0) :
    topple c i j = (if j = i then c j - 2 else c j) +
      (if j.val = i.val + 1 then 1 else 0) + (if j.val + 1 = i.val then 1 else 0) := by
  have hi' := i.isLt
  have hj' := j.isLt
  have e1 : (j.val = (i.val + 1) % n) ↔ (j.val = i.val + 1) := by
    rcases Nat.lt_or_ge (i.val + 1) n with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have : i.val + 1 = n := by omega
      rw [this, Nat.mod_self]
      omega
  have e2 : (j.val = (i.val + n - 1) % n) ↔ (j.val + 1 = i.val) := by
    have : i.val + n - 1 = (i.val - 1) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  unfold topple
  rw [if_neg hj]
  simp only [e1, e2]

/-- The height of a nonsink site after a legal run from the initial configuration. -/
theorem inv (n : ℕ) (L : List (Fin n)) (hl : legal (initial n) L) :
    (∀ j : Fin n, j.val ≠ 0 →
      run (initial n) L j + 2 * cnt L j.val = 4 + cnt L (j.val - 1) + cnt L (j.val + 1)) ∧
    cnt L 0 = 0 := by
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨fun j hj => ?_, cnt_nil 0⟩
    simp [run, initial, hj, cnt_nil]
  | append_singleton P i ih =>
    rw [legal_append] at hl
    obtain ⟨hP, hi0, hi4, _⟩ := hl
    obtain ⟨ih1, ih2⟩ := ih hP
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [run_append]
      simp only [run]
      have hj1 := ih1 j hj
      by_cases hji : j = i
      · subst hji
        rw [topple_apply _ _ _ hj hj, if_pos rfl]
        simp only [cnt_snoc]
        split_ifs <;> omega
      · have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
        rw [topple_apply _ _ _ hi0 hj, if_neg hji]
        simp only [cnt_snoc]
        split_ifs <;> omega
    · rw [cnt_snoc, ih2, if_neg hi0]

/-- Least action: a legal run topples each site at most v times, for every v that would
stabilize. -/
theorem least (n : ℕ) (v : ℕ → ℕ)
    (hv : ∀ j, 1 ≤ j → j < n → v (j - 1) + v (j + 1) + 1 ≤ 2 * v j)
    (L : List (Fin n)) (hl : legal (initial n) L) : ∀ k, cnt L k ≤ v k := by
  induction L using List.reverseRecOn with
  | nil => intro k; simp [cnt_nil]
  | append_singleton P i ih =>
    rw [legal_append] at hl
    obtain ⟨hP, hi0, hi4, _⟩ := hl
    have ihP := ih hP
    intro k
    rw [cnt_snoc]
    by_cases hik : i.val = k
    · rw [if_pos hik]
      by_contra hc
      have h1 := (inv n P hP).1 i hi0
      have h2 := ihP k
      have h3 := ihP (k - 1)
      have h4 := ihP (k + 1)
      have h5 := hv k (by omega) (by have := i.isLt; omega)
      rw [hik] at h1
      omega
    · rw [if_neg hik]
      exact ihP k

theorem legal_le (n : ℕ) (L : List (Fin n)) (hl : legal (initial n) L) :
    L.length ≤ ∑ j ∈ Finset.range n, w n j := by
  rw [len_eq]
  exact Finset.sum_le_sum (fun j _ => least n (w n) (w_stab n) L hl j)

/-- A completed run topples site j exactly w n j times. -/
theorem complete_cnt (n : ℕ) (L : List (Fin n)) (hc : completes (initial n) L) :
    ∀ j, j < n → cnt L j = w n j := by
  rw [completes_iff] at hc
  obtain ⟨hl, hfin⟩ := hc
  obtain ⟨h1, h2⟩ := inv n L hl
  have hstab : ∀ j, 1 ≤ j → j < n → cnt L (j - 1) + cnt L (j + 1) + 1 ≤ 2 * cnt L j := by
    intro j hj1 hjn
    have a := h1 ⟨j, hjn⟩ (by simp; omega)
    have b := hfin ⟨j, hjn⟩
    simp only at a
    omega
  intro j hj
  have hlow := min_stab n (cnt L) h2 (cnt_ge L n (le_refl n)) hstab j (by omega)
  have hup := least n (w n) (w_stab n) L hl j
  have htw := two_w n j (by omega)
  omega

theorem complete_len (n : ℕ) (L : List (Fin n)) (hc : completes (initial n) L) :
    L.length = rectangleSum (n - 1) := by
  rw [len_eq, Finset.sum_congr rfl (fun j hj => complete_cnt n L hc j (Finset.mem_range.mp hj))]
  unfold rectangleSum
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · subst hk
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; simp
    · have e : (2 * k - 1 + 1) / 2 = k := by omega
      rw [e, sum_w_even]
  · subst hk
    have e : (2 * k + 1 - 1 + 1) / 2 = k := by omega
    have e' : 2 * k + 1 - 1 = 2 * k := by omega
    rw [e, e', sum_w_odd]

/-- A legal run extends to a completed one. -/
theorem exists_complete (n : ℕ) : ∀ (k : ℕ) (L : List (Fin n)), legal (initial n) L →
    (∑ j ∈ Finset.range n, w n j) - L.length ≤ k → ∃ M, completes (initial n) M := by
  intro k
  induction k with
  | zero =>
    intro L hl hk
    by_cases hc : ∀ j, run (initial n) L j < 4
    · exact ⟨L, (completes_iff _ _).mpr ⟨hl, hc⟩⟩
    · exfalso
      push_neg at hc
      obtain ⟨j, hj⟩ := hc
      have hj0 : j.val ≠ 0 := by
        intro h0
        have := run_sink j h0 (initial n) (by simp [initial, h0]) L
        omega
      have hl' : legal (initial n) (L ++ [j]) := by
        rw [legal_append]
        exact ⟨hl, hj0, hj, trivial⟩
      have := legal_le n _ hl'
      have := legal_le n L hl
      simp only [List.length_append, List.length_singleton] at *
      omega
  | succ k ih =>
    intro L hl hk
    by_cases hc : ∀ j, run (initial n) L j < 4
    · exact ⟨L, (completes_iff _ _).mpr ⟨hl, hc⟩⟩
    · push_neg at hc
      obtain ⟨j, hj⟩ := hc
      have hj0 : j.val ≠ 0 := by
        intro h0
        have := run_sink j h0 (initial n) (by simp [initial, h0]) L
        omega
      have hl' : legal (initial n) (L ++ [j]) := by
        rw [legal_append]
        exact ⟨hl, hj0, hj, trivial⟩
      apply ih (L ++ [j]) hl'
      simp only [List.length_append, List.length_singleton]
      omega

theorem main' : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ,
    (∃ moves : List (Fin n), completes (initial n) moves ∧ moves.length = m) ↔
      m = rectangleSum (n - 1) := by
  intro n _ m
  constructor
  · rintro ⟨L, hc, rfl⟩
    exact complete_len n L hc
  · rintro rfl
    obtain ⟨M, hM⟩ := exists_complete n _ [] trivial (le_refl _)
    exact ⟨M, hM, complete_len n M hM⟩

end OMA.P_oeis_a293452_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a293452_c2.main := OMA.P_oeis_a293452_c2.main'
