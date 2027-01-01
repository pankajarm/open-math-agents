import OMAStatements.S_oeis_a085376_c2
import Mathlib

/-!
# Proof of OEIS A085376, both conjectures

Parts 1 to 3 below (through `main_proof`) are the proof of oeis-a085376 on main by @xor2k
(pull request 54697), copied with credit; only the namespaces are renamed. Part 4 is new.

We prove that the ratio-determined insertion sequence `I(0.36704)` converges to the
sequence `seq` generated in pairs `(a_{2m+1}, a_{2m+2})` by
`a_{2m+3} = 4 * a_{2m+2} - a_{2m+1}` and `a_{2m+4} = 3 * a_{2m+3} - a_{2m+2}`,
and hence satisfies `a(n) = 10 * a(n - 2) - a(n - 4)` for all `n >= 5`.

The key arithmetic invariant is the self-closing linear inequality
`3125 * a_{2m+1} < 1147 * a_{2m+2}` (equivalently `100000 * a_{2m+1} < 36704 * a_{2m+2}`),
which forces exactly 3 insertions between `a_{2m+2}` and `a_{2m+2} - a_{2m+1}` and
exactly 2 insertions between `a_{2m+3}` and `a_{2m+3} - a_{2m+2}` at every cycle.
-/

namespace OMA.P_oeis_a085376_c2

open OMA.S_oeis_a085376_c2

/-! ### Part 1: Target recurrence sequence and linear inequalities -/

private def pair : ℕ → ℕ × ℕ
  | 0 => (1, 3)
  | m + 1 =>
      let (x, y) := pair m
      (4 * y - x, 11 * y - 3 * x)

private lemma pair_inv (m : ℕ) :
    let (x, y) := pair m
    1 ≤ x ∧ y ≤ 3 * x ∧ 3125 * x < 1147 * y := by
  induction m with
  | zero => simp [pair]
  | succ m ih =>
    rcases hp : pair m with ⟨x, y⟩
    rw [hp] at ih
    rcases ih with ⟨hx, hle, hlt⟩
    simp only [pair, hp]
    refine ⟨by omega, by omega, by omega⟩

private def seq (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n % 2 = 1 then (pair ((n - 1) / 2)).1
  else (pair ((n - 2) / 2)).2

private lemma seq_odd (m : ℕ) : seq (2 * m + 1) = (pair m).1 := by
  unfold seq
  have h2 : (2 * m + 1) % 2 = 1 := by omega
  simp [h2]

private lemma seq_even (m : ℕ) : seq (2 * m + 2) = (pair m).2 := by
  unfold seq
  simp

private lemma seq_rec (n : ℕ) (hn : 5 ≤ n) :
    (seq n : ℤ) = 10 * (seq (n - 2) : ℤ) - (seq (n - 4) : ℤ) := by
  rcases Nat.even_or_odd (n - 5) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn_eq : n = 2 * (m + 2) + 1 := by omega
    have hn2 : n - 2 = 2 * (m + 1) + 1 := by omega
    have hn4 : n - 4 = 2 * m + 1 := by omega
    rw [hn2, hn4, hn_eq, seq_odd, seq_odd, seq_odd]
    have hinv0 := pair_inv m
    have hinv1 := pair_inv (m + 1)
    rcases hp : pair m with ⟨x, y⟩
    rw [hp] at hinv0
    simp only [pair, hp] at hinv1 ⊢
    omega
  · have hn_eq : n = 2 * (m + 2) + 2 := by omega
    have hn2 : n - 2 = 2 * (m + 1) + 2 := by omega
    have hn4 : n - 4 = 2 * m + 2 := by omega
    rw [hn2, hn4, hn_eq, seq_even, seq_even, seq_even]
    have hinv0 := pair_inv m
    have hinv1 := pair_inv (m + 1)
    rcases hp : pair m with ⟨x, y⟩
    rw [hp] at hinv0
    simp only [pair, hp] at hinv1 ⊢
    omega

/-! ### Part 2: Frozen prefix mechanics for `rdisStep` -/

private def IsFrozen : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => 100000 * a < 36704 * b ∧ IsFrozen (b :: rest)

private lemma isFrozen_append_one {p : List ℕ} {u v : ℕ}
    (hp : IsFrozen (p ++ [u])) (huv : 100000 * u < 36704 * v) :
    IsFrozen (p ++ [u, v]) := by
  induction p with
  | nil =>
    simpa [IsFrozen] using huv
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IsFrozen] at hp ⊢
      exact ⟨hp.1, huv, trivial⟩
    | cons b rest' =>
      simp only [List.cons_append, IsFrozen] at hp ⊢
      exact ⟨hp.1, ih hp.2⟩

private lemma rdisStep_frozen_append (p : List ℕ) (u : ℕ) (tail : List ℕ)
    (hp : IsFrozen (p ++ [u])) :
    rdisStep (p ++ u :: tail) = p ++ rdisStep (u :: tail) := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IsFrozen] at hp
      simp only [List.cons_append, List.nil_append, rdisStep]
      have hnot : ¬ (36704 * u ≤ 100000 * a) := by omega
      simp [hnot]
    | cons b rest' =>
      simp only [List.cons_append, IsFrozen] at hp
      simp only [List.cons_append, rdisStep]
      have hnot : ¬ (36704 * b ≤ 100000 * a) := by omega
      simp only [hnot, ↓reduceIte]
      rw [← List.cons_append, ih hp.2]
      rfl

private lemma rdisStep_head (v : ℕ) (tail : List ℕ) :
    ∃ tail', rdisStep (v :: tail) = v :: tail' := by
  cases tail with
  | nil => exact ⟨[], rfl⟩
  | cons w rest =>
    by_cases h : 36704 * w ≤ 100000 * v
    · exact ⟨(v + w) :: rdisStep (w :: rest), by simp [rdisStep, h]⟩
    · exact ⟨rdisStep (w :: rest), by simp [rdisStep, h]⟩

private lemma rdisStep_prefix_insert {p : List ℕ} {u v : ℕ} {tail : List ℕ}
    (hp : IsFrozen (p ++ [u])) (hins : 36704 * v ≤ 100000 * u) :
    ∃ tail', rdisStep (p ++ u :: v :: tail) = p ++ u :: (u + v) :: v :: tail' := by
  rw [rdisStep_frozen_append p u (v :: tail) hp]
  simp only [rdisStep, hins, ↓reduceIte]
  rcases rdisStep_head v tail with ⟨tail', htail'⟩
  exact ⟨tail', by rw [htail']⟩

private lemma rdisStep_prefix_persist {p : List ℕ} {u : ℕ}
    (hp : IsFrozen (p ++ [u])) :
    ∀ k tail, ∃ tail', rdisStep^[k] (p ++ u :: tail) = p ++ u :: tail' := by
  intro k
  induction k with
  | zero => intro tail; exact ⟨tail, rfl⟩
  | succ k ih =>
    intro tail
    rw [Function.iterate_succ_apply']
    rcases ih tail with ⟨tail1, h1⟩
    rw [h1, rdisStep_frozen_append p u tail1 hp]
    rcases rdisStep_head u tail1 with ⟨tail2, h2⟩
    exact ⟨tail2, by rw [h2]⟩

/-! ### Part 3: Exact stage-by-stage evolution of `rdisStage` -/

private def frozenPrefix : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => frozenPrefix m ++ [(pair m).2, (pair (m + 1)).1]

private lemma frozenPrefix_len (m : ℕ) : (frozenPrefix m).length = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [frozenPrefix, ih]; omega

private lemma frozenPrefix_getElem? (m i : ℕ) (hi : i < 2 * m + 1) :
    (frozenPrefix m)[i]? = some (seq (i + 1)) := by
  induction m with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [frozenPrefix, seq, pair]
  | succ m ih =>
    simp only [frozenPrefix]
    by_cases hlt : i < 2 * m + 1
    · rw [List.getElem?_append_left (by rw [frozenPrefix_len]; exact hlt)]
      exact ih hlt
    · rw [List.getElem?_append_right (by rw [frozenPrefix_len]; omega)]
      rw [frozenPrefix_len]
      have hcases : i = 2 * m + 1 ∨ i = 2 * m + 2 := by omega
      rcases hcases with rfl | rfl
      · simp [seq_even]
      · have hsub : 2 * m + 2 - (2 * m + 1) = 1 := by omega
        rw [hsub]
        have hidx : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by omega
        rw [hidx, seq_odd]
        rfl

private lemma stage_cycle (m : ℕ) :
    IsFrozen (frozenPrefix m ++ [(pair m).2]) ∧
    ∃ tail, rdisStage (5 * m + 2) =
      frozenPrefix m ++ (pair m).2 :: ((pair m).2 - (pair m).1) :: tail := by
  induction m with
  | zero =>
    refine ⟨by simp [frozenPrefix, pair, IsFrozen], ?_⟩
    refine ⟨[3, 1], ?_⟩
    decide
  | succ m ih =>
    rcases ih with ⟨hfroz, tail0, hst0⟩
    have hinv := pair_inv m
    rcases hp : pair m with ⟨x, y⟩
    rw [hp] at hinv hfroz hst0
    rcases hinv with ⟨hx, hle, hlt⟩
    set x' : ℕ := 4 * y - x
    set y' : ℕ := 11 * y - 3 * x
    have hp1 : pair (m + 1) = (x', y') := by simp [pair, hp, x', y']
    -- Step 1: 5*m + 2 -> 5*m + 3 (insert y + (y - x))
    have h1_cond : 36704 * (y - x) ≤ 100000 * y := by omega
    rcases rdisStep_prefix_insert hfroz h1_cond with ⟨t1, ht1⟩
    have hs1 : rdisStage (5 * m + 3) =
        frozenPrefix m ++ y :: (y + (y - x)) :: (y - x) :: t1 := by
      change rdisStep (rdisStage (5 * m + 2)) = _
      rw [hst0, ht1]
    -- Step 2: 5*m + 3 -> 5*m + 4 (insert y + (y + (y - x)))
    have h2_cond : 36704 * (y + (y - x)) ≤ 100000 * y := by omega
    rcases rdisStep_prefix_insert hfroz h2_cond with ⟨t2, ht2⟩
    have hs2 : rdisStage (5 * m + 4) =
        frozenPrefix m ++ y :: (y + (y + (y - x))) :: (y + (y - x)) :: t2 := by
      change rdisStep (rdisStage (5 * m + 3)) = _
      rw [hs1, ht2]
    -- Step 3: 5*m + 4 -> 5*m + 5 (insert y + (y + (y + (y - x))) = x')
    have h3_cond : 36704 * (y + (y + (y - x))) ≤ 100000 * y := by omega
    rcases rdisStep_prefix_insert hfroz h3_cond with ⟨t3, ht3⟩
    have hx'_eq : y + (y + (y + (y - x))) = x' := by omega
    have hdiff1 : y + (y + (y - x)) = x' - y := by omega
    have hs3 : rdisStage (5 * m + 5) =
        (frozenPrefix m ++ [y]) ++ x' :: (x' - y) :: t3 := by
      change rdisStep (rdisStage (5 * m + 4)) = _
      rw [hs2, ht3, hx'_eq, hdiff1, List.append_assoc]
      rfl
    -- Freeze (y, x')
    have hfroz1 : IsFrozen ((frozenPrefix m ++ [y]) ++ [x']) := by
      rw [List.append_assoc]
      exact isFrozen_append_one hfroz (by omega)
    -- Step 4: 5*m + 5 -> 5*m + 6 (insert x' + (x' - y))
    have h4_cond : 36704 * (x' - y) ≤ 100000 * x' := by omega
    rcases rdisStep_prefix_insert hfroz1 h4_cond with ⟨t4, ht4⟩
    have hs4 : rdisStage (5 * m + 6) =
        (frozenPrefix m ++ [y]) ++ x' :: (x' + (x' - y)) :: (x' - y) :: t4 := by
      change rdisStep (rdisStage (5 * m + 5)) = _
      rw [hs3, ht4]
    -- Step 5: 5*m + 6 -> 5*m + 7 (insert x' + (x' + (x' - y)) = y')
    have h5_cond : 36704 * (x' + (x' - y)) ≤ 100000 * x' := by omega
    rcases rdisStep_prefix_insert hfroz1 h5_cond with ⟨t5, ht5⟩
    have hy'_eq : x' + (x' + (x' - y)) = y' := by omega
    have hdiff2 : x' + (x' - y) = y' - x' := by omega
    have h5_idx : 5 * (m + 1) + 2 = 5 * m + 7 := by omega
    have hs5 : rdisStage (5 * (m + 1) + 2) =
        frozenPrefix (m + 1) ++ y' :: (y' - x') :: t5 := by
      rw [h5_idx]
      change rdisStep (rdisStage (5 * m + 6)) = _
      rw [hs4, ht5, hy'_eq, hdiff2]
      simp only [frozenPrefix, hp, hp1, List.append_assoc, List.cons_append, List.nil_append]
    -- Freeze (x', y')
    have hfroz2 : IsFrozen (frozenPrefix (m + 1) ++ [y']) := by
      have hstep : 100000 * x' < 36704 * y' := by omega
      have h := isFrozen_append_one hfroz1 hstep
      simpa [frozenPrefix, hp, hp1, List.append_assoc] using h
    rw [hp1]
    exact ⟨hfroz2, t5, hs5⟩

private lemma rdisStage_add (a b : ℕ) : rdisStage (a + b) = rdisStep^[b] (rdisStage a) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, Function.iterate_succ_apply']
    change rdisStep (rdisStage (a + b)) = rdisStep (rdisStep^[b] (rdisStage a))
    rw [ih]

private lemma isRdisLimit_seq (n : ℕ) (hn : 1 ≤ n) : IsRdisLimit n (seq n) := by
  set m := (n - 1) / 2
  refine ⟨5 * m + 2, ?_⟩
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [rdisStage_add]
  rcases stage_cycle m with ⟨hfroz, tail0, hst0⟩
  rw [hst0]
  rcases rdisStep_prefix_persist hfroz k (((pair m).2 - (pair m).1) :: tail0) with ⟨tail', htail'⟩
  rw [htail']
  have hlt : n - 1 < 2 * m + 2 := by omega
  by_cases hlt1 : n - 1 < 2 * m + 1
  · rw [List.getElem?_append_left (by rw [frozenPrefix_len]; exact hlt1)]
    rw [frozenPrefix_getElem? m (n - 1) hlt1, Nat.sub_add_cancel hn]
  · have heq : n - 1 = 2 * m + 1 := by omega
    rw [List.getElem?_append_right (by rw [frozenPrefix_len]; omega)]
    rw [frozenPrefix_len, heq, Nat.sub_self]
    have hn_eq : n = 2 * m + 2 := by omega
    rw [hn_eq, seq_even]
    rfl

private lemma isRdisLimit_unique {n v w : ℕ} (hv : IsRdisLimit n v) (hw : IsRdisLimit n w) :
    v = w := by
  rcases hv with ⟨T1, hT1⟩
  rcases hw with ⟨T2, hT2⟩
  have h1 := hT1 (max T1 T2) (le_max_left T1 T2)
  have h2 := hT2 (max T1 T2) (le_max_right T1 T2)
  rw [h1] at h2
  exact Option.some.inj h2

private lemma a085376_eq_seq {n : ℕ} (hn : 1 ≤ n) : a085376 n = seq n := by
  have hex : ∃ v, IsRdisLimit n v := ⟨seq n, isRdisLimit_seq n hn⟩
  unfold a085376
  rw [dif_pos hex]
  exact isRdisLimit_unique (Classical.choose_spec hex) (isRdisLimit_seq n hn)

theorem main_proof :
    (∀ n ≥ 1, ∃ v, IsRdisLimit n v) ∧
    (∀ n ≥ 5, (a085376 n : ℤ) = 10 * (a085376 (n - 2) : ℤ) - (a085376 (n - 4) : ℤ)) := by
  refine ⟨fun n hn => ⟨seq n, isRdisLimit_seq n hn⟩, ?_⟩
  intro n hn
  rw [a085376_eq_seq (by omega), a085376_eq_seq (by omega), a085376_eq_seq (by omega)]
  exact seq_rec n hn




/-! ### Part 4 (new): partial sums of A129445

The positive solutions of `2k^2 = 3m(m+1) + 2` are those of `8k^2 - 3y^2 = 5` with `y = 2m + 1`.
The map `T (k, y) = (5k + 3y, 8k + 5y)` preserves `8k^2 - 3y^2`, and every solution with `k >= 4`
is `T` of a smaller positive solution `(5k - 3y, 5y - 8k)`; the solutions with `k <= 3` are `(1, 1)` and
`(2, 3)`. So the solutions in increasing order are `sol 0 = (1, 1)`, `sol 1 = (2, 3)`,
`sol (i + 2) = T (sol i)`, and `seq (i + 1) = seq i + (sol i).1` by the explicit form of `seq`. -/

def T (p : ℕ × ℕ) : ℕ × ℕ := (5 * p.1 + 3 * p.2, 8 * p.1 + 5 * p.2)

def sol : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | 1 => (2, 3)
  | i + 2 => T (sol i)

lemma sol_pell (i : ℕ) : 8 * ((sol i).1 : ℤ) ^ 2 - 3 * ((sol i).2 : ℤ) ^ 2 = 5 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => norm_num [sol]
    | 1 => norm_num [sol]
    | i + 2 =>
      have h := ih i (by omega)
      simp only [sol, T]
      push_cast
      linear_combination h

lemma sol_mono (i : ℕ) : (sol i).1 < (sol (i + 1)).1 ∧ (sol i).2 < (sol (i + 1)).2 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => simp [sol]
    | 1 => simp [sol, T]
    | i + 2 =>
      have h := ih (i + 1) (by omega)
      have e1 : sol (i + 2 + 1) = T (sol (i + 1)) := rfl
      have e0 : sol (i + 2) = T (sol i) := rfl
      have h0 := ih i (by omega)
      rw [e1, e0]
      simp only [T] at *
      constructor <;> omega

lemma sol_strictMono : StrictMono fun i => (sol i).1 :=
  strictMono_nat_of_lt_succ fun i => (sol_mono i).1

lemma sol_odd (i : ℕ) : (sol i).2 % 2 = 1 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => simp [sol]
    | 1 => simp [sol]
    | i + 2 =>
      have h := ih i (by omega)
      show (8 * (sol i).1 + 5 * (sol i).2) % 2 = 1
      omega

lemma sol_mem (i : ℕ) : IsA129445 (sol i).1 := by
  have hp := sol_pell i
  have hpos : 0 < (sol i).1 := by
    have : 1 ≤ (sol i).1 := by
      induction i with
      | zero => simp [sol]
      | succ i ih => have := (sol_mono i).1; omega
    omega
  refine ⟨hpos, (sol i).2 / 2, ?_⟩
  have ho := sol_odd i
  have hy : ((sol i).2 : ℤ) = 2 * (((sol i).2 / 2 : ℕ) : ℤ) + 1 := by
    have : (sol i).2 = 2 * ((sol i).2 / 2) + 1 := by omega
    exact_mod_cast this
  have : (2 * (sol i).1 ^ 2 : ℤ) = 3 * (((sol i).2 / 2 : ℕ) : ℤ) * ((((sol i).2 / 2 : ℕ) : ℤ) + 1) + 2 := by
    rw [hy] at hp
    have h4 : 4 * (2 * ((sol i).1 : ℤ) ^ 2) =
        4 * (3 * (((sol i).2 / 2 : ℕ) : ℤ) * ((((sol i).2 / 2 : ℕ) : ℤ) + 1) + 2) := by
      linear_combination hp
    linarith
  exact_mod_cast this

/-- Every solution of `8k^2 - 3y^2 = 5` with `k, y >= 0` is some `sol i`. -/
lemma pell_sol (k : ℕ) : ∀ y : ℕ, 8 * (k : ℤ) ^ 2 - 3 * (y : ℤ) ^ 2 = 5 → ∃ i, sol i = (k, y) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro y hk
  rcases Nat.lt_or_ge k 4 with hk4 | hk4
  · interval_cases k <;> norm_num at hk
    · -- k = 0
      nlinarith [sq_nonneg (y : ℤ)]
    · -- k = 1
      have : (y : ℤ) ^ 2 = 1 := by linarith
      have hy : y = 1 := by
        have : y ^ 2 = 1 := by exact_mod_cast this
        nlinarith [Nat.zero_le y]
      exact ⟨0, by simp [sol, hy]⟩
    · have : (y : ℤ) ^ 2 = 9 := by linarith
      have hy : y = 3 := by
        have : y ^ 2 = 9 := by exact_mod_cast this
        nlinarith [Nat.zero_le y]
      exact ⟨1, by simp [sol, hy]⟩
    · exfalso
      have : (y : ℤ) ^ 2 * 3 = 67 := by linarith
      have : y ^ 2 * 3 = 67 := by exact_mod_cast this
      have : y ≤ 5 := by nlinarith
      interval_cases y <;> omega
  · -- descent
    have hyk : 8 * (k : ℤ) ≤ 5 * y := by
      nlinarith [sq_nonneg (5 * (y : ℤ) - 8 * k), sq_nonneg (5 * (y : ℤ) + 8 * k), Nat.zero_le y,
        Nat.zero_le k]
    have h1 : 3 * (y : ℤ) < 5 * k := by
      nlinarith [Nat.zero_le y, Nat.zero_le k]
    have h2 : 5 * (k : ℤ) - 3 * y < k := by
      nlinarith [Nat.zero_le y, Nat.zero_le k]
    obtain ⟨k', hk'⟩ : ∃ k' : ℕ, (k' : ℤ) = 5 * k - 3 * y := ⟨(5 * (k : ℤ) - 3 * y).toNat, by omega⟩
    obtain ⟨y', hy'⟩ : ∃ y' : ℕ, (y' : ℤ) = 5 * y - 8 * k := ⟨(5 * (y : ℤ) - 8 * k).toNat, by omega⟩
    have hlt : k' < k := by omega
    have hp' : 8 * (k' : ℤ) ^ 2 - 3 * (y' : ℤ) ^ 2 = 5 := by
      rw [hk', hy']; linear_combination hk
    obtain ⟨i, hi⟩ := ih k' hlt y' hp'
    refine ⟨i + 2, ?_⟩
    show T (sol i) = (k, y)
    rw [hi]
    simp only [T, Prod.mk.injEq]
    constructor <;> omega

lemma mem_sol {k : ℕ} (hk : IsA129445 k) : k ∈ Set.range fun i => (sol i).1 := by
  obtain ⟨_, m, hm⟩ := hk
  have hp : 8 * (k : ℤ) ^ 2 - 3 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 = 5 := by
    have : (2 * k ^ 2 : ℤ) = 3 * m * (m + 1) + 2 := by exact_mod_cast hm
    push_cast
    linear_combination 4 * this
  obtain ⟨i, hi⟩ := pell_sol k _ hp
  exact ⟨i, by simp [hi]⟩

lemma A129445_eq (i : ℕ) : A129445 (i + 1) = (sol i).1 := by
  unfold A129445
  rw [Nat.add_sub_cancel]
  have hinf : (Set.ofPred IsA129445).Infinite :=
    Set.infinite_of_injective_forall_mem sol_strictMono.injective (fun i => sol_mem i)
  have h := Nat.nth_comp_of_strictMono (p := IsA129445) (n := i) sol_strictMono
    (fun k hk => mem_sol hk) (fun hf => absurd hf hinf)
  have htrue : (fun j => IsA129445 (sol j).1) = fun _ => True := by
    funext j; simp [sol_mem j]
  rw [htrue, Nat.nth_of_forall (fun _ _ => trivial)] at h
  exact h.symm

/-- `seq (2m) = 3 x - y` with `(x, y) = pair m` (this is `0` for `m = 0`). -/
lemma seq_even' (m : ℕ) : (seq (2 * m) : ℤ) = 3 * (pair m).1 - (pair m).2 := by
  have hinv := pair_inv m
  cases m with
  | zero => simp [seq, pair]
  | succ m =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, seq_even]
    have hinv0 := pair_inv m
    rcases hp : pair m with ⟨x, y⟩
    rw [hp] at hinv0
    simp only [pair, hp]
    omega

/-- The solutions in terms of `pair m = (x, y)`. -/
lemma sol_pair (m : ℕ) :
    ((sol (2 * m)).1 : ℤ) = (pair m).2 - 2 * (pair m).1 ∧
    3 * ((sol (2 * m)).2 : ℤ) = 9 * (pair m).1 - 2 * (pair m).2 ∧
    ((sol (2 * m + 1)).1 : ℤ) = (pair m).2 - (pair m).1 ∧
    3 * ((sol (2 * m + 1)).2 : ℤ) = 3 * (pair m).1 + 2 * (pair m).2 := by
  induction m with
  | zero => norm_num [sol, pair]
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hinv := pair_inv m
    rcases hp : pair m with ⟨x, y⟩
    rw [hp] at hinv h1 h2 h3 h4
    have e0 : sol (2 * (m + 1)) = T (sol (2 * m)) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring]; rfl
    have e1 : sol (2 * (m + 1) + 1) = T (sol (2 * m + 1)) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring]; rfl
    rw [e0, e1]
    simp only [pair, hp, T]
    obtain ⟨hx, hle, _⟩ := hinv
    have c1 : ((4 * y - x : ℕ) : ℤ) = 4 * y - x := by push_cast [show x ≤ 4 * y by omega]; ring
    have c2 : ((11 * y - 3 * x : ℕ) : ℤ) = 11 * y - 3 * x := by push_cast [show 3 * x ≤ 11 * y by omega]; ring
    simp only at h1 h2 h3 h4
    rw [c1, c2]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination 5 * h1 + h2
    · linear_combination 24 * h1 + 5 * h2
    · linear_combination 5 * h3 + h4
    · linear_combination 24 * h3 + 5 * h4

lemma seq_step (i : ℕ) : seq (i + 1) = seq i + (sol i).1 := by
  rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show i = 2 * m by omega]
    have h := (sol_pair m).1
    have he := seq_even' m
    have ho : (seq (2 * m + 1) : ℤ) = (pair m).1 := by rw [seq_odd]
    have : (seq (2 * m + 1) : ℤ) = seq (2 * m) + (sol (2 * m)).1 := by rw [ho, he, h]; ring
    exact_mod_cast this
  · rw [hm]
    have h := (sol_pair m).right.right.left
    have ho : (seq (2 * m + 1) : ℤ) = (pair m).1 := by rw [seq_odd]
    have he : (seq (2 * m + 1 + 1) : ℤ) = (pair m).2 := by rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, seq_even]
    have : (seq (2 * m + 1 + 1) : ℤ) = seq (2 * m + 1) + (sol (2 * m + 1)).1 := by rw [ho, he, h]; ring
    exact_mod_cast this

lemma seq_sum (n : ℕ) : seq n = ∑ i ∈ Finset.Icc 1 n, A129445 i := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih, seq_step, A129445_eq]

theorem partial_sums : ∀ n ≥ 1, a085376 n = ∑ i ∈ Finset.Icc 1 n, A129445 i := by
  intro n hn
  rw [a085376_eq_seq hn, seq_sum]

end OMA.P_oeis_a085376_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a085376_c2.main :=
  ⟨OMA.P_oeis_a085376_c2.partial_sums, OMA.P_oeis_a085376_c2.main_proof⟩
