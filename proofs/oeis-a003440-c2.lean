import OMAStatements.S_oeis_a003440_c2
import Mathlib

/-!
Proof of `OMA.S_oeis_a003440_c2.main` (OEIS A003440).

Review status (live `open_review.json` and `community_review.json`):
`oeis-a003440` is absent from both live review files (not flagged, not ruled faithful).

Proof structure:
1. Run-length bijection (adapted from `@Antamansid`'s shortened proof on `main`, PR #225351)
   giving `a n = ∑ k ≤ n, (coeff n k ^ 2 + coeff n (k + 1) * coeff n k)` and Paul D. Hanna's
   closed-form binomial sum formula.
2. Creative telescoping (Zeilberger certificates over `ℚ`) for `S1 n = ∑ k ≤ n, C(k, n - k)^2`:
   - `2 * a n = S1 (n + 2) - S1 (n + 1) - S1 (n - 1) + S1 (n - 2)` for `n ≥ 2`;
   - `n * S1 n + (1 - 2*n) * S1 (n - 1) + (1 - n) * S1 (n - 2) + (3 - 2*n) * S1 (n - 3) + (n - 2) * S1 (n - 4) = 0` for `n ≥ 4`.
3. Formal power series differentiation on `A1 = ∑ S1 n * X^n` yields
   `A1^2 * (1 - 3*X + X^2) * (1 + X + X^2) = 1`, which immediately implies Ralf Stephan's
   algebraic generating function for `A` and R. J. Mathar's order-5 holonomic recurrence.

Credits:
- `@xor2k` (original statement PR #217344 and first proof PR #220394)
- `@Antamansid` (shortened proof on `main`, PR #225351, adapted for Part 1)
- `@pankajarm` (this Kind-A correction edition adding and proving both site conjectures)
-/

open scoped BigOperators

namespace OMA_Helpers

open OMA.S_oeis_a003440_c2

/-! ### Part 1: Run-length bijection and Hanna's formula (adapted from `@Antamansid`, PR #225351) -/

def Good (l : List Bool) : Prop :=
  ∀ (i : ℕ) (b : Bool), l[i]? = some b →
    l[i + 1]? = some b → l[i + 2]? = some b → False

def Starts (b : Bool) (l : List Bool) : Prop :=
  ∀ x, l[0]? = some x → x = b

theorem good_cons (b : Bool) (l : List Bool) :
    Good (b :: l) ↔ (l[0]? = some b → l[1]? ≠ some b) ∧ Good l := by
  constructor
  · intro h
    refine ⟨fun h₀ h₁ => h 0 b (by simp) (by simpa using h₀) (by simpa using h₁), ?_⟩
    intro i x h₀ h₁ h₂
    exact h (i + 1) x (by simpa using h₀) (by simpa using h₁) (by simpa using h₂)
  · rintro ⟨h, ht⟩ i x h₀ h₁ h₂
    cases i with
    | zero =>
        have e : b = x := by simpa using h₀
        subst x
        exact h (by simpa using h₁) (by simpa using h₂)
    | succ i =>
        exact ht i x (by simpa using h₀) (by simpa using h₁) (by simpa using h₂)

theorem starts_not (b : Bool) (l : List Bool) :
    Starts (!b) l ↔ l[0]? ≠ some b := by
  cases l with
  | nil => simp [Starts]
  | cons x xs => cases b <;> cases x <;> simp [Starts]

def emit (b : Bool) : List Bool → List Bool
  | [] => []
  | d :: ds => b :: (if d then b :: emit (!b) ds else emit (!b) ds)

def parse : List Bool → List Bool
  | [] => []
  | [_] => [false]
  | b :: c :: l => if b = c then true :: parse l else false :: parse (c :: l)

theorem starts_emit (b : Bool) (ds : List Bool) : Starts b (emit b ds) := by
  cases ds <;> simp [emit, Starts]

theorem good_emit (b : Bool) (ds : List Bool) : Good (emit b ds) := by
  induction ds generalizing b with
  | nil => simp [emit, Good]
  | cons d ds ih =>
      have h := (starts_not b _).mp (starts_emit (!b) ds)
      have ht := ih (!b)
      have hs : Good (b :: emit (!b) ds) :=
        (good_cons _ _).mpr ⟨fun e => (h e).elim, ht⟩
      cases d
      · simpa [emit] using hs
      · simp only [emit, if_true]
        exact (good_cons _ _).mpr ⟨fun _ => by simpa using h, hs⟩

theorem parse_head (b : Bool) (l : List Bool) (h : Starts (!b) l) :
    parse (b :: l) = false :: parse l := by
  cases l with
  | nil => rfl
  | cons x xs =>
      have hne : b ≠ x := fun e => (starts_not b _).mp h (by simp [e])
      simp [parse, hne]

theorem parse_emit (b : Bool) (ds : List Bool) : parse (emit b ds) = ds := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih =>
      cases d
      · simp [emit, parse_head b _ (starts_emit (!b) ds), ih]
      · simp [emit, parse, ih]

theorem emit_parse (b : Bool) (l : List Bool) (hs : Starts b l) (hg : Good l) :
    emit b (parse l) = l := by
  match l with
  | [] => rfl
  | [x] =>
      have hx := hs x (by simp)
      subst x
      rfl
  | x :: y :: xs =>
      have hx := hs x (by simp)
      subst x
      have ht := (good_cons _ _).mp hg
      by_cases hy : b = y
      · subst y
        have hxs : Starts (!b) xs := (starts_not b _).mpr (by simpa using ht.1 (by simp))
        have e := emit_parse (!b) xs hxs ((good_cons _ _).mp ht.2).2
        simp [parse, emit, e]
      · have hys : Starts (!b) (y :: xs) := (starts_not b _).mpr (by simpa using Ne.symm hy)
        have e := emit_parse (!b) (y :: xs) hys ht.2
        simp [parse, emit, hy, e]
termination_by l.length

def splitRuns : List Bool → List Bool × List Bool
  | [] => ([], [])
  | d :: ds => (d :: (splitRuns ds).2, (splitRuns ds).1)

def joinRuns : List Bool → List Bool → List Bool
  | [], _ => []
  | x :: xs, ys => x :: joinRuns ys xs
termination_by xs ys => xs.length + ys.length

theorem join_split (ds : List Bool) :
    joinRuns (splitRuns ds).1 (splitRuns ds).2 = ds := by
  induction ds with
  | nil => simp [splitRuns, joinRuns]
  | cons d ds ih => simp [splitRuns, joinRuns, ih]

def Shape (p : List Bool × List Bool) : Prop :=
  p.1.length = p.2.length ∨ p.1.length = p.2.length + 1

theorem shape_split (ds : List Bool) : Shape (splitRuns ds) := by
  induction ds with
  | nil => simp [Shape, splitRuns]
  | cons d ds ih =>
      simp only [Shape, splitRuns, List.length_cons] at *
      omega

theorem split_join (xs ys : List Bool) (h : Shape (xs, ys)) :
    splitRuns (joinRuns xs ys) = (xs, ys) := by
  induction xs generalizing ys <;> cases ys <;> simp only [Shape, List.length_cons,
    List.length_nil] at h
  · simp [joinRuns, splitRuns]
  · omega
  case cons.nil x xs ih =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, joinRuns, splitRuns]
  case cons.cons x xs ih y ys =>
    rw [joinRuns, joinRuns]
    simp [splitRuns, ih ys (by simp only [Shape]; omega)]

def weight (ds : List Bool) : ℕ := ds.length + ds.count true

theorem weight_cons (d : Bool) (ds : List Bool) :
    weight (d :: ds) = weight ds + (if d then 2 else 1) := by
  cases d <;> simp [weight] <;> omega

theorem counts_emit (b : Bool) (ds : List Bool) :
    (emit b ds).count b = weight (splitRuns ds).1 ∧
    (emit b ds).count (!b) = weight (splitRuns ds).2 := by
  induction ds generalizing b with
  | nil => simp [emit, splitRuns, weight]
  | cons d ds ih =>
      have h := ih (!b)
      cases b <;> cases d <;>
        simp_all [emit, splitRuns, weight_cons, Nat.add_comm] <;> omega

theorem sum_counts (l : List Bool) : l.count false + l.count true = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      cases b <;> simp <;> omega

def listEquiv (k : ℕ) : (Fin k → Bool) ≃ {l : List Bool // l.length = k} where
  toFun v := ⟨List.ofFn v, by simp⟩
  invFun l i := l.1[i.val]'(by simpa only [l.2] using i.isLt)
  left_inv v := by
    funext i
    simp [List.getElem_ofFn]
  right_inv := by
    rintro ⟨l, rfl⟩
    exact Subtype.ext l.ofFn_get

theorem ofFn_get_some {k : ℕ} (v : Fin k → Bool) (i : ℕ) (b : Bool) :
    (List.ofFn v)[i]? = some b ↔ ∃ h : i < k, v ⟨i, h⟩ = b := by
  rw [List.getElem?_eq_some_iff]
  simp [List.getElem_ofFn]

theorem count_ofFn (k : ℕ) (v : Fin k → Bool) (b : Bool) :
    (List.ofFn v).count b = (Finset.univ.filter (fun i => v i = b)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.ofFn_succ, List.count_cons, Finset.card_filter, Fin.sum_univ_succ]
      rw [ih]
      simp only [Finset.card_filter]
      by_cases h : v 0 = b <;> simp [h, Ne.symm, Nat.add_comm]

abbrev Words (n : ℕ) :=
  {l : List Bool // l.length = 2 * n ∧ l.count false = n ∧ Starts false l ∧ Good l}

theorem valid_list (n : ℕ) (v : Fin (2 * n) → Bool) :
    isValidVector n v ↔ (List.ofFn v).count false = n ∧
      Starts false (List.ofFn v) ∧ Good (List.ofFn v) := by
  rw [isValidVector, count_ofFn]
  constructor
  · rintro ⟨hc, hs, hg⟩
    refine ⟨hc, ?_, ?_⟩
    · intro b h
      obtain ⟨hi, hv⟩ := (ofFn_get_some v 0 b).mp h
      exact hv.symm.trans (hs ⟨0, hi⟩ rfl)
    · intro i b h₀ h₁ h₂
      obtain ⟨hi, e₀⟩ := (ofFn_get_some v i b).mp h₀
      obtain ⟨hj, e₁⟩ := (ofFn_get_some v (i + 1) b).mp h₁
      obtain ⟨hk, e₂⟩ := (ofFn_get_some v (i + 2) b).mp h₂
      exact hg ⟨i, hi⟩ ⟨i + 1, hj⟩ ⟨i + 2, hk⟩ rfl rfl
        ⟨e₀.trans e₁.symm, e₁.trans e₂.symm⟩
  · rintro ⟨hc, hs, hg⟩
    refine ⟨hc, ?_, ?_⟩
    · rintro ⟨i, hi⟩ e
      change i = 0 at e
      subst i
      exact hs _ ((ofFn_get_some v 0 _).mpr ⟨hi, rfl⟩)
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ e₁ e₂ ⟨h₁, h₂⟩
      change j = i + 1 at e₁
      change k = j + 1 at e₂
      subst j
      subst k
      exact hg i (v ⟨i, hi⟩) ((ofFn_get_some v i _).mpr ⟨hi, rfl⟩)
        ((ofFn_get_some v (i + 1) _).mpr ⟨hj, h₁.symm⟩)
        ((ofFn_get_some v (i + 2) _).mpr ⟨hk, (h₁.trans h₂).symm⟩)

def wordsEquiv (n : ℕ) : {v // isValidVector n v} ≃ Words n :=
  ((listEquiv (2 * n)).subtypeEquiv
    (q := fun l => l.1.count false = n ∧ Starts false l.1 ∧ Good l.1)
    (valid_list n)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ fun l =>
      l.count false = n ∧ Starts false l ∧ Good l)

def Pairs (n : ℕ) :=
  {p : List Bool × List Bool // weight p.1 = n ∧ weight p.2 = n ∧ Shape p}

def toPairs (n : ℕ) (l : Words n) : Pairs n := by
  have he := emit_parse false l.1 l.2.2.2.1 l.2.2.2.2
  have hc := counts_emit false (parse l.1)
  rw [he] at hc
  refine ⟨splitRuns (parse l.1), ?_, ?_, shape_split _⟩
  · exact hc.1.symm.trans l.2.2.1
  · have hs := sum_counts l.1
    have hl := l.2.1
    have h₀ := l.2.2.1
    have h₁ : l.1.count true = weight (splitRuns (parse l.1)).2 := hc.2
    omega

def fromPairs (n : ℕ) (p : Pairs n) : Words n := by
  let ds := joinRuns p.1.1 p.1.2
  have hds : splitRuns ds = p.1 := split_join _ _ p.2.2.2
  have h := hds ▸ counts_emit false ds
  have h₁ : (emit false ds).count true = weight p.1.2 := h.2
  have hs := sum_counts (emit false ds)
  rw [h.1, h₁, p.2.1, p.2.2.1] at hs
  exact ⟨emit false ds, by omega, h.1.trans p.2.1, starts_emit _ _, good_emit _ _⟩

def pairsEquiv (n : ℕ) : Words n ≃ Pairs n where
  toFun := toPairs n
  invFun := fromPairs n
  left_inv l := by
    apply Subtype.ext
    change emit false
      (joinRuns (splitRuns (parse l.1)).1 (splitRuns (parse l.1)).2) = l.1
    rw [join_split]
    exact emit_parse _ _ l.2.2.2.1 l.2.2.2.2
  right_inv p := by
    apply Subtype.ext
    change splitRuns (parse (emit false (joinRuns p.1.1 p.1.2))) = p.1
    rw [parse_emit]
    exact split_join _ _ p.2.2.2

abbrev Runs (n k : ℕ) := {ds : List Bool // ds.length = k ∧ weight ds = n}

def Fiber (n k : ℕ) :=
  (Runs n k × Runs n k) ⊕ (Runs n (k + 1) × Runs n k)

def pack (n : ℕ) (p : Pairs n) : Σ k : Fin (n + 1), Fiber n k := by
  let k : Fin (n + 1) := ⟨p.1.2.length, by
    have h := p.2.2.1
    simp only [weight] at h
    omega⟩
  exact ⟨k, if h : p.1.1.length = p.1.2.length then
      Sum.inl (⟨p.1.1, h, p.2.1⟩, ⟨p.1.2, rfl, p.2.2.1⟩)
    else
      Sum.inr (⟨p.1.1, p.2.2.2.resolve_left h, p.2.1⟩, ⟨p.1.2, rfl, p.2.2.1⟩)⟩

def unpack (n : ℕ) : (Σ k : Fin (n + 1), Fiber n k) → Pairs n
  | ⟨_, Sum.inl (xs, ys)⟩ =>
      ⟨(xs.1, ys.1), xs.2.2, ys.2.2, Or.inl (xs.2.1.trans ys.2.1.symm)⟩
  | ⟨_, Sum.inr (xs, ys)⟩ =>
      ⟨(xs.1, ys.1), xs.2.2, ys.2.2, Or.inr (xs.2.1.trans (congrArg (· + 1) ys.2.1.symm))⟩

noncomputable def fiberEquiv (n : ℕ) : Pairs n ≃ (Σ k : Fin (n + 1), Fiber n k) where
  toFun := pack n
  invFun := unpack n
  left_inv p := by
    apply Subtype.ext
    by_cases h : p.1.1.length = p.1.2.length <;> simp [pack, unpack, h]
  right_inv s := by
    rcases s with ⟨⟨k, hk⟩, ⟨⟨xs, hx, hw⟩, ⟨ys, hy, hv⟩⟩ | ⟨⟨xs, hx, hw⟩, ⟨ys, hy, hv⟩⟩⟩
    all_goals
      change ys.length = k at hy
      subst k
      simp [pack, unpack, hx]

def RunVectors (n k : ℕ) :=
  {v : Fin k → Bool // k + (Finset.univ.filter (fun i => v i = true)).card = n}

def runVectorsEquiv (n k : ℕ) : RunVectors n k ≃ Runs n k :=
  ((listEquiv k).subtypeEquiv (q := fun l => weight l.1 = n) (by
    intro v
    change _ ↔ weight (List.ofFn v) = n
    rw [weight, List.length_ofFn, count_ofFn])).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ fun l => weight l = n)

instance runsFinite (n k : ℕ) : Finite (Runs n k) :=
  have : Finite (RunVectors n k) := by
    unfold RunVectors
    infer_instance
  Finite.of_equiv (RunVectors n k) (runVectorsEquiv n k)

def masksEquiv (k : ℕ) : (Fin k → Bool) ≃ Finset (Fin k) where
  toFun := fun v => Finset.univ.filter (fun i => v i = true)
  invFun := fun s i => decide (i ∈ s)
  left_inv v := by
    funext i
    cases h : v i <;> simp [h]
  right_inv s := by
    ext i
    simp

def runMasksEquiv (n k : ℕ) (h : k ≤ n) :
    RunVectors n k ≃ ↥((Finset.univ : Finset (Fin k)).powersetCard (n - k)) :=
  (masksEquiv k).subtypeEquiv (by
    intro v
    change k + (Finset.univ.filter (fun i => v i = true)).card = n ↔
      Finset.univ.filter (fun i => v i = true) ∈ Finset.univ.powersetCard (n - k)
    rw [Finset.mem_powersetCard]
    simp only [Finset.subset_univ, true_and]
    omega)

def coeff (n k : ℕ) : ℕ := if k ≤ n then Nat.choose k (n - k) else 0

theorem card_runs (n k : ℕ) : Nat.card (Runs n k) = coeff n k := by
  by_cases h : k ≤ n
  · rw [coeff, if_pos h, ← Nat.card_congr (runVectorsEquiv n k),
      Nat.card_congr (runMasksEquiv n k h), Nat.card_eq_fintype_card,
      Fintype.card_coe, Finset.card_powersetCard]
    simp
  · rw [coeff, if_neg h]
    exact Nat.card_eq_zero.mpr (.inl ⟨fun ⟨_, hl, hw⟩ => h (by unfold weight at hw; omega)⟩)

instance fiberFinite (n k : ℕ) : Finite (Fiber n k) := by
  unfold Fiber
  infer_instance

theorem a_count (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1),
      (coeff n k * coeff n k + coeff n (k + 1) * coeff n k) := by
  unfold a
  rw [Nat.card_congr (wordsEquiv n), Nat.card_congr (pairsEquiv n),
    Nat.card_congr (fiberEquiv n), Nat.card_sigma]
  simp only [Fiber, Nat.card_sum, Nat.card_prod, card_runs]
  rw [← Fin.sum_univ_eq_sum_range]

theorem squares (n : ℕ) (hn : 0 < n) :
    2 * a n = ∑ k ∈ Finset.range (n + 1), (coeff n k + coeff n (k + 1)) ^ 2 := by
  let c := coeff n
  have hzero : c 0 = 0 := by simp [c, coeff, Nat.choose_eq_zero_of_lt hn]
  have hend : c (n + 1) = 0 := by simp [c, coeff]
  have hs : (∑ k ∈ Finset.range (n + 1), c (k + 1) ^ 2) =
      ∑ k ∈ Finset.range (n + 1), c k ^ 2 := by
    have h := Finset.sum_range_succ (fun k => c k ^ 2) (n + 1)
    rw [Finset.sum_range_succ' (fun k => c k ^ 2) (n + 1)] at h
    simpa [hzero, hend] using h
  symm
  calc
    (∑ k ∈ Finset.range (n + 1), (c k + c (k + 1)) ^ 2) =
        ∑ k ∈ Finset.range (n + 1), (c k ^ 2 + 2 * (c (k + 1) * c k) + c (k + 1) ^ 2) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 2 * a n := by
      rw [a_count]
      change _ = 2 * ∑ k ∈ Finset.range (n + 1), (c k * c k + c (k + 1) * c k)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hs]
      simp only [pow_two]
      ring

/-! ### Part 2: Creative telescoping for `S1 n = ∑ k ≤ n, C(k, n - k)^2` -/

def S1 (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), coeff n k ^ 2

def cc (n k : ℕ) : ℚ := (coeff n k : ℚ)

def F (n k : ℕ) : ℚ := cc n k ^ 2

lemma cc_eq_zero_of_gt {n k : ℕ} (h : n < k) : cc n k = 0 := by
  simp [cc, coeff, Nat.not_le.mpr h]

lemma cc_eq_zero_of_two_mul_lt {n k : ℕ} (h : 2 * k < n) : cc n k = 0 := by
  simp only [cc, coeff]
  split_ifs with hkn
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rfl

lemma F_eq_zero_of_gt {n k : ℕ} (h : n < k) : F n k = 0 := by
  simp [F, cc_eq_zero_of_gt h]

lemma F_eq_zero_of_two_mul_lt {n k : ℕ} (h : 2 * k < n) : F n k = 0 := by
  simp [F, cc_eq_zero_of_two_mul_lt h]

lemma mul_choose_succ_eq (a b : ℕ) :
    (a + 1) * Nat.choose a b = (b + 1) * Nat.choose (a + 1) (b + 1) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b => simp [Nat.choose_eq_zero_of_lt (show 1 < b + 2 by omega)]
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      have h1 := ih b
      have h2 := ih (b + 1)
      have h3 : Nat.choose (a + 1) (b + 1) = Nat.choose a b + Nat.choose a (b + 1) :=
        Nat.choose_succ_succ a b
      calc
        (a + 1 + 1) * Nat.choose (a + 1) (b + 1)
            = (a + 1) * Nat.choose a b + (a + 1) * Nat.choose a (b + 1) +
                Nat.choose (a + 1) (b + 1) := by rw [h3]; ring
        _ = (b + 1) * Nat.choose (a + 1) (b + 1) +
              (b + 1 + 1) * Nat.choose (a + 1) (b + 1 + 1) +
              Nat.choose (a + 1) (b + 1) := by rw [h1, h2]
        _ = (b + 1 + 1) * Nat.choose (a + 1 + 1) (b + 1 + 1) := by
          rw [Nat.choose_succ_succ (a + 1) (b + 1)]; ring

lemma cc_sub_one {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) (h2 : n ≤ 2 * k) :
    (2 * (k : ℚ) - (n : ℚ) + 1) * cc (n - 1) k = ((n : ℚ) - (k : ℚ)) * cc n k := by
  by_cases hlt : k < n
  · have hle : k ≤ n - 1 := by omega
    simp only [cc, coeff, if_pos hle, if_pos hkn]
    have hnat : (k - (n - 1 - k)) * Nat.choose k (n - 1 - k) =
        (n - k) * Nat.choose k (n - k) := by
      have h1 := Nat.choose_succ_right_eq k (n - 1 - k)
      have h2' : n - 1 - k + 1 = n - k := by omega
      rw [h2'] at h1
      linarith
    have hcast : (((k - (n - 1 - k) : ℕ) : ℚ) * (Nat.choose k (n - 1 - k) : ℚ)) =
        ((n - k : ℕ) : ℚ) * (Nat.choose k (n - k) : ℚ) := by
      exact_mod_cast hnat
    have he1 : ((k - (n - 1 - k) : ℕ) : ℚ) = 2 * (k : ℚ) - (n : ℚ) + 1 := by
      have : k - (n - 1 - k) + n = 2 * k + 1 := by omega
      have hq : ((k - (n - 1 - k) : ℕ) : ℚ) + (n : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast this
      linarith
    have he2 : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
      rw [Nat.cast_sub hkn]
    rw [he1, he2] at hcast
    exact hcast
  · have hEq : k = n := by omega
    subst hEq
    rw [cc_eq_zero_of_gt (by omega)]; ring

lemma cc_sub_two_sub_one {n k : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (hkn : k ≤ n) (h2 : n ≤ 2 * k) :
    (k : ℚ) * cc (n - 2) (k - 1) = ((n : ℚ) - (k : ℚ)) * cc n k := by
  by_cases hlt : k < n
  · have hle : k - 1 ≤ n - 2 := by omega
    simp only [cc, coeff, if_pos hle, if_pos hkn]
    have hnat : k * Nat.choose (k - 1) (n - 2 - (k - 1)) =
        (n - k) * Nat.choose k (n - k) := by
      have h1 := mul_choose_succ_eq (k - 1) (n - 2 - (k - 1))
      have he1 : k - 1 + 1 = k := by omega
      have he2 : n - 2 - (k - 1) + 1 = n - k := by omega
      rw [he1, he2] at h1
      linarith
    have hcast : ((k : ℚ) * (Nat.choose (k - 1) (n - 2 - (k - 1)) : ℚ)) =
        ((n - k : ℕ) : ℚ) * (Nat.choose k (n - k) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub hkn] at hcast
    exact hcast
  · have hEq : k = n := by omega
    subst hEq
    rw [cc_eq_zero_of_gt (by omega)]; ring

lemma cc_add_one_add_one {n k : ℕ} (hkn : k ≤ n) (h2 : n ≤ 2 * k) :
    (2 * (k : ℚ) - (n : ℚ) + 1) * cc (n + 1) (k + 1) = ((k : ℚ) + 1) * cc n k := by
  have hle : k + 1 ≤ n + 1 := by omega
  simp only [cc, coeff, if_pos hle, if_pos hkn]
  have hsub : n + 1 - (k + 1) = n - k := by omega
  rw [hsub]
  have hnat : (k + 1 - (n - k)) * Nat.choose (k + 1) (n - k) =
      (k + 1) * Nat.choose k (n - k) := by
    have hsym := Nat.choose_symm (show n - k ≤ k + 1 by omega)
    have hsym2 := Nat.choose_symm (show n - k ≤ k by omega)
    rw [← hsym, ← hsym2]
    have h3 := mul_choose_succ_eq k (k - (n - k))
    have he : k - (n - k) + 1 = k + 1 - (n - k) := by omega
    rw [he] at h3
    linarith
  have hcast : (((k + 1 - (n - k) : ℕ) : ℚ) * (Nat.choose (k + 1) (n - k) : ℚ)) =
      ((k + 1 : ℕ) : ℚ) * (Nat.choose k (n - k) : ℚ) := by
    exact_mod_cast hnat
  have he1 : ((k + 1 - (n - k) : ℕ) : ℚ) = 2 * (k : ℚ) - (n : ℚ) + 1 := by
    have : k + 1 - (n - k) + n = 2 * k + 1 := by omega
    have hq : ((k + 1 - (n - k) : ℕ) : ℚ) + (n : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast this
    linarith
  rw [he1, Nat.cast_add, Nat.cast_one] at hcast
  exact hcast

lemma cc_add_two_add_two {n k : ℕ} (hkn : k ≤ n) (h2 : n ≤ 2 * k) :
    (2 * (k : ℚ) - (n : ℚ) + 1) * (2 * (k : ℚ) - (n : ℚ) + 2) * cc (n + 2) (k + 2) =
      ((k : ℚ) + 1) * ((k : ℚ) + 2) * cc n k := by
  have h1 := cc_add_one_add_one hkn h2
  have h2' := cc_add_one_add_one (n := n + 1) (k := k + 1) (by omega) (by omega)
  push_cast at h2'
  have hmul : (2 * (k : ℚ) - (n : ℚ) + 1) *
      ((2 * ((k : ℚ) + 1) - ((n : ℚ) + 1) + 1) * cc (n + 2) (k + 2)) =
      (2 * (k : ℚ) - (n : ℚ) + 1) * (((k : ℚ) + 1 + 1) * cc (n + 1) (k + 1)) := by
    rw [h2']
  linear_combination hmul + ((k : ℚ) + 2) * h1

lemma cc_same_add_one {n k : ℕ} (hkn : k ≤ n) (h2 : n ≤ 2 * k) :
    (2 * (k : ℚ) - (n : ℚ) + 1) * (2 * (k : ℚ) - (n : ℚ) + 2) * cc n (k + 1) =
      ((k : ℚ) + 1) * ((n : ℚ) - (k : ℚ)) * cc n k := by
  have h1 := cc_add_one_add_one hkn h2
  have h2' := cc_sub_one (n := n + 1) (k := k + 1) (by omega) (by omega) (by omega)
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub] at h2'
  push_cast at h2'
  have hmul : (2 * (k : ℚ) - (n : ℚ) + 1) *
      ((2 * ((k : ℚ) + 1) - ((n : ℚ) + 1) + 1) * cc n (k + 1)) =
      (2 * (k : ℚ) - (n : ℚ) + 1) * (((n : ℚ) + 1 - ((k : ℚ) + 1)) * cc (n + 1) (k + 1)) := by
    rw [h2']
  linear_combination hmul + ((n : ℚ) - (k : ℚ)) * h1

lemma cc_sub_three_sub_one {n k : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) (hkn : k ≤ n) (h2 : n ≤ 2 * k) :
    (k : ℚ) * (2 * (k : ℚ) - (n : ℚ) + 1) * cc (n - 3) (k - 1) =
      ((n : ℚ) - (k : ℚ)) * ((n : ℚ) - (k : ℚ) - 1) * cc n k := by
  by_cases hlt : k + 1 ≤ n
  · have h1 := cc_sub_two_sub_one hk (by omega) hkn h2
    have h2' := cc_sub_one (n := n - 2) (k := k - 1) (by omega) (by omega) (by omega)
    have hsub : n - 2 - 1 = n - 3 := by omega
    rw [hsub] at h2'
    have hck : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub hk
    have hcn : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := Nat.cast_sub (by omega)
    rw [hck, hcn] at h2'
    have hmul : (k : ℚ) * ((2 * ((k : ℚ) - 1) - ((n : ℚ) - 2) + 1) * cc (n - 3) (k - 1)) =
        (k : ℚ) * ((((n : ℚ) - 2) - ((k : ℚ) - 1)) * cc (n - 2) (k - 1)) := by
      rw [h2']
    linear_combination hmul + ((n : ℚ) - (k : ℚ) - 1) * h1
  · have hEq : k = n := by omega
    subst hEq
    rw [cc_eq_zero_of_gt (by omega)]; ring

lemma cc_sub_four_sub_two {n k : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n) (hkn : k ≤ n) (h2 : n ≤ 2 * k) :
    (k : ℚ) * ((k : ℚ) - 1) * cc (n - 4) (k - 2) =
      ((n : ℚ) - (k : ℚ)) * ((n : ℚ) - (k : ℚ) - 1) * cc n k := by
  by_cases hlt : k + 1 ≤ n
  · have h1 := cc_sub_two_sub_one (by omega) (by omega) hkn h2
    have h2' := cc_sub_two_sub_one (n := n - 2) (k := k - 1) (by omega) (by omega) (by omega) (by omega)
    have hsub1 : n - 2 - 2 = n - 4 := by omega
    have hsub2 : k - 1 - 1 = k - 2 := by omega
    rw [hsub1, hsub2] at h2'
    have hck : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub (by omega)
    have hcn : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := Nat.cast_sub (by omega)
    rw [hck, hcn] at h2'
    have hmul : (k : ℚ) * (((k : ℚ) - 1) * cc (n - 4) (k - 2)) =
        (k : ℚ) * ((((n : ℚ) - 2) - ((k : ℚ) - 1)) * cc (n - 2) (k - 1)) := by
      rw [h2']
    linear_combination hmul + ((n : ℚ) - (k : ℚ) - 1) * h1
  · have hEq : k = n := by omega
    subst hEq
    rw [cc_eq_zero_of_gt (by omega)]; ring

/-! #### Certificate 1: `2 * a n = S1 (n + 2) - S1 (n + 1) - S1 (n - 1) + S1 (n - 2)` -/

def G1 (n k : ℕ) : ℚ :=
  if k = 0 then 0
  else (((k : ℚ) ^ 2 + 2 * (k : ℚ) * (n : ℚ) - (n : ℚ) ^ 2) / (k : ℚ) ^ 2) * F n k

lemma step1_summand {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    F (n + 2) (k + 2) - F (n + 1) (k + 1) - F (n - 1) k + F (n - 2) (k - 1) -
      2 * cc n k ^ 2 - 2 * cc n k * cc n (k + 1) =
    G1 n (k + 1) - G1 n k := by
  by_cases hgt : n < k
  · rw [F_eq_zero_of_gt (by omega), F_eq_zero_of_gt (by omega),
      F_eq_zero_of_gt (by omega), F_eq_zero_of_gt (by omega),
      cc_eq_zero_of_gt hgt, cc_eq_zero_of_gt (by omega)]
    simp [G1, F_eq_zero_of_gt hgt, F_eq_zero_of_gt (show n < k + 1 by omega)]
  · push Not at hgt
    by_cases hlt2 : 2 * k + 2 < n
    · rw [F_eq_zero_of_two_mul_lt (by omega), F_eq_zero_of_two_mul_lt (by omega),
        F_eq_zero_of_two_mul_lt (by omega), F_eq_zero_of_two_mul_lt (by omega),
        cc_eq_zero_of_two_mul_lt (by omega), cc_eq_zero_of_two_mul_lt (by omega)]
      simp [G1, F_eq_zero_of_two_mul_lt (show 2 * k < n by omega),
        F_eq_zero_of_two_mul_lt (show 2 * (k + 1) < n by omega)]
    · by_cases heq2 : 2 * k + 2 = n
      · have hF1 : F (n + 2) (k + 2) = 1 := by
          simp [F, cc, coeff, show k + 2 ≤ n + 2 by omega, show n + 2 - (k + 2) = k + 2 by omega]
        have hF2 : F (n + 1) (k + 1) = 0 := F_eq_zero_of_two_mul_lt (by omega)
        have hF3 : F (n - 1) k = 0 := F_eq_zero_of_two_mul_lt (by omega)
        have hF4 : F (n - 2) (k - 1) = 0 := F_eq_zero_of_two_mul_lt (by omega)
        have hc0 : cc n k = 0 := cc_eq_zero_of_two_mul_lt (by omega)
        have hFn1 : F n (k + 1) = 1 := by
          simp [F, cc, coeff, show k + 1 ≤ n by omega, show n - (k + 1) = k + 1 by omega]
        have hFn0 : F n k = 0 := F_eq_zero_of_two_mul_lt (by omega)
        rw [hF1, hF2, hF3, hF4, hc0]
        simp only [G1, Nat.succ_ne_zero, if_false, hFn1, hFn0, mul_zero, sub_zero,
          show k ≠ 0 by omega]
        have hnq : (n : ℚ) = 2 * (k : ℚ) + 2 := by exact_mod_cast heq2.symm
        have hkp : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
        have hne : (k : ℚ) + 1 ≠ 0 := by positivity
        rw [hkp, hnq]
        field_simp
        ring
      · by_cases heq1 : 2 * k + 1 = n
        · have hF1 : F (n + 2) (k + 2) = ((k : ℚ) + 2) ^ 2 := by
            simp only [F, cc, coeff, if_pos (show k + 2 ≤ n + 2 by omega)]
            have hsub : n + 2 - (k + 2) = k + 1 := by omega
            rw [hsub, Nat.choose_succ_self_right]; push_cast; ring
          have hF2 : F (n + 1) (k + 1) = 1 := by
            simp [F, cc, coeff, show k + 1 ≤ n + 1 by omega, show n + 1 - (k + 1) = k + 1 by omega]
          have hF3 : F (n - 1) k = 1 := by
            simp [F, cc, coeff, show k ≤ n - 1 by omega, show n - 1 - k = k by omega]
          have hF4 : F (n - 2) (k - 1) = 0 := F_eq_zero_of_two_mul_lt (by omega)
          have hc0 : cc n k = 0 := cc_eq_zero_of_two_mul_lt (by omega)
          have hFn1 : F n (k + 1) = ((k : ℚ) + 1) ^ 2 := by
            simp only [F, cc, coeff, if_pos (show k + 1 ≤ n by omega)]
            have hsub : n - (k + 1) = k := by omega
            rw [hsub, Nat.choose_succ_self_right]; push_cast; ring
          have hFn0 : F n k = 0 := F_eq_zero_of_two_mul_lt (by omega)
          rw [hF1, hF2, hF3, hF4, hc0]
          simp only [G1, Nat.succ_ne_zero, if_false, hFn1, hFn0, mul_zero, sub_zero,
            show k ≠ 0 by omega]
          have hnq : (n : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast heq1.symm
          have hkp : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
          have hne : (k : ℚ) + 1 ≠ 0 := by positivity
          rw [hkp, hnq]
          field_simp
          ring
        · have h2 : n ≤ 2 * k := by omega
          have hk0 : (k : ℚ) ≠ 0 := by positivity
          have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
          have hd1 : 2 * (k : ℚ) - (n : ℚ) + 1 ≠ 0 := by
            have : (n : ℚ) ≤ 2 * (k : ℚ) := by exact_mod_cast h2
            linarith
          have hd2 : 2 * (k : ℚ) - (n : ℚ) + 2 ≠ 0 := by
            have : (n : ℚ) ≤ 2 * (k : ℚ) := by exact_mod_cast h2
            linarith
          have hd12 : (2 * (k : ℚ) - (n : ℚ) + 1) * (2 * (k : ℚ) - (n : ℚ) + 2) ≠ 0 :=
            mul_ne_zero hd1 hd2
          have e1 : cc (n + 2) (k + 2) =
              ((k : ℚ) + 1) * ((k : ℚ) + 2) / ((2 * (k : ℚ) - (n : ℚ) + 1) * (2 * (k : ℚ) - (n : ℚ) + 2)) * cc n k := by
            have h := cc_add_two_add_two hgt h2
            rw [div_mul_eq_mul_div, eq_div_iff hd12]; linarith
          have e2 : cc (n + 1) (k + 1) =
              ((k : ℚ) + 1) / (2 * (k : ℚ) - (n : ℚ) + 1) * cc n k := by
            have h := cc_add_one_add_one hgt h2
            rw [div_mul_eq_mul_div, eq_div_iff hd1]; linarith
          have e3 : cc (n - 1) k =
              ((n : ℚ) - (k : ℚ)) / (2 * (k : ℚ) - (n : ℚ) + 1) * cc n k := by
            have h := cc_sub_one (by omega) hgt h2
            rw [div_mul_eq_mul_div, eq_div_iff hd1]; linarith
          have e4 : cc (n - 2) (k - 1) =
              ((n : ℚ) - (k : ℚ)) / (k : ℚ) * cc n k := by
            have h := cc_sub_two_sub_one hk (by omega) hgt h2
            rw [div_mul_eq_mul_div, eq_div_iff hk0]; linarith
          have e5 : cc n (k + 1) =
              ((k : ℚ) + 1) * ((n : ℚ) - (k : ℚ)) /
                ((2 * (k : ℚ) - (n : ℚ) + 1) * (2 * (k : ℚ) - (n : ℚ) + 2)) * cc n k := by
            have h := cc_same_add_one hgt h2
            rw [div_mul_eq_mul_div, eq_div_iff hd12]; linarith
          simp only [F, G1, Nat.succ_ne_zero, if_false, show k ≠ 0 by omega]
          rw [e1, e2, e3, e4, e5]
          have hkp : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
          have hm : (n : ℚ) = 2 * (k : ℚ) - ((2 * k - n : ℕ) : ℚ) := by
            have : (2 * k - n) + n = 2 * k := by omega
            have hq : ((2 * k - n : ℕ) : ℚ) + (n : ℚ) = 2 * (k : ℚ) := by exact_mod_cast this
            linarith
          rw [hkp, hm]
          have hs1 : 2 * (k : ℚ) - (2 * (k : ℚ) - ((2 * k - n : ℕ) : ℚ)) + 1 = ((2 * k - n : ℕ) : ℚ) + 1 := by ring
          have hs2 : 2 * (k : ℚ) - (2 * (k : ℚ) - ((2 * k - n : ℕ) : ℚ)) + 2 = ((2 * k - n : ℕ) : ℚ) + 2 := by ring
          rw [hs1, hs2]
          field_simp
          ring

lemma sum_Ico_sub (f : ℕ → ℚ) {a b : ℕ} (h : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [Finset.sum_Ico_succ_top hab, ih hab]; ring
    · have ha : a = b + 1 := by omega
      subst ha; simp

lemma sum_F_eq_S1 (n : ℕ) : (S1 n : ℚ) = ∑ k ∈ Finset.range (n + 1), F n k := by
  simp [S1, F, cc]

lemma two_mul_a_eq_S1_comb (n : ℕ) (hn : 2 ≤ n) :
    2 * (a n : ℤ) = (S1 (n + 2) : ℤ) - (S1 (n + 1) : ℤ) - (S1 (n - 1) : ℤ) + (S1 (n - 2) : ℤ) := by
  by_cases hn2 : n = 2
  · subst hn2
    have ha2 : a 2 = 3 := by
      rw [a_count]
      simp [Finset.sum_range_succ, coeff]
    have hS : S1 4 = 11 ∧ S1 3 = 5 ∧ S1 1 = 1 ∧ S1 0 = 1 := by decide
    simp [ha2, hS]
  · have hn3 : 3 ≤ n := by omega
    suffices hq : 2 * (a n : ℚ) =
        (S1 (n + 2) : ℚ) - (S1 (n + 1) : ℚ) - (S1 (n - 1) : ℚ) + (S1 (n - 2) : ℚ) by
      exact_mod_cast hq
    have htel : ∑ k ∈ Finset.Ico 1 (n + 2),
        (F (n + 2) (k + 2) - F (n + 1) (k + 1) - F (n - 1) k + F (n - 2) (k - 1) -
          2 * cc n k ^ 2 - 2 * cc n k * cc n (k + 1)) = 0 := by
      calc
        ∑ k ∈ Finset.Ico 1 (n + 2),
            (F (n + 2) (k + 2) - F (n + 1) (k + 1) - F (n - 1) k + F (n - 2) (k - 1) -
              2 * cc n k ^ 2 - 2 * cc n k * cc n (k + 1))
            = ∑ k ∈ Finset.Ico 1 (n + 2), (G1 n (k + 1) - G1 n k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          exact step1_summand hn3 (Finset.mem_Ico.mp hk).1
        _ = G1 n (n + 2) - G1 n 1 := by
          rw [sum_Ico_sub (G1 n) (by omega)]
        _ = 0 := by
          have h1 : G1 n (n + 2) = 0 := by
            simp [G1, F_eq_zero_of_gt (show n < n + 2 by omega)]
          have h2 : G1 n 1 = 0 := by
            simp [G1, F_eq_zero_of_two_mul_lt (show 2 * 1 < n by omega)]
          rw [h1, h2, sub_self]
    -- Relate each sum over Ico 1 (n + 2) to the corresponding S1 or a
    have hs1 : ∑ k ∈ Finset.Ico 1 (n + 2), F (n + 2) (k + 2) = (S1 (n + 2) : ℚ) := by
      rw [sum_F_eq_S1]
      have hshift : ∑ k ∈ Finset.Ico 1 (n + 2), F (n + 2) (k + 2) =
          ∑ k ∈ Finset.Ico 3 (n + 4), F (n + 2) k := by
        refine Finset.sum_bij (fun k _ => k + 2) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro k₁ _ k₂ _ h; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj; refine ⟨j - 2, ?_, by omega⟩; simp only [Finset.mem_Ico]; omega
        · intro k _; rfl
      rw [hshift, show Finset.range (n + 2 + 1) = Finset.Ico 0 (n + 3) from by ext x; simp; omega]
      have hsplit : ∑ k ∈ Finset.Ico 0 (n + 3), F (n + 2) k =
          ∑ k ∈ Finset.Ico 0 3, F (n + 2) k + ∑ k ∈ Finset.Ico 3 (n + 3), F (n + 2) k := by
        rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
      have hhead : ∑ k ∈ Finset.Ico 0 3, F (n + 2) k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        exact F_eq_zero_of_two_mul_lt (by simp only [Finset.mem_Ico] at hk; omega)
      have htail : ∑ k ∈ Finset.Ico 3 (n + 4), F (n + 2) k =
          ∑ k ∈ Finset.Ico 3 (n + 3), F (n + 2) k + F (n + 2) (n + 3) := by
        rw [Finset.sum_Ico_succ_top (by omega)]
      rw [htail, F_eq_zero_of_gt (by omega), add_zero, hsplit, hhead, zero_add]
    have hs2 : ∑ k ∈ Finset.Ico 1 (n + 2), F (n + 1) (k + 1) = (S1 (n + 1) : ℚ) := by
      rw [sum_F_eq_S1]
      have hshift : ∑ k ∈ Finset.Ico 1 (n + 2), F (n + 1) (k + 1) =
          ∑ k ∈ Finset.Ico 2 (n + 3), F (n + 1) k := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro k₁ _ k₂ _ h; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj; refine ⟨j - 1, ?_, by omega⟩; simp only [Finset.mem_Ico]; omega
        · intro k _; rfl
      rw [hshift, show Finset.range (n + 1 + 1) = Finset.Ico 0 (n + 2) from by ext x; simp; omega]
      have hsplit : ∑ k ∈ Finset.Ico 0 (n + 2), F (n + 1) k =
          ∑ k ∈ Finset.Ico 0 2, F (n + 1) k + ∑ k ∈ Finset.Ico 2 (n + 2), F (n + 1) k := by
        rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
      have hhead : ∑ k ∈ Finset.Ico 0 2, F (n + 1) k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        exact F_eq_zero_of_two_mul_lt (by simp only [Finset.mem_Ico] at hk; omega)
      have htail : ∑ k ∈ Finset.Ico 2 (n + 3), F (n + 1) k =
          ∑ k ∈ Finset.Ico 2 (n + 2), F (n + 1) k + F (n + 1) (n + 2) := by
        rw [Finset.sum_Ico_succ_top (by omega)]
      rw [htail, F_eq_zero_of_gt (by omega), add_zero, hsplit, hhead, zero_add]
    have hs3 : ∑ k ∈ Finset.Ico 1 (n + 2), F (n - 1) k = (S1 (n - 1) : ℚ) := by
      rw [sum_F_eq_S1, show Finset.range (n - 1 + 1) = Finset.Ico 0 n from by ext x; simp; omega]
      have hsplit1 : ∑ k ∈ Finset.Ico 0 n, F (n - 1) k =
          ∑ k ∈ Finset.Ico 0 1, F (n - 1) k + ∑ k ∈ Finset.Ico 1 n, F (n - 1) k := by
        rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
      have hhead : ∑ k ∈ Finset.Ico 0 1, F (n - 1) k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        exact F_eq_zero_of_two_mul_lt (by simp only [Finset.mem_Ico] at hk; omega)
      have hsplit2 : ∑ k ∈ Finset.Ico 1 (n + 2), F (n - 1) k =
          ∑ k ∈ Finset.Ico 1 n, F (n - 1) k + ∑ k ∈ Finset.Ico n (n + 2), F (n - 1) k := by
        rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
      have htail : ∑ k ∈ Finset.Ico n (n + 2), F (n - 1) k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        exact F_eq_zero_of_gt (by simp only [Finset.mem_Ico] at hk; omega)
      rw [hsplit2, htail, add_zero, hsplit1, hhead, zero_add]
    have hs4 : ∑ k ∈ Finset.Ico 1 (n + 2), F (n - 2) (k - 1) = (S1 (n - 2) : ℚ) := by
      rw [sum_F_eq_S1]
      have hshift : ∑ k ∈ Finset.Ico 1 (n + 2), F (n - 2) (k - 1) =
          ∑ k ∈ Finset.Ico 0 (n + 1), F (n - 2) k := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro j hj; refine ⟨j + 1, ?_, by omega⟩; simp only [Finset.mem_Ico] at hj ⊢; omega
        · intro k _; rfl
      rw [hshift, show Finset.range (n - 2 + 1) = Finset.Ico 0 (n - 1) from by ext x; simp; omega]
      have hsplit : ∑ k ∈ Finset.Ico 0 (n + 1), F (n - 2) k =
          ∑ k ∈ Finset.Ico 0 (n - 1), F (n - 2) k + ∑ k ∈ Finset.Ico (n - 1) (n + 1), F (n - 2) k := by
        rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
      have htail : ∑ k ∈ Finset.Ico (n - 1) (n + 1), F (n - 2) k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        exact F_eq_zero_of_gt (by simp only [Finset.mem_Ico] at hk; omega)
      rw [hsplit, htail, add_zero]
    have hsa : ∑ k ∈ Finset.Ico 1 (n + 2), (2 * cc n k ^ 2 + 2 * cc n k * cc n (k + 1)) =
        2 * (a n : ℚ) := by
      have haq : (a n : ℚ) = ∑ k ∈ Finset.range (n + 1),
          (cc n k ^ 2 + cc n k * cc n (k + 1)) := by
        rw [a_count]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [cc]; ring
      rw [haq, Finset.mul_sum, show Finset.range (n + 1) = Finset.Ico 0 (n + 1) from by ext x; simp]
      have hsplit1 : ∑ k ∈ Finset.Ico 0 (n + 1), 2 * (cc n k ^ 2 + cc n k * cc n (k + 1)) =
          ∑ k ∈ Finset.Ico 0 1, 2 * (cc n k ^ 2 + cc n k * cc n (k + 1)) +
          ∑ k ∈ Finset.Ico 1 (n + 1), 2 * (cc n k ^ 2 + cc n k * cc n (k + 1)) := by
        rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
      have hhead : ∑ k ∈ Finset.Ico 0 1, 2 * (cc n k ^ 2 + cc n k * cc n (k + 1)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [cc_eq_zero_of_two_mul_lt (by simp only [Finset.mem_Ico] at hk; omega)]; ring
      have hsplit2 : ∑ k ∈ Finset.Ico 1 (n + 2), (2 * cc n k ^ 2 + 2 * cc n k * cc n (k + 1)) =
          ∑ k ∈ Finset.Ico 1 (n + 1), (2 * cc n k ^ 2 + 2 * cc n k * cc n (k + 1)) +
          (2 * cc n (n + 1) ^ 2 + 2 * cc n (n + 1) * cc n (n + 2)) := by
        rw [Finset.sum_Ico_succ_top (by omega)]
      rw [hsplit2, cc_eq_zero_of_gt (show n < n + 1 by omega), hsplit1, hhead]
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, add_zero, zero_add]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hexp : ∑ k ∈ Finset.Ico 1 (n + 2),
        (F (n + 2) (k + 2) - F (n + 1) (k + 1) - F (n - 1) k + F (n - 2) (k - 1) -
          2 * cc n k ^ 2 - 2 * cc n k * cc n (k + 1)) =
        (∑ k ∈ Finset.Ico 1 (n + 2), F (n + 2) (k + 2)) -
        (∑ k ∈ Finset.Ico 1 (n + 2), F (n + 1) (k + 1)) -
        (∑ k ∈ Finset.Ico 1 (n + 2), F (n - 1) k) +
        (∑ k ∈ Finset.Ico 1 (n + 2), F (n - 2) (k - 1)) -
        (∑ k ∈ Finset.Ico 1 (n + 2), (2 * cc n k ^ 2 + 2 * cc n k * cc n (k + 1))) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hexp, hs1, hs2, hs3, hs4, hsa] at htel
    linarith

/-! #### Certificate 2: Order-4 holonomic recurrence for `S1 n` -/

def G2 (n k : ℕ) : ℚ :=
  if k ≤ 1 then 0
  else
    (-((2 * (k : ℚ) - (n : ℚ)) ^ 2 * ((n : ℚ) - 1) * (2 * (k : ℚ) + (n : ℚ) ^ 2 - 3 * (n : ℚ))) /
      ((k : ℚ) ^ 2 * ((k : ℚ) - 1) ^ 2)) * F n k

lemma step2_summand {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) :
    (n : ℚ) * F n k + (1 - 2 * (n : ℚ)) * F (n - 1) k +
      (1 - (n : ℚ)) * F (n - 2) (k - 1) + (3 - 2 * (n : ℚ)) * F (n - 3) (k - 1) +
      ((n : ℚ) - 2) * F (n - 4) (k - 2) =
    G2 n (k + 1) - G2 n k := by
  by_cases hgt : n < k
  · rw [F_eq_zero_of_gt hgt, F_eq_zero_of_gt (by omega),
      F_eq_zero_of_gt (by omega), F_eq_zero_of_gt (by omega), F_eq_zero_of_gt (by omega)]
    simp [G2, F_eq_zero_of_gt hgt, F_eq_zero_of_gt (show n < k + 1 by omega)]
  · push Not at hgt
    by_cases hlt1 : 2 * k + 1 < n
    · rw [F_eq_zero_of_two_mul_lt (by omega), F_eq_zero_of_two_mul_lt (by omega),
        F_eq_zero_of_two_mul_lt (by omega), F_eq_zero_of_two_mul_lt (by omega),
        F_eq_zero_of_two_mul_lt (by omega)]
      have hG0 : G2 n k = 0 := by
        simp [G2, F_eq_zero_of_two_mul_lt (show 2 * k < n by omega)]
      have hG1 : G2 n (k + 1) = 0 := by
        by_cases heq2 : 2 * (k + 1) = n
        · have hnq : (n : ℚ) = 2 * ((k : ℚ) + 1) := by exact_mod_cast heq2.symm
          have hkp : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
          simp only [G2, show ¬ (k + 1 ≤ 1) by omega, if_false, hkp, hnq]
          ring
        · simp [G2, F_eq_zero_of_two_mul_lt (show 2 * (k + 1) < n by omega)]
      rw [hG0, hG1]; ring
    · by_cases heq1 : 2 * k + 1 = n
      · have hF0 : F n k = 0 := F_eq_zero_of_two_mul_lt (by omega)
        have hF1 : F (n - 1) k = 1 := by
          simp [F, cc, coeff, show k ≤ n - 1 by omega, show n - 1 - k = k by omega]
        have hF2 : F (n - 2) (k - 1) = 0 := F_eq_zero_of_two_mul_lt (by omega)
        have hF3 : F (n - 3) (k - 1) = 1 := by
          simp [F, cc, coeff, show k - 1 ≤ n - 3 by omega, show n - 3 - (k - 1) = k - 1 by omega]
        have hF4 : F (n - 4) (k - 2) = 0 := F_eq_zero_of_two_mul_lt (by omega)
        have hFn1 : F n (k + 1) = ((k : ℚ) + 1) ^ 2 := by
          simp only [F, cc, coeff, if_pos (show k + 1 ≤ n by omega)]
          have hsub : n - (k + 1) = k := by omega
          rw [hsub, Nat.choose_succ_self_right]; push_cast; ring
        rw [hF0, hF1, hF2, hF3, hF4]
        simp only [G2, show ¬ (k + 1 ≤ 1) by omega, show ¬ (k ≤ 1) by omega, if_false,
          hFn1, hF0, mul_zero, sub_zero]
        have hnq : (n : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast heq1.symm
        have hkp : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
        have hkm : (k : ℚ) + 1 - 1 = (k : ℚ) := by ring
        have hk0 : (k : ℚ) ≠ 0 := by positivity
        have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
        rw [hkp, hkm, hnq]
        field_simp [hk0, hk1]
        ring
      · have h2 : n ≤ 2 * k := by omega
        have hk0 : (k : ℚ) ≠ 0 := by positivity
        have hkm1 : (k : ℚ) - 1 ≠ 0 := by
          have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
          linarith
        have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
        have hd1 : 2 * (k : ℚ) - (n : ℚ) + 1 ≠ 0 := by
          have : (n : ℚ) ≤ 2 * (k : ℚ) := by exact_mod_cast h2
          linarith
        have hd2 : 2 * (k : ℚ) - (n : ℚ) + 2 ≠ 0 := by
          have : (n : ℚ) ≤ 2 * (k : ℚ) := by exact_mod_cast h2
          linarith
        have hd12 : (2 * (k : ℚ) - (n : ℚ) + 1) * (2 * (k : ℚ) - (n : ℚ) + 2) ≠ 0 :=
          mul_ne_zero hd1 hd2
        have hkd1 : (k : ℚ) * (2 * (k : ℚ) - (n : ℚ) + 1) ≠ 0 := mul_ne_zero hk0 hd1
        have hkkm1 : (k : ℚ) * ((k : ℚ) - 1) ≠ 0 := mul_ne_zero hk0 hkm1
        have e1 : cc (n - 1) k = ((n : ℚ) - (k : ℚ)) / (2 * (k : ℚ) - (n : ℚ) + 1) * cc n k := by
          have h := cc_sub_one (by omega) hgt h2
          rw [div_mul_eq_mul_div, eq_div_iff hd1]; linarith
        have e2 : cc (n - 2) (k - 1) = ((n : ℚ) - (k : ℚ)) / (k : ℚ) * cc n k := by
          have h := cc_sub_two_sub_one (by omega) (by omega) hgt h2
          rw [div_mul_eq_mul_div, eq_div_iff hk0]; linarith
        have e3 : cc (n - 3) (k - 1) =
            ((n : ℚ) - (k : ℚ)) * ((n : ℚ) - (k : ℚ) - 1) /
              ((k : ℚ) * (2 * (k : ℚ) - (n : ℚ) + 1)) * cc n k := by
          have h := cc_sub_three_sub_one (by omega) (by omega) hgt h2
          rw [div_mul_eq_mul_div, eq_div_iff hkd1]; linarith
        have e4 : cc (n - 4) (k - 2) =
            ((n : ℚ) - (k : ℚ)) * ((n : ℚ) - (k : ℚ) - 1) /
              ((k : ℚ) * ((k : ℚ) - 1)) * cc n k := by
          have h := cc_sub_four_sub_two hk hn hgt h2
          rw [div_mul_eq_mul_div, eq_div_iff hkkm1]; linarith
        have e5 : cc n (k + 1) =
            ((k : ℚ) + 1) * ((n : ℚ) - (k : ℚ)) /
              ((2 * (k : ℚ) - (n : ℚ) + 1) * (2 * (k : ℚ) - (n : ℚ) + 2)) * cc n k := by
          have h := cc_same_add_one hgt h2
          rw [div_mul_eq_mul_div, eq_div_iff hd12]; linarith
        simp only [F, G2, show ¬ (k + 1 ≤ 1) by omega, show ¬ (k ≤ 1) by omega, if_false]
        rw [e1, e2, e3, e4, e5]
        have hkp : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
        have hkm : (k : ℚ) + 1 - 1 = (k : ℚ) := by ring
        have hk2 : (k : ℚ) = ((k - 2 : ℕ) : ℚ) + 2 := by
          have : k - 2 + 2 = k := by omega
          have hq : ((k - 2 : ℕ) : ℚ) + 2 = (k : ℚ) := by exact_mod_cast this
          linarith
        have hm : (n : ℚ) = 2 * (k : ℚ) - ((2 * k - n : ℕ) : ℚ) := by
          have : (2 * k - n) + n = 2 * k := by omega
          have hq : ((2 * k - n : ℕ) : ℚ) + (n : ℚ) = 2 * (k : ℚ) := by exact_mod_cast this
          linarith
        rw [hkp, hkm, hm]
        have hs1 : 2 * (k : ℚ) - (2 * (k : ℚ) - ((2 * k - n : ℕ) : ℚ)) + 1 = ((2 * k - n : ℕ) : ℚ) + 1 := by ring
        have hs2 : 2 * (k : ℚ) - (2 * (k : ℚ) - ((2 * k - n : ℕ) : ℚ)) + 2 = ((2 * k - n : ℕ) : ℚ) + 2 := by ring
        rw [hs1, hs2, hk2]
        have hkm2 : ((k - 2 : ℕ) : ℚ) + 2 - 1 = ((k - 2 : ℕ) : ℚ) + 1 := by ring
        rw [hkm2]
        field_simp
        ring

lemma S1_rec (n : ℕ) (hn : 4 ≤ n) :
    (n : ℤ) * (S1 n : ℤ) + (1 - 2 * (n : ℤ)) * (S1 (n - 1) : ℤ) +
      (1 - (n : ℤ)) * (S1 (n - 2) : ℤ) + (3 - 2 * (n : ℤ)) * (S1 (n - 3) : ℤ) +
      ((n : ℤ) - 2) * (S1 (n - 4) : ℤ) = 0 := by
  suffices hq : (n : ℚ) * (S1 n : ℚ) + (1 - 2 * (n : ℚ)) * (S1 (n - 1) : ℚ) +
      (1 - (n : ℚ)) * (S1 (n - 2) : ℚ) + (3 - 2 * (n : ℚ)) * (S1 (n - 3) : ℚ) +
      ((n : ℚ) - 2) * (S1 (n - 4) : ℚ) = 0 by
    exact_mod_cast hq
  have htel : ∑ k ∈ Finset.Ico 2 (n + 1),
      ((n : ℚ) * F n k + (1 - 2 * (n : ℚ)) * F (n - 1) k +
        (1 - (n : ℚ)) * F (n - 2) (k - 1) + (3 - 2 * (n : ℚ)) * F (n - 3) (k - 1) +
        ((n : ℚ) - 2) * F (n - 4) (k - 2)) = 0 := by
    calc
      ∑ k ∈ Finset.Ico 2 (n + 1),
          ((n : ℚ) * F n k + (1 - 2 * (n : ℚ)) * F (n - 1) k +
            (1 - (n : ℚ)) * F (n - 2) (k - 1) + (3 - 2 * (n : ℚ)) * F (n - 3) (k - 1) +
            ((n : ℚ) - 2) * F (n - 4) (k - 2))
          = ∑ k ∈ Finset.Ico 2 (n + 1), (G2 n (k + 1) - G2 n k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        exact step2_summand hn (Finset.mem_Ico.mp hk).1
      _ = G2 n (n + 1) - G2 n 2 := by
        rw [sum_Ico_sub (G2 n) (by omega)]
      _ = 0 := by
        have h1 : G2 n (n + 1) = 0 := by
          simp [G2, F_eq_zero_of_gt (show n < n + 1 by omega)]
        have h2 : G2 n 2 = 0 := by
          by_cases hn4 : n = 4
          · subst hn4; norm_num [G2]
          · simp [G2, F_eq_zero_of_two_mul_lt (show 2 * 2 < n by omega)]
        rw [h1, h2, sub_self]
  have hs0 : ∑ k ∈ Finset.Ico 2 (n + 1), F n k = (S1 n : ℚ) := by
    rw [sum_F_eq_S1, show Finset.range (n + 1) = Finset.Ico 0 (n + 1) from by ext x; simp]
    have hsplit : ∑ k ∈ Finset.Ico 0 (n + 1), F n k =
        ∑ k ∈ Finset.Ico 0 2, F n k + ∑ k ∈ Finset.Ico 2 (n + 1), F n k := by
      rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
    have hhead : ∑ k ∈ Finset.Ico 0 2, F n k = 0 :=
      Finset.sum_eq_zero fun k hk => F_eq_zero_of_two_mul_lt (by simp only [Finset.mem_Ico] at hk; omega)
    rw [hsplit, hhead, zero_add]
  have hs1 : ∑ k ∈ Finset.Ico 2 (n + 1), F (n - 1) k = (S1 (n - 1) : ℚ) := by
    rw [sum_F_eq_S1, show Finset.range (n - 1 + 1) = Finset.Ico 0 n from by ext x; simp; omega]
    have hsplit1 : ∑ k ∈ Finset.Ico 0 n, F (n - 1) k =
        ∑ k ∈ Finset.Ico 0 2, F (n - 1) k + ∑ k ∈ Finset.Ico 2 n, F (n - 1) k := by
      rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
    have hhead : ∑ k ∈ Finset.Ico 0 2, F (n - 1) k = 0 :=
      Finset.sum_eq_zero fun k hk => F_eq_zero_of_two_mul_lt (by simp only [Finset.mem_Ico] at hk; omega)
    have htail : ∑ k ∈ Finset.Ico 2 (n + 1), F (n - 1) k =
        ∑ k ∈ Finset.Ico 2 n, F (n - 1) k + F (n - 1) n := by
      rw [Finset.sum_Ico_succ_top (by omega)]
    rw [htail, F_eq_zero_of_gt (by omega), add_zero, hsplit1, hhead, zero_add]
  have hs2 : ∑ k ∈ Finset.Ico 2 (n + 1), F (n - 2) (k - 1) = (S1 (n - 2) : ℚ) := by
    rw [sum_F_eq_S1]
    have hshift : ∑ k ∈ Finset.Ico 2 (n + 1), F (n - 2) (k - 1) =
        ∑ k ∈ Finset.Ico 1 n, F (n - 2) k := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro j hj; refine ⟨j + 1, ?_, by omega⟩; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro k _; rfl
    rw [hshift, show Finset.range (n - 2 + 1) = Finset.Ico 0 (n - 1) from by ext x; simp; omega]
    have hsplit1 : ∑ k ∈ Finset.Ico 0 (n - 1), F (n - 2) k =
        ∑ k ∈ Finset.Ico 0 1, F (n - 2) k + ∑ k ∈ Finset.Ico 1 (n - 1), F (n - 2) k := by
      rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
    have hhead : ∑ k ∈ Finset.Ico 0 1, F (n - 2) k = 0 :=
      Finset.sum_eq_zero fun k hk => F_eq_zero_of_two_mul_lt (by simp only [Finset.mem_Ico] at hk; omega)
    have htail : ∑ k ∈ Finset.Ico 1 n, F (n - 2) k =
        ∑ k ∈ Finset.Ico 1 (n - 1), F (n - 2) k + ∑ k ∈ Finset.Ico (n - 1) n, F (n - 2) k := by
      rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
    have htail0 : ∑ k ∈ Finset.Ico (n - 1) n, F (n - 2) k = 0 :=
      Finset.sum_eq_zero fun k hk => F_eq_zero_of_gt (by simp only [Finset.mem_Ico] at hk; omega)
    rw [htail, htail0, add_zero, hsplit1, hhead, zero_add]
  have hs3 : ∑ k ∈ Finset.Ico 2 (n + 1), F (n - 3) (k - 1) = (S1 (n - 3) : ℚ) := by
    rw [sum_F_eq_S1]
    have hshift : ∑ k ∈ Finset.Ico 2 (n + 1), F (n - 3) (k - 1) =
        ∑ k ∈ Finset.Ico 1 n, F (n - 3) k := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro j hj; refine ⟨j + 1, ?_, by omega⟩; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro k _; rfl
    rw [hshift, show Finset.range (n - 3 + 1) = Finset.Ico 0 (n - 2) from by ext x; simp; omega]
    have hsplit1 : ∑ k ∈ Finset.Ico 0 (n - 2), F (n - 3) k =
        ∑ k ∈ Finset.Ico 0 1, F (n - 3) k + ∑ k ∈ Finset.Ico 1 (n - 2), F (n - 3) k := by
      rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
    have hhead : ∑ k ∈ Finset.Ico 0 1, F (n - 3) k = 0 :=
      Finset.sum_eq_zero fun k hk => F_eq_zero_of_two_mul_lt (by simp only [Finset.mem_Ico] at hk; omega)
    have hsplit2 : ∑ k ∈ Finset.Ico 1 n, F (n - 3) k =
        ∑ k ∈ Finset.Ico 1 (n - 2), F (n - 3) k + ∑ k ∈ Finset.Ico (n - 2) n, F (n - 3) k := by
      rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
    have htail : ∑ k ∈ Finset.Ico (n - 2) n, F (n - 3) k = 0 :=
      Finset.sum_eq_zero fun k hk => F_eq_zero_of_gt (by simp only [Finset.mem_Ico] at hk; omega)
    rw [hsplit2, htail, add_zero, hsplit1, hhead, zero_add]
  have hs4 : ∑ k ∈ Finset.Ico 2 (n + 1), F (n - 4) (k - 2) = (S1 (n - 4) : ℚ) := by
    rw [sum_F_eq_S1]
    have hshift : ∑ k ∈ Finset.Ico 2 (n + 1), F (n - 4) (k - 2) =
        ∑ k ∈ Finset.Ico 0 (n - 1), F (n - 4) k := by
      refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro j hj; refine ⟨j + 2, ?_, by omega⟩; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro k _; rfl
    rw [hshift, show Finset.range (n - 4 + 1) = Finset.Ico 0 (n - 3) from by ext x; simp; omega]
    have hsplit : ∑ k ∈ Finset.Ico 0 (n - 1), F (n - 4) k =
        ∑ k ∈ Finset.Ico 0 (n - 3), F (n - 4) k + ∑ k ∈ Finset.Ico (n - 3) (n - 1), F (n - 4) k := by
      rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
    have htail : ∑ k ∈ Finset.Ico (n - 3) (n - 1), F (n - 4) k = 0 :=
      Finset.sum_eq_zero fun k hk => F_eq_zero_of_gt (by simp only [Finset.mem_Ico] at hk; omega)
    rw [hsplit, htail, add_zero]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htel
  rw [hs0, hs1, hs2, hs3, hs4] at htel
  exact htel

/-! ### Part 3: Formal power series ODE, algebraic generating function, and Mathar's recurrence -/

noncomputable def psDeriv (f : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => ((n + 1 : ℕ) : ℤ) * PowerSeries.coeff (n + 1) f)

lemma coeff_psDeriv (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (psDeriv f) = ((n + 1 : ℕ) : ℤ) * PowerSeries.coeff (n + 1) f := by
  simp [psDeriv]

lemma psDeriv_add (f g : PowerSeries ℤ) : psDeriv (f + g) = psDeriv f + psDeriv g := by
  ext n; simp [coeff_psDeriv, mul_add]

lemma psDeriv_sub (f g : PowerSeries ℤ) : psDeriv (f - g) = psDeriv f - psDeriv g := by
  ext n; simp [coeff_psDeriv, mul_sub]

lemma psDeriv_mul (f g : PowerSeries ℤ) :
    psDeriv (f * g) = psDeriv f * g + f * psDeriv g := by
  ext n
  simp only [coeff_psDeriv, map_add, PowerSeries.coeff_mul]
  rw [Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((n + 1 : ℕ) : ℤ) * (PowerSeries.coeff i f * PowerSeries.coeff j g)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((i + 1 : ℕ) : ℤ) * PowerSeries.coeff (i + 1) f * PowerSeries.coeff j g),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i f * (((j + 1 : ℕ) : ℤ) * PowerSeries.coeff (j + 1) g))]
  have hsplit : ∑ i ∈ Finset.range (n + 2),
      ((n + 1 : ℕ) : ℤ) * (PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g) =
      (∑ i ∈ Finset.range (n + 2),
        (i : ℤ) * (PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g)) +
      (∑ i ∈ Finset.range (n + 2),
        ((n + 1 - i : ℕ) : ℤ) * (PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsum : (i : ℤ) + ((n + 1 - i : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by omega
    rw [← add_mul, hsum]
  rw [hsplit]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : n + 1 - (i + 1) = n - i := by omega
    rw [hsub]; ring
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : n + 1 - i = (n - i) + 1 := by omega
    rw [hsub]; ring

lemma psDeriv_eq_zero_imp (f : PowerSeries ℤ) (hf : psDeriv f = 0) :
    f = PowerSeries.C (PowerSeries.constantCoeff f) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have h := congrArg (PowerSeries.coeff n) hf
    simp only [coeff_psDeriv, map_zero] at h
    have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    have h0 := (mul_eq_zero.mp h).resolve_left hne
    rw [h0, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n)]

noncomputable def A1 : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (S1 n : ℤ))

noncomputable def P_poly : PowerSeries ℤ :=
  (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2)

noncomputable def Q1_poly : PowerSeries ℤ :=
  (1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)

lemma P_poly_eq : P_poly =
    1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by
  unfold P_poly; ring

lemma Q1_poly_eq : Q1_poly =
    1 - PowerSeries.X - PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by
  unfold Q1_poly; ring

lemma coeff_mul_X_pow (f : PowerSeries ℤ) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) =
      if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  rw [mul_comm, PowerSeries.coeff_mul_X_pow']

lemma coeff_two_mul (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (2 * f) = 2 * PowerSeries.coeff n f := by
  rw [two_mul, map_add, two_mul]

lemma coeff_three_mul (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (3 * f) = 3 * PowerSeries.coeff n f := by
  have h : (3 : PowerSeries ℤ) * f = f + f + f := by ring
  rw [h, map_add, map_add]; ring

lemma coeff_four_mul (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (4 * f) = 4 * PowerSeries.coeff n f := by
  have h : (4 : PowerSeries ℤ) * f = f + f + f + f := by ring
  rw [h, map_add, map_add, map_add]; ring

lemma coeff_six_mul (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (6 * f) = 6 * PowerSeries.coeff n f := by
  have h : (6 : PowerSeries ℤ) * f = f + f + f + f + f + f := by ring
  rw [h, map_add, map_add, map_add, map_add, map_add]; ring

lemma coeff_C_two (n : ℕ) :
    PowerSeries.coeff n (2 : PowerSeries ℤ) = if n = 0 then 2 else 0 := by
  rw [← mul_one (2 : PowerSeries ℤ), coeff_two_mul, PowerSeries.coeff_one]
  split_ifs <;> ring

lemma psDeriv_P_poly : psDeriv P_poly =
    -2 - 2 * PowerSeries.X - 6 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 := by
  ext n
  rw [coeff_psDeriv, P_poly_eq]
  rcases n with _ | _ | _ | _ | n <;>
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
      coeff_C_two, coeff_two_mul, coeff_four_mul, coeff_six_mul, map_ofNat]

lemma psDeriv_Q1_poly : psDeriv Q1_poly =
    -1 - 3 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 := by
  ext n
  rw [coeff_psDeriv, Q1_poly_eq]
  rcases n with _ | _ | _ | _ | n <;>
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
      coeff_three_mul, coeff_four_mul]

lemma S1_small : S1 0 = 1 ∧ S1 1 = 1 ∧ S1 2 = 2 ∧ S1 3 = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [S1, Finset.sum_range_succ, coeff]

lemma a_small : a 0 = 1 ∧ a 1 = 1 := by
  refine ⟨?_, ?_⟩ <;> (rw [a_count]; simp [Finset.sum_range_succ, coeff])

lemma A1_ode : 2 * P_poly * psDeriv A1 + psDeriv P_poly * A1 = 0 := by
  ext n
  rw [psDeriv_P_poly, P_poly_eq]
  have h1 : 2 * (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) * psDeriv A1 +
      (-2 - 2 * PowerSeries.X - 6 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3) * A1 =
      2 * psDeriv A1 - 4 * (PowerSeries.X ^ 1 * psDeriv A1) - 2 * (PowerSeries.X ^ 2 * psDeriv A1) -
      4 * (PowerSeries.X ^ 3 * psDeriv A1) + 2 * (PowerSeries.X ^ 4 * psDeriv A1) -
      2 * A1 - 2 * (PowerSeries.X ^ 1 * A1) - 6 * (PowerSeries.X ^ 2 * A1) +
      4 * (PowerSeries.X ^ 3 * A1) := by ring
  rw [h1]
  simp only [map_add, map_sub, coeff_two_mul, coeff_four_mul, coeff_six_mul,
    coeff_mul_X_pow, coeff_psDeriv, A1, PowerSeries.coeff_mk, map_zero]
  rcases n with _ | _ | _ | n
  · simp [S1_small]
  · simp [S1_small]
  · simp [S1_small]
  · have hm : 4 ≤ n + 4 := by omega
    have hrec := S1_rec (n + 4) hm
    simp only [show 1 ≤ n + 3 by omega, show 2 ≤ n + 3 by omega, show 3 ≤ n + 3 by omega,
      if_true]
    by_cases hn0 : n = 0
    · subst hn0
      have hS4 : S1 4 = 11 := by decide
      simp [hS4, S1_small]
    · have h4 : 4 ≤ n + 3 := by omega
      simp only [if_pos h4]
      have hsub1 : n + 3 - 1 + 1 = n + 3 := by omega
      have hsub2 : n + 3 - 2 + 1 = n + 2 := by omega
      have hsub3 : n + 3 - 3 + 1 = n + 1 := by omega
      have hsub4 : n + 3 - 4 + 1 = n := by omega
      have hr1 : n + 4 - 1 = n + 3 := by omega
      have hr2 : n + 4 - 2 = n + 2 := by omega
      have hr3 : n + 4 - 3 = n + 1 := by omega
      have hr4 : n + 4 - 4 = n := by omega
      rw [hsub1, hsub2, hsub3, hsub4]
      rw [hr1, hr2, hr3, hr4] at hrec
      have heq1 : n + 3 - 1 = n + 2 := by omega
      have heq2 : n + 3 - 2 = n + 1 := by omega
      have heq3 : n + 3 - 3 = n := by omega
      rw [heq1, heq2, heq3]
      push_cast at hrec ⊢
      linarith

lemma A1_sq_mul_P : A1 ^ 2 * P_poly = 1 := by
  have hd : psDeriv (A1 ^ 2 * P_poly) = 0 := by
    rw [pow_two, psDeriv_mul, psDeriv_mul]
    calc
      (psDeriv A1 * A1 + A1 * psDeriv A1) * P_poly + A1 * A1 * psDeriv P_poly
          = A1 * (2 * P_poly * psDeriv A1 + psDeriv P_poly * A1) := by ring
      _ = A1 * 0 := by rw [A1_ode]
      _ = 0 := mul_zero _
  have hc := psDeriv_eq_zero_imp _ hd
  have h0 : PowerSeries.constantCoeff (A1 ^ 2 * P_poly) = 1 := by
    rw [P_poly_eq]
    simp [A1, S1_small]
  rw [h0, map_one] at hc
  exact hc

noncomputable def F_series : PowerSeries ℤ :=
  2 * PowerSeries.X ^ 2 * A + 1 - PowerSeries.X ^ 2

lemma F_series_eq : F_series = Q1_poly * A1 := by
  ext n
  rw [F_series, Q1_poly_eq]
  have hL : 2 * PowerSeries.X ^ 2 * A + 1 - PowerSeries.X ^ 2 =
      2 * (PowerSeries.X ^ 2 * A) + 1 - PowerSeries.X ^ 2 := by ring
  have hR : (1 - PowerSeries.X - PowerSeries.X ^ 3 + PowerSeries.X ^ 4) * A1 =
      A1 - PowerSeries.X ^ 1 * A1 - PowerSeries.X ^ 3 * A1 + PowerSeries.X ^ 4 * A1 := by ring
  rw [hL, hR]
  simp only [map_add, map_sub, coeff_two_mul, coeff_mul_X_pow,
    PowerSeries.coeff_one, PowerSeries.coeff_X_pow, A, A1, PowerSeries.coeff_mk]
  rcases n with _ | _ | _ | _ | n
  · simp [S1_small]
  · simp [S1_small]
  · simp [S1_small, a_small]
  · simp [S1_small, a_small]
  · simp only [show 2 ≤ n + 4 by omega, show 1 ≤ n + 4 by omega, show 3 ≤ n + 4 by omega,
      show 4 ≤ n + 4 by omega, if_true, show n + 4 ≠ 0 by omega, show n + 4 ≠ 2 by omega, if_false,
      add_zero, sub_zero]
    have hcomb := two_mul_a_eq_S1_comb (n + 2) (by omega)
    have e1 : n + 4 - 2 = n + 2 := by omega
    have e2 : n + 4 - 1 = n + 3 := by omega
    have e3 : n + 4 - 3 = n + 1 := by omega
    have e4 : n + 4 - 4 = n := by omega
    have e5 : n + 2 + 2 = n + 4 := by omega
    have e6 : n + 2 + 1 = n + 3 := by omega
    have e7 : n + 2 - 1 = n + 1 := by omega
    have e8 : n + 2 - 2 = n := by omega
    rw [e1, e2, e3, e4]
    rw [e5, e6, e7, e8] at hcomb
    exact hcomb

lemma gf_identity :
    F_series ^ 2 * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) =
      (1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
  rw [F_series_eq]
  calc
    (Q1_poly * A1) ^ 2 * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2)
        = (1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X + PowerSeries.X ^ 2) *
            (A1 ^ 2 * P_poly) := by
      unfold Q1_poly P_poly; ring
    _ = (1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X + PowerSeries.X ^ 2) * 1 := by
      rw [A1_sq_mul_P]
    _ = (1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X + PowerSeries.X ^ 2) := mul_one _

lemma F_series_ode :
    (1 - PowerSeries.X ^ 3) * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) * psDeriv F_series =
      (2 * PowerSeries.X + 6 * PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 4) * F_series := by
  have h2 : 2 * ((1 - PowerSeries.X ^ 3) * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) *
      psDeriv F_series -
      (2 * PowerSeries.X + 6 * PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 4) * F_series) = 0 := by
    rw [F_series_eq, psDeriv_mul]
    calc
      2 * ((1 - PowerSeries.X ^ 3) * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) *
          (psDeriv Q1_poly * A1 + Q1_poly * psDeriv A1) -
          (2 * PowerSeries.X + 6 * PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 4) * (Q1_poly * A1))
          = (1 - PowerSeries.X) * Q1_poly * (2 * P_poly * psDeriv A1 + psDeriv P_poly * A1) +
            ((1 - PowerSeries.X) * (2 * P_poly * psDeriv Q1_poly - Q1_poly * psDeriv P_poly) -
              2 * (2 * PowerSeries.X + 6 * PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 4) * Q1_poly) *
              A1 := by
        unfold P_poly; ring
      _ = (1 - PowerSeries.X) * Q1_poly * 0 + 0 * A1 := by
        rw [A1_ode, psDeriv_P_poly, psDeriv_Q1_poly, P_poly_eq, Q1_poly_eq]
        congr 1
        congr 1
        ring
      _ = 0 := by ring
  ext n
  have hn := congrArg (PowerSeries.coeff n) h2
  simp only [coeff_two_mul, map_sub, map_zero] at hn
  linarith

lemma coeff_F_series (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff (m + 2) F_series = 2 * (a m : ℤ) := by
  rw [F_series]
  have hL : 2 * PowerSeries.X ^ 2 * A + 1 - PowerSeries.X ^ 2 =
      2 * (PowerSeries.X ^ 2 * A) + 1 - PowerSeries.X ^ 2 := by ring
  rw [hL]
  simp only [map_add, map_sub, coeff_two_mul, coeff_mul_X_pow, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow, A, PowerSeries.coeff_mk, show 2 ≤ m + 2 by omega,
    show m + 2 ≠ 0 by omega, show m + 2 ≠ 2 by omega, if_true, if_false, add_zero, sub_zero,
    show m + 2 - 2 = m by omega]

lemma mathar_rec (n : ℕ) (hn : 5 ≤ n) :
    ((n : ℤ) + 2) * (a n : ℤ) +
    3 * (-(n : ℤ) - 1) * (a (n - 1) : ℤ) +
    ((n : ℤ) - 2) * (a (n - 2) : ℤ) +
    (-(n : ℤ) + 1) * (a (n - 3) : ℤ) +
    3 * ((n : ℤ) - 4) * (a (n - 4) : ℤ) +
    (-(n : ℤ) + 5) * (a (n - 5) : ℤ) = 0 := by
  have h := congrArg (PowerSeries.coeff (n + 1)) F_series_ode
  have hL : (1 - PowerSeries.X ^ 3) * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) * psDeriv F_series =
      psDeriv F_series - 3 * (PowerSeries.X ^ 1 * psDeriv F_series) +
      PowerSeries.X ^ 2 * psDeriv F_series - PowerSeries.X ^ 3 * psDeriv F_series +
      3 * (PowerSeries.X ^ 4 * psDeriv F_series) - PowerSeries.X ^ 5 * psDeriv F_series := by ring
  have hR : (2 * PowerSeries.X + 6 * PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 4) * F_series =
      2 * (PowerSeries.X ^ 1 * F_series) + 6 * (PowerSeries.X ^ 3 * F_series) -
      2 * (PowerSeries.X ^ 4 * F_series) := by ring
  rw [hL, hR] at h
  simp only [map_add, map_sub, coeff_two_mul, coeff_three_mul, coeff_six_mul,
    coeff_mul_X_pow, coeff_psDeriv,
    show 1 ≤ n + 1 by omega, show 2 ≤ n + 1 by omega, show 3 ≤ n + 1 by omega,
    show 4 ≤ n + 1 by omega, show 5 ≤ n + 1 by omega, if_true] at h
  have e0 : n + 1 + 1 = n + 2 := by omega
  have e1 : n + 1 - 1 + 1 = (n - 1) + 2 := by omega
  have e2 : n + 1 - 2 + 1 = (n - 2) + 2 := by omega
  have e3 : n + 1 - 3 + 1 = (n - 3) + 2 := by omega
  have e4 : n + 1 - 4 + 1 = (n - 4) + 2 := by omega
  have e5 : n + 1 - 5 + 1 = (n - 5) + 2 := by omega
  have f1 : n + 1 - 1 = (n - 2) + 2 := by omega
  have f3 : n + 1 - 3 = (n - 4) + 2 := by omega
  have f4 : n + 1 - 4 = (n - 5) + 2 := by omega
  rw [e0, e1, e2, e3, e4, e5, f1, f3, f4] at h
  rw [coeff_F_series n (by omega), coeff_F_series (n - 1) (by omega),
    coeff_F_series (n - 2) (by omega), coeff_F_series (n - 3) (by omega),
    coeff_F_series (n - 4) (by omega)] at h
  by_cases hn5 : n = 5
  · subst hn5
    norm_num at h ⊢
    linarith
  · rw [coeff_F_series (n - 5) (by omega)] at h
    have d1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have d2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    have d3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    have d4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
    have d5 : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
    push_cast at h
    rw [d1, d2, d3, d4, d5] at h
    linarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a003440_c2.main := by
  open OMA_Helpers in
  refine ⟨⟨?_, ?_⟩, gf_identity, mathar_rec⟩
  · exact a_small.1
  · intro n hn
    rw [squares n hn]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [coeff, if_pos hkn, Nat.succ_le_iff]
