import OMAStatements.S_oeis_a198976_c2
import Mathlib

/-
Route. First conjunct: the merged proof of the parent edition oeis-a198976 (by @physbuzz, pull
request 27626, shortened by @vubui, pull request 62693): its closed-form functions G and its final
step are copied below; its lemma L (every extension count is G t n) is proved again by a card count,
because the copied proof needs a raised heartbeat limit. Second conjunct (new here): splitting off
the first row (Fin.consEquiv), an array whose earlier rows used the values 0..m-1 and whose last row
was (a, b) continues exactly by the rows (x, y) with x, y different from a, b and from each other,
x at most m, and y at most m or (x, y) = (m, m + 1); the continuation is again such an array, with
the values 0..newM-1 used. The multiset of the resulting states equals the multiset of the states in
the parent's five branches (checked by decide in the kernel for the 70 reachable states), so the
counts satisfy the parent's recursion, and the first row of a full array is forced to be (0, 1).
-/

namespace OMA.P_oeis_a198976_c2

open OMA.S_oeis_a198976_c2 Finset

def G : ℕ → ℕ → ℚ
  | 0, n => 21 ^ n / 24 + 7 ^ n / 4 + 3 ^ n / 3 + 3 / 8
  | 1, n => 21 ^ n / 6 + 7 ^ n / 2 + 3 ^ n / 3
  | 2, n => (21 ^ n + 7 ^ n) / 2
  | _, n => 21 ^ n

theorem L (n t a b : ℕ) (ht : t ≤ 4) (ha : a < t + 2) (hb : b < t + 2) (hab : a ≠ b) :
    (extensions 6 n t a b : ℚ) = G t n := by
  induction n generalizing t a b with
  | zero => interval_cases t <;> simp [extensions, G] <;> norm_num
  | succ n ih =>
    have hb' : b ∈ range (t + 2) := mem_range.mpr hb
    have ha' : a ∈ range (t + 2) := mem_range.mpr ha
    have c1 : ((range (t + 2)).erase b).card = t + 1 := by
      rw [card_erase_of_mem hb', card_range]; omega
    have c1a : ((range (t + 2)).erase a).card = t + 1 := by
      rw [card_erase_of_mem ha', card_range]; omega
    have s1 : ∑ y ∈ (range (t + 2)).erase b, (extensions 6 n t b y : ℚ) = (t + 1) * G t n := by
      rw [sum_congr rfl (fun y hy => ih t b y ht hb (mem_range.mp (mem_of_mem_erase hy))
        (ne_of_mem_erase hy).symm), sum_const, c1, nsmul_eq_mul]
      push_cast; ring
    have s2 : ∑ x ∈ ((range (t + 2)).erase a).erase b, ∑ y ∈ ((range (t + 2)).erase b).erase x,
        (extensions 6 n t x y : ℚ) = t * t * G t n := by
      have inner : ∀ x ∈ ((range (t + 2)).erase a).erase b,
          ∑ y ∈ ((range (t + 2)).erase b).erase x, (extensions 6 n t x y : ℚ) = t * G t n := by
        intro x hx
        have hxb := ne_of_mem_erase hx
        have hxa := ne_of_mem_erase (mem_of_mem_erase hx)
        have hxr := mem_range.mp (mem_of_mem_erase (mem_of_mem_erase hx))
        rw [sum_congr rfl (fun y hy => ih t x y ht hxr
          (mem_range.mp (mem_of_mem_erase (mem_of_mem_erase hy)))
          (ne_of_mem_erase hy).symm), sum_const,
          card_erase_of_mem (mem_erase.mpr ⟨hxb, mem_range.mpr hxr⟩), c1, nsmul_eq_mul]
        push_cast; ring
      rw [sum_congr rfl inner, sum_const,
        card_erase_of_mem (mem_erase.mpr ⟨fun h => hab h.symm, hb'⟩), c1a, nsmul_eq_mul]
      push_cast; ring
    have s3 : t + 2 < 6 → ∑ y ∈ (range (t + 2)).erase b, (extensions 6 n (t + 1) (t + 2) y : ℚ) =
        (t + 1) * G (t + 1) n := by
      intro h6
      rw [sum_congr rfl (fun y hy => ih (t + 1) (t + 2) y (by omega) (by omega)
        (by have := mem_range.mp (mem_of_mem_erase hy); omega)
        (by have := mem_range.mp (mem_of_mem_erase hy); omega)), sum_const, c1, nsmul_eq_mul]
      push_cast; ring
    have s4 : t + 2 < 6 → ∑ x ∈ (range (t + 2)).erase a, (extensions 6 n (t + 1) x (t + 2) : ℚ) =
        (t + 1) * G (t + 1) n := by
      intro h6
      rw [sum_congr rfl (fun x hx => ih (t + 1) x (t + 2) (by omega)
        (by have := mem_range.mp (mem_of_mem_erase hx); omega) (by omega)
        (by have := mem_range.mp (mem_of_mem_erase hx); omega)), sum_const, c1a, nsmul_eq_mul]
      push_cast; ring
    have s5 : t + 3 < 6 → (extensions 6 n (t + 2) (t + 2) (t + 3) : ℚ) = G (t + 2) n :=
      fun h6 => ih (t + 2) (t + 2) (t + 3) (by omega) (by omega) (by omega) (by omega)
    simp only [extensions]
    push_cast
    rw [s1, s2]
    by_cases h1 : t + 2 < 6 <;> by_cases h2 : t + 3 < 6 <;> simp only [h1, h2, if_true, if_false]
    · rw [s3 h1, s4 h1, s5 h2]
      have : t ≤ 2 := by omega
      interval_cases t <;> simp [G] <;> ring
    · rw [s3 h1, s4 h1]
      obtain rfl : t = 3 := by omega
      simp [G]; ring
    · omega
    · obtain rfl : t = 4 := by omega
      simp [G]; ring


/-- The parent's theorem (Barker's conjectures), final step copied from pull request 62693. -/
private lemma parent_solution :
    (∀ m : ℕ, 504 * OMA.S_oeis_a198976_c2.sequence (m+1) =
      189 + 56*3^(m+1) + 18*7^(m+1) + 21^(m+1)) ∧
    (∀ n : ℕ, delayed 0 n - 32*delayed 1 n + 262*delayed 2 n - 672*delayed 3 n +
      441*delayed 4 n = numerator n) := by
  constructor <;> rintro (_|_|_|_|_|k) <;>
    simp [delayed, numerator, OMA.S_oeis_a198976_c2.sequence] <;> qify <;> simp [L, G] <;> ring

/-! The count. -/

def rowOK (m a b x y : ℕ) : Prop :=
  x ≠ a ∧ y ≠ b ∧ x ≠ y ∧ x ≤ m ∧ (y ≤ m ∨ (x = m ∧ y = m + 1))

instance (m a b x y : ℕ) : Decidable (rowOK m a b x y) := by unfold rowOK; infer_instance

def newM (m x y : ℕ) : ℕ := max m (max (x + 1) (y + 1))

lemma newM_lt {m x y v : ℕ} (h : rowOK m 6 6 x y ∨ True) (hv : v < newM m x y) :
    v < m ∨ v = x ∨ v = y ∨ v < x ∨ v < y := by
  unfold newM at hv; omega

def IntroFrom {k : ℕ} (m : ℕ) (A : Fin k → Fin 2 → Fin 6) : Prop :=
  ∀ p : Fin k × Fin 2, ∀ v : ℕ, v < (A p.1 p.2 : ℕ) →
    v < m ∨ ∃ q : Fin k × Fin 2, Before q p ∧ (A q.1 q.2 : ℕ) = v

def PropFrom {k : ℕ} (a b : ℕ) (A : Fin k → Fin 2 → Fin 6) : Prop :=
  NoEqualNeighbor A ∧ ∀ i : Fin k, (i : ℕ) = 0 → (A i 0 : ℕ) ≠ a ∧ (A i 1 : ℕ) ≠ b

def Good (k m a b : ℕ) (A : Fin k → Fin 2 → Fin 6) : Prop := IntroFrom m A ∧ PropFrom a b A

lemma before_zero {k : ℕ} {q : Fin (k + 1) × Fin 2} {c : Fin 2} (h : Before q (0, c)) :
    q.1 = 0 ∧ q.2 < c := by
  rcases h with h | h
  · exact absurd h (Fin.not_lt_zero _)
  · exact h

lemma before_succ {k : ℕ} {i j : Fin k} {c d : Fin 2} :
    Before (i.succ, c) (j.succ, d) ↔ Before (i, c) (j, d) := by
  simp [Before, Fin.succ_lt_succ_iff, Fin.succ_inj]

lemma before_zero_succ {k : ℕ} (j : Fin k) (c d : Fin 2) : Before (0, c) (j.succ, d) :=
  Or.inl (Fin.succ_pos j)

lemma fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by fin_cases c <;> simp

lemma cons_iff (k m a b : ℕ) (A' : Fin (k + 1) → Fin 2 → Fin 6) :
    Good (k + 1) m a b A' ↔ rowOK m a b (A' 0 0) (A' 0 1) ∧
      Good k (newM m (A' 0 0) (A' 0 1)) (A' 0 0) (A' 0 1) (Fin.tail A') := by
  constructor
  · rintro ⟨hI, hP⟩
    have hx : ((A' 0 0 : Fin 6) : ℕ) ≤ m := by
      by_contra hc
      rcases hI (0, 0) m (by simp only; omega) with h | ⟨q, hq, _⟩
      · omega
      · have := (before_zero hq).2; exact absurd this (Fin.not_lt_zero _)
    have hrow : rowOK m a b (A' 0 0) (A' 0 1) := by
      refine ⟨(hP.2 0 rfl).1, (hP.2 0 rfl).2, fun h => hP.1.1 0 (Fin.ext h), hx, ?_⟩
      by_contra hc
      have only00 : ∀ v : ℕ, v < ((A' 0 1 : Fin 6) : ℕ) → v < m ∨ v = (A' 0 0 : ℕ) := by
        intro v hv
        rcases hI (0, 1) v hv with h | ⟨q, hq, hqv⟩
        · exact Or.inl h
        · obtain ⟨hq1, hq2⟩ := before_zero hq
          have hq2' : q.2 = 0 := by
            rcases fin2_cases q.2 with h | h
            · exact h
            · rw [h] at hq2; exact absurd hq2 (lt_irrefl _)
          right; rw [← hqv, hq1, hq2']
      have h1 := only00 m (by omega)
      have h2 := only00 (m + 1)
      omega
    refine ⟨hrow, ?_, ?_, ?_⟩
    · rintro ⟨i, c⟩ v hv
      rcases hI (i.succ, c) v hv with h | ⟨q, hq, hqv⟩
      · left; unfold newM; omega
      · obtain ⟨q1, q2⟩ := q
        cases q1 using Fin.cases with
        | zero =>
          left
          rcases fin2_cases q2 with h | h <;> subst h <;> simp only at hqv <;> unfold newM <;> omega
        | succ i' =>
          right
          exact ⟨(i', q2), before_succ.mp hq, hqv⟩
    · refine ⟨fun i => hP.1.1 i.succ, fun i j hij c => hP.1.2 i.succ j.succ ?_ c⟩
      rw [Fin.val_succ, Fin.val_succ, hij]
    · intro i hi
      have e : ((i.succ : Fin (k + 1)) : ℕ) = ((0 : Fin (k + 1)) : ℕ) + 1 := by
        rw [Fin.val_succ, hi, Fin.val_zero]
      refine ⟨fun h => hP.1.2 0 i.succ e 0 (Fin.ext h.symm),
        fun h => hP.1.2 0 i.succ e 1 (Fin.ext h.symm)⟩
  · rintro ⟨hrow, hI, hP⟩
    obtain ⟨hxa, hyb, hxy, hxm, hym⟩ := hrow
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨j, c⟩ v hv
      cases j using Fin.cases with
      | zero =>
        rcases fin2_cases c with h | h <;> subst h
        · left; simp only at hv; omega
        · simp only at hv
          by_cases hvm : v < m
          · exact Or.inl hvm
          · right; refine ⟨(0, 0), Or.inr ⟨rfl, show (0 : Fin 2) < 1 from by decide⟩, ?_⟩
            simp only; omega
      | succ i =>
        rcases hI (i, c) v hv with h | ⟨q, hq, hqv⟩
        · unfold newM at h
          by_cases hvm : v < m
          · exact Or.inl hvm
          · right
            by_cases hv0 : v = (A' 0 0 : ℕ)
            · exact ⟨(0, 0), before_zero_succ i 0 c, hv0.symm⟩
            · by_cases hv1 : v = (A' 0 1 : ℕ)
              · exact ⟨(0, 1), before_zero_succ i 1 c, hv1.symm⟩
              · refine ⟨(0, 0), before_zero_succ i 0 c, ?_⟩
                simp only; omega
        · exact Or.inr ⟨(q.1.succ, q.2), before_succ.mpr hq, hqv⟩
    · refine ⟨fun i => ?_, fun i j hij c => ?_⟩
      · cases i using Fin.cases with
        | zero => exact fun h => hxy (congrArg Fin.val h)
        | succ i => exact hP.1.1 i
      · cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => simp at hij
          | succ j =>
            have hj : (j : ℕ) = 0 := by simpa using hij
            have := hP.2 j hj
            rcases fin2_cases c with h | h <;> subst h
            · exact fun h => this.1 (by simp only [Fin.tail] at *; rw [← h])
            · exact fun h => this.2 (by simp only [Fin.tail] at *; rw [← h])
        | succ i =>
          cases j using Fin.cases with
          | zero => simp at hij
          | succ j => exact hP.1.2 i j (by simpa using hij) c
    · intro i hi
      have : i = 0 := Fin.ext hi
      subst this
      exact ⟨hxa, hyb⟩


def msL (t a b : ℕ) : Multiset (ℕ × ℕ × ℕ) :=
  (((range 6) ×ˢ (range 6)).filter (fun p => rowOK (t + 2) a b p.1 p.2)).val.map
    (fun p => (newM (t + 2) p.1 p.2, p.1, p.2))

def msR (t a b : ℕ) : Multiset (ℕ × ℕ × ℕ) :=
  ((range (t + 2)).erase b).val.map (fun y => (t + 2, b, y)) +
  (((range (t + 2)).erase a).erase b).val.bind
    (fun x => (((range (t + 2)).erase b).erase x).val.map (fun y => (t + 2, x, y))) +
  (if t + 2 < 6 then ((range (t + 2)).erase b).val.map (fun y => (t + 3, t + 2, y)) +
      ((range (t + 2)).erase a).val.map (fun x => (t + 3, x, t + 2)) else 0) +
  (if t + 3 < 6 then {(t + 4, t + 2, t + 3)} else 0)

def msGood (t a b : ℕ) : Prop := (a < t + 2 ∧ b < t + 2 ∧ a ≠ b) → msL t a b = msR t a b

instance (t a b : ℕ) : Decidable (msGood t a b) := by unfold msGood; infer_instance

lemma ms_eq_all : ∀ t, t < 5 → ∀ a, a < 6 → ∀ b, b < 6 → msGood t a b := by
  decide +kernel

lemma key (h : ℕ → ℕ → ℕ → ℤ) (t a b : ℕ) (ht : t ≤ 4) (ha : a < t + 2) (hb : b < t + 2)
    (hab : a ≠ b) :
    ∑ x ∈ range 6, ∑ y ∈ range 6, (if rowOK (t + 2) a b x y then h (newM (t + 2) x y) x y else 0) =
    (∑ y ∈ (range (t + 2)).erase b, h (t + 2) b y) +
    (∑ x ∈ ((range (t + 2)).erase a).erase b, ∑ y ∈ ((range (t + 2)).erase b).erase x,
      h (t + 2) x y) +
    (if t + 2 < 6 then
       (∑ y ∈ (range (t + 2)).erase b, h (t + 3) (t + 2) y) +
       (∑ x ∈ (range (t + 2)).erase a, h (t + 3) x (t + 2)) else 0) +
    (if t + 3 < 6 then h (t + 4) (t + 2) (t + 3) else 0) := by
  have hms := ms_eq_all t (by omega) a (by omega) b (by omega) ⟨ha, hb, hab⟩
  let H : ℕ × ℕ × ℕ → ℤ := fun s => h s.1 s.2.1 s.2.2
  have hL : ∑ x ∈ range 6, ∑ y ∈ range 6,
      (if rowOK (t + 2) a b x y then h (newM (t + 2) x y) x y else 0) = ((msL t a b).map H).sum := by
    rw [← Finset.sum_product (f := fun p : ℕ × ℕ =>
      if rowOK (t + 2) a b p.1 p.2 then h (newM (t + 2) p.1 p.2) p.1 p.2 else 0),
      ← Finset.sum_filter, Finset.sum_eq_multiset_sum, msL, Multiset.map_map]
    rfl
  have hR : ((msR t a b).map H).sum = (∑ y ∈ (range (t + 2)).erase b, h (t + 2) b y) +
    (∑ x ∈ ((range (t + 2)).erase a).erase b, ∑ y ∈ ((range (t + 2)).erase b).erase x,
      h (t + 2) x y) +
    (if t + 2 < 6 then
       (∑ y ∈ (range (t + 2)).erase b, h (t + 3) (t + 2) y) +
       (∑ x ∈ (range (t + 2)).erase a, h (t + 3) x (t + 2)) else 0) +
    (if t + 3 < 6 then h (t + 4) (t + 2) (t + 3) else 0) := by
    unfold msR
    split_ifs <;> simp [H, Multiset.map_add, Multiset.sum_add, Finset.sum_eq_multiset_sum,
      Multiset.map_map, Multiset.map_bind, Multiset.sum_bind, Function.comp_def]
  rw [hL, hms, hR]


noncomputable def GC (k m a b : ℕ) : ℕ := Nat.card {A : Fin k → Fin 2 → Fin 6 // Good k m a b A}

lemma GC_zero (m a b : ℕ) : GC 0 m a b = 1 := by
  unfold GC
  have hg : Good 0 m a b (fun i => i.elim0) :=
    ⟨fun p => p.1.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  have : Unique {A : Fin 0 → Fin 2 → Fin 6 // Good 0 m a b A} :=
    ⟨⟨⟨fun i => i.elim0, hg⟩⟩, fun A => Subtype.ext (funext fun i => i.elim0)⟩
  exact Nat.card_unique

lemma sum_rows (g : ℕ → ℕ → ℕ) :
    ∑ r : Fin 2 → Fin 6, g (r 0) (r 1) = ∑ x ∈ range 6, ∑ y ∈ range 6, g x y := by
  rw [← (piFinTwoEquiv fun _ => Fin 6).symm.sum_comp, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  rw [← Fin.sum_univ_eq_sum_range (fun x => ∑ y ∈ range 6, g x y)]
  refine sum_congr rfl (fun x _ => ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun y => g x y)]

lemma GC_succ (k m a b : ℕ) : GC (k + 1) m a b = ∑ x ∈ range 6, ∑ y ∈ range 6,
    (if rowOK m a b x y then GC k (newM m x y) x y else 0) := by
  have e : {A' : Fin (k + 1) → Fin 2 → Fin 6 // Good (k + 1) m a b A'} ≃
      Σ r : Fin 2 → Fin 6, {A : Fin k → Fin 2 → Fin 6 //
        rowOK m a b (r 0) (r 1) ∧ Good k (newM m (r 0) (r 1)) (r 0) (r 1) A} :=
    ((Fin.consEquiv (fun _ => Fin 2 → Fin 6)).symm.subtypeEquiv
      (fun A' => cons_iff k m a b A')).trans
      (Equiv.subtypeProdEquivSigmaSubtype (fun (r : Fin 2 → Fin 6) (A : Fin k → Fin 2 → Fin 6) =>
        rowOK m a b (r 0) (r 1) ∧ Good k (newM m (r 0) (r 1)) (r 0) (r 1) A))
  have h1 : ∀ r : Fin 2 → Fin 6, Nat.card {A : Fin k → Fin 2 → Fin 6 //
      rowOK m a b (r 0) (r 1) ∧ Good k (newM m (r 0) (r 1)) (r 0) (r 1) A} =
      (if rowOK m a b (r 0) (r 1) then GC k (newM m (r 0) (r 1)) (r 0) (r 1) else 0) := by
    intro r
    by_cases h : rowOK m a b (r 0) (r 1)
    · rw [if_pos h]
      exact Nat.card_congr (Equiv.subtypeEquivRight (fun A => and_iff_right h))
    · rw [if_neg h]
      haveI : IsEmpty {A : Fin k → Fin 2 → Fin 6 //
          rowOK m a b (r 0) (r 1) ∧ Good k (newM m (r 0) (r 1)) (r 0) (r 1) A} :=
        ⟨fun A => h A.2.1⟩
      exact Nat.card_of_isEmpty
  unfold GC
  rw [Nat.card_congr e, Nat.card_sigma, sum_congr rfl (fun r _ => h1 r)]
  exact sum_rows (fun x y => if rowOK m a b x y then GC k (newM m x y) x y else 0)

lemma GC_eq (k : ℕ) : ∀ t a b : ℕ, t ≤ 4 → a < t + 2 → b < t + 2 → a ≠ b →
    (GC k (t + 2) a b : ℤ) = extensions 6 k t a b := by
  induction k with
  | zero => intro t a b _ _ _ _; rw [GC_zero]; simp [extensions]
  | succ k ih =>
    intro t a b ht ha hb hab
    rw [GC_succ]
    push_cast
    have step : ∀ x ∈ range 6, ∀ y ∈ range 6,
        ((if rowOK (t + 2) a b x y then (GC k (newM (t + 2) x y) x y : ℤ) else 0)) =
        (if rowOK (t + 2) a b x y then
          (fun m' x y => extensions 6 k (m' - 2) x y) (newM (t + 2) x y) x y else 0) := by
      intro x hx y hy
      rw [mem_range] at hx hy
      split_ifs with h
      · obtain ⟨hxa, hyb, hxy, hxm, hym⟩ := h
        have e2 : newM (t + 2) x y = (newM (t + 2) x y - 2) + 2 := by unfold newM; omega
        have := ih (newM (t + 2) x y - 2) x y (by unfold newM; omega) (by unfold newM; omega)
          (by unfold newM; omega) hxy
        rw [← e2] at this
        exact this
      · rfl
    rw [sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => step x hx y hy)),
      key (fun m' x y => extensions 6 k (m' - 2) x y) t a b ht ha hb hab]
    simp only [extensions, show t + 2 - 2 = t by omega, show t + 3 - 2 = t + 1 by omega,
      show t + 4 - 2 = t + 2 by omega]

lemma good_iff {k : ℕ} (A : Fin k → Fin 2 → Fin 6) :
    (Introduced A ∧ NoEqualNeighbor A) ↔ Good k 0 6 6 A := by
  constructor
  · rintro ⟨hI, hN⟩
    refine ⟨fun p v hv => ?_, hN, fun i _ => ⟨(A i 0).isLt.ne, (A i 1).isLt.ne⟩⟩
    obtain ⟨q, hq, hqv⟩ := hI p ⟨v, by have := (A p.1 p.2).isLt; omega⟩ hv
    exact Or.inr ⟨q, hq, by rw [hqv]⟩
  · rintro ⟨hI, hN, _⟩
    refine ⟨fun p v hv => ?_, hN⟩
    rcases hI p v hv with h | ⟨q, hq, hqv⟩
    · exact absurd h (Nat.not_lt_zero _)
    · exact ⟨q, hq, Fin.ext hqv⟩

theorem count : ∀ n : ℕ, 1 ≤ n → (Nat.card (Arrays n) : ℤ) = OMA.S_oeis_a198976_c2.sequence n := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : Nat.card (Arrays (k + 1)) = GC (k + 1) 0 6 6 :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun A => good_iff A))
  rw [h1, GC_succ]
  have h2 : ∑ x ∈ range 6, ∑ y ∈ range 6,
      (if rowOK 0 6 6 x y then GC k (newM 0 x y) x y else 0) = GC k 2 0 1 := by
    simp [Finset.sum_range_succ, rowOK, newM]
  rw [h2, show (2 : ℕ) = 0 + 2 from rfl, GC_eq k 0 0 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  rfl

end OMA.P_oeis_a198976_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a198976_c2.main :=
  ⟨OMA.P_oeis_a198976_c2.parent_solution, OMA.P_oeis_a198976_c2.count⟩
