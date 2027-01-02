import OMAStatements.S_oeis_a360145_c2
import Mathlib

/-! Proof of `OMA.S_oeis_a360145_c2.main`.
Conjunct (i) is proved by the merged proof of oeis-a360145 on upstream main, @yongukpark's shorter proof
of @ishaanko's proof (PR #50254), copied below with its namespace renamed and its final theorem turned into
`parent_main`; its own header comment follows unchanged. Conjunct (ii) (`site_main`) counts the
paths by their first step. -/

-- Problem oeis-a360145 (Schott: middle column of the reverse pyramid), shorter proof
-- Credit: @yongukpark
-- Proof: unfold the pyramid into 3^m walks; T(n,k) = 3^m n - e m 0 with e the sum of |x| over endpoints,
-- and the Euler identity for e plus the reflection identity walks = s give e m 0 = 2 * A132894(m).

namespace OMA.A360145c2Proof

open OMA.S_oeis_a360145_c2

def e : ℕ → ℤ → ℤ
  | 0, i => if 0 ≤ i then i else -i
  | m + 1, i => e m (i - 1) + e m i + e m (i + 1)

def s : ℕ → ℤ → ℤ
  | 0, i => if 0 < i then 1 else if i = 0 then 0 else -1
  | m + 1, i => s m (i - 1) + s m i + s m (i + 1)

theorem s_neg (m : ℕ) : ∀ i, s m (-i) = -s m i := by
  induction m with
  | zero => intro i; simp only [s]; split_ifs <;> omega
  | succ m ih =>
    intro i
    simp only [s]
    rw [show -i - 1 = -(i + 1) by ring, show -i + 1 = -(i - 1) by ring, ih, ih, ih]
    ring

theorem e_euler (m : ℕ) : ∀ i,
    e (m + 1) i = i * s (m + 1) i + (m + 1) * (s m (i + 1) - s m (i - 1)) := by
  induction m with
  | zero => intro i; simp only [e, s]; split_ifs <;> push_cast <;> omega
  | succ m ih =>
    intro i
    have h1 := ih (i - 1)
    have h3 := ih (i + 1)
    simp only [sub_add_cancel, add_sub_cancel_right] at h1 h3
    rw [e, h1, ih, h3]
    simp only [s, sub_add_cancel, add_sub_cancel_right]
    push_cast
    ring

theorem walks_eq (m : ℕ) : ∀ h : ℕ, (walks m h : ℤ) = s m (h + 1) := by
  induction m with
  | zero => intro h; simp only [walks, s]; split_ifs <;> omega
  | succ m ih =>
    intro h
    cases h with
    | zero =>
      have := s_neg m 0
      rw [neg_zero] at this
      simp only [walks, s]
      push_cast
      rw [ih, ih]
      norm_num
      linarith
    | succ h =>
      simp only [walks, s]
      push_cast
      rw [ih, ih, ih]
      push_cast
      ring_nf

theorem horizontal_eq (m : ℕ) : ∀ h, horizontal (m + 1) h = (m + 1) * walks m h := by
  induction m with
  | zero => intro h; cases h <;> simp [horizontal, walks]
  | succ m ih => intro h; cases h <;> rw [horizontal] <;> simp only [ih, walks] <;> ring

theorem row_eq (n : ℕ) (m : ℕ) : ∀ i : ℤ, i.natAbs + m ≤ n →
    (row n m i : ℤ) = 3 ^ m * n - e m i := by
  induction m with
  | zero => intro i hi; simp only [row, e]; split_ifs <;> omega
  | succ m ih =>
    intro i hi
    simp only [row, e]
    push_cast
    rw [ih _ (by omega), ih _ (by omega), ih _ (by omega)]
    ring


theorem parent_main : ∀ n k : ℕ, 1 ≤ k → k ≤ n → T n k = 3 ^ (k - 1) * n - 2 * b (k - 1) := by
  intro n k hk1 hkn
  have h1 := row_eq n (k - 1) 0 (by simp only [Int.natAbs_zero]; omega)
  have h2 : e (k - 1) 0 = 2 * (horizontal (k - 1) 0 : ℤ) := by
    rcases k with _ | _ | m
    · omega
    · simp [e, horizontal]
    · rw [Nat.add_sub_cancel, e_euler, zero_sub, s_neg, horizontal_eq]
      push_cast
      rw [walks_eq]
      ring
  refine Nat.eq_sub_of_add_eq ?_
  exact_mod_cast (by linarith : (row n (k - 1) 0 : ℤ) + 2 * (horizontal (k - 1) 0 : ℤ) =
    3 ^ (k - 1) * (n : ℤ))

/-! Counting the paths by their first step. -/

/-- The height after the first `k` steps (all steps when `k ≥ m`). -/
def pre {m : ℕ} (f : Fin m → Fin 3) (k : ℕ) : ℤ := ∑ i : Fin m, if i.val < k then step (f i) else 0

/-- Paths from height `h`. -/
def P (h : ℤ) (m : ℕ) (f : Fin m → Fin 3) : Prop := ∀ k : Fin (m + 1), 0 ≤ h + pre f k.val

instance (h : ℤ) (m : ℕ) : DecidablePred (P h m) := fun f => by unfold P; infer_instance

def fl {m : ℕ} (f : Fin m → Fin 3) : ℕ := ∑ i : Fin m, if f i = 2 then 1 else 0

lemma pre_zero {m : ℕ} (f : Fin m → Fin 3) : pre f 0 = 0 := by simp [pre]

lemma pre_cons {m : ℕ} (s : Fin 3) (g : Fin m → Fin 3) (k : ℕ) :
    pre (Fin.cons s g : Fin (m + 1) → Fin 3) (k + 1) = step s + pre g k := by
  simp [pre, Fin.sum_univ_succ]

lemma fl_cons {m : ℕ} (s : Fin 3) (g : Fin m → Fin 3) :
    fl (Fin.cons s g : Fin (m + 1) → Fin 3) = (if s = 2 then 1 else 0) + fl g := by
  rw [fl, fl, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma P_cons {m : ℕ} (h : ℤ) (hh : 0 ≤ h) (s : Fin 3) (g : Fin m → Fin 3) :
    P h (m + 1) (Fin.cons s g) ↔ P (h + step s) m g := by
  unfold P
  rw [Fin.forall_fin_succ]
  simp only [Fin.val_zero, pre_zero, add_zero, Fin.val_succ, pre_cons, ← add_assoc]
  exact ⟨fun h' => h'.2, fun h' => ⟨hh, h'⟩⟩

lemma P_neg {m : ℕ} (g : Fin m → Fin 3) : ¬ P (-1) m g := by
  intro h'
  have := h' 0
  simp [pre_zero] at this

lemma sum_cons {M : Type*} [AddCommMonoid M] {m : ℕ} (F : (Fin (m + 1) → Fin 3) → M) :
    ∑ f, F f = ∑ s : Fin 3, ∑ g : Fin m → Fin 3, F (Fin.cons s g) := by
  rw [← (Fin.consEquiv (fun _ => Fin 3)).sum_comp, Fintype.sum_prod_type]
  rfl

def W (h : ℤ) (m : ℕ) : ℕ := ∑ f : Fin m → Fin 3, if P h m f then 1 else 0

def Hz (h : ℤ) (m : ℕ) : ℕ := ∑ f : Fin m → Fin 3, if P h m f then fl f else 0

lemma W_neg (m : ℕ) : W (-1) m = 0 := by simp [W, P_neg]
lemma Hz_neg (m : ℕ) : Hz (-1) m = 0 := by simp [Hz, P_neg]

lemma W_succ (h : ℕ) (m : ℕ) :
    W h (m + 1) = W ((h : ℤ) + 1) m + W ((h : ℤ) - 1) m + W h m := by
  rw [W, sum_cons, Fin.sum_univ_three]
  simp only [P_cons _ (Int.natCast_nonneg h)]
  simp [W, step, sub_eq_add_neg]

lemma Hz_succ (h : ℕ) (m : ℕ) :
    Hz h (m + 1) = Hz ((h : ℤ) + 1) m + Hz ((h : ℤ) - 1) m + (Hz h m + W h m) := by
  rw [Hz, sum_cons, Fin.sum_univ_three]
  simp only [P_cons _ (Int.natCast_nonneg h), fl_cons]
  simp [Hz, W, step, sub_eq_add_neg, ite_add_zero, Finset.sum_add_distrib, add_comm]

lemma count (m : ℕ) : ∀ h : ℕ, W h m = walks m h ∧ Hz h m = horizontal m h := by
  induction m with
  | zero =>
    intro h
    constructor
    · simp [W, walks, P, pre]
    · simp [Hz, horizontal, fl]
  | succ m ih =>
    intro h
    rcases h with _ | h
    · have e1 : ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) := by norm_num
      have e2 : ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
      rw [W_succ, Hz_succ, e1, e2, W_neg, Hz_neg, (ih 1).1, (ih 1).2, (ih 0).1, (ih 0).2]
      simp only [walks, horizontal]
      constructor <;> ring
    · have e1 : ((h + 1 : ℕ) : ℤ) + 1 = ((h + 2 : ℕ) : ℤ) := by push_cast; ring
      have e2 : ((h + 1 : ℕ) : ℤ) - 1 = ((h : ℕ) : ℤ) := by push_cast; ring
      rw [W_succ, Hz_succ, e1, e2, (ih (h + 2)).1, (ih (h + 2)).2, (ih h).1, (ih h).2,
        (ih (h + 1)).1, (ih (h + 1)).2]
      simp only [walks, horizontal]
      constructor <;> ring

lemma isPath_iff {m : ℕ} (f : Fin m → Fin 3) : IsPath m f ↔ P 0 m f := by
  unfold IsPath P pre
  simp only [zero_add, Finset.sum_filter]

lemma flats_eq {m : ℕ} (f : Fin m → Fin 3) : flats f = fl f := by
  rw [flats, fl, Finset.card_filter]

theorem site_main (m : ℕ) : b m = ∑ f ∈ Finset.univ.filter (IsPath m), flats f := by
  rw [Finset.sum_filter]
  have := (count m 0).2
  rw [b, ← this, Hz]
  push_cast
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [flats_eq]
  exact if_congr (isPath_iff f).symm rfl rfl

end OMA.A360145c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a360145_c2.main :=
  ⟨OMA.A360145c2Proof.parent_main, OMA.A360145c2Proof.site_main⟩
