import OMAStatements.S_mo_91135_c2
import Mathlib

namespace MO91135B

open OMA.S_mo_91135_c2 HahnSeries

/-- The order of a Laurent series (as an element of `T`). -/
noncomputable def ot (x : T) : WithTop ℤ := (ofLex x).orderTop

lemma ot_sub_comm (x y : T) : ot (x - y) = ot (y - x) := by
  unfold ot
  rw [← neg_sub, ofLex_neg, orderTop_neg]

lemma abs_lt_of_ot (x y : T) (h : ot y < ot x) : |x| < |y| := abs_lt_abs_of_orderTop_ofLex h

lemma ot_mono {d D : T} (h0 : 0 ≤ d) (h : d ≤ D) : ot D ≤ ot d := by
  by_contra hc
  push Not at hc
  have := abs_lt_of_ot D d hc
  rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h)] at this
  exact absurd h (not_le.2 this)

noncomputable def eps (k : ℤ) : T := toLex (single k (1 : ℝ))

lemma eps_pos (k : ℤ) : 0 < eps k := by
  rw [lt_iff]
  refine ⟨k, fun j hj => ?_, ?_⟩
  · simp [eps, coeff_single_of_ne hj.ne]
  · simp [eps]

lemma ot_eps (k : ℤ) : ot (eps k) = k := orderTop_single one_ne_zero

lemma coeff_agree {x y : T} {k : ℤ} (h : (k : WithTop ℤ) ≤ ot (x - y)) (m : ℤ) (hm : m < k) :
    (ofLex x).coeff m = (ofLex y).coeff m := by
  have := (le_orderTop_iff_forall.1 h) m (by exact_mod_cast hm)
  rw [ofLex_sub, coeff_sub] at this
  exact sub_eq_zero.1 this

lemma ot_of_agree {x y : T} {k : ℤ}
    (h : ∀ m < k, (ofLex x).coeff m = (ofLex y).coeff m) : (k : WithTop ℤ) ≤ ot (x - y) := by
  unfold ot
  rw [le_orderTop_iff_forall]
  intro j hj
  rw [ofLex_sub, coeff_sub, h j (by exact_mod_cast hj), sub_self]

lemma exists_lb (x : T) : ∃ L : ℤ, (L : WithTop ℤ) ≤ ot x := by
  by_cases hx : ofLex x = 0
  · refine ⟨0, ?_⟩; unfold ot; rw [hx, orderTop_zero]; exact le_top
  · have : ot x ≠ ⊤ := by unfold ot; simpa using hx
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.1 this
    exact ⟨j, hj ▸ le_rfl⟩

lemma exists_gt_ot {d : T} (hd : d ≠ 0) : ∃ k : ℤ, ot d < k := by
  have : ot d ≠ ⊤ := by
    unfold ot; simpa using (show ofLex d ≠ 0 from hd)
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.1 this
  exact ⟨j + 1, by rw [← hj]; exact_mod_cast (lt_add_one j)⟩

theorem shrink (a b : ℕ → T) (ha : Monotone a) (hb : Antitone b) (hab : ∀ n, a n ≤ b n)
    (hε : ∀ ε : T, 0 < ε → ∃ n, b n - a n < ε) : ∃ y : T, ∀ n, a n ≤ y ∧ y ≤ b n := by
  choose N hN using fun k : ℤ => hε (eps k) (eps_pos k)
  -- stabilization of the coefficients of `a`
  have stab : ∀ k : ℤ, ∀ n, N k ≤ n → (k : WithTop ℤ) ≤ ot (a n - a (N k)) := by
    intro k n hn
    have h0 : 0 ≤ a n - a (N k) := sub_nonneg.2 (ha hn)
    have h1 : a n - a (N k) ≤ eps k := by
      have : a n ≤ b (N k) := (hab n).trans (hb hn)
      exact le_of_lt (lt_of_le_of_lt (by linarith) (hN k))
    rw [← ot_eps k]; exact ot_mono h0 h1
  let c : ℤ → ℝ := fun m => (ofLex (a (N (m + 1)))).coeff m
  have agree : ∀ k : ℤ, ∀ n, N k ≤ n → ∀ m < k, (ofLex (a n)).coeff m = c m := by
    intro k n hn m hm
    let n' := max n (N (m + 1))
    have e1 : (ofLex (a n')).coeff m = (ofLex (a (N k))).coeff m :=
      coeff_agree (stab k n' (le_trans hn (le_max_left _ _))) m hm
    have e2 : (ofLex (a n)).coeff m = (ofLex (a (N k))).coeff m :=
      coeff_agree (stab k n hn) m hm
    have e3 : (ofLex (a n')).coeff m = c m :=
      coeff_agree (stab (m + 1) n' (le_max_right _ _)) m (lt_add_one m)
    rw [e2, ← e1, e3]
  -- lower bound for the support
  obtain ⟨L1, hL1⟩ := exists_lb (a 0)
  obtain ⟨L2, hL2⟩ := exists_lb (b 0 - a 0)
  have hbdd : BddBelow (Function.support c) := by
    refine ⟨min L1 L2, fun m hm => ?_⟩
    by_contra hlt
    push Not at hlt
    apply hm
    let n := N (m + 1)
    have hot : ot (b 0 - a 0) ≤ ot (a n - a 0) :=
      ot_mono (sub_nonneg.2 (ha (Nat.zero_le n)))
        (by have := (hab n).trans (hb (Nat.zero_le n)); linarith)
    have z1 : (ofLex (a 0)).coeff m = 0 :=
      coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast
        (lt_of_lt_of_le hlt (min_le_left _ _))) hL1)
    have z2 : (ofLex (a n - a 0)).coeff m = 0 :=
      coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (lt_of_lt_of_le (by exact_mod_cast
        (lt_of_lt_of_le hlt (min_le_right _ _))) hL2) hot)
    rw [ofLex_sub, coeff_sub, z1, sub_zero] at z2
    exact z2
  let y : T := toLex (ofSuppBddBelow c hbdd)
  have close : ∀ k : ℤ, ∀ n, N k ≤ n → (k : WithTop ℤ) ≤ ot (y - a n) := by
    intro k n hn
    apply ot_of_agree
    intro m hm
    rw [agree k n hn m hm]
    rfl
  refine ⟨y, fun n => ⟨?_, ?_⟩⟩
  · by_contra h
    push Not at h
    have hd : 0 < a n - y := sub_pos.2 h
    obtain ⟨k, hk⟩ := exists_gt_ot hd.ne'
    let n' := max n (N k)
    have hc := close k n' (le_max_right _ _)
    rw [ot_sub_comm] at hc
    have hlt := abs_lt_of_ot (a n' - y) (a n - y) (lt_of_lt_of_le hk hc)
    rw [abs_of_pos hd] at hlt
    have : a n - y ≤ a n' - y := by have := ha (le_max_left n (N k)); linarith
    exact absurd (this.trans (le_abs_self _)) (not_le.2 hlt)
  · by_contra h
    push Not at h
    have hd : 0 < y - b n := sub_pos.2 h
    obtain ⟨k, hk⟩ := exists_gt_ot hd.ne'
    let n' := max n (N k)
    have hc := close k n' (le_max_right _ _)
    have hlt := abs_lt_of_ot (y - a n') (y - b n) (lt_of_lt_of_le hk hc)
    rw [abs_of_pos hd] at hlt
    have : y - b n ≤ y - a n' := by
      have h1 := hb (le_max_left n (N k)); have h2 := hab n'; linarith
    exact absurd (this.trans (le_abs_self _)) (not_le.2 hlt)

end MO91135B

theorem OMA.solution : type_of% @OMA.S_mo_91135_c2.main := MO91135B.shrink
