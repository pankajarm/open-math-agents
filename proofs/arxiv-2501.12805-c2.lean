import OMAStatements.S_arxiv_2501_12805_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

open OMA.S_arxiv_2501_12805_c2

private lemma upper (z w : C) : mix z w ≤ 8 * (fourth z + fourth w) := by
  let a := magnitudeSq (z.1+w.1,z.2+w.2)
  have ha : 0 ≤ a := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs : a ≤ 2*(magnitudeSq z + magnitudeSq w) := by
    simp only [a, magnitudeSq]
    linarith only [sq_nonneg (z.1-w.1), sq_nonneg (z.2-w.2)]
  change a^2 ≤ 8 * (magnitudeSq z ^ 2 + magnitudeSq w ^ 2)
  linarith only [mul_self_le_mul_self ha hs, sq_nonneg (magnitudeSq z - magnitudeSq w)]

private lemma lower (z w : C) :
    fourth z + fourth w ≤ 8 * mix z w + 4 * cross z w := by
  let a := magnitudeSq (z.1+w.1,z.2+w.2)
  let b := magnitudeSq (z.1-w.1,z.2-w.2)
  have eq : a*b = fourth z + fourth w - 2 * cross z w := by
    simp only [a, b, fourth, magnitudeSq, cross]
    ring
  have hb : b^2 ≤ 8 * (fourth z + fourth w) := by
    simpa only [b, mix, fourth, magnitudeSq, sub_eq_add_neg, neg_sq] using
      upper z (-w.1,-w.2)
  change fourth z + fourth w ≤ 8 * a^2 + 4 * cross z w
  linarith only [eq, hb, sq_nonneg (8*a-b)]

private lemma integrate {f g h : ℝ → ℝ} {M N P : ℝ}
    (hf : moment f M) (hg : moment g N) (hh : moment h P)
    (le : ∀ x, f x ≤ 8 * g x + 4 * h x) : M ≤ 8*N + 4*P := by
  have finite (n k : ℕ) : sumN (fun i => f ((i:ℝ)/n-n)) k ≤
      8 * sumN (fun i => g ((i:ℝ)/n-n)) k + 4 * sumN (fun i => h ((i:ℝ)/n-n)) k := by
    induction k with
    | zero => simp [sumN]
    | succ k ih =>
      simp only [sumN]
      linarith only [ih, le ((k:ℝ)/n-n)]
  have hn (n : ℕ) : grid f n ≤ 8 * grid g n + 4 * grid h n := by
    unfold grid
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (finite n _) (Nat.cast_nonneg _)
  by_contra! bad
  let ε := (M - (8*N + 4*P)) / 13
  have he : 0 < ε := by unfold ε; linarith only [bad]
  obtain ⟨a,ha⟩ := hf ε he
  obtain ⟨b,hb⟩ := hg ε he
  obtain ⟨c,hc⟩ := hh ε he
  let n := a+b+c
  have ea := (abs_lt.mp (ha n (by unfold n; omega))).1
  have eb := (abs_lt.mp (hb n (by unfold n; omega))).2
  have ec := (abs_lt.mp (hc n (by unfold n; omega))).2
  unfold ε at ea eb ec
  linarith only [ea,eb,ec,hn n]

private lemma zeroIntegral : moment (fun _ => 0) 0 := by
  intro ε he
  refine ⟨0, fun n _ => ?_⟩
  have h (k : ℕ) : sumN (fun _ => 0) k = 0 := by
    induction k <;> simp_all [sumN]
  simpa [grid,h] using he

private lemma countTimes (S : Finset ℝ) (m : ℕ) (a : Fin m → ℝ) (δ : ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x-y|)
    (hcov : ∀ x ∈ S, ∃ i : Fin m, a i ≤ x ∧ x < a i + δ) : S.card ≤ m := by
  classical
  choose b hb using fun x : S => hcov x x.property
  have hi : Function.Injective b := by
    intro x y he
    apply Subtype.ext
    by_contra hne
    obtain ⟨hx, hx'⟩ := hb x
    obtain ⟨hy, hy'⟩ := hb y
    rw [he] at hx hx'
    have hd := hsep x x.property y y.property hne
    exact (not_lt.mpr hd) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  simpa using Fintype.card_le_of_injective b hi

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_12805_c2.main := by
  intro F G A H h hp j S m a hsep hcov
  have hi (t : ℝ) : A t ≤ 8*H := by
    obtain ⟨hm,hs,-⟩ := h t
    simpa using integrate hm hs zeroIntegral (fun x => by
      simpa using upper (F (x+t)) (G (x-t)))
  have lo (t : ℝ) : H ≤ 8*A t := by
    obtain ⟨hm,hs,hc⟩ := h t
    simpa using integrate hs hm hc (fun x => lower (F (x+t)) (G (x-t)))
  constructor
  · calc
      _ = ∑ _ ∈ S, A 0 := by simp [nsmul_eq_mul]
      _ ≤ ∑ t ∈ S, 64 * A t := Finset.sum_le_sum fun t _ => by linarith only [hi 0, lo t]
      _ = _ := (Finset.mul_sum _ _ _).symm
  · have hc : (S.card : ℝ) ≤ m := by exact_mod_cast countTimes S m a _ hsep hcov
    calc
      _ ≤ ∑ _ ∈ S, 64 * A 0 := Finset.sum_le_sum fun t _ => by linarith only [hi t, lo 0]
      _ = (S.card : ℝ) * (64 * A 0) := by simp [nsmul_eq_mul]
      _ ≤ (m:ℝ) * (64 * A 0) := mul_le_mul_of_nonneg_right hc (by linarith)
      _ = _ := by ring
