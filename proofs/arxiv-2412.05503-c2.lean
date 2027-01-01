import OMAStatements.S_arxiv_2412_05503_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2412_05503_c2

private lemma scaleBound {R C ε t : ℝ} {d : ℕ}
    (hd : 8 < d) (ht : 1 ≤ t) (hr : 0 < R) (he : 0 < ε)
    (eq : R^4 = t^d) (cut : (3*C)^4 ≤ ε^4 * t) :
    3*C*t^2 ≤ ε*R := by
  have hs : (3*C*t^2)^4 ≤ (ε*R)^4 := by
    calc
      _ = (3*C)^4 * t^8 := by ring
      _ ≤ ε^4 * t * t^8 := mul_le_mul_of_nonneg_right cut (pow_nonneg (by linarith) _)
      _ = ε^4 * t^9 := by ring
      _ ≤ ε^4 * t^d := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hd) (pow_pos he _).le
      _ = _ := by rw [mul_pow ε R,eq]
  by_contra! bad
  exact hs.not_gt (pow_lt_pow_left₀ bad (mul_pos he hr).le (by decide))

private lemma discrepancy {X : Type} [Fintype X] [DecidableEq X]
    (G B : X → ℝ) (E : Finset X) {R c δ K : ℝ}
    (vol : (Fintype.card X : ℝ) = R^4)
    (pl : ∀ x, |R^3 * (G x - B x) - c| ≤ δ + if x ∈ E then K else 0) :
    |R^3 * ((∑ x, G x) - ∑ x, B x) - R^4*c| ≤ δ*R^4 + K*E.card := by
  have est := (Finset.abs_sum_le_sum_abs (fun x => R^3 * (G x - B x) - c)
    Finset.univ).trans (Finset.sum_le_sum (fun x _ => pl x))
  have he : (∑ x, if x ∈ E then K else 0) = ∑ _ ∈ E, K :=
    Finset.sum_ite_mem_eq E (fun _ => K)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, he] at est
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,vol] at est
  exact est.trans (le_of_eq (by ring))

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_05503_c2.main := by
  intro d r hd _ tree z s R c C δ K B E _ hr eq _ _ hB G pl χ
  have vol : (Fintype.card (T d r) : ℝ) = R^4 := by
    rw [eq]
    simp [T,Fintype.card_fun]
  have ht : 1 ≤ (r:ℝ)+1 := by linarith only [Nat.cast_nonneg (α := ℝ) r]
  have hr3 : 0 < R^3 := pow_pos hr _
  have bound : R^3 * |χ - c*R| ≤ δ*R^4 + K*E.card + C*((r:ℝ)+1)^2*R^3 := by
    have decomp : R^3 * (χ - c*R) =
        R^3 * ((∑ x, G x) - ∑ x, B x) - R^4*c + R^3 * ∑ x, B x := by
      unfold χ
      ring
    rw [← abs_of_pos hr3, ← abs_mul, decomp]
    refine (abs_add_le _ _).trans (add_le_add (discrepancy G B E vol pl) ?_)
    rw [abs_mul,abs_of_pos hr3,mul_comm (R^3)]
    exact mul_le_mul_of_nonneg_right hB hr3.le
  refine ⟨bound, ?_⟩
  intro ε he hδ hK hC
  have bg := mul_le_mul_of_nonneg_right (scaleBound hd ht hr he eq hC) hr3.le
  have bulk := mul_le_mul_of_nonneg_right hδ (pow_pos hr 4).le
  rw [div_sub' hr.ne',mul_comm R c,abs_div,abs_of_pos hr]
  apply (div_le_iff₀ hr).mpr
  apply le_of_mul_le_mul_left _ hr3
  linarith only [bound,bg,bulk,hK]
