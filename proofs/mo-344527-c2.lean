import OMAStatements.S_mo_344527_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

open OMA.S_mo_344527_c2

private theorem telescope {d : ℕ} (f g e : Fin d → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (hg : ∀ i, |g i| ≤ 1) (he : ∀ i, |f i - g i| ≤ e i)
    (s : Finset (Fin d)) : |s.prod f - s.prod g| ≤ ∑ i ∈ s, e i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have bound : |s.prod g| ≤ 1 := by
      clear ih hi
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j u hj hu =>
        rw [Finset.prod_insert hj, abs_mul]
        exact (mul_le_mul (hg j) hu (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    rw [show f i * s.prod f - g i * s.prod g =
        (f i - g i)*s.prod g + f i * (s.prod f - s.prod g) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_left bound (abs_nonneg _)).trans (by simpa using he i)
    · exact (mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _)).trans (by simpa using ih)

theorem OMA.solution : type_of% @OMA.S_mo_344527_c2.main := by
  intro d
  have hb : ∀ x : Fin d → ℝ, ∀ t : ℝ, 0 ≤ t → (ball x t ↔ box x t) := by
    intro x t ht
    constructor
    · intro h i
      have hv := h.2 (fun j => if j = i then 1 else 0)
      simp [mul_ite] at hv
      constructor <;> nlinarith
    · intro h
      refine ⟨ht,?_⟩
      intro v
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_nonneg (sub_nonneg.mpr (h i).2) (show 0 ≤ t + x i by linarith [(h i).1])]
  refine ⟨hb,?_⟩
  intro Ω Ξ p q n A G s ε hs _ hε Z hp hq hbe t
  by_cases ht : 0 ≤ t
  · have ep : {w | ball (Z w) t} = {w | box (Z w) t} := Set.ext (fun w => hb _ _ ht)
    have eq : {w | ball (G w) t} = {w | box (G w) t} := Set.ext (fun w => hb _ _ ht)
    obtain ⟨px,hx⟩ := hp.2 t ht
    obtain ⟨py,hy⟩ := hq.2 t ht
    rw [ep,eq,px,py,Finset.mul_sum, Finset.sum_div]
    apply telescope _ _ _ hx hy
    intro i
    rw [show p {w | Z w i ≤ t} - p {w | Z w i < -t} - (q {w | G w i ≤ t} - q {w | G w i < -t}) =
      (p {w | Z w i ≤ t} - q {w | G w i ≤ t}) - (p {w | Z w i < -t} - q {w | G w i < -t}) by ring]
    refine (abs_sub _ _).trans ?_
    rw [two_mul,add_div]
    exact add_le_add (hbe i t).1 (hbe i (-t)).2
  · have ep : {w | ball (Z w) t} = ∅ := Set.eq_empty_of_forall_notMem (fun _ h => ht h.1)
    have eq : {w | ball (G w) t} = ∅ := Set.eq_empty_of_forall_notMem (fun _ h => ht h.1)
    rw [ep,eq,hp.1,hq.1,sub_self,abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => hε i))) hs.le
