import OMAStatements.S_mo_59886
import Mathlib

namespace OMA.W208

def pts : Option (Fin 7) → (Fin 7 → Bool)
  | none => fun _ => false
  | some l => fun i => decide (i ≠ l)

noncomputable def ms : Option (Fin 7) → ℝ
  | none => 1/36
  | some _ => 5/36

noncomputable def wt (x : Fin 7 → Bool) : ℝ := ∑ p, ms p * (if x = pts p then 1 else 0)

theorem sum_wt (P : (Fin 7 → Bool) → Prop) [DecidablePred P] :
    ∑ x, (if P x then wt x else 0) = ∑ p, ms p * (if P (pts p) then 1 else 0) := by
  have h1 : ∀ x, (if P x then wt x else 0) = ∑ p, ms p * ((if P x then 1 else 0) * (if x = pts p then 1 else 0)) := by
    intro x
    unfold wt
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single (pts p)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

noncomputable def u : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 (fun _ => 3/8)

noncomputable def FF (y : EuclideanSpace ℝ (Fin 7)) : ℝ := innerSL ℝ u y

theorem FF_pt (x : Fin 7 → Bool) : FF (OMA.S_mo_59886.pt x) = ∑ i, (if x i then (3/8:ℝ) else 0) := by
  simp [FF, u, OMA.S_mo_59886.pt, PiLp.inner_apply]

theorem FF_none : FF (OMA.S_mo_59886.pt (pts none)) = 0 := by
  rw [FF_pt]; simp [pts]

theorem FF_some (l : Fin 7) : FF (OMA.S_mo_59886.pt (pts (some l))) = 9/4 := by
  rw [FF_pt]
  simp [pts, Finset.sum_ite, Finset.filter_ne']
  norm_num

theorem sum_ms (Q : (Fin 7 → Bool) → Prop) [DecidablePred Q] :
    ∑ p, ms p * (if Q (pts p) then 1 else 0) =
      1/36 * (if Q (pts none) then 1 else 0) +
        5/36 * ((Finset.univ.filter fun l => Q (pts (some l))).card : ℝ) := by
  rw [Fintype.sum_option, ← Finset.sum_boole, Finset.mul_sum]
  rfl

theorem cnt2 : ∀ i j : Fin 7, i ≠ j → ∀ bi bj : Bool,
    (Finset.univ.filter fun l : Fin 7 => pts (some l) i = bi ∧ pts (some l) j = bj).card =
      if bi then (if bj then 5 else 1) else (if bj then 1 else 0) := by
  decide

theorem cnt1 : ∀ i : Fin 7, ∀ bi : Bool,
    (Finset.univ.filter fun l : Fin 7 => pts (some l) i = bi).card = if bi then 6 else 1 := by
  decide

theorem marg (i : Fin 7) (bi : Bool) :
    ∑ x, (if x i = bi then wt x else 0) = if bi then 5/6 else 1/6 := by
  rw [sum_wt, sum_ms (fun y => y i = bi)]
  rw [cnt1]
  cases bi <;> norm_num [pts]

theorem indep (S : Finset (Fin 7)) (b : Fin 7 → Bool) (hS : S.card ≤ 2) :
    ∑ x, (if ∀ i ∈ S, x i = b i then wt x else 0) =
      ∏ i ∈ S, ∑ x, (if x i = b i then wt x else 0) := by
  simp only [marg]
  rw [sum_wt, sum_ms (fun y => ∀ i ∈ S, y i = b i)]
  interval_cases h : S.card
  · rw [Finset.card_eq_zero] at h
    subst h
    simp [pts]
    norm_num
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton]
    rw [cnt1]
    cases b i <;> norm_num [pts]
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      Finset.prod_pair hij]
    rw [cnt2 i j hij]
    cases b i <;> cases b j <;> norm_num [pts]

end OMA.W208

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59886.main) := by
  intro h
  have hnn : ∀ x, 0 ≤ OMA.W208.wt x := by
    intro x
    unfold OMA.W208.wt
    refine Finset.sum_nonneg (fun p _ => mul_nonneg ?_ (by split_ifs <;> norm_num))
    cases p <;> norm_num [OMA.W208.ms]
  have htot : ∑ x, OMA.W208.wt x = 1 := by
    have := OMA.W208.sum_wt (fun _ => True)
    simp only [if_true] at this
    rw [this]
    simp [Fintype.sum_option, OMA.W208.ms]
    norm_num
  have hconv : ConvexOn ℝ Set.univ OMA.W208.FF :=
    (innerSL ℝ OMA.W208.u).toLinearMap.convexOn convex_univ
  have hlip : LipschitzWith 1 OMA.W208.FF := by
    have hn : ‖OMA.W208.u‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [OMA.W208.u]
      rw [Real.sqrt_sq (by norm_num)]
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num), Real.sqrt_nonneg 7]
    have : ‖innerSL ℝ OMA.W208.u‖ ≤ ((1 : NNReal) : ℝ) := by
      rw [innerSL_apply_norm]; simpa using hn
    exact ContinuousLinearMap.lipschitzWith_of_opNorm_le this
  have key := h 7 2 le_rfl OMA.W208.wt hnn htot
    (fun S b hS => OMA.W208.indep S b hS) OMA.W208.FF hconv hlip (9/4) ?_ ?_ (11/5) (by norm_num)
  · rw [OMA.W208.sum_wt, OMA.W208.sum_ms (fun y => 11/5 < |OMA.W208.FF (OMA.S_mo_59886.pt y) - 9/4|)] at key
    simp only [OMA.W208.FF_none, OMA.W208.FF_some] at key
    norm_num at key
    have he : Real.exp (121/25) > 72 := by
      have h1 : Real.exp 1 > 2.7 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp (121/25) = Real.exp 4 * Real.exp (21/25) := by
        rw [← Real.exp_add]; norm_num
      have h3 : Real.exp (21/25) ≥ 21/25 + 1 := Real.add_one_le_exp _
      have h5 : Real.exp 1 ^ 4 > 2.7 ^ 4 := by gcongr
      rw [h2, h4]
      nlinarith
    rw [Real.exp_neg] at key
    have hp := Real.exp_pos (121/25)
    rw [← div_eq_mul_inv] at key
    rw [le_div_iff₀ hp] at key
    linarith
  · rw [OMA.W208.sum_wt, OMA.W208.sum_ms (fun y => OMA.W208.FF (OMA.S_mo_59886.pt y) ≤ 9/4)]
    simp only [OMA.W208.FF_none, OMA.W208.FF_some]
    norm_num
  · rw [OMA.W208.sum_wt, OMA.W208.sum_ms (fun y => 9/4 ≤ OMA.W208.FF (OMA.S_mo_59886.pt y))]
    simp only [OMA.W208.FF_none, OMA.W208.FF_some]
    norm_num
