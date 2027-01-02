import OMAStatements.S_mo_132990_c2
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_132990_c2

private noncomputable def coeff : ℕ → ℝ
  | 0 => 1
  | k + 1 => -(∑ i : Fin (k + 1), ∑ j : Fin (k - i.val + 1),
    coeff i.val * coeff j.val * coeff (k - i.val - j.val)) / weight k
termination_by n => n
decreasing_by all_goals omega

private lemma weight_pos (k : ℕ) : 0 < weight k := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  unfold weight
  exact mul_pos (by linarith) (by linarith)

private lemma equations : CubicSeries coeff := by
  constructor
  · rw [coeff]
  · intro k
    rw [coeff, mul_div_cancel₀ _ (weight_pos k).ne']
    exact neg_add_cancel (triple coeff k)

private lemma unique_coeff (b : ℕ → ℝ) (hb : CubicSeries b) : b = coeff := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact hb.1.trans equations.1.symm
    | succ k =>
      have he : triple b k = triple coeff k := by
        unfold triple
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [ih i.val (by omega), ih j.val (by omega), ih (k - i.val - j.val) (by omega)]
      apply mul_left_cancel₀ (weight_pos k).ne'
      linarith only [hb.2 k, equations.2 k, he]

private lemma triple_bound (k : ℕ) (ih : ∀ n < k + 1, |coeff n| ≤ 1) :
    |triple coeff k| ≤ weight k := by
  unfold triple
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (k + 1), ((k : ℝ) + 1) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j : Fin (k - i.val + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [abs_mul, abs_mul]
          exact mul_le_one₀ (mul_le_one₀ (ih _ (by omega)) (abs_nonneg _)
            (ih _ (by omega))) (abs_nonneg _) (ih _ (by omega))
        _ ≤ (k : ℝ) + 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          rw [Nat.cast_add, Nat.cast_one]
          exact add_le_add (Nat.cast_le.mpr (Nat.sub_le _ _)) le_rfl
    _ ≤ weight k := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, weight]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma bound (n : ℕ) : |coeff n| ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [equations.1]
    | succ k =>
      have hh : coeff (k+1) = -triple coeff k / weight k := by rw [coeff]; try rfl
      rw [hh, abs_div, abs_neg, abs_of_pos (weight_pos k)]
      exact (div_le_iff₀ (weight_pos k)).mpr (by rw [one_mul]; exact triple_bound k ih)

private lemma nested (s e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hs : ∀ n, |s (n+1) - s n| ≤ e n - e (n+1)) :
    ∃ u : ℝ, ∀ n, |u - s n| ≤ e n := by
  let low := fun n => s n - e n
  let high := fun n => s n + e n
  have hl : Monotone low := by
    apply monotone_nat_of_le_succ
    intro n
    unfold low
    linarith [(abs_sub_le_iff.mp (hs n)).2]
  have hh : Antitone high := by
    apply antitone_nat_of_succ_le
    intro n
    unfold high
    linarith [(abs_sub_le_iff.mp (hs n)).1]
  have between (m n : ℕ) : low m ≤ high n := by
    have haux (j : ℕ) : low j ≤ high j := by
      unfold low high
      linarith [he j]
    rcases le_total m n with hm | hn
    · exact (hl hm).trans (haux n)
    · exact (haux m).trans (hh hn)
  have hupper (n : ℕ) : ∀ y ∈ Set.range low, y ≤ high n := by
    rintro _ ⟨j, rfl⟩
    exact between j n
  refine ⟨sSup (Set.range low), fun n => ?_⟩
  have ha := le_csSup (s := Set.range low) ⟨high 0, fun {_} hy => hupper 0 _ hy⟩ (show low n ∈ Set.range low from ⟨n, rfl⟩)
  have hb := csSup_le (Set.range_nonempty low) (hupper n)
  change s n - e n ≤ _ at ha
  change _ ≤ s n + e n at hb
  rw [abs_sub_le_iff]
  constructor <;> linarith

private lemma second (lam t : ℝ) :
    approxU coeff lam t 2 = t - lam * t ^ 5 / 20 := by
  have h₀ := equations.2 0
  have ht : triple coeff 0 = 1 := by
    unfold triple
    rw [Fin.sum_univ_one]
    change (∑ j : Fin 1, coeff 0 * coeff j.val * coeff (0 - 0 - j.val)) = 1
    rw [Fin.sum_univ_one]
    change coeff 0 * coeff 0 * coeff 0 = 1
    rw [equations.1, one_mul, one_mul]
  norm_num [ht, weight] at h₀
  have h₁ : coeff 1 = -(1:ℝ)/20 := by linarith
  norm_num [approxU, Finset.sum_range_succ, equations.1, h₁]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_132990_c2.main := by
  refine ⟨coeff, equations, unique_coeff, bound, ?_⟩
  intro lam t hl ht hr
  let r := lam * t ^ 4
  have rpos : 0 ≤ r := mul_nonneg hl.le (pow_nonneg ht _)
  have step (n : ℕ) : |approxU coeff lam t (n+1) - approxU coeff lam t n| ≤
      2 * t * r ^ n - 2 * t * r ^ (n+1) := by
    have hs : approxU coeff lam t (n+1) - approxU coeff lam t n =
        t * (coeff n * r ^ n) := by
      unfold approxU r
      rw [Finset.sum_range_succ]
      ring
    rw [hs, abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg (pow_nonneg rpos n)]
    have tn := mul_nonneg ht (pow_nonneg rpos n)
    calc
      _ ≤ t * (1 * r ^ n) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (bound n) (pow_nonneg rpos n)) ht
      _ ≤ 2 * t * r ^ n - 2 * t * r ^ (n+1) := by
        rw [pow_succ]
        change r ≤ 1/2 at hr
        linarith only [mul_le_mul_of_nonneg_left hr tn]
  obtain ⟨u, hu⟩ := nested (approxU coeff lam t) (fun n => 2 * t * r ^ n)
    (fun n => mul_nonneg (mul_nonneg zero_le_two ht) (pow_nonneg rpos n)) step
  refine ⟨u, hu, ?_⟩
  rw [← second]
  exact hu 2
