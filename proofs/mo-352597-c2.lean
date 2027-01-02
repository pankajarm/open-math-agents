import OMAStatements.S_mo_352597_c2
import Mathlib

namespace OMA.P_mo_352597_c2

open OMA.S_mo_352597_c2
open MeasureTheory ProbabilityTheory

/-- central binomial numbers -/
noncomputable def c (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

lemma c_succ (n : ℕ) : ((n : ℝ) + 1) * c (n + 1) = ((n : ℝ) + 1 / 2) * c n := by
  have h := Nat.succ_mul_centralBinom_succ n
  have h' : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) = 2 * (2 * n + 1) * n.centralBinom := by exact_mod_cast h
  unfold c
  rw [pow_succ]
  field_simp
  linear_combination 2 * h'

lemma c_zero : c 0 = 1 := by simp [c]

lemma c_nonneg (n : ℕ) : 0 ≤ c n := by unfold c; positivity

lemma c_conv (n : ℕ) : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c p.1 * c p.2 = 1 := by
  have sym : ∀ n : ℕ, 2 * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (p.1 : ℝ) * (c p.1 * c p.2) = n * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c p.1 * c p.2 := by
    intro n
    have h := Finset.Nat.sum_antidiagonal_swap (n := n) (f := fun p => (p.1 : ℝ) * (c p.1 * c p.2))
    rw [two_mul]
    conv_lhs => arg 1; rw [← h]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have : (p.1 : ℝ) + p.2 = n := by exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [← this]; ring
  induction n with
  | zero => simp [c_zero]
  | succ n ih =>
    have h1 := sym (n + 1)
    have h2 := sym n
    rw [ih] at h2
    have h3 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), (p.1 : ℝ) * (c p.1 * c p.2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (((p.1 : ℝ) * (c p.1 * c p.2)) + 1 / 2 * (c p.1 * c p.2)) := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast
      linear_combination c p.2 * c_succ p.1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih] at h3
    rw [h3] at h1
    push_cast at h1
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    linear_combination h2 - h1

lemma uniq (a : ℕ → ℝ) (h0 : a 0 = 1) (h : ∀ n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * a p.2 = 1) (n : ℕ) : a n = c n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [h0, c_zero]
    · have h1 := h (n + 1)
      have h2 := c_conv (n + 1)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_succ'] at h1 h2
      have h3 : ∑ k ∈ Finset.range n, a (k + 1) * a (n + 1 - (k + 1)) = ∑ k ∈ Finset.range n, c (k + 1) * c (n + 1 - (k + 1)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have := Finset.mem_range.1 hk
        rw [ih _ (by omega), ih _ (by omega)]
      simp only [Nat.sub_zero, Nat.sub_self, h0, c_zero] at h1 h2
      rw [h3] at h1
      linarith

lemma c_lower (n : ℕ) (hn : 0 < n) : 1 / Real.sqrt n ≤ 2 * ((n.centralBinom : ℝ) / 4 ^ n) := by
  have key : ∀ k : ℕ, 1 ≤ (2 * c (k + 1)) ^ 2 * (k + 1) := by
    intro k
    induction k with
    | zero => have := c_succ 0; rw [c_zero] at this; norm_num at this; rw [this]; norm_num
    | succ k ih =>
      have h := c_succ (k + 1)
      push_cast at h ⊢
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h' : c (k + 1 + 1) = ((k : ℝ) + 1 + 1 / 2) * c (k + 1) / (k + 1 + 1) := by field_simp; linear_combination 2 * h
      rw [h']
      have : (2 * (((k : ℝ) + 1 + 1 / 2) * c (k + 1) / (k + 1 + 1))) ^ 2 * (k + 1 + 1) =
          (2 * c (k + 1)) ^ 2 * (k + 1) * (((k : ℝ) + 1 + 1 / 2) ^ 2 / ((k + 1) * (k + 1 + 1))) := by field_simp
      rw [this]
      have h2 : 1 ≤ ((k : ℝ) + 1 + 1 / 2) ^ 2 / ((k + 1) * (k + 1 + 1)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := key k
  have hs : 0 < Real.sqrt ((k.succ : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_iff₀ hs]
  have hq : (1 : ℝ) ^ 2 ≤ (2 * c (k + 1) * Real.sqrt ((k.succ : ℕ) : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; simpa using h
  exact (abs_le_of_sq_le_sq' hq (mul_nonneg (mul_nonneg (by norm_num) (c_nonneg _)) hs.le)).2

instance (n : ℕ) : IsProbabilityMeasure (walkLaw n) := by unfold walkLaw; infer_instance

lemma meas_walk (n j : ℕ) : Measurable fun x : Fin n → ℝ => walk x j := by
  unfold walk
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs
  · exact measurable_pi_apply i
  · exact measurable_const

/-- the increments split into two independent blocks -/
lemma mp_append (k l : ℕ) : MeasurePreserving (fun p : (Fin k → ℝ) × (Fin l → ℝ) => Fin.append p.1 p.2)
    ((walkLaw k).prod (walkLaw l)) (walkLaw (k + l)) := by
  have hm : Measurable (fun p : (Fin k → ℝ) × (Fin l → ℝ) => Fin.append p.1 p.2) := by
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact (measurable_pi_apply i).comp measurable_fst
    · simp only [Fin.append_right]; exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun p : (Fin k → ℝ) × (Fin l → ℝ) => Fin.append p.1 p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun i => s (Fin.castAdd l i)) ×ˢ (Set.univ.pi fun i => s (Fin.natAdd k i)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h; exact ⟨fun i => by simpa using h (Fin.castAdd l i), fun i => by simpa using h (Fin.natAdd k i)⟩
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using h1 i
      · simpa using h2 i
  rw [this, Measure.prod_prod, walkLaw, walkLaw, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

/-- symmetry of the increments under sign change and permutation -/
lemma mp_neg {n : ℕ} (e : Equiv.Perm (Fin n)) : MeasurePreserving (fun (x : Fin n → ℝ) i => - x (e i)) (walkLaw n) (walkLaw n) := by
  have hm : Measurable (fun (x : Fin n → ℝ) i => - x (e i)) := measurable_pi_iff.2 fun i => (measurable_pi_apply (e i)).neg
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun (x : Fin n → ℝ) i => - x (e i)) ⁻¹' (Set.univ.pi s) = Set.univ.pi fun i => (fun t => -t) ⁻¹' s (e.symm i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i; simpa using h (e.symm i)
    · intro h i; simpa using h (e i)
  rw [this, walkLaw, Measure.pi_pi, ← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Equiv.symm_apply_apply, ← Measure.map_apply measurable_neg (hs i), gaussianReal_map_neg, neg_zero]

def Pos (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ j, 0 < j → j ≤ n → 0 < walk x j}

def NN (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ j, 0 < j → j ≤ n → 0 ≤ walk x j}

lemma walk_zero {n : ℕ} (x : Fin n → ℝ) : walk x 0 = 0 := by simp [walk]

lemma meas_Pos (n : ℕ) : MeasurableSet (Pos n) := by
  unfold Pos; simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_lt measurable_const (meas_walk n j)

lemma meas_NN (n : ℕ) : MeasurableSet (NN n) := by
  unfold NN; simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_le measurable_const (meas_walk n j)

lemma walk_append {k l : ℕ} (u : Fin k → ℝ) (v : Fin l → ℝ) (j : ℕ) : walk (Fin.append u v) j = walk u j + walk v (j - k) := by
  unfold walk
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    have : (Fin.natAdd k i).val < j ↔ i.val < j - k := by rw [Fin.val_natAdd]; omega
    simp only [this, Fin.append_right]

lemma walk_ge {k : ℕ} (u : Fin k → ℝ) (j : ℕ) (h : k ≤ j) : walk u j = walk u k := by
  unfold walk
  refine Finset.sum_congr rfl fun i _ => ?_
  have := i.2
  rw [if_pos (by omega), if_pos (by omega)]

lemma walk_rev {k : ℕ} (u : Fin k → ℝ) (j : ℕ) (h : j ≤ k) :
    walk (fun i => - u (Fin.revPerm i)) j = walk u (k - j) - walk u k := by
  unfold walk
  rw [← Finset.sum_sub_distrib, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := i.2
  have e : (Fin.revPerm i).val = k - (i.val + 1) := by simp [Fin.val_rev]
  have e2 : Fin.revPerm (Fin.revPerm i) = i := by simp
  show (if (Fin.revPerm i).val < j then - u (Fin.revPerm (Fin.revPerm i)) else 0) = _
  rw [e, e2, if_pos i.2]
  by_cases hi : i.val < k - j
  · rw [if_neg (by omega), if_pos hi]; ring
  · rw [if_pos (by omega), if_neg hi]; ring

/-- zero is hit with probability zero -/
lemma null (n j : ℕ) (hj : 0 < j) (hn : 0 < n) : walkLaw n {x | walk x j = 0} = 0 := by
  obtain ⟨l, rfl⟩ : ∃ l, n = 1 + l := ⟨n - 1, by omega⟩
  have hm : MeasurableSet {x : Fin (1 + l) → ℝ | walk x j = 0} := measurableSet_eq_fun (meas_walk _ j) measurable_const
  rw [← (mp_append 1 l).measure_preimage hm.nullMeasurableSet, Measure.prod_apply_symm ((mp_append 1 l).measurable hm)]
  refine (lintegral_congr fun v => ?_).trans lintegral_zero
  refine measure_mono_null (t := {u : Fin 1 → ℝ | u 0 = - walk v (j - 1)}) ?_ ?_
  · intro u hu
    have hu' : walk (Fin.append u v) j = 0 := hu
    rw [walk_append] at hu'
    have : walk u j = u 0 := by simp [walk, hj]
    rw [this] at hu'
    show u 0 = _
    linarith
  · have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact Measure.pi_hyperplane (fun _ : Fin 1 => gaussianReal 0 1) 0 _

lemma NN_eq (n : ℕ) : walkLaw n (NN n) = walkLaw n (Pos n) := by
  refine le_antisymm ?_ (measure_mono fun x hx j h1 h2 => (hx j h1 h2).le)
  have hsub : NN n ⊆ Pos n ∪ ⋃ j ∈ Finset.Icc 1 n, {x | walk x j = 0} := by
    intro x hx
    by_cases h : x ∈ Pos n
    · exact Or.inl h
    · right
      unfold Pos at h
      simp only [Set.mem_ofPred_eq, not_forall, not_lt] at h
      obtain ⟨j, h1, h2, h3⟩ := h
      simp only [Set.mem_iUnion]
      exact ⟨j, Finset.mem_Icc.2 ⟨h1, h2⟩, le_antisymm h3 (hx j h1 h2)⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have : walkLaw n (⋃ j ∈ Finset.Icc 1 n, {x | walk x j = 0}) = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet (Finset.Icc 1 n))).2 ?_
    intro j hj
    have := Finset.mem_Icc.1 hj
    exact null n j (by omega) (by omega)
  rw [this, add_zero]

/-- the first minimum of the walk is at time `k` -/
def Emin (n k : ℕ) : Set (Fin n → ℝ) := {x | (∀ j, j < k → walk x k < walk x j) ∧ ∀ j, k < j → j ≤ n → walk x k ≤ walk x j}

lemma meas_Emin (n k : ℕ) : MeasurableSet (Emin n k) := by
  unfold Emin
  refine MeasurableSet.inter (s₁ := {x | ∀ j, j < k → walk x k < walk x j}) (s₂ := {x | ∀ j, k < j → j ≤ n → walk x k ≤ walk x j}) ?_ ?_
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_lt (meas_walk n k) (meas_walk n j)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_le (meas_walk n k) (meas_walk n j)

lemma Emin_law (k l : ℕ) : walkLaw (k + l) (Emin (k + l) k) = walkLaw k (Pos k) * walkLaw l (Pos l) := by
  rw [← (mp_append k l).measure_preimage (meas_Emin _ _).nullMeasurableSet, ← NN_eq l,
    ← (mp_neg (Fin.revPerm (n := k))).measure_preimage (meas_Pos k).nullMeasurableSet, ← Measure.prod_prod]
  congr 1
  ext ⟨u, v⟩
  simp only [Set.mem_preimage, Set.mem_prod, Emin, Pos, NN, Set.mem_ofPred_eq, walk_append, Nat.sub_self, walk_zero, add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj hk => ?_, fun j hj hl => ?_⟩
    · rw [walk_rev u j hk]
      have := h1 (k - j) (by omega)
      rw [show k - j - k = 0 by omega, walk_zero] at this
      linarith
    · have := h2 (k + j) (by omega) (by omega)
      rw [walk_ge u (k + j) (by omega), Nat.add_sub_cancel_left] at this
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => ?_, fun j hj hl => ?_⟩
    · have := h1 (k - j) (by omega) (by omega)
      rw [walk_rev u _ (by omega), show k - (k - j) = j by omega] at this
      rw [show j - k = 0 by omega, walk_zero]
      linarith
    · rw [walk_ge u j (by omega)]
      have := h2 (j - k) (by omega) (by omega)
      linarith

lemma total (n : ℕ) : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, walkLaw p.1 (Pos p.1) * walkLaw p.2 (Pos p.2) = 1 := by
  have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, walkLaw p.1 (Pos p.1) * walkLaw p.2 (Pos p.2) =
      ∑ k ∈ Finset.range (n + 1), walkLaw n (Emin n k) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    rw [Emin_law, Nat.add_sub_cancel_left]
  rw [h1, ← measure_biUnion_finset _ fun k _ => meas_Emin n k]
  · rw [← measure_univ (μ := walkLaw n)]
    congr 1
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.range (n + 1)) (fun j => walk x j) ⟨0, by simp⟩
    have hex : ∃ k, k ≤ n ∧ ∀ j, j ≤ n → walk x k ≤ walk x j :=
      ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), fun j hj => hmin j (Finset.mem_range.2 (by omega))⟩
    classical
    obtain ⟨g1, g2⟩ := Nat.find_spec hex
    simp only [Set.mem_iUnion]
    refine ⟨Nat.find hex, Finset.mem_range.2 (by omega), fun j hj => ?_, fun j _ hj => g2 j hj⟩
    by_contra hc
    push Not at hc
    exact Nat.find_min hex hj ⟨by omega, fun i hi => hc.trans (g2 i hi)⟩
  · have lt : ∀ i j, i < j → j ≤ n → Disjoint (Emin n i) (Emin n j) := by
      intro i j hij hj
      rw [Set.disjoint_left]
      intro x hx hy
      exact absurd (hy.1 i hij) (not_lt.2 (hx.2 j hij hj))
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    rcases lt_or_gt_of_ne hij with h | h
    · exact lt i j h (by omega)
    · exact (lt j i h (by omega)).symm

lemma exact_pos (n : ℕ) : walkLaw n {x | ∀ j, 0 < j → j ≤ n → 0 < walk x j} = ENNReal.ofReal ((n.centralBinom : ℝ) / 4 ^ n) := by
  have h := uniq (fun n => (walkLaw n (Pos n)).toReal) (by
    have : Pos 0 = Set.univ := Set.eq_univ_iff_forall.2 fun x j h1 h2 => by omega
    simp [this]) (fun n => by
      have := congrArg ENNReal.toReal (total n)
      rw [ENNReal.toReal_sum (fun p _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at this
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_one] using this) n
  show walkLaw n (Pos n) = ENNReal.ofReal (c n)
  rw [← h, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma walk_neg {n : ℕ} (x : Fin n → ℝ) (j : ℕ) : walk (fun i => - x ((Equiv.refl _) i)) j = - walk x j := by
  unfold walk
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma lower (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ENNReal.ofReal (2 * ((n.centralBinom : ℝ) / 4 ^ n)) ≤ walkLaw n {x | ¬ HasCrossings x m} := by
  have hN := (mp_neg (Equiv.refl (Fin n))).measure_preimage (meas_Pos n).nullMeasurableSet
  have hmN := (mp_neg (Equiv.refl (Fin n))).measurable (meas_Pos n)
  set Ne := (fun (x : Fin n → ℝ) i => - x ((Equiv.refl _) i)) ⁻¹' Pos n with hNe
  have hNm : ∀ x ∈ Ne, ∀ j, 0 < j → j ≤ n → walk x j < 0 := by
    intro x hx j h1 h2
    have := hx j h1 h2
    rw [walk_neg] at this; linarith
  have hd : Disjoint (Pos n) Ne := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact absurd (hx 1 one_pos hn) (not_lt.2 (hNm x hy 1 one_pos hn).le)
  have hP : walkLaw n (Pos n) = ENNReal.ofReal ((n.centralBinom : ℝ) / 4 ^ n) := exact_pos n
  calc ENNReal.ofReal (2 * ((n.centralBinom : ℝ) / 4 ^ n)) = walkLaw n (Pos n) + walkLaw n Ne := by
        rw [hN, hP, ← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
    _ = walkLaw n (Pos n ∪ Ne) := (measure_union hd hmN).symm
    _ ≤ _ := by
      apply measure_mono
      rintro x hx ⟨a, b, h, -⟩
      obtain ⟨h1, h2, h3, h4⟩ := h ⟨0, hm⟩
      rcases hx with hx | hx
      · rcases Nat.eq_zero_or_pos (a ⟨0, hm⟩) with h0 | h0
        · rw [h0, walk_zero] at h3; exact lt_irrefl _ h3
        · exact lt_asymm h3 (hx _ h0 (by omega))
      · exact lt_asymm h4 (hNm x hx _ (by omega) h2)

end OMA.P_mo_352597_c2

theorem OMA.solution : type_of% @OMA.S_mo_352597_c2.main := ⟨OMA.P_mo_352597_c2.exact_pos, fun m n hm hn => ⟨OMA.P_mo_352597_c2.lower m n hm hn,
  (ENNReal.ofReal_le_ofReal (OMA.P_mo_352597_c2.c_lower n hn)).trans (OMA.P_mo_352597_c2.lower m n hm hn)⟩⟩
