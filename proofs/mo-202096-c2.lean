import OMAStatements.S_mo_202096_c2
import Mathlib

open OMA.S_mo_202096_c2 MeasureTheory

namespace P202096

lemma off_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ offDiagSq M := by
  unfold offDiagSq
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact le_rfl
  · positivity

lemma quad {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (h1 : ∀ i, M i i = 1)
    (x : Fin n → ℝ) (hx : ∑ i, x i ^ 2 = 1) :
    1 - √((1 - 1 / (n : ℝ)) * offDiagSq M) ≤ ∑ i, x i * ∑ j, M i j * x j := by
  set E : Fin n × Fin n → ℝ := fun p => if p.1 = p.2 then 0 else M p.1 p.2 with hE
  set w : Fin n × Fin n → ℝ := fun p => if p.1 = p.2 then 0 else x p.1 * x p.2 with hw
  have e1 : ∑ i, x i * ∑ j, M i j * x j = 1 + ∑ p, E p * w p := by
    rw [Fintype.sum_prod_type, ← hx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : x i ^ 2 = ∑ j, if i = j then x i * x j else 0 := by simp [sq]
    rw [this, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp [hE, hw, h1]
    · simp only [hE, hw, h, if_false]; ring
  have e2 : ∑ p, E p ^ 2 = offDiagSq M := by
    rw [Fintype.sum_prod_type, offDiagSq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [hE, h]
  have e3 : ∑ p, w p ^ 2 = 1 - ∑ i, (x i ^ 2) ^ 2 := by
    have : (1 : ℝ) = ∑ i, ∑ j, x i ^ 2 * x j ^ 2 := by
      rw [← Finset.sum_mul_sum, hx, one_mul]
    rw [this, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (x i ^ 2) ^ 2 = ∑ j, if i = j then x i ^ 2 * x j ^ 2 else 0 := by simp [sq]
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [hw, h]
    · simp only [hw, h, if_false]; ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e4 : 1 / (n : ℝ) ≤ ∑ i, (x i ^ 2) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => x i ^ 2)
    rw [hx, Finset.card_univ, Fintype.card_fin] at this
    rw [div_le_iff₀ hn']; linarith
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ E w
  rw [e2, e3] at cs
  have : (∑ p, E p * w p) ^ 2 ≤ (1 - 1 / (n : ℝ)) * offDiagSq M := by
    nlinarith [off_nonneg M]
  have := Real.abs_le_sqrt this
  rw [e1]
  linarith [(abs_le.1 this).1]

lemma low {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (h1 : ∀ i, M i i = 1)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    1 - √((1 - 1 / (n : ℝ)) * offDiagSq M) ≤ ‖Matrix.toEuclideanLin M x‖ := by
  have h2 : ∑ i, x i ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq x
    rw [← this, hx]; norm_num
  refine (quad hn M h1 x h2).trans ?_
  have h3 := real_inner_le_norm x (Matrix.toEuclideanLin M x)
  rw [hx, one_mul] at h3
  refine le_trans (le_of_eq ?_) h3
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.mulVec, dotProduct, mul_comm]

lemma sph {n : ℕ} (hn : 0 < n) :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩⟩

lemma bound {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (h1 : ∀ i, M i i = 1) :
    1 - √((1 - 1 / (n : ℝ)) * offDiagSq M) ≤ smallestSV M := by
  haveI := sph hn
  exact le_ciInf fun x => low hn M h1 x (by simpa using x.2)

lemma model_diag {n : ℕ} (Q : ℕ → Matrix.specialOrthogonalGroup (Fin n) ℝ) (i : Fin n) :
    modelMatrix Q i i = 1 := by simp [modelMatrix]

lemma entry_le {n : ℕ} (A : Matrix.specialOrthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    |(A : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 :=
  entry_norm_bound_of_unitary (𝕜 := ℝ) (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).1 i j

lemma model_le {n : ℕ} (Q : ℕ → Matrix.specialOrthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    |modelMatrix Q i j| ≤ 1 := by
  unfold modelMatrix
  split_ifs
  · simp
  · exact entry_le _ _ _
  · exact entry_le _ _ _

lemma off_le {n : ℕ} (Q : ℕ → Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    offDiagSq (modelMatrix Q) ≤ (n : ℝ) * n := by
  have : offDiagSq (modelMatrix Q) ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) := by
    unfold offDiagSq
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact zero_le_one
    · rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (model_le Q i j)
  simpa using this

lemma list_meas {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (Q : ℕ → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hQ : ∀ k i j, Measurable fun ω => (Q k ω : Matrix (Fin n) (Fin n) ℝ) i j) (l : List ℕ) :
    ∀ i j, Measurable fun ω =>
      (((l.map fun k => Q k ω).prod : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) i j := by
  induction l with
  | nil => intro i j; simp
  | cons a l ih =>
    intro i j
    simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => (hQ a i k).mul (ih k j)

lemma off_meas {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (Q : ℕ → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hQ : ∀ k i j, Measurable fun ω => (Q k ω : Matrix (Fin n) (Fin n) ℝ) i j) :
    Measurable fun ω => offDiagSq (modelMatrix fun k => Q k ω) := by
  unfold offDiagSq
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · simp only [h, if_false, modelMatrix]
    refine Measurable.pow_const ?_ 2
    by_cases h' : i < j
    · simp only [h', if_true]; exact list_meas Q hQ _ _ _
    · simp only [h', if_false]; exact list_meas Q hQ _ _ _

end P202096

open P202096 in
theorem OMA.solution : type_of% @OMA.S_mo_202096_c2.main := by
  refine ⟨fun n hn M h1 => bound hn M h1, ?_, ?_⟩
  · intro n hn Ω _ P _ Q hQ
    have hint : Integrable (fun ω => offDiagSq (modelMatrix fun k => Q k ω)) P := by
      refine Integrable.of_bound (off_meas Q hQ).aestronglyMeasurable ((n : ℝ) * n)
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (off_nonneg _)]
      exact off_le _
    refine ⟨hint, fun δ hδ => ?_⟩
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hc : 0 ≤ 1 - 1 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hn'
    have hd : 0 < (1 - δ) ^ 2 := by
      have : 0 < 1 - δ := by linarith
      positivity
    rw [le_div_iff₀ hd, ← integral_const_mul, mul_comm]
    have mk := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (f := fun ω => (1 - 1 / (n : ℝ)) * offDiagSq (modelMatrix fun k => Q k ω))
      (Filter.Eventually.of_forall fun ω => mul_nonneg hc (off_nonneg _)) (hint.const_mul _)
      ((1 - δ) ^ 2)
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hd.le) mk
    intro ω hω
    have h := (bound hn _ (model_diag fun k => Q k ω)).trans_lt hω
    have h2 : 1 - δ < √((1 - 1 / (n : ℝ)) * offDiagSq (modelMatrix fun k => Q k ω)) := by linarith
    exact ((Real.lt_sqrt (by linarith)).1 h2).le
  · intro n hn
    have hn0 : 0 < n := by omega
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hm : (n : ℝ) - 1 ≠ 0 := by linarith
    have hm0 : (n : ℝ) ≠ 0 := by linarith
    refine ⟨fun i j => if i = j then 1 else -1 / ((n : ℝ) - 1), ?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      show (if j = i then (1 : ℝ) else -1 / ((n : ℝ) - 1)) = if i = j then 1 else -1 / ((n : ℝ) - 1)
      simp only [eq_comm]
    · intro i; simp
    · intro i j hij
      simp only [hij, if_false]
      have : 0 < (n : ℝ) - 1 := by linarith
      constructor
      · rw [lt_div_iff₀ this]; linarith
      · rw [div_lt_one this]; linarith
    · have : offDiagSq (fun i j : Fin n => if i = j then 1 else -1 / ((n : ℝ) - 1)) =
          ∑ i : Fin n, ∑ j : Fin n, ((1 / ((n : ℝ) - 1)) ^ 2 -
            if i = j then (1 / ((n : ℝ) - 1)) ^ 2 else 0) := by
        unfold offDiagSq
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · simp [h]
        · simp only [h, if_false]; ring
      rw [this]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, nsmul_eq_mul]
      field_simp
    · haveI := sph hn0
      refine le_antisymm ?_ (Real.iInf_nonneg fun _ => norm_nonneg _)
      have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
      let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ => 1 / √(n : ℝ)
      have hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        simp [x, Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith), hm0]
      refine (ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ ⟨x, hx⟩).trans ?_
      refine le_of_eq (norm_eq_zero.2 ?_)
      ext i
      have : ∀ j : Fin n, (if i = j then (1 : ℝ) else -1 / ((n : ℝ) - 1)) * (1 / √(n : ℝ)) =
          (-1 / ((n : ℝ) - 1)) * (1 / √(n : ℝ)) +
            if i = j then (1 + 1 / ((n : ℝ) - 1)) * (1 / √(n : ℝ)) else 0 := by
        intro j; by_cases h : i = j
        · simp only [h, if_true]; ring
        · simp [h]
      show ∑ j : Fin n, (if i = j then (1 : ℝ) else -1 / ((n : ℝ) - 1)) * (1 / √(n : ℝ)) = 0
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, nsmul_eq_mul]
      field_simp
      ring
