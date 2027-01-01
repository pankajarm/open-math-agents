import OMAStatements.S_mo_223775_c2
import Mathlib

namespace P223775
open MeasureTheory OMA.S_mo_223775_c2
open scoped Pointwise

/-! ### The standard simplex has volume 1/6 -/

private def T : Set (Fin 3 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

private def sg (b : Bool) : ℝ := if b then 1 else -1

private def S (ε : Fin 3 → Bool) : Set (Fin 3 → ℝ) := (fun x i => sg (ε i) * x i) ⁻¹' T

private lemma T_closed : IsClosed T := by
  have : T = (⋂ i, {x : Fin 3 → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ 1} := by
    ext x; simp [T]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

private lemma S_mp (ε : Fin 3 → Bool) :
    MeasurePreserving (fun (x : Fin 3 → ℝ) i => sg (ε i) * x i) volume volume := by
  refine volume_preserving_pi (f := fun i (t : ℝ) => sg (ε i) * t) fun i => ?_
  cases ε i
  · have := Measure.measurePreserving_neg (volume : Measure ℝ)
    simpa [sg] using this
  · have h : (fun t : ℝ => sg true * t) = id := by ext t; simp [sg]
    rw [h]; exact MeasurePreserving.id _

private lemma sg_abs (b : Bool) (t : ℝ) (h : 0 ≤ sg b * t) : sg b * t = |t| := by
  rw [← abs_of_nonneg h, abs_mul]; cases b <;> simp [sg]

private lemma T_vol : volume T = ENNReal.ofReal (1 / 6) := by
  have h1 : (⋃ ε, S ε) = {x : Fin 3 → ℝ | (∑ i, |x i| ^ (1:ℝ)) ^ (1 / (1:ℝ)) ≤ 1} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Real.rpow_one, div_one]
    constructor
    · rintro ⟨ε, h1, h2⟩
      simp only at h1 h2
      calc ∑ i, |x i| = ∑ i, sg (ε i) * x i :=
            Finset.sum_congr rfl fun i _ => (sg_abs _ _ (h1 i)).symm
        _ ≤ 1 := h2
    · intro h
      have h0 : ∀ i, sg (decide (0 ≤ x i)) * x i = |x i| := by
        intro i
        by_cases hx : 0 ≤ x i
        · simp [sg, hx, abs_of_nonneg hx]
        · simp [sg, hx, abs_of_neg (not_le.1 hx)]
      refine ⟨fun i => decide (0 ≤ x i), fun i => ?_, ?_⟩
      · show 0 ≤ sg (decide (0 ≤ x i)) * x i
        rw [h0]; exact abs_nonneg _
      · show ∑ i, sg (decide (0 ≤ x i)) * x i ≤ 1
        simp only [h0]; exact h
  have h2 := measure_iUnion₀ (μ := (volume : Measure (Fin 3 → ℝ))) (f := S) (by
      intro ε ε' hne
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      refine measure_mono_null (t := {x | x i = 0}) ?_ (Measure.pi_hyperplane _ i 0)
      rintro x ⟨a, b⟩
      have a1 : 0 ≤ sg (ε i) * x i := a.1 i
      have b1 : 0 ≤ sg (ε' i) * x i := b.1 i
      show x i = 0
      cases h : ε i <;> cases h' : ε' i <;> simp [h, h', sg] at hi a1 b1 <;> linarith)
    (fun ε => ((S_mp ε).measurable T_closed.measurableSet).nullMeasurableSet)
  have h3 : ∀ ε, volume (S ε) = volume T := fun ε =>
    (S_mp ε).measure_preimage T_closed.measurableSet.nullMeasurableSet
  rw [h1, volume_sum_rpow_le (Fin 3) (le_refl (1:ℝ)) 1] at h2
  simp only [h3, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_bool, Finset.prod_const, Fintype.card_fin] at h2
  have g1 : Real.Gamma (1 / 1 + 1) = 1 := by
    norm_num [Real.Gamma_two]
  have g2 : Real.Gamma ((3 : ℕ) / 1 + 1) = 6 := by
    have := Real.Gamma_nat_eq_factorial 3
    rw [div_one, this]; norm_num [Nat.factorial]
  rw [g1, g2] at h2
  have h4 : volume T ≠ ⊤ := by
    intro h
    rw [h] at h2
    simp at h2
  rw [← ENNReal.ofReal_toReal h4] at h2 ⊢
  congr 1
  have h5 := congrArg ENNReal.toReal h2
  rw [nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at h5
  norm_num at h5
  linarith

/-! ### Convex hulls of stars -/

private lemma hull_eq {n : ℕ} (O : Fin 3 → ℝ) (v : Fin n → Fin 3 → ℝ) :
    convexHull ℝ (insert O (Set.range v)) =
      {p | ∃ l : Fin n → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i ≤ 1 ∧ p = O + ∑ i, l i • (v i - O)} := by
  apply le_antisymm
  · refine convexHull_min ?_ ?_
    · rintro p (rfl | ⟨i, rfl⟩)
      · exact ⟨0, by simp, by simp, by simp⟩
      · refine ⟨Pi.single i 1, fun j => ?_, by simp, ?_⟩
        · by_cases h : j = i
          · subst h; simp
          · simp [h]
        · simp [Pi.single_apply, ite_smul]
    · rintro p ⟨l, h1, h2, rfl⟩ q ⟨m, h3, h4, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * l i + b * m i, fun i => ?_, ?_, ?_⟩
      · have := h1 i; have := h3 i; positivity
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        nlinarith
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]
        have : a • O + b • O = O := by rw [← add_smul, hab, one_smul]
        linear_combination (exp := 1) this
  · rintro p ⟨l, h1, h2, rfl⟩
    have := (convex_convexHull ℝ (insert O (Set.range v))).sum_mem (t := Finset.univ)
      (w := (Fin.cons (1 - ∑ i, l i) l : Fin (n+1) → ℝ))
      (z := (Fin.cons O v : Fin (n+1) → Fin 3 → ℝ))
      (fun i _ => by
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using h2
        · simpa using h1 i)
      (by rw [Fin.sum_univ_succ]; simp)
      (fun i _ => subset_convexHull ℝ _ (by
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · right; exact ⟨i, by simp⟩))
    rw [Fin.sum_univ_succ] at this
    simp only [Fin.cons_zero, Fin.cons_succ] at this
    convert this using 1
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
    abel

private lemma tet_vol (O : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) :
    volume.real (convexHull ℝ (insert O (Set.range v))) =
      |Matrix.det (Matrix.of fun i => v i - O)| / 6 := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => v i - O with hM
  have e : convexHull ℝ (insert O (Set.range v)) = O +ᵥ (Matrix.toLin' M.transpose '' T) := by
    rw [hull_eq]
    have hL : ∀ l : Fin 3 → ℝ, Matrix.toLin' M.transpose l = ∑ i, l i • (v i - O) := by
      intro l
      rw [Matrix.toLin'_apply, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]
      rfl
    ext p
    constructor
    · rintro ⟨l, h1, h2, rfl⟩
      exact ⟨_, ⟨l, ⟨h1, h2⟩, rfl⟩, by simp only [hL, vadd_eq_add]⟩
    · rintro ⟨_, ⟨l, ⟨h1, h2⟩, rfl⟩, rfl⟩
      exact ⟨l, h1, h2, by simp only [hL, vadd_eq_add]⟩
  rw [e, measureReal_def, measure_vadd, Measure.addHaar_image_linearMap, T_vol,
    LinearMap.det_toLin', Matrix.det_transpose, ← ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma cover (O : Fin 3 → ℝ) (v : Fin 4 → Fin 3 → ℝ) :
    convexHull ℝ (insert O (Set.range v)) ⊆
      ⋃ i : Fin 4, convexHull ℝ (insert O (Set.range (v ∘ i.succAbove))) := by
  intro p hp
  rw [hull_eq] at hp
  obtain ⟨l, h1, h2, rfl⟩ := hp
  have hdep : ¬ LinearIndependent ℝ (fun i => v i - O) := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, hg0, hgs⟩ : ∃ g : Fin 4 → ℝ, ∑ i, g i • (v i - O) = 0 ∧ (∃ i, g i ≠ 0) ∧
      0 ≤ ∑ i, g i := by
    obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
    rcases le_total 0 (∑ i, g i) with h | h
    · exact ⟨g, hg, ⟨i, hi⟩, h⟩
    · refine ⟨fun i => -g i, ?_, ⟨i, by simpa using hi⟩, ?_⟩
      · simp only [neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
      · simpa using h
  have hpos : ∃ i, 0 < g i := by
    by_contra! hc
    obtain ⟨i, hi⟩ := hg0
    have h3 : ∑ i, g i < ∑ _i : Fin 4, (0:ℝ) :=
      Finset.sum_lt_sum (fun i _ => hc i) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hc i) hi⟩
    simp at h3
    linarith
  obtain ⟨i0, hi0⟩ := hpos
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => 0 < g i)
    (fun i => l i / g i) ⟨i0, by simp [hi0]⟩
  have hgi : 0 < g i := by simpa using hi
  set t := l i / g i with ht
  have ht0 : 0 ≤ t := div_nonneg (h1 i) hgi.le
  have hti : t * g i = l i := div_mul_cancel₀ _ hgi.ne'
  have hnn : ∀ j, 0 ≤ l j - t * g j := by
    intro j
    rcases le_or_gt (g j) 0 with h | h
    · have := mul_nonneg ht0 (neg_nonneg.2 h)
      have := h1 j
      linarith
    · have := (le_div_iff₀ h).1 (hmin j (by simp [h]))
      linarith
  have hsum : ∑ j, (l j - t * g j) ≤ 1 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have := mul_nonneg ht0 hgs
    linarith
  have hcomb : ∑ j, (l j - t * g j) • (v j - O) = ∑ j, l j • (v j - O) := by
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hg]
    simp
  rw [Set.mem_iUnion]
  refine ⟨i, ?_⟩
  rw [hull_eq, ← hcomb]
  rw [Fin.sum_univ_succAbove _ i, hti, sub_self, zero_add] at hsum
  refine ⟨fun j => l (i.succAbove j) - t * g (i.succAbove j), fun j => hnn _, hsum, ?_⟩
  rw [Fin.sum_univ_succAbove _ i, hti, sub_self, zero_smul, zero_add]
  rfl

/-! ### Hadamard's inequality and the scalar inequality -/

private lemma hadamard (N : Matrix (Fin 4) (Fin 4) ℝ) :
    |N.det| ≤ ∏ i, √(∑ j, N i j ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) := ⟨finrank_euclideanSpace_fin⟩
  let o := b.toBasis.orientation
  have h := o.abs_volumeForm_apply_le (fun i => WithLp.toLp 2 (N i))
  rw [o.volumeForm_robust' b] at h
  have e : b.toBasis.det (fun i => WithLp.toLp 2 (N i)) = N.det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
  rw [e] at h
  refine h.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
  rw [EuclideanSpace.norm_eq]
  simp

private lemma two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℝ) (hm : x + y = 2 * m) :
    (2 / 3 ≤ m ^ 2 → (1 + 3 * x ^ 2) * (1 + 3 * y ^ 2) ≤ (1 + 3 * m ^ 2) ^ 2) ∧
    (m ^ 2 ≤ 2 / 3 → (1 + 3 * x ^ 2) * (1 + 3 * y ^ 2) ≤ 1 + 12 * m ^ 2) := by
  have e : (1 + 3 * x ^ 2) * (1 + 3 * y ^ 2) = 1 + 12 * m ^ 2 + x * y * (9 * (x * y) - 6) := by
    have : x ^ 2 + y ^ 2 = 4 * m ^ 2 - 2 * (x * y) := by
      have : (x + y) ^ 2 = (2 * m) ^ 2 := by rw [hm]
      linarith
    linear_combination 3 * this
  have q0 : 0 ≤ x * y := mul_nonneg hx hy
  have q1 : x * y ≤ m ^ 2 := by nlinarith [sq_nonneg (x - y)]
  rw [e]
  generalize x * y = q at *
  constructor
  · intro h; nlinarith [mul_nonneg (sub_nonneg.2 q1) q0, mul_nonneg (sub_nonneg.2 q1) (sub_nonneg.2 h)]
  · intro h; nlinarith [mul_nonneg q0 (sub_nonneg.2 (q1.trans h))]

private lemma poly (n : ℝ) (h0 : 0 ≤ n) (h1 : n ^ 2 ≤ 2 / 3) :
    (1 + 3 * (2 - n) ^ 2) ^ 2 * (1 + 12 * n ^ 2) ≤ 256 := by
  have h2 : n ≤ 0.82 := by nlinarith
  nlinarith [sq_nonneg (n - 2/3), sq_nonneg (n * (n - 2/3)), sq_nonneg (n ^ 2 * (n - 2/3)), mul_nonneg h0 (sub_nonneg.2 h2), mul_nonneg h0 (sq_nonneg (n - 2/3)), mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (n * (n - 2/3)))]

private lemma scalar_aux (x y z w m n : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hm : x + y = 2 * m) (hn : z + w = 2 * n) (hmn : m + n = 2) (hle : n ≤ m) :
    (1 + 3 * x ^ 2) * (1 + 3 * y ^ 2) * ((1 + 3 * z ^ 2) * (1 + 3 * w ^ 2)) ≤ 256 := by
  have hn0 : 0 ≤ n := by linarith
  have hm1 : 1 ≤ m := by linarith
  have a := (two hx hy m hm).1 (by nlinarith)
  rcases le_total (2/3) (n ^ 2) with h | h
  · have b := (two hz hw n hn).1 h
    refine (mul_le_mul a b (by positivity) (by positivity)).trans ?_
    have c : (1 + 3 * m ^ 2) * (1 + 3 * n ^ 2) ≤ 16 := by
      have hq : m * n ≤ 1 := by nlinarith [sq_nonneg (m - n)]
      have hq0 : 0 ≤ m * n := by positivity
      have e : (1 + 3 * m ^ 2) * (1 + 3 * n ^ 2) = 13 - 6 * (m * n) + 9 * (m * n) ^ 2 := by
        have : m ^ 2 + n ^ 2 = 4 - 2 * (m * n) := by
          have : (m + n) ^ 2 = 2 ^ 2 := by rw [hmn]
          linarith
        linear_combination 3 * this
      rw [e]; nlinarith
    rw [← mul_pow]
    have := pow_le_pow_left₀ (by positivity) c 2
    linarith
  · have b := (two hz hw n hn).2 h
    refine (mul_le_mul a b (by positivity) (by positivity)).trans ?_
    have : m = 2 - n := by linarith
    rw [this]
    exact poly n hn0 h

private lemma scalar (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    ∏ i, (1 / 48 + x i ^ 2) ≤ (1 / 12) ^ 4 := by
  rw [Fin.prod_univ_four]
  rw [Fin.sum_univ_four] at hs
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  have key : (1 + 3 * (4 * x 0) ^ 2) * (1 + 3 * (4 * x 1) ^ 2) *
      ((1 + 3 * (4 * x 2) ^ 2) * (1 + 3 * (4 * x 3) ^ 2)) ≤ 256 := by
    rcases le_total (x 0 + x 1) (x 2 + x 3) with h | h
    · have := scalar_aux (4 * x 2) (4 * x 3) (4 * x 0) (4 * x 1) (2 * (x 2 + x 3)) (2 * (x 0 + x 1))
        (by linarith) (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by linarith)
        (by linarith)
      linarith
    · exact scalar_aux (4 * x 0) (4 * x 1) (4 * x 2) (4 * x 3) (2 * (x 0 + x 1)) (2 * (x 2 + x 3))
        (by linarith) (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by linarith)
        (by linarith)
  have e : (1 / 48 + x 0 ^ 2) * (1 / 48 + x 1 ^ 2) * (1 / 48 + x 2 ^ 2) * (1 / 48 + x 3 ^ 2) =
      (1 / 48) ^ 4 * ((1 + 3 * (4 * x 0) ^ 2) * (1 + 3 * (4 * x 1) ^ 2) *
      ((1 + 3 * (4 * x 2) ^ 2) * (1 + 3 * (4 * x 3) ^ 2))) := by ring
  rw [e]
  nlinarith

private lemma sumdet (w : Fin 4 → Fin 3 → ℝ) (hw : ∑ i, len (w i) = 1) :
    ∑ i : Fin 4, |Matrix.det (Matrix.of fun j => w (i.succAbove j))| ≤ √3 / 36 := by
  set D : Fin 4 → ℝ := fun i => Matrix.det (Matrix.of fun j => w (i.succAbove j)) with hD
  set s : ℝ := √3 / 12 with hs
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : s ^ 2 = 1 / 48 := by rw [hs, div_pow, h3]; norm_num
  let N : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i => Fin.cons (s * (-1) ^ (i : ℕ) * (SignType.sign (D i) : ℝ)) (w i)
  have hdet : N.det = s * ∑ i, |D i| := by
    rw [Matrix.det_succ_column_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : N i 0 = s * (-1) ^ (i : ℕ) * (SignType.sign (D i) : ℝ) := rfl
    have e2 : N.submatrix i.succAbove Fin.succ = Matrix.of fun j => w (i.succAbove j) := rfl
    have e3 : ((-1 : ℝ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by
      rw [← mul_pow]; norm_num
    rw [e1, e2, ← sign_mul_self (D i)]
    show _ = s * ((SignType.sign (D i) : ℝ) * D i)
    linear_combination (s * (SignType.sign (D i) : ℝ) * D i) * e3
  have hrow : ∀ i, ∑ j, N i j ^ 2 ≤ 1 / 48 + len (w i) ^ 2 := by
    intro i
    have e1 : N i 0 = s * (-1) ^ (i : ℕ) * (SignType.sign (D i) : ℝ) := rfl
    rw [Fin.sum_univ_succ, e1, mul_pow, mul_pow, hs2, ← pow_mul, mul_comm (i : ℕ) 2, pow_mul]
    have e2 : ∑ j : Fin 3, N i j.succ ^ 2 = len (w i) ^ 2 := by
      rw [len, Real.sq_sqrt (by positivity), Fin.sum_univ_three]; rfl
    rw [e2]
    have : (SignType.sign (D i) : ℝ) ^ 2 ≤ 1 := by
      rcases lt_trichotomy (D i) 0 with h | h | h <;> simp [h]
    rw [neg_one_sq, one_pow, mul_one]
    linarith
  have hH := hadamard N
  rw [hdet, ← Real.sqrt_prod _ (fun i _ => by positivity)] at hH
  have hP : √(∏ i, ∑ j, N i j ^ 2) ≤ 1 / 144 := by
    rw [Real.sqrt_le_left (by norm_num)]
    refine (Finset.prod_le_prod (fun i _ => by positivity) fun i _ => hrow i).trans ?_
    refine (scalar (fun i => len (w i)) (fun i => Real.sqrt_nonneg _) hw).trans ?_
    norm_num
  have h4 := (le_abs_self _).trans (hH.trans hP)
  have h5 : √3 * (s * ∑ i, |D i|) ≤ √3 * (1 / 144) := mul_le_mul_of_nonneg_left h4 h3p.le
  have h6 : √3 * (s * ∑ i, |D i|) = (∑ i, |D i|) / 4 := by
    rw [hs]; linear_combination (∑ i, |D i|) / 12 * h3
  rw [h6] at h5
  show ∑ i, |D i| ≤ _
  linarith

private lemma upper (O : Fin 3 → ℝ) (v : Fin 4 → Fin 3 → ℝ) (h : ∑ i, len (v i - O) = 1) :
    volume.real (convexHull ℝ (insert O (Set.range v))) ≤ √3 / 216 := by
  have hfin : ∀ i : Fin 4,
      volume (convexHull ℝ (insert O (Set.range (v ∘ i.succAbove)))) ≠ ⊤ := fun i =>
    (Set.Finite.isCompact_convexHull ℝ ((Set.finite_range _).insert O)).measure_lt_top.ne
  calc _ ≤ volume.real (⋃ i : Fin 4, convexHull ℝ (insert O (Set.range (v ∘ i.succAbove)))) :=
        measureReal_mono (cover O v) (by
          refine ne_top_of_le_ne_top ?_ (measure_iUnion_le _)
          rw [tsum_fintype]
          exact ENNReal.sum_ne_top.2 fun i _ => hfin i)
    _ ≤ ∑ i : Fin 4, volume.real (convexHull ℝ (insert O (Set.range (v ∘ i.succAbove)))) :=
        measureReal_iUnion_fintype_le _
    _ = (∑ i : Fin 4, |Matrix.det (Matrix.of fun j => v (i.succAbove j) - O)|) / 6 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => tet_vol O _
    _ ≤ _ := by
        have := sumdet (fun i => v i - O) h
        linarith

private noncomputable def ex : Fin 4 → Fin 3 → ℝ :=
  fun i j => √3 / 12 * (![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] i j)

private lemma ex_len : ∑ i, len (ex i - 0) = 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : ∀ i, len (ex i - 0) = 1 / 4 := by
    intro i
    rw [len, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
    fin_cases i <;> simp [ex] <;> linarith
  simp only [this]
  norm_num

private lemma ex_vol : √3 / 216 ≤ volume.real (convexHull ℝ (insert 0 (Set.range ex))) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have e := tet_vol (ex 0) (fun i => ex i.succ)
  have hd : Matrix.det (Matrix.of fun i : Fin 3 => ex i.succ - ex 0) = -(√3 / 36) := by
    rw [Matrix.det_fin_three]
    simp [ex]
    ring_nf
    have : √3 ^ 3 = 3 * √3 := by rw [pow_succ, h3]
    rw [this]; ring
  rw [hd, abs_neg, abs_of_pos (by positivity)] at e
  have e' : √3 / 216 = √3 / 36 / 6 := by ring
  rw [e', ← e]
  refine measureReal_mono (convexHull_mono ?_)
    (Set.Finite.isCompact_convexHull ℝ ((Set.finite_range _).insert 0)).measure_lt_top.ne
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨i.succ, rfl⟩

end P223775

theorem OMA.solution : type_of% @OMA.S_mo_223775_c2.main := by
  open P223775 in
  constructor
  · exact ⟨0, ex, ex_len, le_antisymm ex_vol (upper 0 ex ex_len)⟩
  · rintro V ⟨O, v, h, rfl⟩
    exact upper O v h
