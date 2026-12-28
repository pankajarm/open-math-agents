import OMAStatements.S_mo_131984_c2
import Mathlib

open Matrix MeasureTheory OMA.S_mo_131984_c2
open scoped ComplexOrder

namespace W131984

theorem inj_of_rank {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (h : A.rank = K) :
    Function.Injective A.mulVec := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 : Module.finrank ℂ (LinearMap.range A.mulVecLin) = K := h
  rw [h2, Module.finrank_fin_fun] at h1
  have h3 : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 0 := by omega
  have h4 : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h3
  exact LinearMap.ker_eq_bot.mp h4

theorem pd_of_pos {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (hinj : Function.Injective A.mulVec)
    (d : Fin N → ℝ) (hd : ∀ i, 0 < d i) : (wgram A d).PosDef := by
  unfold wgram
  exact (Matrix.PosDef.diagonal (fun i => Complex.zero_lt_real.mpr (hd i))).conjTranspose_mul_mul_same hinj

theorem wgram_const {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (c : ℝ) :
    wgram A (fun _ => c) = (c : ℂ) • (Aᴴ * A) := by
  unfold wgram
  rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

theorem tr_const {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (hMu : IsUnit (Aᴴ * A).det) (c : ℝ)
    (hc : c ≠ 0) : tr A (fun _ => c) = (K : ℂ) / c := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hinv : ((c : ℂ) • (Aᴴ * A))⁻¹ = (c : ℂ)⁻¹ • (Aᴴ * A)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hMu, smul_smul,
      mul_inv_cancel₀ hc', one_smul]
  unfold tr
  rw [wgram_const, hinv, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hMu, Matrix.trace_smul,
    Matrix.trace_one]
  simp [div_eq_inv_mul]

theorem int_two {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x1 x2 : Fin N → ℝ) (f : (Fin N → ℝ) → E) :
    Integrable f (ENNReal.ofReal p • Measure.dirac x1 + ENNReal.ofReal (1 - p) • Measure.dirac x2) ∧
    ∫ d, f d ∂(ENNReal.ofReal p • Measure.dirac x1 + ENNReal.ofReal (1 - p) • Measure.dirac x2)
      = p • f x1 + (1 - p) • f x2 := by
  have i1 : Integrable f (ENNReal.ofReal p • Measure.dirac x1) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have i2 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac x2) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨i1.add_measure i2, ?_⟩
  rw [integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (by linarith)]

theorem two_point {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (hMu : IsUnit (Aᴴ * A).det) (b : ℝ)
    (good : (Fin N → ℝ) → Prop) (p c1 c2 : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h1 : c1 ≠ 0)
    (h2 : c2 ≠ 0) (hmean : p * c1 + (1 - p) * c2 = b) (g1 : good (fun _ => c1))
    (g2 : good (fun _ => c2)) :
    (K : ℝ) * (p / c1 + (1 - p) / c2) ∈ values A b good := by
  refine ⟨ENNReal.ofReal p • Measure.dirac (fun _ => c1)
    + ENNReal.ofReal (1 - p) • Measure.dirac (fun _ => c2), ⟨?_⟩, ?_, ?_, ?_⟩
  · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hp0 (by linarith)]
    simp
  · intro i
    obtain ⟨hi, he⟩ := int_two p hp0 hp1 (fun _ => c1) (fun _ => c2) (fun d : Fin N → ℝ => d i)
    refine ⟨hi, ?_⟩
    rw [he]
    simpa [smul_eq_mul] using hmean
  · rw [ae_add_measure_iff]
    constructor
    · apply Measure.ae_smul_measure
      rw [ae_dirac_eq]
      exact Filter.eventually_pure.mpr g1
    · apply Measure.ae_smul_measure
      rw [ae_dirac_eq]
      exact Filter.eventually_pure.mpr g2
  · obtain ⟨hi, he⟩ := int_two p hp0 hp1 (fun _ => c1) (fun _ => c2) (tr A)
    refine ⟨hi, ?_⟩
    rw [he, tr_const A hMu c1 h1, tr_const A hMu c2 h2]
    simp only [Complex.real_smul]
    push_cast
    ring

theorem key {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (X Xi Mi : Matrix (Fin K) (Fin K) ℂ) (c : ℝ)
    (hX : X.PosSemidef) (h1 : Xi * X = 1) (h1' : X * Xi = 1) (h2 : Mi * (Aᴴ * A) = 1)
    (hXi : Xiᴴ = Xi) (hMi : Miᴴ = Mi) :
    2 * c * K ≤ (trace (Xi * (Aᴴ * A)) + (c : ℂ) ^ 2 * trace (Mi * X)).re := by
  obtain ⟨V, hV⟩ : ∃ V, V = Xi - (c : ℂ) • Mi := ⟨_, rfl⟩
  have hVh : Vᴴ = V := by
    rw [hV, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hXi, hMi]
    simp
  have htr := (hX.conjTranspose_mul_mul_same (V * Aᴴ)).trace_nonneg
  have a1 : V * X = 1 - (c : ℂ) • (Mi * X) := by rw [hV, Matrix.sub_mul, h1, Matrix.smul_mul]
  have a2 : V * (Aᴴ * A) = Xi * (Aᴴ * A) - (c : ℂ) • 1 := by
    rw [hV, Matrix.sub_mul, Matrix.smul_mul, h2]
  have a3 : (Mi * X) * (Xi * (Aᴴ * A)) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, h1', Matrix.one_mul, h2]
  have e : trace ((V * Aᴴ)ᴴ * X * (V * Aᴴ))
      = (trace (Xi * (Aᴴ * A)) + (c : ℂ) ^ 2 * trace (Mi * X)) - ((2 * c * K : ℝ) : ℂ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hVh]
    have e0 : A * V * X * (V * Aᴴ) = A * (V * X * V * Aᴴ) := by simp only [Matrix.mul_assoc]
    rw [e0, Matrix.trace_mul_comm, Matrix.mul_assoc (V * X * V), Matrix.mul_assoc (V * X), a1, a2,
      Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_one, a3]
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  rw [e] at htr
  have h := (Complex.le_def.mp htr).1
  rw [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at h
  linarith

theorem lower {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (hM : (Aᴴ * A).PosDef) (b : ℝ) (hb : 0 < b)
    (v : ℝ) (hv : v ∈ values A b (fun d => (wgram A d).PosDef)) : (K : ℝ) / b ≤ v := by
  obtain ⟨P, hP, hmean, hgood, hint, hval⟩ := hv
  have hMu : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  obtain ⟨Mi, hMi⟩ : ∃ Mi, Mi = (Aᴴ * A)⁻¹ := ⟨_, rfl⟩
  have m1 : Mi * (Aᴴ * A) = 1 := by rw [hMi]; exact Matrix.nonsing_inv_mul _ hMu
  have m2 : (Aᴴ * A) * Mi = 1 := by rw [hMi]; exact Matrix.mul_nonsing_inv _ hMu
  have mH : Miᴴ = Mi := by rw [hMi]; exact hM.inv.isHermitian
  obtain ⟨H, hH⟩ : ∃ H : Fin N → ℂ, H = fun i => (A * Mi * Aᴴ) i i := ⟨_, rfl⟩
  have hL : ∀ d : Fin N → ℝ, trace (Mi * wgram A d) = ∑ i, (d i : ℂ) * H i := by
    intro d
    unfold wgram
    have e : Mi * (Aᴴ * diagonal (fun i => (d i : ℂ)) * A)
        = (Mi * Aᴴ * diagonal (fun i => (d i : ℂ))) * A := by simp only [Matrix.mul_assoc]
    have e2 : A * (Mi * Aᴴ * diagonal (fun i => (d i : ℂ)))
        = (A * Mi * Aᴴ) * diagonal (fun i => (d i : ℂ)) := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, e2, Matrix.trace_mul_comm, hH]
    simp [Matrix.trace, Matrix.diagonal_mul]
  have hHs : ∑ i, H i = (K : ℂ) := by
    have e : ∑ i, H i = trace (A * Mi * Aᴴ) := by rw [hH]; rfl
    rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, m2, Matrix.trace_one]
    simp
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = b⁻¹ := ⟨_, rfl⟩
  have hLint : Integrable (fun d : Fin N → ℝ => ∑ i, (d i : ℂ) * H i) P :=
    integrable_finset_sum _ (fun i _ => ((hmean i).1.ofReal).mul_const (H i))
  have hGint : Integrable (fun d => tr A d + (c : ℂ) ^ 2 * ∑ i, (d i : ℂ) * H i) P :=
    hint.add (hLint.const_mul _)
  have hGval : ∫ d, (tr A d + (c : ℂ) ^ 2 * ∑ i, (d i : ℂ) * H i) ∂P
      = ((v + c ^ 2 * (b * K) : ℝ) : ℂ) := by
    rw [integral_add hint (hLint.const_mul _), hval, integral_const_mul,
      integral_finset_sum Finset.univ (f := fun i (d : Fin N → ℝ) => (d i : ℂ) * H i)
        (fun i _ => ((hmean i).1.ofReal).mul_const (H i))]
    have : ∀ i, ∫ d, ((d i : ℝ) : ℂ) * H i ∂P = (b : ℂ) * H i := by
      intro i
      rw [integral_mul_const]
      congr 1
      rw [← (hmean i).2]
      exact integral_ofReal
    simp only [this]
    rw [← Finset.mul_sum, hHs]
    push_cast
    ring
  have hreI : Integrable (fun d => (tr A d + (c : ℂ) ^ 2 * ∑ i, (d i : ℂ) * H i).re) P :=
    Complex.reCLM.integrable_comp hGint
  have hreV : ∫ d, (tr A d + (c : ℂ) ^ 2 * ∑ i, (d i : ℂ) * H i).re ∂P
      = (∫ d, (tr A d + (c : ℂ) ^ 2 * ∑ i, (d i : ℂ) * H i) ∂P).re :=
    Complex.reCLM.integral_comp_comm hGint
  have hnn : 0 ≤ ∫ d, ((tr A d + (c : ℂ) ^ 2 * ∑ i, (d i : ℂ) * H i).re - 2 * c * K) ∂P := by
    apply integral_nonneg_of_ae
    filter_upwards [hgood] with d hd
    have hXu : IsUnit (wgram A d).det := (Matrix.isUnit_iff_isUnit_det _).mp hd.isUnit
    have := key A (wgram A d) (wgram A d)⁻¹ Mi c hd.posSemidef (Matrix.nonsing_inv_mul _ hXu)
      (Matrix.mul_nonsing_inv _ hXu) m1 hd.inv.isHermitian mH
    rw [hL d] at this
    have h0 : (0 : (Fin N → ℝ) → ℝ) d = 0 := rfl
    rw [h0]
    unfold tr
    linarith
  rw [integral_sub hreI (integrable_const _), hreV, hGval, Complex.ofReal_re, integral_const] at hnn
  simp at hnn
  have hcb : c ^ 2 * (b * K) = K / b := by rw [hc]; field_simp
  rw [hcb, hc] at hnn
  have : 2 * b⁻¹ * (K : ℝ) = 2 * (K / b) := by field_simp
  linarith

theorem sym (K b v : ℝ) (hK : 0 < K) (hb : 0 < b) (hv : K / b ≤ v ∨ v < 0) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≠ b ∧ (K / b ≤ v → x < b) ∧
      K * ((1 / 2) / (b + x) + (1 - 1 / 2) / (b - x)) = v := by
  have hv0 : v ≠ 0 := by
    rcases hv with h | h
    · have := div_pos hK hb
      linarith
    · exact h.ne
  have hq : 0 ≤ b ^ 2 - b * K / v := by
    rcases hv with h | h
    · have hvp : 0 < v := lt_of_lt_of_le (div_pos hK hb) h
      rw [div_le_iff₀ hb] at h
      have : b * K / v ≤ b ^ 2 := by rw [div_le_iff₀ hvp]; nlinarith
      linarith
    · have : b * K / v < 0 := div_neg_of_pos_of_neg (by positivity) h
      nlinarith [sq_nonneg b]
  obtain ⟨x, hx0, hx2⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ^ 2 = b ^ 2 - b * K / v :=
    ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.sq_sqrt hq⟩
  have hbk : b * K / v ≠ 0 := div_ne_zero (by positivity) hv0
  have hxb : x ≠ b := by
    intro h
    rw [h] at hx2
    apply hbk
    linarith
  refine ⟨x, hx0, hxb, ?_, ?_⟩
  · intro h
    have hvp : 0 < v := lt_of_lt_of_le (div_pos hK hb) h
    have : 0 < b * K / v := by positivity
    by_contra hh
    push_neg at hh
    nlinarith
  · have hne1 : b + x ≠ 0 := by linarith
    have hne2 : b - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxb)
    have hprod : (b + x) * (b - x) = b * K / v := by
      have : (b + x) * (b - x) = b ^ 2 - x ^ 2 := by ring
      rw [this, hx2]
      ring
    have e : (1 / 2 : ℝ) / (b + x) + (1 - 1 / 2) / (b - x) = b / ((b + x) * (b - x)) := by
      field_simp
      ring
    rw [e, hprod]
    field_simp

end W131984

theorem OMA.solution : type_of% @OMA.S_mo_131984_c2.main := by
  intro N K hK hKN A hA b hb
  have hinj := W131984.inj_of_rank A hA
  have hM : (Aᴴ * A).PosDef := Matrix.PosDef.conjTranspose_mul_self A hinj
  have hMu : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hsym : ∀ v : ℝ, ((K : ℝ) / b ≤ v ∨ v < 0) → ∀ good : (Fin N → ℝ) → Prop,
      (∀ c : ℝ, c ≠ 0 → ((K : ℝ) / b ≤ v → 0 < c) → good (fun _ => c)) → v ∈ values A b good := by
    intro v hv good hg
    obtain ⟨x, hx0, hxb, hxlt, hval⟩ := W131984.sym K b v hKr hb hv
    have h1 : b + x ≠ 0 := by linarith
    have h2 : b - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxb)
    have := W131984.two_point A hMu b good (1 / 2) (b + x) (b - x) (by norm_num) (by norm_num) h1 h2
      (by ring) (hg _ h1 (fun _ => by linarith)) (hg _ h2 (fun h => by linarith [hxlt h]))
    rwa [hval] at this
  have hunit : ∀ c : ℝ, c ≠ 0 → IsUnit (wgram A (fun _ => c)) := by
    intro c hc
    rw [Matrix.isUnit_iff_isUnit_det, W131984.wgram_const, Matrix.det_smul]
    exact (IsUnit.pow _ (isUnit_iff_ne_zero.mpr (by exact_mod_cast hc))).mul hMu
  refine ⟨?_, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · intro v hv
      apply W131984.lower A hM b hb v
      obtain ⟨P, hP, hm, hg, hi, hv⟩ := hv
      exact ⟨P, hP, hm, hg.mono (fun d hd => W131984.pd_of_pos A hinj d hd), hi, hv⟩
    · intro v hv
      exact hsym v (Or.inl hv) _ (fun c _ hc i => hc hv)
  · apply Set.Subset.antisymm
    · intro v hv
      exact W131984.lower A hM b hb v hv
    · intro v hv
      exact hsym v (Or.inl hv) _ (fun c _ hc => W131984.pd_of_pos A hinj _ (fun _ => hc hv))
  · apply Set.eq_univ_of_forall
    intro v
    by_cases h1 : (K : ℝ) / b ≤ v
    · exact hsym v (Or.inl h1) _ (fun c hc _ => hunit c hc)
    by_cases h2 : v < 0
    · exact hsym v (Or.inr h2) _ (fun c hc _ => hunit c hc)
    push_neg at h1 h2
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = b * v / K := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have hu1 : u < 1 := by
      rw [hu, div_lt_one hKr]
      rw [lt_div_iff₀ hb] at h1
      linarith
    have hvu : v = K * u / b := by rw [hu]; field_simp
    have hp0 : 0 ≤ (2 + 2 * u) / (3 + u) := by positivity
    have hp1 : (2 + 2 * u) / (3 + u) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hc1 : 2 * b / (1 + u) ≠ 0 := by positivity
    have hc2 : -b ≠ 0 := by linarith
    have := W131984.two_point A hMu b (fun d => IsUnit (wgram A d)) ((2 + 2 * u) / (3 + u))
      (2 * b / (1 + u)) (-b) hp0 hp1 hc1 hc2 (by field_simp; ring) (hunit _ hc1) (hunit _ hc2)
    have e : (K : ℝ) * ((2 + 2 * u) / (3 + u) / (2 * b / (1 + u)) + (1 - (2 + 2 * u) / (3 + u)) / -b)
        = v := by
      rw [hvu]
      field_simp
      ring
    rwa [e] at this
