import OMAStatements.S_arxiv_2002_04804_c2
import Mathlib

namespace KentZ1c
open OMA.S_arxiv_2002_04804_c2 Set

lemma gamma_pos (v : Fin 3 → ℝ) : 0 < gamma v := Real.sqrt_pos.2 (by positivity)

lemma ends_eq {f f' : ℝ → ℝ} {s t : ℝ} (hst : s < t) (hf : ContinuousOn f (Icc s t))
    (hd : ∀ u ∈ Ioo s t, HasDerivAt f (f' u) u) (h0 : ∀ u ∈ Ioo s t, f' u = 0) : f t = f s := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope f f' hst hf hd
  rw [h0 c hc, eq_comm, div_eq_zero_iff] at h
  rcases h with h | h <;> linarith

lemma partA (b : ℝ → ℝ) (s t : ℝ) (X V : ℝ → Fin 3 → ℝ) (hb : Continuous b) (hst : s < t)
    (h : IsTrajectory b s t X V) (hs : X s 0 = 0) (ht : X t 0 = 0)
    (hneg : ∀ u ∈ Ioo s t, X u 0 < 0) : V t = reflect (V s) := by
  obtain ⟨hX, hV, hd⟩ := h
  have cX : ContinuousOn (fun u => X u 0) (Icc s t) := continuousOn_pi.1 hX 0
  have cV : ∀ i, ContinuousOn (fun u => V u i) (Icc s t) := continuousOn_pi.1 hV
  have dX : ∀ u ∈ Ioo s t, HasDerivAt (fun u => X u 0) ((gamma (V u))⁻¹ * V u 0) u := fun u hu => by
    simpa using hasDerivAt_pi.1 (hd u hu).1 0
  have d0 : ∀ u ∈ Ioo s t, HasDerivAt (fun u => V u 0) ((gamma (V u))⁻¹ * (b (X u 0) * V u 1)) u :=
    fun u hu => by simpa using hasDerivAt_pi.1 (hd u hu).2 0
  have d1 : ∀ u ∈ Ioo s t,
      HasDerivAt (fun u => V u 1) ((gamma (V u))⁻¹ * (-(b (X u 0) * V u 0))) u :=
    fun u hu => by simpa using hasDerivAt_pi.1 (hd u hu).2 1
  have d2 : ∀ u ∈ Ioo s t, HasDerivAt (fun u => V u 2) 0 u :=
    fun u hu => by simpa using hasDerivAt_pi.1 (hd u hu).2 2
  have e2 : V t 2 = V s 2 := ends_eq hst (cV 2) d2 fun _ _ => rfl
  have dP : ∀ y, HasDerivAt (fun y => ∫ z in (0 : ℝ)..y, b z) (b y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
      (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt
  have cP : Continuous (fun y => ∫ z in (0 : ℝ)..y, b z) :=
    continuous_iff_continuousAt.2 fun y => (dP y).continuousAt
  have e1 : V t 1 = V s 1 := by
    have := ends_eq (f := fun u => V u 1 + ∫ z in (0 : ℝ)..(X u 0), b z) hst
      ((cV 1).add (cP.comp_continuousOn cX))
      (f' := fun u => (gamma (V u))⁻¹ * (-(b (X u 0) * V u 0)) +
        b (X u 0) * ((gamma (V u))⁻¹ * V u 0))
      (fun u hu => (d1 u hu).add (HasDerivAt.comp (h₂ := fun y => ∫ z in (0 : ℝ)..y, b z) u
        (dP (X u 0)) (dX u hu))) (fun u _ => by ring)
    simpa [hs, ht] using this
  have e0 : V t 0 ^ 2 = V s 0 ^ 2 := by
    have := ends_eq (f := fun u => V u 0 ^ 2 + V u 1 ^ 2) hst
      (((cV 0).pow 2).add ((cV 1).pow 2))
      (fun u hu => ((d0 u hu).pow 2).add ((d1 u hu).pow 2)) (fun u _ => by push_cast; ring)
    simp only [e1] at this
    linarith
  have gp : ∀ u, 0 < (gamma (V u))⁻¹ := fun u => inv_pos.2 (gamma_pos _)
  have s0 : V s 0 ≤ 0 := by
    by_contra hlt
    have hev := (cV 0 s (left_mem_Icc.2 hst.le)).eventually (lt_mem_nhds (not_le.1 hlt))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set u := min (s + ε / 2) ((s + t) / 2) with hu
    have hu1 : s < u := lt_min (by linarith) (by linarith)
    have hu2 : u ≤ s + ε / 2 := min_le_left _ _
    have hu3 : u ≤ (s + t) / 2 := min_le_right _ _
    obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope (fun u => X u 0)
      (fun u => (gamma (V u))⁻¹ * V u 0) hu1 (cX.mono (Icc_subset_Icc le_rfl (by linarith)))
      (fun w hw => dX w ⟨hw.1, by linarith [hw.2]⟩)
    have hcp : 0 < V c 0 := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hc.1, hc.2],
      hc.1.le, by linarith [hc.2]⟩
    have h1 := mul_pos (gp c) hcp
    rw [h] at h1
    have h2 := (div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < u - s)).1 h1
    have h3 := hneg u ⟨hu1, by linarith⟩
    linarith
  have t0 : 0 ≤ V t 0 := by
    by_contra hlt
    have hev := (cV 0 t (right_mem_Icc.2 hst.le)).eventually (gt_mem_nhds (not_le.1 hlt))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set u := max (t - ε / 2) ((s + t) / 2) with hu
    have hu1 : u < t := max_lt (by linarith) (by linarith)
    have hu2 : t - ε / 2 ≤ u := le_max_left _ _
    have hu3 : (s + t) / 2 ≤ u := le_max_right _ _
    obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope (fun u => X u 0)
      (fun u => (gamma (V u))⁻¹ * V u 0) hu1 (cX.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun w hw => dX w ⟨by linarith [hw.1], hw.2⟩)
    have hcp : V c 0 < 0 := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hc.1, hc.2],
      by linarith [hc.1], hc.2.le⟩
    have h1 := mul_neg_of_pos_of_neg (gp c) hcp
    rw [h] at h1
    have h2 : X t 0 - X u 0 < 0 := by
      by_contra hh
      exact absurd (div_nonneg (not_lt.1 hh) (by linarith : (0 : ℝ) ≤ t - u)) (not_le.2 h1)
    have h3 := hneg u ⟨by linarith, hu1⟩
    linarith
  have e0' : V t 0 = -V s 0 := by
    have : V t 0 ^ 2 = (-V s 0) ^ 2 := by rw [e0]; ring
    exact (pow_left_inj₀ t0 (by linarith) two_ne_zero).1 this
  ext i
  fin_cases i <;> simp [reflect, e0', e1, e2]

lemma partB (K : ℝ) (x v : Fin 3 → ℝ) (hK : 0 < K) (hx : x 0 = 0) (hv : v 0 < 0) :
    ∃ (T : ℝ) (X V : ℝ → Fin 3 → ℝ), 0 < T ∧ T ≤ 2 * Real.pi * gamma v / K ∧
        IsTrajectory (fun _ => K) 0 T X V ∧ X 0 = x ∧ V 0 = v ∧
        (∀ u ∈ Set.Ioo 0 T, X u 0 < 0 ∧ -(2 * gamma v / K) ≤ X u 0) ∧
        X T = x + ![0, -2 * v 0 / K, T * v 2 / gamma v] ∧ V T = reflect v := by
  set G := gamma v with hG
  have hGp : 0 < G := gamma_pos v
  have hG2 : G ^ 2 = 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := Real.sq_sqrt (by positivity)
  set r := Real.sqrt (v 0 ^ 2 + v 1 ^ 2) with hr
  have hrp : 0 < r := Real.sqrt_pos.2 (by nlinarith [sq_nonneg (v 1), mul_pos_of_neg_of_neg hv hv])
  have hr2 : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hv1 : |v 1| ≤ r := Real.abs_le_sqrt (by nlinarith [sq_nonneg (v 0)])
  have hv1' := abs_le.1 hv1
  have hrG : r ≤ G := by
    refine Real.sqrt_le_sqrt ?_; nlinarith [sq_nonneg (v 2)]
  set φ := Real.arccos (v 1 / r) with hφ
  have hcos : Real.cos φ = v 1 / r := Real.cos_arccos
    (by rw [le_div_iff₀ hrp]; linarith) (by rw [div_le_iff₀ hrp]; linarith)
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg _
  have hφπ : φ ≤ Real.pi := Real.arccos_le_pi _
  have hsin : Real.sin φ = -v 0 / r := by
    have h1 : Real.sin φ ^ 2 = (-v 0 / r) ^ 2 := by
      rw [Real.sin_sq, hcos]; field_simp; rw [hr2]; ring
    exact (pow_left_inj₀ (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ)
      (div_nonneg (by linarith) hrp.le) two_ne_zero).1 h1
  have hsp : 0 < Real.sin φ := by rw [hsin]; exact div_pos (by linarith) hrp
  have hφp : 0 < φ := by
    rcases hφ0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hsp; simp at hsp
  let A : ℝ → ℝ := fun u => v 0 * Real.cos (K / G * u) + v 1 * Real.sin (K / G * u)
  let B : ℝ → ℝ := fun u => -v 0 * Real.sin (K / G * u) + v 1 * Real.cos (K / G * u)
  have hAB : ∀ u, A u ^ 2 + B u ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun u => by
    simp only [A, B]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq (K / G * u)
  have dl : ∀ u, HasDerivAt (fun u => K / G * u) (K / G) u := fun u => by
    simpa using (hasDerivAt_id u).const_mul (K / G)
  have dA : ∀ u, HasDerivAt A (K / G * B u) u := fun u =>
    (((dl u).cos.const_mul (v 0)).add ((dl u).sin.const_mul (v 1))).congr_deriv (by
      simp only [B]; ring)
  have dB : ∀ u, HasDerivAt B (-(K / G * A u)) u := fun u =>
    (((dl u).sin.const_mul (-v 0)).add ((dl u).cos.const_mul (v 1))).congr_deriv (by
      simp only [A]; ring)
  let V : ℝ → Fin 3 → ℝ := fun u => ![A u, B u, v 2]
  let X : ℝ → Fin 3 → ℝ := fun u => ![(v 1 - B u) / K, x 1 + (A u - v 0) / K, x 2 + u * v 2 / G]
  have hg : ∀ u, gamma (V u) = G := fun u => by
    rw [hG, gamma, gamma]; congr 1
    have := hAB u
    simp [V]; linarith
  have hdX : ∀ u, HasDerivAt X (G⁻¹ • V u) u := fun u => by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · refine (((dB u).const_sub (v 1)).div_const K).congr_deriv ?_
      simp [V]; field_simp
    · refine ((((dA u).sub_const (v 0)).div_const K).const_add (x 1)).congr_deriv ?_
      simp [V]; field_simp
    · refine ((((hasDerivAt_id u).mul_const (v 2)).div_const G).const_add (x 2)).congr_deriv ?_
      simp [V]; field_simp
  have hdV : ∀ u, HasDerivAt V (G⁻¹ • ![K * V u 1, -(K * V u 0), 0]) u := fun u => by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · refine (dA u).congr_deriv ?_
      simp [V]; field_simp
    · refine (dB u).congr_deriv ?_
      simp [V]; field_simp
    · refine (hasDerivAt_const u (v 2)).congr_deriv ?_
      simp
  have hθ : K / G * (2 * φ * G / K) = 2 * φ := by field_simp
  have hAT : A (2 * φ * G / K) = -v 0 := by
    simp only [A]; rw [hθ, Real.cos_two_mul, Real.sin_two_mul, hcos, hsin]; field_simp
    rw [hr2]; ring
  have hBT : B (2 * φ * G / K) = v 1 := by
    simp only [B]; rw [hθ, Real.cos_two_mul, Real.sin_two_mul, hcos, hsin]; field_simp
    rw [hr2]; ring
  refine ⟨2 * φ * G / K, X, V, by positivity, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · gcongr
  · exact fun u _ => (hdX u).continuousAt.continuousWithinAt
  · exact fun u _ => (hdV u).continuousAt.continuousWithinAt
  · intro u _
    rw [hg]; exact ⟨hdX u, hdV u⟩
  · ext i; fin_cases i <;> simp [X, A, B, hx]
  · ext i; fin_cases i <;> simp [V, A, B]
  · intro u hu
    have hX0 : X u 0 = (v 1 - B u) / K := rfl
    rw [hX0]
    constructor
    · refine div_neg_of_neg_of_pos ?_ hK
      set ψ := K / G * u / 2 with hψ
      have h2 : K / G * u = 2 * ψ := by rw [hψ]; ring
      have hψ0 : 0 < ψ := by have := hu.1; positivity
      have hψφ : ψ < φ := by
        have := mul_lt_mul_of_pos_left hu.2 (div_pos hK hGp)
        rw [hθ] at this; linarith
      have s1 : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith)
      have s2 : 0 < Real.sin (φ - ψ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have key : v 1 - B u = -(2 * r * (Real.sin ψ * Real.sin (φ - ψ))) := by
        simp only [B]
        rw [h2, Real.sin_sub, hcos, hsin, Real.sin_two_mul, Real.cos_two_mul, Real.cos_sq']
        field_simp; ring
      rw [key]
      have := mul_pos hrp (mul_pos s1 s2)
      linarith
    · have hB : B u ≤ r := Real.le_sqrt_of_sq_le (by nlinarith [hAB u, sq_nonneg (A u)])
      rw [← neg_div]
      gcongr
      linarith [hv1'.1]
  · ext i; fin_cases i
    · simp [X, hBT, hx]
    · simp [X, hAT]; ring
    · simp [X]
  · ext i; fin_cases i <;> simp [V, hAT, hBT, reflect]

end KentZ1c

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_04804_c2.main :=
  ⟨KentZ1c.partA, KentZ1c.partB⟩
