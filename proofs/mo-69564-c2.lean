import OMAStatements.S_mo_69564_c2
import Mathlib

namespace W6

open OMA.S_mo_69564_c2

theorem vertex_norm (n k : ℕ) : ‖vertex n k‖ = 1 := by
  unfold vertex
  rw [Complex.norm_exp]
  have : (2 * Real.pi * Complex.I * k / n).re = 0 := by
    simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
  rw [this, Real.exp_zero]

theorem poly_closed (n : ℕ) : IsCompact (polygon n) := by
  unfold polygon
  exact (Set.finite_range (fun k : Fin n => vertex n k)).isCompact_convexHull ℝ

theorem poly_sub (n : ℕ) : polygon n ⊆ Metric.closedBall 0 1 := by
  unfold polygon
  refine convexHull_min ?_ (convex_closedBall (0 : ℂ) 1)
  rintro _ ⟨k, rfl⟩
  simp [vertex_norm]

theorem vsp (n : ℕ) (hn : 3 ≤ n) :
    vectorSpan ℝ (Set.range (fun k : Fin n => vertex n k)) = ⊤ := by
  set θ : ℝ := 2 * Real.pi / n with hθ
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hθpos : 0 < θ := by positivity
  have hθlt : θ < Real.pi := by
    rw [hθ, div_lt_iff₀ (by positivity)]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hθlt
  have hc : Real.cos θ - 1 ≠ 0 := by
    have := Real.sin_sq_add_cos_sq θ
    intro h
    have : Real.cos θ = 1 := by linarith
    nlinarith
  have hn0' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  have e1 : vertex n 1 = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    unfold vertex
    have : 2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / n = (θ : ℂ) * Complex.I := by
      rw [hθ]; push_cast; field_simp
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e2 : vertex n (n - 1) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    unfold vertex
    have : 2 * Real.pi * Complex.I * ((n - 1 : ℕ) : ℂ) / n =
        ((-θ : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
      rw [Nat.cast_sub (by omega), hθ]; push_cast; field_simp; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have v0 : vertex n 0 = 1 := by simp [vertex]
  have m1 : vertex n 1 ∈ Set.range (fun k : Fin n => vertex n k) := ⟨⟨1, by omega⟩, rfl⟩
  have m0 : vertex n 0 ∈ Set.range (fun k : Fin n => vertex n k) := ⟨⟨0, by omega⟩, rfl⟩
  have m2 : vertex n (n - 1) ∈ Set.range (fun k : Fin n => vertex n k) := ⟨⟨n - 1, by omega⟩, rfl⟩
  have hc' : (Real.cos θ : ℂ) - 1 ≠ 0 := by exact_mod_cast hc
  have hs' : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [eq_top_iff]
  intro z _
  have ha := vsub_mem_vectorSpan ℝ m1 m0
  have hb := vsub_mem_vectorSpan ℝ m2 m0
  rw [vsub_eq_sub] at ha hb
  have h1 : (1 : ℂ) ∈ vectorSpan ℝ (Set.range (fun k : Fin n => vertex n k)) := by
    have := Submodule.smul_mem _ (1 / (2 * (Real.cos θ - 1))) (Submodule.add_mem _ ha hb)
    convert this using 1
    rw [e1, e2, v0, Complex.real_smul]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_ofNat]
    generalize (Real.cos θ : ℂ) = C at hc' ⊢
    field_simp; ring
  have hI : Complex.I ∈ vectorSpan ℝ (Set.range (fun k : Fin n => vertex n k)) := by
    have := Submodule.smul_mem _ (1 / (2 * Real.sin θ)) (Submodule.sub_mem _ ha hb)
    convert this using 1
    rw [e1, e2, Complex.real_smul]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    generalize (Real.sin θ : ℂ) = S at hs' ⊢
    field_simp; ring
  have := Submodule.add_mem _ (Submodule.smul_mem _ z.re h1) (Submodule.smul_mem _ z.im hI)
  convert this using 1
  rw [Complex.real_smul, Complex.real_smul, mul_one]; exact (Complex.re_add_im z).symm

end W6

theorem OMA.solution : type_of% @OMA.S_mo_69564_c2.main := by
  intro n hn
  have hK := W6.poly_closed n
  have hcl : closure (OMA.S_mo_69564_c2.polygon n) = OMA.S_mo_69564_c2.polygon n :=
    hK.isClosed.closure_eq
  have hint : (interior (OMA.S_mo_69564_c2.polygon n)).Nonempty := by
    unfold OMA.S_mo_69564_c2.polygon
    rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ ℂ ℂ
        (show (Set.range (fun k : Fin n => OMA.S_mo_69564_c2.vertex n k)).Nonempty from
          ⟨_, ⟨⟨0, by omega⟩, rfl⟩⟩)]
    exact W6.vsp n hn
  have hconv : Convex ℝ (OMA.S_mo_69564_c2.polygon n) := convex_convexHull ℝ _
  obtain ⟨h, h1, h2, h3⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint hK.isBounded
  rw [hcl] at h2
  refine ⟨⟨h, h2, h1, h3⟩, ?_, ?_⟩
  · intro k
    rw [frontier, hcl]
    refine ⟨subset_convexHull ℝ _ ⟨k, rfl⟩, ?_⟩
    intro hv
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hv
    set v := OMA.S_mo_69564_c2.vertex n k with hvdef
    have hvn : ‖v‖ = 1 := W6.vertex_norm n k
    have hw : ((1 + ε / 2 : ℝ) : ℂ) * v ∈ Metric.ball v ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : ((1 + ε / 2 : ℝ) : ℂ) * v - v = ((ε / 2 : ℝ) : ℂ) * v := by push_cast; ring
      rw [this, norm_mul, hvn, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    have hw2 := W6.poly_sub n (interior_subset (hball hw))
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hvn, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)] at hw2
    linarith
  · intro p hp q hq
    have hp1 : h p ∈ Metric.sphere (0 : ℂ) 1 := h3 ▸ Set.mem_image_of_mem h hp
    have hq1 : h q ∈ Metric.sphere (0 : ℂ) 1 := h3 ▸ Set.mem_image_of_mem h hq
    rw [mem_sphere_zero_iff_norm] at hp1 hq1
    have hp0 : h p ≠ 0 := by intro h0; rw [h0, norm_zero] at hp1; exact zero_ne_one hp1
    set c := h q / h p with hcdef
    have hcn : ‖c‖ = 1 := by rw [hcdef, norm_div, hp1, hq1, div_one]
    have hc0 : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hcn; exact zero_ne_one hcn
    have hR : (Homeomorph.mulLeft₀ c hc0) '' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
      ext z
      simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, Homeomorph.coe_mulLeft₀]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [norm_mul, hcn, one_mul]; exact hw
      · intro hz
        refine ⟨c⁻¹ * z, ?_, ?_⟩
        · rw [norm_mul, norm_inv, hcn, inv_one, one_mul]; exact hz
        · field_simp
    refine ⟨(h.trans (Homeomorph.mulLeft₀ c hc0)).trans h.symm, ?_, ?_⟩
    · change (h.symm ∘ (Homeomorph.mulLeft₀ c hc0) ∘ h) '' _ = _
      rw [Set.image_comp, Set.image_comp, h2, hR, ← h2, Set.image_image]
      simp
    · simp only [Homeomorph.trans_apply, Homeomorph.coe_mulLeft₀]
      rw [hcdef, div_mul_cancel₀ _ hp0, Homeomorph.symm_apply_apply]
