import OMAStatements.S_mo_454340_c2
import Mathlib

namespace W6P454340

open OMA.S_mo_454340_c2
open UpperHalfPlane
open scoped MatrixGroups

lemma pr_eq {Γ : Subgroup SL(2, ℝ)} {z w : ℍ} : pr Γ z = pr Γ w ↔ ∃ γ : Γ, γ • w = z := by
  unfold pr
  rw [Quotient.eq]
  rfl

/-- displacement formula -/
lemma disp (γ : SL(2, ℝ)) (z : ℍ) {c : ℝ} (h : dist z (γ • z) = c) :
    (γ 1 0 * (z.re ^ 2 - z.im ^ 2) + (γ 1 1 - γ 0 0) * z.re - γ 0 1) ^ 2
      + (2 * γ 1 0 * z.re * z.im + (γ 1 1 - γ 0 0) * z.im) ^ 2
      = 4 * Real.sinh (c / 2) ^ 2 * z.im ^ 2 := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe; rwa [Matrix.det_fin_two] at this
  set w := γ • z with hw
  have hD : ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.im h0
    have h2 := congrArg Complex.re h0
    simp at h1 h2
    have hy := z.im_pos.ne'
    have h3 : γ 1 0 = 0 := h1.resolve_right hy
    rw [h3] at h2 hdet
    simp at h2
    rw [h2] at hdet; simp at hdet
  have hmul : (w : ℂ) * ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) = (γ 0 0 : ℂ) * z + (γ 0 1 : ℂ) := by
    rw [hw, coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    exact div_mul_cancel₀ _ hD
  have e1 := congrArg Complex.re hmul
  have e2 := congrArg Complex.im hmul
  simp at e1 e2
  have hs := sinh_half_dist z w
  rw [h] at hs
  have hpos : 0 < z.im * w.im := mul_pos z.im_pos w.im_pos
  have hs2 : 4 * Real.sinh (c / 2) ^ 2 * (z.im * w.im)
      = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    rw [hs, div_pow, mul_pow, Real.sq_sqrt hpos.le, Complex.dist_eq, Complex.sq_norm,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, coe_re, coe_im]
    have := z.im_pos.ne'
    have := w.im_pos.ne'
    field_simp
    try ring
  generalize z.re = x at *
  generalize z.im = y at *
  generalize w.re = p at *
  generalize w.im = q at *
  generalize γ 0 0 = a' at *
  generalize γ 0 1 = b' at *
  generalize γ 1 0 = c' at *
  generalize γ 1 1 = d' at *
  have f1 : c' * (x ^ 2 - y ^ 2) + (d' - a') * x - b'
      = (x - p) * (c' * x + d') - (y - q) * (c' * y) := by linear_combination e1
  have f2 : 2 * c' * x * y + (d' - a') * y
      = (x - p) * (c' * y) + (y - q) * (c' * x + d') := by linear_combination e2
  have f3 : q * ((c' * x + d') ^ 2 + (c' * y) ^ 2) = y := by
    linear_combination (c' * x + d') * e2 - c' * y * e1 + y * hdet
  rw [f1, f2]
  linear_combination (-((c' * x + d') ^ 2 + (c' * y) ^ 2)) * hs2
    + 4 * Real.sinh (c / 2) ^ 2 * y * f3

lemma no_const (γ : SL(2, ℝ)) (c : ℝ) (hc : 0 < c) (U : Set ℍ) (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ z ∈ U, dist z (γ • z) = c) : False := by
  obtain ⟨z0, hz0⟩ := hne
  have hk : 0 < Real.sinh (c / 2) ^ 2 := by
    have := Real.sinh_pos_iff.2 (half_pos hc); positivity
  set k := Real.sinh (c / 2) ^ 2
  -- a small box around z0
  obtain ⟨ε, hε, hεy, hbox⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < z0.im ∧ ∀ x y : ℝ, |x - z0.re| < ε →
      |y - z0.im| < ε → ∀ hy : 0 < y, (⟨⟨x, y⟩, hy⟩ : ℍ) ∈ U := by
    have h1 : IsOpen ((fun z : ℍ => (z : ℂ)) '' U) := isOpenEmbedding_coe.isOpenMap _ hU
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 h1 z0 ⟨z0, hz0, rfl⟩
    refine ⟨min (r / 2) (z0.im / 2), by have := z0.im_pos; positivity, ?_, ?_⟩
    · have := z0.im_pos
      exact (min_le_right _ _).trans_lt (by linarith)
    · intro x y hx hy hy0
      have hx' := hx.trans_le (min_le_left _ _)
      have hy' := hy.trans_le (min_le_left _ _)
      have : (⟨x, y⟩ : ℂ) ∈ Metric.ball (z0 : ℂ) r := by
        rw [Metric.mem_ball, Complex.dist_eq]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        have e1 : ((⟨x, y⟩ : ℂ) - z0).re = x - z0.re := by simp
        have e2 : ((⟨x, y⟩ : ℂ) - z0).im = y - z0.im := by simp
        rw [e1, e2]; linarith
      obtain ⟨w, hw, hwe⟩ := hb this
      have : w = ⟨⟨x, y⟩, hy0⟩ := UpperHalfPlane.ext hwe
      rwa [← this]
  set A := γ 1 0
  set E := γ 1 1 - γ 0 0
  set B := γ 0 1
  have key : ∀ x y : ℝ, |x - z0.re| < ε → |y - z0.im| < ε →
      (A * (x ^ 2 - y ^ 2) + E * x - B) ^ 2 + (2 * A * x * y + E * y) ^ 2 = 4 * k * y ^ 2 := by
    intro x y hx hy
    have hy0 : 0 < y := by have := (abs_lt.1 hy).1; linarith
    have := disp γ _ (h _ (hbox x y hx hy hy0))
    simpa using this
  -- fix x, and compare several heights
  have hq : ∀ x, |x - z0.re| < ε → A = 0 ∧ A * x ^ 2 + E * x - B = 0 := by
    intro x hx
    have h1 := key x z0.im hx (by simpa using hε)
    have h2 := key x (z0.im + ε / 2) hx (by
      rw [show z0.im + ε / 2 - z0.im = ε / 2 by ring, abs_of_pos (by positivity)]; linarith)
    have h3 := key x (z0.im - ε / 2) hx (by
      rw [show z0.im - ε / 2 - z0.im = -(ε / 2) by ring, abs_neg, abs_of_pos (by positivity)]
      linarith)
    generalize z0.im = y0 at *
    obtain ⟨δ, hδ, hδy, hδe⟩ : ∃ δ, 0 < δ ∧ δ < y0 ∧ ε / 2 = δ :=
      ⟨ε / 2, by positivity, by linarith, rfl⟩
    rw [hδe] at h2 h3
    have hy0 : 0 < y0 := hδ.trans hδy
    set β := (2 * A * x + E) ^ 2 - 2 * A * (A * x ^ 2 + E * x - B) - 4 * k
    have g2 : A ^ 2 * (y0 ^ 2 + (y0 + δ) ^ 2) + β = 0 := by
      have : (δ * (2 * y0 + δ)) * (A ^ 2 * (y0 ^ 2 + (y0 + δ) ^ 2) + β) = 0 := by
        simp only [β]; linear_combination h2 - h1
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    have g3 : A ^ 2 * (y0 ^ 2 + (y0 - δ) ^ 2) + β = 0 := by
      have : (δ * (2 * y0 - δ)) * (A ^ 2 * (y0 ^ 2 + (y0 - δ) ^ 2) + β) = 0 := by
        simp only [β]; linear_combination h1 - h3
      exact (mul_eq_zero.1 this).resolve_left (mul_pos hδ (by linarith)).ne'
    have hA2 : A ^ 2 = 0 := by
      have : (4 * y0 * δ) * A ^ 2 = 0 := by linear_combination g2 - g3
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    have hβ : β = 0 := by rw [hA2] at g2; linarith
    refine ⟨by simpa using hA2, ?_⟩
    have : (A * x ^ 2 + E * x - B) ^ 2 = 0 := by
      have e : (A * (x ^ 2 - y0 ^ 2) + E * x - B) ^ 2 + (2 * A * x * y0 + E * y0) ^ 2
          - 4 * k * y0 ^ 2 = A ^ 2 * y0 ^ 4 + β * y0 ^ 2 + (A * x ^ 2 + E * x - B) ^ 2 := by
        simp only [β]; ring
      rw [hA2, hβ] at e; linarith
    simpa using this
  have hA : A = 0 := (hq z0.re (by simpa using hε)).1
  have h1 := (hq z0.re (by simpa using hε)).2
  have h2 := (hq (z0.re + ε / 2) (by
    rw [show z0.re + ε / 2 - z0.re = ε / 2 by ring, abs_of_pos (by positivity)]; linarith)).2
  rw [hA] at h1 h2
  have hE : E = 0 := by
    have : E * (ε / 2) = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  have hB : B = 0 := by rw [hE] at h1; linarith
  have h3 := key z0.re z0.im (by simpa using hε) (by simpa using hε)
  rw [hA, hE, hB] at h3
  have := z0.im_pos
  have : 0 < 4 * k * z0.im ^ 2 := by positivity
  rw [← h3] at this
  simp at this

end W6P454340

open W6P454340
open UpperHalfPlane
open scoped MatrixGroups
open OMA.S_mo_454340_c2

theorem OMA.solution : type_of% @OMA.S_mo_454340_c2.main := by
  intro Γ hΓ hne G _ _ hG htr
  obtain ⟨γ₀, hγ₀, z₀, hz₀⟩ := hne
  set c := dist z₀ (γ₀ • z₀) with hcdef
  have hc : 0 < c := dist_pos.2 (Ne.symm hz₀)
  have hall : ∀ z : ℍ, ∃ γ : Γ, dist z ((γ : SL(2, ℝ)) • z) = c := by
    intro z
    obtain ⟨a, ha⟩ := htr.exists_smul_eq (pr Γ z₀) (pr Γ z)
    obtain ⟨g, hg, hgf⟩ := hG a
    have h1 : pr Γ (g z₀) = pr Γ z := by rw [← hgf]; exact ha
    have h2 : pr Γ (g (γ₀ • z₀)) = pr Γ z := by
      rw [← hgf, ← ha]
      have : pr Γ (γ₀ • z₀) = pr Γ z₀ := pr_eq.2 ⟨⟨γ₀, hγ₀⟩, rfl⟩
      simp only [this]
    obtain ⟨η, hη⟩ := pr_eq.1 h1.symm
    obtain ⟨θ, hθ⟩ := pr_eq.1 (h2.trans h1.symm)
    obtain ⟨θ', hθ'⟩ := pr_eq.1 h2
    refine ⟨η * θ', ?_⟩
    have e1 : ((η * θ' : Γ) : SL(2, ℝ)) • z = η • g (γ₀ • z₀) := by
      rw [← hθ', smul_smul]; rfl
    rw [e1, ← hη]
    have : dist (η • g z₀) (η • g (γ₀ • z₀)) = dist (g z₀) (g (γ₀ • z₀)) :=
      dist_smul (η : SL(2, ℝ)) _ _
    rw [this, hg.dist_eq]
  have hcl : ∀ γ : Γ, IsClosed {z : ℍ | dist z ((γ : SL(2, ℝ)) • z) = c} := fun γ =>
    isClosed_eq (continuous_id.dist (continuous_const_smul _)) continuous_const
  have hun : (⋃ γ : Γ, {z : ℍ | dist z ((γ : SL(2, ℝ)) • z) = c}) = Set.univ := by
    ext z; simpa using hall z
  obtain ⟨γ, hγ⟩ := nonempty_interior_of_iUnion_of_closed hcl hun
  exact no_const γ c hc _ isOpen_interior hγ (fun z hz =>
    (interior_subset (s := {z : ℍ | dist z ((γ : SL(2, ℝ)) • z) = c}) hz :))
