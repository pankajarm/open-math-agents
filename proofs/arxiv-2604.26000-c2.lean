import OMAStatements.S_arxiv_2604_26000_c2
import Mathlib

namespace W19D
open OMA.S_arxiv_2604_26000_c2

variable {V : Type} [AddCommGroup V] [Module ℝ V] {p q m : V}

/-- Coordinates with respect to `p, q` are unique. -/
lemma coord (h : LinearIndependent ℝ ![p, q]) {a b c d : ℝ} (e : a • p + b • q = c • p + d • q) :
    a = c ∧ b = d := by
  have := LinearIndependent.pair_iff.mp h (a - c) (b - d) (by
    rw [sub_smul, sub_smul, ← sub_eq_zero.mpr e]; abel)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Solving `x + ℓ m = y` for `m`. -/
lemma solve {ℓ s t s' t' : ℝ} (hℓ : 0 < ℓ) (e : s • p + t • q + ℓ • m = s' • p + t' • q) :
    m = ((s' - s) / ℓ) • p + ((t' - t) / ℓ) • q := by
  have h1 : ℓ • m = (s' - s) • p + (t' - t) • q := by
    rw [sub_smul, sub_smul, ← sub_eq_zero]
    rw [← sub_eq_zero] at e
    rw [← e]; abel
  calc m = ℓ⁻¹ • (ℓ • m) := by rw [smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul]
    _ = _ := by rw [h1, smul_add, smul_smul, smul_smul]; congr 2 <;> ring

/-- From the ray on `p` into the open cone: the coefficient of `q` must be positive. -/
lemma ray_cone (x : V) (hx : x ∈ OpenRay p) :
    Reaches m x (OpenCone p q) ↔ ∃ α β : ℝ, 0 < β ∧ m = α • p + β • q := by
  obtain ⟨s, hs, rfl⟩ := hx
  constructor
  · rintro ⟨ℓ, hℓ, s', t', hs', ht', e⟩
    refine ⟨_, _, ?_, solve (s := s) (t := 0) (s' := s') (t' := t') hℓ (by rw [zero_smul, add_zero]; exact e)⟩
    rw [sub_zero]; exact div_pos ht' hℓ
  · rintro ⟨α, β, hβ, rfl⟩
    have h1 : 0 < |α| + 1 := by positivity
    refine ⟨s / (|α| + 1), div_pos hs h1, s + s / (|α| + 1) * α, s / (|α| + 1) * β, ?_, by positivity, ?_⟩
    · have : s + s / (|α| + 1) * α = s * (|α| + 1 + α) / (|α| + 1) := by field_simp
      rw [this]
      exact div_pos (mul_pos hs (by linarith [neg_abs_le α])) h1
    · module

/-- From the open cone onto the ray on `q`, with the dependence on the starting point. -/
lemma cone_ray {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Reaches m (s • p + t • q) (OpenRay q) ↔
      ∃ α β : ℝ, 0 < α ∧ 0 < t * α + s * β ∧ m = -(α • p) + β • q := by
  constructor
  · rintro ⟨ℓ, hℓ, t', ht', e⟩
    have := solve (p := p) (q := q) (m := m) (s := s) (t := t) (s' := 0) (t' := t') hℓ (by rw [zero_smul, zero_add]; exact e)
    refine ⟨s / ℓ, (t' - t) / ℓ, div_pos hs hℓ, ?_, ?_⟩
    · have : t * (s / ℓ) + s * ((t' - t) / ℓ) = s * t' / ℓ := by ring
      rw [this]; positivity
    · rw [this, zero_sub, neg_div, neg_smul]
  · rintro ⟨α, β, hα, h, rfl⟩
    refine ⟨s / α, div_pos hs hα, (t * α + s * β) / α, div_pos h hα, ?_⟩
    have e1 : s / α * α = s := by field_simp
    have e2 : (t * α + s * β) / α = t + s / α * β := by field_simp
    rw [e2, smul_add, smul_neg, smul_smul, e1]
    module

/-- Inside the open cone every slope in the plane of `p, q` is realised by a short edge. -/
lemma cone_cone (x : V) (hx : x ∈ OpenCone p q) :
    Reaches m x (OpenCone p q) ↔ ∃ α β : ℝ, m = α • p + β • q := by
  obtain ⟨s, t, hs, ht, rfl⟩ := hx
  constructor
  · rintro ⟨ℓ, hℓ, s', t', -, -, e⟩
    exact ⟨_, _, solve hℓ e⟩
  · rintro ⟨α, β, rfl⟩
    have hD : 0 < s * |β| + t * |α| + s + t := by positivity
    set D := s * |β| + t * |α| + s + t
    have key : ∀ u v γ : ℝ, 0 < u → 0 < v → v * |γ| < D → 0 < u + u * v / D * γ := by
      intro u v γ hu hv h
      have e : u + u * v / D * γ = u * (D + v * γ) / D := by field_simp
      have : -(v * |γ|) ≤ v * γ := by nlinarith [neg_abs_le γ]
      rw [e]
      exact div_pos (mul_pos hu (by linarith)) hD
    refine ⟨s * t / D, by positivity, s + s * t / D * α, t + s * t / D * β,
      key s t α hs ht ?_, ?_, by module⟩
    · have : 0 ≤ s * |β| := by positivity
      show t * |α| < s * |β| + t * |α| + s + t
      linarith
    · rw [mul_comm s t]
      refine key t s β ht hs ?_
      have : 0 ≤ t * |α| := by positivity
      show s * |β| < s * |β| + t * |α| + s + t
      linarith

end W19D

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26000_c2.main := by
  intro V _ _ p q m h
  refine ⟨fun hm => ⟨fun x hx => ?_, fun x hx => ?_⟩, W19D.ray_cone, fun s t => W19D.cone_ray,
    W19D.cone_cone⟩
  · rw [W19D.ray_cone x hx]
    constructor
    · rintro ⟨α, β, hβ, e⟩
      have hα : α ≤ 0 := by
        rcases hm with ⟨s, t, hs, ht, e'⟩ | ⟨s, t, hs, ht, e'⟩
        · have := (W19D.coord h (e.symm.trans (e'.trans (by module : _ = s • p + (-t) • q)))).2
          linarith
        · have := (W19D.coord h (e.symm.trans (e'.trans (by module : _ = (-s) • p + t • q)))).1
          linarith
      refine ⟨⟨-α, β, by linarith, hβ.le, by rw [e]; module⟩, ?_⟩
      rintro ⟨s, -, e'⟩
      have := (W19D.coord h (e.symm.trans (e'.trans (by module : _ = (-s) • p + (0 : ℝ) • q)))).2
      linarith
    · rintro ⟨⟨s, t, hs, ht, e⟩, hn⟩
      refine ⟨-s, t, lt_of_le_of_ne ht fun h0 => hn ⟨s, hs, ?_⟩, by rw [e]; module⟩
      rw [e, ← h0]; module
  · obtain ⟨s₀, t₀, hs₀, ht₀, rfl⟩ := hx
    rw [W19D.cone_ray hs₀ ht₀]
    constructor
    · rintro ⟨α, β, hα, hc, e⟩
      have e : m = (-α) • p + β • q := by rw [e]; module
      have hβ : 0 ≤ β := by
        rcases hm with ⟨s, t, hs, ht, e'⟩ | ⟨s, t, hs, ht, e'⟩
        · have := (W19D.coord h (e.symm.trans (e'.trans (by module : _ = s • p + (-t) • q)))).1
          linarith
        · have := (W19D.coord h (e.symm.trans (e'.trans (by module : _ = (-s) • p + t • q)))).2
          linarith
      refine ⟨⟨α, β, hα.le, hβ, by rw [e]; module⟩, ?_⟩
      rintro ⟨s, -, e'⟩
      have := (W19D.coord h (e.symm.trans (e'.trans (by module : _ = (0 : ℝ) • p + s • q)))).1
      linarith
    · rintro ⟨⟨s, t, hs, ht, e⟩, hn⟩
      have hs' : 0 < s := lt_of_le_of_ne hs fun h0 => hn ⟨t, ht, by rw [e, ← h0]; module⟩
      exact ⟨s, t, hs', by positivity, by rw [e]; module⟩
