import OMAStatements.S_mo_189050
import Mathlib
-- Credit: @pankajarm

open Filter Topology

namespace OMA.X244w2_189

open OMA.S_mo_189050

theorem prod_deriv (g : ℂ → ℂ × ℂ) (w : ℂ × ℂ) (hg0 : g 0 = 0) (hg : HasDerivAt g w 0)
    (hev : ∀ᶠ s in 𝓝 (0 : ℂ), (g s).1 * (g s).2 = 0) : w.1 * w.2 = 0 := by
  by_contra h
  rcases mul_ne_zero_iff.1 h with ⟨hw1, hw2⟩
  have d1 : HasDerivAt (fun s => (g s).1) w.1 0 :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hg
  have d2 : HasDerivAt (fun s => (g s).2) w.2 0 :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hg
  have e1 := d1.eventually_ne (c := 0) hw1
  have e2 := d2.eventually_ne (c := 0) hw2
  have e3 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (g s).1 * (g s).2 = 0 := nhdsWithin_le_nhds hev
  obtain ⟨z, hz1, hz2, hz3⟩ := (e1.and (e2.and e3)).exists
  exact mul_ne_zero hz1 hz2 hz3

theorem line (f : Plane → Plane) (L : Plane →L[ℂ] Plane) (hf0 : f 0 = 0)
    (hL : HasFDerivAt f L 0)
    (hev : ∀ᶠ p in 𝓝 (0 : Plane), boundary p → (f p).1 * (f p).2 = 0)
    (v : Plane) (hv : ∀ s : ℂ, boundary (s • v)) : (L v).1 * (L v).2 = 0 := by
  have hs : HasDerivAt (fun s : ℂ => s • v) ((1 : ℂ) • v) 0 := (hasDerivAt_id (0 : ℂ)).smul_const v
  rw [one_smul] at hs
  have hL' : HasFDerivAt f L ((fun s : ℂ => s • v) 0) := by simpa using hL
  have hg := hL'.comp_hasDerivAt (0 : ℂ) hs
  have hc : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun s : ℂ => s • v) := continuous_id.smul continuous_const
    exact hcont.tendsto' 0 0 (by simp)
  have hev' := hc.eventually hev
  apply prod_deriv (f ∘ fun s : ℂ => s • v) (L v)
  · simp [hf0]
  · exact hg
  · filter_upwards [hev'] with s hs
    exact hs (hv s)

theorem solve :
    ¬ ∃ (f : Plane → Plane) (L : Plane →L[ℂ] Plane),
      f 0 = 0 ∧ HasFDerivAt f L 0 ∧ Function.Surjective L ∧
      ∀ᶠ p in 𝓝 (0 : Plane), boundary p → (f p).1 * (f p).2 = 0 := by
  rintro ⟨f, L, hf0, hL, hsurj, hev⟩
  have hinj : Function.Injective L := by
    have : Function.Surjective (L : Plane →ₗ[ℂ] Plane) := hsurj
    exact LinearMap.injective_iff_surjective.2 this
  have ha := line f L hf0 hL hev (1, 0) (fun s => Or.inr (Or.inl (by simp)))
  have hb := line f L hf0 hL hev (0, 1) (fun s => Or.inl (by simp))
  have hab := line f L hf0 hL hev (1, 1) (fun s => Or.inr (Or.inr (by simp)))
  have hsplit : ∀ c d : ℂ, L (c, d) = c • L (1, 0) + d • L (0, 1) := by
    intro c d
    rw [← L.map_smul, ← L.map_smul, ← L.map_add]
    congr 1
    ext <;> simp
  have h11 : L (1, 1) = L (1, 0) + L (0, 1) := by
    simpa using hsplit 1 1
  rw [h11] at hab
  set a := L (1, 0) with ha_def
  set b := L (0, 1) with hb_def
  simp only [Prod.fst_add, Prod.snd_add] at hab
  have hcross : a.1 * b.2 + b.1 * a.2 = 0 := by linear_combination hab - ha - hb
  have hzero : ∀ c d : ℂ, c • a + d • b = 0 → c = 0 ∧ d = 0 := by
    intro c d h
    rw [← hsplit] at h
    have := hinj (h.trans (L.map_zero).symm)
    simp only [Prod.mk_eq_zero] at this
    exact this
  rcases mul_eq_zero.1 ha with h1 | h2
  · -- a = (0, a2)
    have ha2 : a.2 ≠ 0 := by
      intro h2
      have := hzero 1 0 (by ext <;> simp [h1, h2])
      exact one_ne_zero this.1
    have hb1 : b.1 = 0 := by
      rw [h1, zero_mul, zero_add] at hcross
      exact (mul_eq_zero.1 hcross).resolve_right ha2
    have := hzero b.2 (-a.2) (by ext <;> simp [h1, hb1]; ring)
    exact ha2 (neg_eq_zero.1 this.2)
  · -- a = (a1, 0)
    have ha1 : a.1 ≠ 0 := by
      intro h1
      have := hzero 1 0 (by ext <;> simp [h1, h2])
      exact one_ne_zero this.1
    have hb2 : b.2 = 0 := by
      rw [h2, mul_zero, add_zero] at hcross
      exact (mul_eq_zero.1 hcross).resolve_left ha1
    have := hzero b.1 (-a.1) (by ext <;> simp [h2, hb2]; ring)
    exact ha1 (neg_eq_zero.1 this.2)

end OMA.X244w2_189

theorem OMA.solution : type_of% @OMA.S_mo_189050.main := OMA.X244w2_189.solve
