import OMAStatements.S_mo_154463_c2
import Mathlib

namespace W6P154463

open OMA.S_mo_154463_c2
open scoped Topology

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- reflection of `x` in the hyperplane orthogonal to `c` -/
noncomputable def refl (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c x : V) : V := x - (2 * q x c / q c c) • c

lemma refl_q (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, q x y = q y x) {c : V} (hc : q c c ≠ 0)
    (x y : V) : q (refl q c x) (refl q c y) = q x y := by
  simp only [refl, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hs c y]
  field_simp
  ring

lemma near (L : AddSubgroup V) (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hL : IsBogomolovLattice L q) (h : V)
    (hh : h ∈ L) (hpos : 0 < q h h) (σ : V × V) (hσ : IsPeriod q σ) (hp : Perp q σ h) :
    σ ∈ closure {σ | IsProjectivePeriod L q σ ∧ ¬ Perp q σ h} := by
  have hs := hL.symm
  -- an integral class that is not orthogonal to the period
  obtain ⟨e, heL, he⟩ : ∃ e ∈ L, ¬ Perp q σ e := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ y, q σ.1 y = 0 := by
      intro y
      have hy : y ∈ Submodule.span ℝ (L : Set V) := by rw [hL.spans]; trivial
      induction hy using Submodule.span_induction with
      | mem x hx => exact (hcon x hx).1
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, hx, smul_zero]
    have h2 : ∀ y, q σ.2 y = 0 := by
      intro y
      have hy : y ∈ Submodule.span ℝ (L : Set V) := by rw [hL.spans]; trivial
      induction hy using Submodule.span_induction with
      | mem x hx => exact (hcon x hx).2
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, hx, smul_zero]
    have := hσ.2.2
    rw [h1, h2] at this
    simp at this
  let m : ℕ → V := fun n => h + ((n : ℝ) + 1)⁻¹ • e
  let Q : ℕ → ℝ := fun n => q (m n) (m n)
  let c : ℕ → V := fun n => (√(q h h))⁻¹ • h + (√(Q n))⁻¹ • m n
  have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hQe : ∀ n, Q n = q h h + 2 * ((n : ℝ) + 1)⁻¹ * q h e + (((n : ℝ) + 1)⁻¹) ^ 2 * q e e := by
    intro n
    simp only [Q, m, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hs e h]; ring
  have hQ : Filter.Tendsto Q Filter.atTop (𝓝 (q h h)) := by
    have := ((hinv.const_mul 2).mul_const (q h e)).const_add (q h h) |>.add
      ((hinv.pow 2).mul_const (q e e))
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at this
    exact this.congr (fun n => (hQe n).symm)
  have hm : Filter.Tendsto m Filter.atTop (𝓝 h) := by
    have := (hinv.smul_const e).const_add h
    simpa [m] using this
  have hs0 : √(q h h) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : √(q h h) ^ 2 = q h h := Real.sq_sqrt hpos.le
  have hc : Filter.Tendsto c Filter.atTop (𝓝 ((2 * (√(q h h))⁻¹) • h)) := by
    have h1 := ((Real.continuous_sqrt.tendsto _).comp hQ).inv₀ hs0
    have := (h1.smul hm).const_add ((√(q h h))⁻¹ • h)
    have e1 : (2 * (√(q h h))⁻¹) • h = (√(q h h))⁻¹ • h + (√(q h h))⁻¹ • h := by
      rw [← add_smul]; congr 1; ring
    rw [e1]
    exact this
  have hqc : Continuous fun p : V × V => q p.1 p.2 := by
    have h1 : Continuous fun x : V => LinearMap.toContinuousLinearMap (q x) :=
      (LinearMap.toContinuousLinearMap.toLinearMap.comp q).continuous_of_finiteDimensional
    exact (h1.comp continuous_fst).clm_apply continuous_snd
  have hqcc : Filter.Tendsto (fun n => q (c n) (c n)) Filter.atTop (𝓝 4) := by
    have := (hqc.tendsto ((2 * (√(q h h))⁻¹) • h, (2 * (√(q h h))⁻¹) • h)).comp
      (hc.prodMk_nhds hc)
    have e2 : q ((2 * (√(q h h))⁻¹) • h) ((2 * (√(q h h))⁻¹) • h) = 4 := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have e3 : (√(q h h))⁻¹ ^ 2 * q h h = 1 := by
        rw [inv_pow, hsq, inv_mul_cancel₀ hpos.ne']
      linear_combination 4 * e3
    simp only [e2] at this
    exact this
  have hlim : ∀ x : V, q x h = 0 →
      Filter.Tendsto (fun n => refl q (c n) x) Filter.atTop (𝓝 x) := by
    intro x hx
    have h1 := (hqc.tendsto (x, (2 * (√(q h h))⁻¹) • h)).comp
      ((tendsto_const_nhds (x := x)).prodMk_nhds hc)
    have h2 := ((h1.const_mul 2).div hqcc (by norm_num)).smul hc
    have h3 := (tendsto_const_nhds (x := x)).sub h2
    simpa [refl, hx] using h3
  refine mem_closure_of_tendsto (f := fun n => (refl q (c n) σ.1, refl q (c n) σ.2))
    ((hlim _ hp.1).prodMk_nhds (hlim _ hp.2)) ?_
  filter_upwards [hqcc.eventually (lt_mem_nhds (show (0 : ℝ) < 4 by norm_num)),
    hQ.eventually (lt_mem_nhds hpos)] with n hcn hQn
  have hsQ : √(Q n) ≠ 0 := (Real.sqrt_pos.2 hQn).ne'
  have hsQ2 : √(Q n) ^ 2 = Q n := Real.sq_sqrt hQn.le
  have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
  -- q (c, h-hat) and so on
  have hccval : q (c n) (c n) = 2 + 2 * (√(q h h))⁻¹ * (√(Q n))⁻¹ * q h (m n) := by
    have e1 : q (c n) (c n) = ((√(q h h))⁻¹) ^ 2 * q h h + 2 * (√(q h h))⁻¹ * (√(Q n))⁻¹ * q h (m n)
        + ((√(Q n))⁻¹) ^ 2 * Q n := by
      simp only [c, Q, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hs (m n) h]; ring
    rw [e1, inv_pow, inv_pow, hsq, hsQ2, inv_mul_cancel₀ hpos.ne', inv_mul_cancel₀ hQn.ne']
    ring
  have hxm : ∀ x, q x h = 0 → q x (m n) = ((n : ℝ) + 1)⁻¹ * q x e := by
    intro x hx; simp [m, hx]
  have hxc : ∀ x, q x h = 0 → q x (c n) = (√(Q n))⁻¹ * q x (m n) := by
    intro x hx; simp [c, hx]
  have hcm : q (c n) (m n) = √(Q n) * q (c n) (c n) / 2 := by
    rw [hccval]
    simp only [c, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    change _ + (√(Q n))⁻¹ * Q n = _
    have : (√(Q n))⁻¹ * Q n = √(Q n) := by
      nth_rewrite 2 [← hsQ2]; field_simp
    rw [this]; field_simp; ring
  have hch : q (c n) h = √(q h h) * q (c n) (c n) / 2 := by
    rw [hccval]
    simp only [c, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have : (√(q h h))⁻¹ * q h h = √(q h h) := by
      nth_rewrite 2 [← hsq]; field_simp
    rw [this, hs (m n) h]; field_simp
  have key1 : ∀ x, q x h = 0 → q (refl q (c n) x) (m n) = 0 := by
    intro x hx
    simp only [refl, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hxc x hx, hcm]; field_simp; ring
  have key2 : ∀ x, q x h = 0 → q (refl q (c n) x) h
      = -(√(q h h) * (√(Q n))⁻¹ * ((n : ℝ) + 1)⁻¹) * q x e := by
    intro x hx
    simp only [refl, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hx, hxc x hx, hxm x hx, hch]; field_simp; ring
  have hne : -(√(q h h) * (√(Q n))⁻¹ * ((n : ℝ) + 1)⁻¹) ≠ 0 := by
    rw [neg_ne_zero]; positivity
  refine ⟨⟨⟨?_, ?_, ?_⟩, ((n : ℝ) + 1) • m n, ?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [refl_q q hs hcn.ne']; exact hσ.1
  · simp only [refl_q q hs hcn.ne']; exact hσ.2.1
  · simp only [refl_q q hs hcn.ne']; exact hσ.2.2
  · have : ((n : ℝ) + 1) • m n = (n + 1) • h + e := by
      simp only [m, smul_add, smul_smul, mul_inv_cancel₀ hn0, one_smul]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℝ]; push_cast; rfl
    rw [this]
    exact L.add_mem (L.nsmul_mem hh _) heL
  · simp only [map_smul, key1 _ hp.1, smul_zero]
  · simp only [map_smul, key1 _ hp.2, smul_zero]
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    change 0 < _ * (_ * Q n)
    positivity
  · rintro ⟨a, b⟩
    simp only [key2 _ hp.1, key2 _ hp.2] at a b
    exact he ⟨(mul_eq_zero.1 a).resolve_left hne, (mul_eq_zero.1 b).resolve_left hne⟩
end

end W6P154463

open W6P154463
open scoped Topology
open OMA.S_mo_154463_c2

theorem OMA.solution : type_of% @OMA.S_mo_154463_c2.main := by
  intro V _ _ _ L q hL h hh hpos
  exact ⟨fun σ hσ => ⟨hσ.1, h, hh, hσ.2, hpos⟩, fun σ hσ hp => near L q hL h hh hpos σ hσ hp⟩
