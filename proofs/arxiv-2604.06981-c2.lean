import OMAStatements.S_arxiv_2604_06981_c2
import Mathlib

namespace UcpPLap
open OMA.S_arxiv_2604_06981_c2 Set Filter Topology

lemma deriv_pos_part (m : ℝ) (hm : 1 < m) (s : ℝ) :
    HasDerivAt (fun s : ℝ => max s 0 ^ m) (m * max s 0 ^ (m - 1)) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · rw [max_eq_right h.le, Real.zero_rpow (by linarith), mul_zero]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy), Real.zero_rpow (by linarith)]
  · subst h
    rw [max_self, Real.zero_rpow (by linarith), mul_zero]
    have h1 : HasDerivWithinAt (fun s : ℝ => max s 0 ^ m) 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr (fun y hy => ?_) ?_
      · rw [max_eq_right hy, Real.zero_rpow (by linarith)]
      · rw [max_self, Real.zero_rpow (by linarith)]
    have h2 : HasDerivWithinAt (fun s : ℝ => max s 0 ^ m) 0 (Ici 0) 0 := by
      have h3 := (Real.hasDerivAt_rpow_const (x := 0) (p := m) (Or.inr hm.le)).hasDerivWithinAt (s := Ici 0)
      rw [Real.zero_rpow (by linarith), mul_zero] at h3
      refine h3.congr (fun y hy => ?_) ?_
      · rw [max_eq_left hy]
      · rw [max_self]
    have h4 := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h4
  · rw [max_eq_left h.le]
    refine (Real.hasDerivAt_rpow_const (Or.inl h.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

lemma wave (n : ℕ) (p : ℝ) (hn : 1 ≤ n) (hp : 2 < p) :
    ∃ u : Space n → ℝ → ℝ, ParabolicSolution p u ∧ (∀ x t, 0 ≤ u x t) ∧
      (∃ G : Set (Space n), IsOpen G ∧ G.Nonempty ∧ ∀ x ∈ G, ∀ t ∈ Ioo (0 : ℝ) 1, u x t = 0) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∃ x, u x t ≠ 0 := by
  have hp2 : 0 < p - 2 := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = (p - 1) / (p - 2) := ⟨_, rfl⟩
  have hm1 : 1 < m := by rw [hm, lt_div_iff₀ hp2]; linarith
  have hm0 : 0 < m := by linarith
  have hmp : (m - 1) * (p - 1) = m := by rw [hm]; field_simp; ring
  obtain ⟨c, hc⟩ : ∃ c, c = m ^ (p - 1) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  let i₀ : Fin n := ⟨0, hn⟩
  let e : Space n := EuclideanSpace.single i₀ 1
  let ℓ : Space n →L[ℝ] ℝ := EuclideanSpace.proj i₀
  have hℓ : ∀ x : Space n, ℓ x = x i₀ := fun x => rfl
  have hℓe : ∀ x : Space n, inner ℝ e x = x i₀ := by
    intro x; simp [e, EuclideanSpace.inner_single_left]
  have hen : ‖e‖ = 1 := by simp [e]
  let u : Space n → ℝ → ℝ := fun x t => max (c * t - x i₀) 0 ^ m
  -- derivative of `x ↦ φ(ct - x₀)`
  have hsx : ∀ (t : ℝ) (x : Space n), HasFDerivAt (fun y : Space n => c * t - y i₀) (-ℓ) x := by
    intro t x
    exact (ℓ.hasFDerivAt (x := x)).const_sub (c * t)
  have hux : ∀ (t : ℝ) (x : Space n), HasFDerivAt (fun y => u y t)
      ((m * max (c * t - x i₀) 0 ^ (m - 1)) • (-ℓ)) x := by
    intro t x
    exact (deriv_pos_part m hm1 (c * t - x i₀)).comp_hasFDerivAt x (hsx t x)
  have hgrad : ∀ (t : ℝ) (x : Space n), gradient (fun y => u y t) x =
      (-(m * max (c * t - x i₀) 0 ^ (m - 1))) • e := by
    intro t x
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hux t x).congr_fderiv ?_
    symm
    ext v
    change inner ℝ ((-(m * max (c * t - x i₀) 0 ^ (m - 1))) • e) v =
      (m * max (c * t - x i₀) 0 ^ (m - 1)) * (-(v i₀))
    rw [inner_smul_left, hℓe]
    simp
  have hflux : ∀ t : ℝ, flux p (fun y => u y t) = fun x => (-(c * max (c * t - x i₀) 0 ^ m)) • e := by
    intro t
    funext x
    have hs : (0 : ℝ) ≤ max (c * t - x i₀) 0 := le_max_right _ _
    set s := max (c * t - x i₀) 0 with hsdef
    have hy : 0 ≤ m * s ^ (m - 1) := by positivity
    rw [flux, hgrad, ← hsdef, norm_smul, hen, mul_one, norm_neg, Real.norm_of_nonneg hy, smul_smul]
    congr 1
    have h1 : (m * s ^ (m - 1)) ^ (p - 2) * (m * s ^ (m - 1)) = (m * s ^ (m - 1)) ^ (p - 1) := by
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one' hy (by linarith)]
    rw [mul_neg, h1, Real.mul_rpow hm0.le (by positivity), ← Real.rpow_mul hs, hmp, hc]
  have hfl : ∀ (t : ℝ) (x : Space n), HasFDerivAt (flux p (fun y => u y t))
      ((-(c • ((m * max (c * t - x i₀) 0 ^ (m - 1)) • (-ℓ)))).smulRight e) x := by
    intro t x
    rw [hflux]
    exact (((hux t x).const_mul c).neg).smul_const e
  refine ⟨u, ⟨?_, fun x t => ⟨(hux t x).differentiableAt, ?_, (hfl t x).differentiableAt, ?_⟩⟩, ?_, ?_, ?_⟩
  · have : Continuous (fun z : Space n × ℝ => max (c * z.2 - z.1 i₀) 0) := by fun_prop
    exact this.rpow_const (fun _ => Or.inr hm0.le)
  · have h1 : HasDerivAt (fun t => c * t - x i₀) (c * 1) t := ((hasDerivAt_id t).const_mul c).sub_const _
    exact ((deriv_pos_part m hm1 (c * t - x i₀)).comp t h1).differentiableAt
  · have h1 : HasDerivAt (fun t => c * t - x i₀) (c * 1) t := ((hasDerivAt_id t).const_mul c).sub_const _
    have h3 : HasDerivAt (u x) ((m * max (c * t - x i₀) 0 ^ (m - 1)) * (c * 1)) t :=
      HasDerivAt.comp (h₂ := fun s : ℝ => max s 0 ^ m) t (deriv_pos_part m hm1 (c * t - x i₀)) h1
    have h2 := h3.deriv
    rw [h2, divergence, (hfl t x).fderiv]
    rw [Finset.sum_eq_single i₀]
    · simp [e, hℓ]; ring
    · intro j _ hj
      simp [e, hj]
    · simp
  · intro x t; exact Real.rpow_nonneg (le_max_right _ _) _
  · refine ⟨{x | c < x i₀}, isOpen_lt continuous_const (by fun_prop), ⟨(c + 1) • e, ?_⟩, ?_⟩
    · simp [e]
    · intro x hx t ht
      have h1 : c * t - x i₀ ≤ 0 := by
        have : c * t ≤ c := by nlinarith [ht.2]
        have hx' : c < x i₀ := hx
        linarith
      change max (c * t - x i₀) 0 ^ m = 0
      rw [max_eq_right h1, Real.zero_rpow hm0.ne']
  · intro t ht
    refine ⟨0, ?_⟩
    have h1 : 0 < c * t := mul_pos hc0 ht.1
    change max (c * t - (0 : Space n) i₀) 0 ^ m ≠ 0
    have h2 : c * t - (0 : Space n) i₀ = c * t := by simp
    rw [h2, max_eq_left h1.le]
    exact (Real.rpow_pos_of_pos h1 _).ne'

lemma radial (n : ℕ) (p R₁ R₂ : ℝ) (u : Space n → ℝ) (hn : 1 ≤ n) (hp : 1 < p) (hR : 0 ≤ R₁)
    (hrad : ∀ x y : Space n, R₁ < ‖x‖ → ‖x‖ < R₂ → ‖x‖ = ‖y‖ → u x = u y)
    (hu : PHarmonicOn p u {x | R₁ < ‖x‖ ∧ ‖x‖ < R₂})
    (G : Set (Space n)) (hG : IsOpen G) (hne : G.Nonempty) (hGA : G ⊆ {x | R₁ < ‖x‖ ∧ ‖x‖ < R₂})
    (h0 : ∀ x ∈ G, u x = 0) (x : Space n) (hx1 : R₁ < ‖x‖) (hx2 : ‖x‖ < R₂) : u x = 0 := by
  set A : Set (Space n) := {x | R₁ < ‖x‖ ∧ ‖x‖ < R₂} with hA
  have hAo : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  let i₀ : Fin n := ⟨0, hn⟩
  let e : Space n := EuclideanSpace.single i₀ 1
  have hen : ‖e‖ = 1 := by simp [e]
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hen]; norm_num
  have hre : ∀ r ∈ Ioo R₁ R₂, ‖r • e‖ = r := by
    intro r hr
    rw [norm_smul, hen, mul_one, Real.norm_of_nonneg (hR.trans hr.1.le)]
  have hreA : ∀ r ∈ Ioo R₁ R₂, r • e ∈ A := by
    intro r hr; simp only [hA, mem_ofPred_eq, hre r hr]; exact hr
  let f : ℝ → ℝ := fun r => u (r • e)
  have hline : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r • e) e r := by
    intro r; simpa using (hasDerivAt_id r).smul_const e
  have hf : ∀ r ∈ Ioo R₁ R₂, HasDerivAt f (deriv f r) r := by
    intro r hr
    have := (hu _ (hreA r hr)).1.hasFDerivAt.comp_hasDerivAt r (hline r)
    exact this.differentiableAt.hasDerivAt
  have huf : ∀ y ∈ A, u y = f ‖y‖ := by
    intro y hy
    exact hrad y _ hy.1 hy.2 (hre _ hy).symm
  have hpos : ∀ y ∈ A, 0 < ‖y‖ := fun y hy => lt_of_le_of_lt hR hy.1
  -- derivative of a radial scalar function
  have hnorm : ∀ y ∈ A, HasFDerivAt (fun z : Space n => ‖z‖) ((1 / ‖y‖) • innerSL ℝ y) y := by
    intro y hy
    have h1 := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have h2 := h1.sqrt (by have := hpos y hy; positivity)
    have h3 : (fun z : Space n => Real.sqrt (‖z‖ ^ 2)) = fun z => ‖z‖ := by
      funext z; exact Real.sqrt_sq (norm_nonneg z)
    rw [h3, Real.sqrt_sq (norm_nonneg y)] at h2
    refine h2.congr_fderiv ?_
    ext v
    simp
    field_simp
  let h : ℝ → ℝ := fun r => |deriv f r| ^ (p - 2) * (deriv f r / r)
  have hgrad : ∀ y ∈ A, gradient u y = (deriv f ‖y‖ / ‖y‖) • y := by
    intro y hy
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (hf ‖y‖ hy).comp_hasFDerivAt y (hnorm y hy)
    have h2 : HasFDerivAt u (deriv f ‖y‖ • (1 / ‖y‖) • innerSL ℝ y) y := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hAo.mem_nhds hy] with z hz using huf z hz
    refine h2.congr_fderiv ?_
    ext v
    simp [div_eq_mul_inv, mul_assoc]
  have hflux : ∀ y ∈ A, flux p u y = h ‖y‖ • y := by
    intro y hy
    have hy0 := hpos y hy
    rw [flux, hgrad y hy, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ hy0.ne', smul_smul,
      Real.norm_eq_abs]
  have hhdiff : ∀ r ∈ Ioo R₁ R₂, DifferentiableAt ℝ h r := by
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt hR hr.1
    have h1 : DifferentiableAt ℝ (fun s : ℝ => flux p u (s • e)) r :=
      DifferentiableAt.comp (g := flux p u) r (hu _ (hreA r hr)).2.1 (hline r).differentiableAt
    have h2 : DifferentiableAt ℝ (fun s : ℝ => inner ℝ e (flux p u (s • e)) / s) r :=
      ((differentiableAt_const e).inner ℝ h1).div differentiableAt_id hr0.ne'
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    have hs0 : 0 < s := lt_of_le_of_lt hR hs.1
    rw [hflux _ (hreA s hs), hre s hs, inner_smul_right, inner_smul_right, hee]
    field_simp
  have hode : ∀ r ∈ Ioo R₁ R₂, r * deriv h r + n * h r = 0 := by
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt hR hr.1
    have hy := hreA r hr
    have hny := hre r hr
    have h1 : HasFDerivAt (fun y : Space n => h ‖y‖)
        (deriv h ‖r • e‖ • (1 / ‖r • e‖) • innerSL ℝ (r • e)) (r • e) := by
      have := (hhdiff _ hy).hasDerivAt.comp_hasFDerivAt (r • e) (hnorm _ hy)
      exact this
    have h2 := h1.smul (hasFDerivAt_id (r • e))
    have h3 : HasFDerivAt (flux p u) _ (r • e) := h2.congr_of_eventuallyEq (by
      filter_upwards [hAo.mem_nhds hy] with z hz using hflux z hz)
    have h4 := (hu _ hy).2.2
    rw [divergence, h3.fderiv, hny] at h4
    have h5 : ∀ i : Fin n, e i = if i = i₀ then 1 else 0 := by
      intro i; simp [e, Pi.single_apply]
    have h6 : ∀ i : Fin n, inner ℝ e (EuclideanSpace.single i (1 : ℝ)) = if i = i₀ then (1 : ℝ) else 0 := by
      intro i; rw [EuclideanSpace.inner_single_right]; simp [h5]
    simp only [id, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, PiLp.add_apply,
      PiLp.smul_apply, inner_smul_left, h6, h5, smul_eq_mul, EuclideanSpace.single_apply, if_true,
      Finset.sum_add_distrib, mul_one] at h4
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hny] at h4
    simp at h4
    field_simp at h4
    linarith
  -- `r^n h(r)` is constant
  have hconst : ∀ r ∈ Ioo R₁ R₂, ∀ s ∈ Ioo R₁ R₂, r ^ n * h r = s ^ n * h s := by
    intro r hr s hs
    have hd : ∀ r ∈ Ioo R₁ R₂, HasDerivAt (fun r => r ^ n * h r) 0 r := by
      intro r hr
      have hr0 : 0 < r := lt_of_le_of_lt hR hr.1
      refine ((hasDerivAt_pow n r).mul (hhdiff r hr).hasDerivAt).congr_deriv ?_
      have h1 := hode r hr
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h2 : r ^ k * (r * deriv h r + ((k + 1 : ℕ) : ℝ) * h r) = 0 := by rw [h1, mul_zero]
      rw [Nat.add_sub_cancel, pow_succ]
      linear_combination h2
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) (fun r hr => (hd r hr).deriv) hr hs
  obtain ⟨x₀, hx₀⟩ := hne
  have hxA := hGA hx₀
  have hh0 : h ‖x₀‖ = 0 := by
    have h1 : gradient u x₀ = 0 := by
      apply HasGradientAt.gradient
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]
      refine (hasFDerivAt_const (0 : ℝ) x₀).congr_of_eventuallyEq ?_
      filter_upwards [hG.mem_nhds hx₀] with z hz using h0 z hz
    have h2 := hflux x₀ hxA
    rw [flux, h1, smul_zero] at h2
    rcases smul_eq_zero.1 h2.symm with h3 | h3
    · exact h3
    · exact absurd (norm_eq_zero.2 h3) (hpos x₀ hxA).ne'
  have hf0 : ∀ r ∈ Ioo R₁ R₂, deriv f r = 0 := by
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt hR hr.1
    have h1 := hconst r hr ‖x₀‖ hxA
    rw [hh0, mul_zero] at h1
    have h2 : h r = 0 := (mul_eq_zero.1 h1).resolve_left (by positivity)
    by_contra h3
    have h4 : 0 < |deriv f r| ^ (p - 2) := Real.rpow_pos_of_pos (abs_pos.2 h3) _
    exact (mul_ne_zero h4.ne' (div_ne_zero h3 hr0.ne')) h2
  have h7 : f ‖x‖ = f ‖x₀‖ := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (hf r hr).differentiableAt.differentiableWithinAt) hf0 (⟨hx1, hx2⟩ : ‖x‖ ∈ Ioo R₁ R₂) hxA
  rw [huf x ⟨hx1, hx2⟩, h7, ← huf x₀ hxA, h0 x₀ hx₀]

end UcpPLap

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_06981_c2.main :=
  ⟨UcpPLap.wave, UcpPLap.radial⟩
