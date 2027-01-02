import OMAStatements.S_arxiv_2212_14590_c2
import Mathlib

/-!
Eliminating `n` and `φ` gives `(s - u²) u' = ν s + (ν + νi) u²` with `s = 1 + κ`. At `u² = s` this is impossible, and the
function `2 √s arctan (u / √s) - u` grows at least as fast as `ν x`. Without collisions its inverse gives the solution.
-/

namespace PreSheathProof

open Set

noncomputable def g (a v : ℝ) : ℝ := 2 * a * Real.arctan (v / a) - v

lemma g_deriv {a : ℝ} (ha : 0 < a) (v : ℝ) :
    HasDerivAt (g a) ((a ^ 2 - v ^ 2) / (a ^ 2 + v ^ 2)) v := by
  have h := ((((hasDerivAt_id v).div_const a).arctan).const_mul (2 * a)).sub (hasDerivAt_id v)
  refine h.congr_deriv ?_
  have h1 : a ^ 2 + v ^ 2 ≠ 0 := by positivity
  have h2 : 1 + (v / a) ^ 2 ≠ 0 := by positivity
  simp only [id]
  field_simp
  ring

lemma g_mono {a : ℝ} (ha : 0 < a) : StrictMonoOn (g a) (Icc (-a) a) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (g_deriv ha x).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(g_deriv ha x).deriv]
  have : 0 < (a - x) * (a + x) := mul_pos (by linarith [hx.2]) (by linarith [hx.1])
  have h2 : 0 < a ^ 2 - x ^ 2 := by nlinarith
  positivity

lemma g_top {a : ℝ} (ha : 0 < a) : g a a = (Real.pi / 2 - 1) * a := by
  unfold g
  rw [div_self ha.ne', Real.arctan_one]; ring

lemma g_zero (a : ℝ) : g a 0 = 0 := by simp [g]

lemma ode {κ ν L : ℝ} {νi n u φ : ℝ → ℝ} (hL : 0 < L)
    (h : OMA.S_arxiv_2212_14590_c2.IsPreSheath κ ν L νi n u φ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    ∃ u' : ℝ, HasDerivWithinAt u u' (Icc 0 L) x ∧
      ((1 + κ) - u x ^ 2) * u' = ν * (1 + κ) + (ν + νi x) * u x ^ 2 := by
  obtain ⟨hn, p, -, h1, h2, h3⟩ := h x hx
  have hq := h2.div h1 hn.ne'
  have hu : HasDerivWithinAt u ((ν * n x * n x - n x * u x * (n x * p)) / n x ^ 2) (Icc 0 L) x := by
    refine hq.congr_of_mem ?_ hx
    intro y hy
    have := (h y hy).1.ne'
    simp only [Pi.div_apply]
    field_simp
  refine ⟨_, hu, ?_⟩
  have h4 := (h1.mul (hu.pow 2)).add (h1.const_mul κ)
  have h5 := (uniqueDiffOn_Icc hL x hx).eq_deriv _ h3 h4
  have e : (ν * n x * n x - n x * u x * (n x * p)) / n x ^ 2 = ν - u x * p := by
    field_simp
  rw [e] at h5 ⊢
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply] at h5
  have h6 : n x * (-p - νi x * u x - (p * u x ^ 2 + 2 * u x * (ν - u x * p) + κ * p)) = 0 := by
    linear_combination h5
  have h7 := (mul_eq_zero.mp h6).resolve_left hn.ne'
  linear_combination u x * h7

lemma part1 {κ ν : ℝ} (hκ : 0 ≤ κ) (hν : 0 < ν) (L : ℝ) (νi n u φ : ℝ → ℝ) (hL : 0 ≤ L)
    (hi : ∀ x ∈ Icc 0 L, 0 ≤ νi x)
    (h : OMA.S_arxiv_2212_14590_c2.IsPreSheath κ ν L νi n u φ) (h0 : u 0 = 0) :
    (∀ x ∈ Icc 0 L, u x < √(1 + κ)) ∧ ν * L < (Real.pi / 2 - 1) * √(1 + κ) := by
  have hs : 0 < 1 + κ := by linarith
  set a := √(1 + κ) with ha
  have ha0 : 0 < a := Real.sqrt_pos.mpr hs
  have ha2 : a ^ 2 = 1 + κ := Real.sq_sqrt hs.le
  rcases hL.eq_or_lt with rfl | hL
  · refine ⟨fun x hx => ?_, ?_⟩
    · have : x = 0 := le_antisymm hx.2 hx.1
      rw [this, h0]; exact ha0
    · have := Real.pi_gt_three
      rw [mul_zero]; exact mul_pos (by linarith) ha0
  have hc : ContinuousOn u (Icc 0 L) := fun x hx => by
    obtain ⟨u', hu, -⟩ := ode hL h hx
    exact hu.continuousWithinAt
  have hne : ∀ x ∈ Icc 0 L, u x ^ 2 ≠ a ^ 2 := by
    intro x hx hxa
    obtain ⟨u', -, hu⟩ := ode hL h hx
    rw [hxa, ha2, sub_self, zero_mul] at hu
    have := mul_pos hν hs
    have := mul_nonneg (add_nonneg hν.le (hi x hx)) hs.le
    linarith
  have hlt : ∀ x ∈ Icc 0 L, u x < a := by
    intro x hx
    by_contra hcon
    have hsub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc_right hx.2
    obtain ⟨y, hy, hya⟩ := intermediate_value_Icc hx.1 (hc.mono hsub)
      (show a ∈ Icc (u 0) (u x) from ⟨by rw [h0]; exact ha0.le, not_lt.mp hcon⟩)
    exact hne y (hsub hy) (by rw [hya])
  have hgt : ∀ x ∈ Icc 0 L, -a < u x := by
    intro x hx
    by_contra hcon
    have hsub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc_right hx.2
    obtain ⟨y, hy, hya⟩ := intermediate_value_Icc' hx.1 (hc.mono hsub)
      (show -a ∈ Icc (u x) (u 0) from ⟨not_lt.mp hcon, by rw [h0]; linarith⟩)
    exact hne y (hsub hy) (by rw [hya]; ring)
  refine ⟨hlt, ?_⟩
  have hmono : MonotoneOn (fun x => g a (u x) - ν * x) (Icc 0 L) := by
    have hd : ∀ x ∈ Icc 0 L, ∃ d, 0 ≤ d ∧
        HasDerivWithinAt (fun x => g a (u x) - ν * x) d (Icc 0 L) x := by
      intro x hx
      obtain ⟨u', hu, he⟩ := ode hL h hx
      refine ⟨_, ?_, ((g_deriv ha0 (u x)).comp_hasDerivWithinAt x hu).sub
        ((hasDerivWithinAt_id x _).const_mul ν)⟩
      have hp : 0 < a ^ 2 + u x ^ 2 := by positivity
      rw [← ha2] at he
      rw [div_mul_eq_mul_div, he, mul_one, sub_nonneg, le_div_iff₀ hp]
      have := mul_nonneg (hi x hx) (sq_nonneg (u x))
      nlinarith
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro x hx
      obtain ⟨d, -, hd⟩ := hd x hx
      exact hd.continuousWithinAt
    · intro x hx
      obtain ⟨d, -, hd⟩ := hd x (interior_subset hx)
      exact (hd.mono interior_subset).differentiableWithinAt
    · intro x hx
      obtain ⟨d, hd0, hd⟩ := hd x (interior_subset hx)
      rw [(hd.hasDerivAt (mem_interior_iff_mem_nhds.mp hx)).deriv]
      exact hd0
  have hm := hmono (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le) hL.le
  simp only [h0, g_zero, mul_zero, sub_zero] at hm
  have hLm := right_mem_Icc.mpr hL.le
  have := g_mono ha0 ⟨(hgt L hLm).le, (hlt L hLm).le⟩ (right_mem_Icc.mpr (by linarith)) (hlt L hLm)
  rw [g_top ha0] at this
  linarith

lemma g_neg (a v : ℝ) : g a (-v) = - g a v := by
  unfold g; rw [neg_div, Real.arctan_neg]; ring

lemma inv {a : ℝ} (ha : 0 < a) : ∃ k : ℝ → ℝ, k 0 = 0 ∧
    ∀ y ∈ Ioo (-((Real.pi / 2 - 1) * a)) ((Real.pi / 2 - 1) * a),
      k y ∈ Ioo (-a) a ∧ HasDerivAt k ((a ^ 2 + k y ^ 2) / (a ^ 2 - k y ^ 2)) y := by
  set M := (Real.pi / 2 - 1) * a with hM
  have him : g a '' Ioo (-a) a = Ioo (-M) M := by
    apply Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      have h1 := g_mono ha (left_mem_Icc.mpr (by linarith)) (Ioo_subset_Icc_self hv) hv.1
      have h2 := g_mono ha (Ioo_subset_Icc_self hv) (right_mem_Icc.mpr (by linarith)) hv.2
      rw [g_neg, g_top ha] at h1
      rw [g_top ha] at h2
      exact ⟨h1, h2⟩
    · have := intermediate_value_Ioo (show -a ≤ a by linarith) (f := g a)
        (fun x _ => (g_deriv ha x).continuousAt.continuousWithinAt)
      rwa [g_neg, g_top ha] at this
  have hmo := (g_mono ha).mono (Ioo_subset_Icc_self)
  have hinj := hmo.injOn
  let k := Function.invFunOn (g a) (Ioo (-a) a)
  have hk : ∀ y ∈ Ioo (-M) M, k y ∈ Ioo (-a) a ∧ g a (k y) = y := by
    intro y hy
    rw [← him] at hy
    exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hkl : ∀ v ∈ Ioo (-a) a, k (g a v) = v := fun v hv =>
    hinj (hk _ (him ▸ mem_image_of_mem _ hv)).1 hv (hk _ (him ▸ mem_image_of_mem _ hv)).2
  have hkm : StrictMonoOn k (Ioo (-M) M) := by
    intro y hy z hz hyz
    rw [← hmo.lt_iff_lt (hk y hy).1 (hk z hz).1, (hk y hy).2, (hk z hz).2]
    exact hyz
  have hkim : k '' Ioo (-M) M = Ioo (-a) a := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩; exact (hk y hy).1
    · intro v hv
      exact ⟨g a v, him ▸ mem_image_of_mem _ hv, hkl v hv⟩
  refine ⟨k, ?_, fun y hy => ⟨(hk y hy).1, ?_⟩⟩
  · have := hkl 0 ⟨by linarith, ha⟩
    rwa [g_zero] at this
  · have hky := (hk y hy).1
    have hc : ContinuousAt k y := hkm.continuousAt_of_image_mem_nhds (Ioo_mem_nhds hy.1 hy.2)
      (by rw [hkim]; exact Ioo_mem_nhds hky.1 hky.2)
    have hpos : 0 < a ^ 2 - k y ^ 2 := by
      have : 0 < (a - k y) * (a + k y) := mul_pos (by linarith [hky.2]) (by linarith [hky.1])
      nlinarith
    have := (g_deriv ha (k y)).of_local_left_inverse hc (by positivity)
      (Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) (fun z hz => (hk z hz).2))
    rwa [inv_div] at this

lemma part2 {κ ν : ℝ} (hκ : 0 ≤ κ) (hν : 0 < ν) (L : ℝ) (_hL : 0 ≤ L)
    (h : ν * L < (Real.pi / 2 - 1) * √(1 + κ)) :
    ∃ n u φ : ℝ → ℝ, OMA.S_arxiv_2212_14590_c2.IsPreSheath κ ν L (fun _ => 0) n u φ ∧ u 0 = 0 := by
  have hs : 0 < 1 + κ := by linarith
  have ha0 : 0 < √(1 + κ) := Real.sqrt_pos.mpr hs
  have ha2 : √(1 + κ) ^ 2 = 1 + κ := Real.sq_sqrt hs.le
  obtain ⟨k, hk0, hk⟩ := inv ha0
  rw [ha2] at hk
  set a := √(1 + κ)
  refine ⟨fun x => (1 + κ + k (ν * x) ^ 2)⁻¹, fun x => k (ν * x),
    fun x => Real.log ((1 + κ + k (ν * x) ^ 2)⁻¹), ?_, by simp [hk0]⟩
  intro x hx
  have hpi := Real.pi_gt_three
  have hM : 0 < (Real.pi / 2 - 1) * a := mul_pos (by linarith) ha0
  have hx0 : 0 ≤ ν * x := mul_nonneg hν.le hx.1
  have hxL : ν * x ≤ ν * L := mul_le_mul_of_nonneg_left hx.2 hν.le
  obtain ⟨hm, hd⟩ := hk (ν * x) ⟨by linarith, by linarith⟩
  have hu : HasDerivAt (fun x => k (ν * x))
      ((1 + κ + k (ν * x) ^ 2) / (1 + κ - k (ν * x) ^ 2) * ν) x := by
    refine (hd.comp x ((hasDerivAt_id x).const_mul ν)).congr_deriv ?_
    rw [mul_one]
  have hpos : 0 < 1 + κ - k (ν * x) ^ 2 := by
    have : 0 < (a - k (ν * x)) * (a + k (ν * x)) :=
      mul_pos (by linarith [hm.2]) (by linarith [hm.1])
    nlinarith
  have hq : ∀ y, 0 < 1 + κ + k (ν * y) ^ 2 := fun y => by positivity
  have hqx := hq x
  have hn := ((hu.pow 2).const_add (1 + κ)).inv hqx.ne'
  have hlog := hn.log (inv_ne_zero hqx.ne')
  have hnu := hn.mul hu
  have hfl := hn.const_sub 1
  have hp := inv_pos.mpr hqx
  refine ⟨hp, _, hlog.hasDerivWithinAt, ?_, ?_, ?_⟩
  · refine hn.hasDerivWithinAt.congr_deriv ?_
    exact (mul_div_cancel₀ _ hp.ne').symm
  · refine hnu.hasDerivWithinAt.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.inv_apply]
    generalize k (ν * x) = v at *
    field_simp
    push_cast
    ring
  · have hfe : (fun y => (1 + κ + k (ν * y) ^ 2)⁻¹ * k (ν * y) ^ 2 + κ * (1 + κ + k (ν * y) ^ 2)⁻¹)
        = fun y => 1 - (1 + κ + k (ν * y) ^ 2)⁻¹ := by
      funext y
      have := (hq y).ne'
      field_simp
      ring
    rw [hfe]
    refine hfl.hasDerivWithinAt.congr_deriv ?_
    rw [zero_mul, zero_mul, sub_zero]
    congr 1
    exact (mul_div_cancel₀ _ hp.ne').symm

end PreSheathProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_14590_c2.main := by
  intro κ ν hκ hν
  exact ⟨fun L νi n u φ hL hi h h0 => PreSheathProof.part1 hκ hν L νi n u φ hL hi h h0,
    fun L hL h => PreSheathProof.part2 hκ hν L hL h⟩
