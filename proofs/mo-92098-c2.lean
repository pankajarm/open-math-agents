import OMAStatements.S_mo_92098_c2
import Mathlib

namespace RadialTwo
open OMA.S_mo_92098_c2

/-- diag(m + δw, m - δw) is conjugate to the matrix with diagonal m + δ, m - δ and off-diagonal t,
where w = sqrt(1 + (t/δ)^2). -/
lemma rotate {f : ℝ → ℝ → ℝ → ℝ} (hf : IsInvariant f) (m δ t : ℝ) (hδ : δ ≠ 0) :
    f (m + δ) (m - δ) t =
      f (m + δ * Real.sqrt (1 + (t / δ) ^ 2)) (m - δ * Real.sqrt (1 + (t / δ) ^ 2)) 0 := by
  have hw2 : Real.sqrt (1 + (t / δ) ^ 2) ^ 2 = 1 + (t / δ) ^ 2 := Real.sq_sqrt (by positivity)
  have hw : 0 < Real.sqrt (1 + (t / δ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set w := Real.sqrt (1 + (t / δ) ^ 2)
  have hc2 : Real.sqrt ((1 + 1 / w) / 2) ^ 2 = (1 + 1 / w) / 2 := Real.sq_sqrt (by positivity)
  have hc : 0 < Real.sqrt ((1 + 1 / w) / 2) := Real.sqrt_pos.mpr (by positivity)
  set c := Real.sqrt ((1 + 1 / w) / 2)
  set s := t / (δ * w) / (2 * c) with hs
  have ht : t ^ 2 = δ ^ 2 * (w ^ 2 - 1) := by rw [hw2]; field_simp; ring
  have hcs : 2 * c * s * (δ * w) = t := by rw [hs]; field_simp
  have hcw : 2 * w * c ^ 2 = w + 1 := by rw [hc2]; field_simp
  have hs2 : 2 * w * s ^ 2 = w - 1 := by
    have h1 : (2 * w * s ^ 2) * (2 * w * c ^ 2 * δ ^ 2) = (w - 1) * (2 * w * c ^ 2 * δ ^ 2) := by
      have : (2 * c * s * (δ * w)) ^ 2 = δ ^ 2 * (w ^ 2 - 1) := by rw [hcs, ht]
      linear_combination this - (w - 1) * δ ^ 2 * hcw
    exact mul_right_cancel₀ (by positivity) h1
  have h1 : c ^ 2 + s ^ 2 = 1 := by
    apply mul_left_cancel₀ (show 2 * w ≠ 0 by positivity); linear_combination hcw + hs2
  have h2 : w * (c ^ 2 - s ^ 2) = 1 := by linear_combination (hcw - hs2) / 2
  refine hf !![c, -s; s, c] ?_ _ _ _ _ _ _ ?_
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | linear_combination h1
      | ring1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sym, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination m * h1 + δ * h2
    · linear_combination hcs
    · linear_combination hcs
    · linear_combination m * h1 - δ * h2

lemma deriv_mul_id {K : ℝ → ℝ} (hK : ContinuousAt K 0) : HasDerivAt (fun t => t * K t) (K 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hK.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : t ≠ 0 := ht
  simp [slope_def_field, this]

/-- The second off-diagonal derivative at a diagonal matrix. -/
lemma zz {f : ℝ → ℝ → ℝ → ℝ} (hc : ContDiff ℝ 2 (fun v : ℝ × ℝ × ℝ => f v.1 v.2.1 v.2.2))
    (hf : IsInvariant f) (a b : ℝ) (hab : a ≠ b) :
    deriv (deriv (fun t => f a b t)) 0 =
      2 * ((deriv (fun s => f s b 0) a - deriv (fun t => f a t 0) b) / (a - b)) := by
  set F : ℝ × ℝ × ℝ → ℝ := fun v => f v.1 v.2.1 v.2.2 with hF
  set m := (a + b) / 2 with hm
  set δ := (a - b) / 2 with hd
  have hδ : δ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab) two_ne_zero
  have ha : m + δ = a := by rw [hm, hd]; ring
  have hb : m - δ = b := by rw [hm, hd]; ring
  have hFd : ∀ v, HasFDerivAt F (fderiv ℝ F v) v := fun v =>
    (hc.differentiable (by norm_num) v).hasFDerivAt
  set ψ : ℝ → ℝ := fun s => f (m + s) (m - s) 0 with hψ
  have hψd : ∀ s, HasDerivAt ψ (fderiv ℝ F (m + s, m - s, 0) (1, -1, 0)) s := by
    intro s
    have hl : HasDerivAt (fun s : ℝ => ((m + s, m - s, 0) : ℝ × ℝ × ℝ)) (1, -1, 0) s :=
      ((hasDerivAt_id s).const_add m).prodMk
        (((hasDerivAt_id s).const_sub m).prodMk (hasDerivAt_const s (0 : ℝ)))
    exact (hFd (m + s, m - s, 0)).comp_hasDerivAt s hl
  have hψc : Continuous (fun s : ℝ => fderiv ℝ F (m + s, m - s, 0) (1, -1, 0)) :=
    ((hc.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_apply continuous_const
  have h1 : deriv (fun s => f s b 0) a = fderiv ℝ F (a, b, 0) (1, 0, 0) :=
    ((hFd (a, b, 0)).comp_hasDerivAt (f := fun s : ℝ => ((s, b, 0) : ℝ × ℝ × ℝ)) a
      ((hasDerivAt_id a).prodMk
        ((hasDerivAt_const a b).prodMk (hasDerivAt_const a (0 : ℝ))))).deriv
  have h2 : deriv (fun t => f a t 0) b = fderiv ℝ F (a, b, 0) (0, 1, 0) :=
    ((hFd (a, b, 0)).comp_hasDerivAt (f := fun s : ℝ => ((a, s, 0) : ℝ × ℝ × ℝ)) b
      ((hasDerivAt_const b a).prodMk
        ((hasDerivAt_id b).prodMk (hasDerivAt_const b (0 : ℝ))))).deriv
  have hwpos : ∀ t : ℝ, 0 < 1 + (t / δ) ^ 2 := fun t => by positivity
  have hρ : ∀ t : ℝ, HasDerivAt (fun t => δ * Real.sqrt (1 + (t / δ) ^ 2))
      (t * (δ * Real.sqrt (1 + (t / δ) ^ 2))⁻¹) t := by
    intro t
    have h : HasDerivAt (fun t : ℝ => 1 + (t / δ) ^ 2) (2 * (t / δ) * (1 / δ)) t := by
      simpa using (((hasDerivAt_id t).div_const δ).fun_pow 2).const_add 1
    have h3 := (h.sqrt (hwpos t).ne').const_mul δ
    have h4 := (Real.sqrt_pos.mpr (hwpos t)).ne'
    have h5 : δ * (2 * (t / δ) * (1 / δ) / (2 * Real.sqrt (1 + (t / δ) ^ 2))) =
        t * (δ * Real.sqrt (1 + (t / δ) ^ 2))⁻¹ := by
      generalize Real.sqrt (1 + (t / δ) ^ 2) = q at h4
      field_simp
    rwa [h5] at h3
  have hφ : deriv (fun t => f a b t) = fun t => t *
      (fderiv ℝ F (m + δ * Real.sqrt (1 + (t / δ) ^ 2), m - δ * Real.sqrt (1 + (t / δ) ^ 2), 0)
        (1, -1, 0) * (δ * Real.sqrt (1 + (t / δ) ^ 2))⁻¹) := by
    funext t
    have e : (fun t => f a b t) = ψ ∘ (fun t => δ * Real.sqrt (1 + (t / δ) ^ 2)) := by
      funext t
      have := rotate hf m δ t hδ
      rw [ha, hb] at this
      exact this
    rw [e, ((hψd _).comp t (hρ t)).deriv]
    ring
  have hcw : Continuous (fun t : ℝ => δ * Real.sqrt (1 + (t / δ) ^ 2)) := by fun_prop
  rw [hφ, (deriv_mul_id (K := fun t => fderiv ℝ F (m + δ * Real.sqrt (1 + (t / δ) ^ 2),
      m - δ * Real.sqrt (1 + (t / δ) ^ 2), 0) (1, -1, 0) * (δ * Real.sqrt (1 + (t / δ) ^ 2))⁻¹)
      ?_).deriv]
  · have hsplit : fderiv ℝ F (a, b, 0) (1, -1, 0) =
        fderiv ℝ F (a, b, 0) (1, 0, 0) - fderiv ℝ F (a, b, 0) (0, 1, 0) := by
      rw [← map_sub]; simp
    have hs : Real.sqrt (1 + (0 / δ) ^ 2) = 1 := by simp
    rw [hs, mul_one, ha, hb, hsplit, h1, h2, hd]
    have : a - b ≠ 0 := sub_ne_zero.mpr hab
    field_simp
  · exact (hψc.comp hcw).continuousAt.mul (hcw.continuousAt.inv₀
      (mul_ne_zero hδ (Real.sqrt_pos.mpr (hwpos 0)).ne'))

lemma det_sym (x y z : ℝ) : (sym x y z).det = x * y - z ^ 2 := by
  simp [sym, Matrix.det_fin_two]; ring

lemma det_inv (k : ℕ) : IsInvariant (fun x y z => (sym x y z).det ^ k) := by
  intro R hR x y z x' y' z' h
  have h1 : R.det * R.det = 1 := by
    have := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).mp hR)
    simpa [Matrix.star_eq_conjTranspose] using this
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h2
  have h3 : (sym x' y' z').det = (sym x y z).det := by
    rw [← h2]; linear_combination (sym x y z).det * h1
  simp only [h3]

lemma cayley (k : ℕ) (x y z : ℝ) : detOp (fun x y z => (sym x y z).det ^ (k + 1)) x y z =
    ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1 / 2) * (sym x y z).det ^ k := by
  unfold detOp
  simp only [det_sym]
  have e1 : ∀ s : ℝ, deriv (fun t => (s * t - z ^ 2) ^ (k + 1)) y =
      ((k + 1 : ℕ) : ℝ) * (s * y - z ^ 2) ^ k * s := by
    intro s
    have := (((hasDerivAt_id y).const_mul s).sub_const (z ^ 2)).pow (k + 1)
    have h := this.deriv
    simp only [id, add_tsub_cancel_right, mul_one] at h
    exact h
  have e2 : deriv (fun t => (x * y - t ^ 2) ^ (k + 1)) =
      fun t => ((k + 1 : ℕ) : ℝ) * (x * y - t ^ 2) ^ k * (-(2 * t)) := by
    funext t
    have := (((hasDerivAt_id t).pow 2).const_sub (x * y)).pow (k + 1)
    simpa using this.deriv
  simp only [e1, e2]
  have d1 := ((((((hasDerivAt_id x).mul_const y).sub_const (z ^ 2)).pow k).const_mul
    ((k + 1 : ℕ) : ℝ)).mul (hasDerivAt_id x)).deriv
  have d2 := ((((((hasDerivAt_id z).pow 2).const_sub (x * y)).pow k).const_mul
    ((k + 1 : ℕ) : ℝ)).mul (((hasDerivAt_id z).const_mul 2).neg)).deriv
  simp only [id] at d1 d2
  erw [d1, d2]
  rcases k with _ | k
  · simp; ring
  · simp; ring

end RadialTwo

theorem OMA.solution : type_of% @OMA.S_mo_92098_c2.main := by
  refine ⟨fun f hc hf g hg a b hab => ?_, fun k hk => ⟨RadialTwo.det_inv k, fun x y z => ?_⟩⟩
  · have h := RadialTwo.zz hc hf a b hab
    unfold OMA.S_mo_92098_c2.detOp OMA.S_mo_92098_c2.lapOp
    simp only [hg, h]
    constructor <;> ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact RadialTwo.cayley j x y z
