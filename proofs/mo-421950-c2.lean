import OMAStatements.S_mo_421950_c2
import Mathlib

/-!
For a homogeneous solution `u`, `w = u' - i k u` satisfies `w' = -i k w`, so `|w|` is constant and the radiation condition at
`+∞` forces `w = 0`; likewise `u' + i k u = 0` from `-∞`. Subtracting gives `2 i k u = 0`.
-/

namespace SommerfeldProof

open Filter Topology Complex OMA.S_mo_421950_c2

lemma norm_exp_I (t : ℝ) : ‖cexp (I * t)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t

/-- If `w' = c I k w` with `c = ±1` then `‖w‖` is constant. -/
lemma const_norm (k s : ℝ) (w w' : ℝ → ℂ) (hw : ∀ x, HasDerivAt w (w' x) x)
    (he : ∀ x, w' x = -(I * (s * k)) * w x) : ∀ x, ‖w x‖ = ‖w 0‖ := by
  set g : ℝ → ℂ := fun x => w x * cexp (I * ((s * k : ℝ) * x : ℝ))
  have hg : ∀ x, HasDerivAt g 0 x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => I * (((s * k : ℝ) * x : ℝ) : ℂ)) (I * (s * k : ℝ)) x := by
      have := ((hasDerivAt_id x).const_mul (s * k : ℝ)).ofReal_comp.const_mul I
      simpa using this
    have h2 := (hw x).mul h1.cexp
    refine HasDerivAt.congr_deriv h2 ?_
    rw [he x]; push_cast; ring
  have hc := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv)
  intro x
  have := congrArg norm (hc x 0)
  simp only [g, norm_mul, norm_exp_I, mul_one, Complex.ofReal_zero, mul_zero] at this
  simpa using this

lemma zero_of_tendsto (w : ℝ → ℂ) (hc : ∀ x, ‖w x‖ = ‖w 0‖) (l : Filter ℝ) [l.NeBot]
    (ht : Tendsto w l (𝓝 0)) : ∀ x, w x = 0 := by
  have h1 : Tendsto (fun x => ‖w x‖) l (𝓝 0) := by simpa using ht.norm
  have h2 : Tendsto (fun x => ‖w x‖) l (𝓝 ‖w 0‖) := by
    simp_rw [hc]; exact tendsto_const_nhds
  have h0 : ‖w 0‖ = 0 := tendsto_nhds_unique h2 h1
  intro x
  rw [← norm_eq_zero, hc x, h0]

lemma homog (k : ℝ) (hk : k ≠ 0) (u u' u'' : ℝ → ℂ) (hs : IsSol k 0 u u' u'') (hr : Radiating k u u') :
    ∀ x, u x = 0 := by
  have hw : ∀ x, HasDerivAt (fun x => u' x - I * k * u x) (u'' x - I * k * u' x) x :=
    fun x => (hs x).2.1.sub ((hs x).1.const_mul _)
  have hv : ∀ x, HasDerivAt (fun x => u' x + I * k * u x) (u'' x + I * k * u' x) x :=
    fun x => (hs x).2.1.add ((hs x).1.const_mul _)
  have heq : ∀ x, u'' x = -((k : ℂ) ^ 2 * u x) := by
    intro x; have := (hs x).2.2; simp only [Pi.zero_apply] at this; linear_combination -this
  have cw := const_norm k 1 _ _ hw (fun x => by rw [heq x]; push_cast; ring_nf; rw [I_sq]; ring)
  have cv := const_norm k (-1) _ _ hv (fun x => by rw [heq x]; push_cast; ring_nf; rw [I_sq]; ring)
  have w0 := zero_of_tendsto _ cw atTop hr.1
  have v0 := zero_of_tendsto _ cv atBot hr.2
  intro x
  have h := (v0 x).trans (w0 x).symm
  have hk' : (2 * I * k : ℂ) ≠ 0 := by simp [hk]
  have : (2 * I * k : ℂ) * u x = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left hk'

end SommerfeldProof

open Filter Topology Complex OMA.S_mo_421950_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_421950_c2.main := by
  intro k hk
  refine ⟨fun f u u' u'' v v' v'' hu hv ru rv => ?_, ?_⟩
  · have hs : IsSol k 0 (u - v) (u' - v') (u'' - v'') := by
      intro x
      refine ⟨(hu x).1.sub (hv x).1, (hu x).2.1.sub (hv x).2.1, ?_⟩
      have h1 := (hu x).2.2
      have h2 := (hv x).2.2
      simp only [Pi.sub_apply, Pi.zero_apply]
      linear_combination h1 - h2
    have hr : Radiating k (u - v) (u' - v') := by
      refine ⟨?_, ?_⟩
      · have := ru.1.sub rv.1
        simp only [sub_zero] at this
        refine this.congr fun x => ?_
        simp only [Pi.sub_apply]; ring
      · have := ru.2.sub rv.2
        simp only [sub_zero] at this
        refine this.congr fun x => ?_
        simp only [Pi.sub_apply]; ring
    funext x
    have := SommerfeldProof.homog k hk _ _ _ hs hr x
    simpa [sub_eq_zero] using this
  · refine ⟨fun x => cexp (I * k * x), fun x => I * k * cexp (I * k * x),
      fun x => (I * k) ^ 2 * cexp (I * k * x), ?_, ?_, ⟨0, by simp⟩⟩
    · intro x
      have h1 : HasDerivAt (fun x : ℝ => I * k * (x : ℂ)) (I * k) x := by
        have := ((hasDerivAt_id x).ofReal_comp).const_mul (I * k)
        simpa using this
      refine ⟨?_, ?_, ?_⟩
      · have := h1.cexp
        exact this.congr_deriv (by ring)
      · have := h1.cexp.const_mul (I * k)
        exact this.congr_deriv (by ring)
      · simp only [Pi.zero_apply]
        linear_combination (-(k : ℂ) ^ 2 * cexp (I * k * x)) * I_sq
    · simp only [sub_self]; exact tendsto_const_nhds
