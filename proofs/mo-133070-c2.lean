import OMAStatements.S_mo_133070_c2
import Mathlib

open OMA.S_mo_133070_c2

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {L : E →L[ℝ] E} {f g : E → E}

private lemma comp_id (h : Function.LeftInverse g f) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (x v : E) : fderiv ℝ g (f x) (fderiv ℝ f x v) = v := by
  have h1 := ((hg.differentiable one_ne_zero (f x)).hasFDerivAt).comp x
    (hf.differentiable one_ne_zero x).hasFDerivAt
  have h2 : g ∘ f = id := funext h
  rw [h2] at h1
  have := congrArg (fun T : E →L[ℝ] E => T v) (h1.unique (hasFDerivAt_id x))
  simpa using this

private lemma comp_id' (hl : Function.LeftInverse g f) (h : Function.RightInverse g f)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (x v : E) : fderiv ℝ f x (fderiv ℝ g (f x) v) = v := by
  have := comp_id (f := g) (g := f) h hg hf (f x) v
  rwa [hl x] at this

private lemma zeros (H : Linearizes F L f g) : {y | F y = 0} = f '' {x | L x = 0} := by
  ext y
  constructor
  · intro hy
    refine ⟨g y, ?_, H.right y⟩
    have h := H.eqn (g y)
    rw [H.right y, show F y = 0 from hy] at h
    have := comp_id H.left H.smooth H.smooth_inv (g y) (L (g y))
    rw [← h, map_zero] at this
    exact this.symm
  · rintro ⟨x, hx, rfl⟩
    change F (f x) = 0
    rw [H.eqn, show L x = 0 from hx, map_zero]

private lemma conn (H : Linearizes F L f g) : IsConnected {y | F y = 0} := by
  rw [zeros H]
  refine IsConnected.image ?_ f H.smooth.continuous.continuousOn
  have : Convex ℝ {x | L x = 0} := (LinearMap.ker (L : E →ₗ[ℝ] E)).convex
  exact this.isConnected ⟨0, map_zero L⟩

private lemma lin (H : Linearizes F L f g) (x : E) (hx : L x = 0) :
    HasFDerivAt F ((fderiv ℝ f x ∘L L) ∘L fderiv ℝ g (f x)) (f x) := by
  have key : HasFDerivAt (fun z => fderiv ℝ f z (L z)) (fderiv ℝ f x ∘L L) x := by
    have hc : Filter.Tendsto (fun z => fderiv ℝ f z) (nhds x) (nhds (fderiv ℝ f x)) :=
      (H.smooth.continuous_fderiv one_ne_zero).tendsto x
    rw [hasFDerivAt_iff_isLittleO]
    have e : (fun z => fderiv ℝ f z (L z) - fderiv ℝ f x (L x) - (fderiv ℝ f x ∘L L) (z - x)) =
        fun z => (fderiv ℝ f z - fderiv ℝ f x) (L (z - x)) := by
      funext z
      simp [hx]
    rw [e]
    have h1 : (fun z => fderiv ℝ f z - fderiv ℝ f x) =o[nhds x] fun _ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa using hc.sub_const (fderiv ℝ f x)
    have h2 : (fun z => L (z - x)) =O[nhds x] fun z => z - x := L.isBigO_comp _ _
    have h3 : (fun z => (fderiv ℝ f z - fderiv ℝ f x) (L (z - x))) =O[nhds x]
        fun z => ‖fderiv ℝ f z - fderiv ℝ f x‖ * ‖L (z - x)‖ :=
      Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun z => by
        simpa using (fderiv ℝ f z - fderiv ℝ f x).le_opNorm (L (z - x)))
    have h4 := h1.norm_left.mul_isBigO h2.norm_norm
    simp only [one_mul] at h4
    exact (h3.trans_isLittleO h4).of_norm_right
  have hg := (H.smooth_inv.differentiable one_ne_zero (f x)).hasFDerivAt
  have key' : HasFDerivAt (fun z => fderiv ℝ f z (L z)) (fderiv ℝ f x ∘L L) (g (f x)) := by
    rwa [H.left x]
  have := key'.comp (f x) hg
  have e : (fun z => fderiv ℝ f z (L z)) ∘ g = F := by
    funext y
    change fderiv ℝ f (g y) (L (g y)) = F y
    rw [← H.eqn, H.right y]
  rwa [e] at this

private lemma flow [CompleteSpace E] (H : Linearizes F L f g) (y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (NormedSpace.exp (s • L) (g y)))
      (F (f (NormedSpace.exp (t • L) (g y)))) t := by
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • L)) (L * NormedSpace.exp (t • L)) t :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t
  have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • L) (g y))
      ((L * NormedSpace.exp (t • L)) (g y)) t := by
    simpa using h1.clm_apply (hasDerivAt_const t (g y))
  have h3 := (H.smooth.differentiable one_ne_zero
    (NormedSpace.exp (t • L) (g y))).hasFDerivAt.comp_hasDerivAt t h2
  rw [H.eqn]
  exact h3
end

theorem OMA.solution : type_of% @OMA.S_mo_133070_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ _ F L f g hl hr hf hg
    refine ⟨⟨fun H y => ?_, fun h => ⟨hl, hr, hf, hg, fun x => ?_⟩⟩, fun H =>
      ⟨zeros H, conn H, fun x hx => ?_, fun y => ⟨?_, flow H y⟩⟩⟩
    · have := H.eqn (g y)
      rw [hr y] at this
      rw [this]
      have := comp_id hl hf hg (g y) (L (g y))
      rwa [hr y] at this
    · have := h (f x)
      rw [hl x] at this
      rw [← this, comp_id' hl hr hf hg]
    · refine ⟨ContinuousLinearEquiv.equivOfInverse (fderiv ℝ f x) (fderiv ℝ g (f x))
        (comp_id hl hf hg x) (comp_id' hl hr hf hg x), rfl, ?_⟩
      exact lin H x hx
    · rw [zero_smul, NormedSpace.exp_zero]
      exact hr y
  · rintro ⟨L, f, g, H⟩
    have h := (conn H).isPreconnected.ordConnected
    have := h.out (show (0 : ℝ) ∈ _ by simp) (show (1 : ℝ) ∈ _ by simp)
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    norm_num at this
  · rintro ⟨L, f, g, H⟩
    have h0 : (0 : ℝ) ∈ {y : ℝ | y ^ 2 = 0} := by simp
    rw [zeros H] at h0
    obtain ⟨x, hx, hfx⟩ := h0
    have h1 := lin H x hx
    have h2 : HasFDerivAt (fun y : ℝ => y ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
      have := (hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt
      simpa using this
    rw [← hfx] at h2
    have h3 := h1.unique h2
    have hL : ∀ v, L v = 0 := by
      intro v
      have h4 := congrArg (fun T : ℝ →L[ℝ] ℝ => fderiv ℝ g (f x) (T (fderiv ℝ f x v))) h3
      simp only [ContinuousLinearMap.comp_apply, _root_.zero_apply,
        map_zero] at h4
      rwa [comp_id H.left H.smooth H.smooth_inv, comp_id H.left H.smooth H.smooth_inv] at h4
    have h5 : (1 : ℝ) ∈ {y : ℝ | y ^ 2 = 0} := by
      rw [zeros H]
      exact ⟨g 1, hL _, H.right 1⟩
    norm_num at h5
