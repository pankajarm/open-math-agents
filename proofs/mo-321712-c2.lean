import OMAStatements.S_mo_321712_c2
import Mathlib

open scoped Manifold ContDiff
open OMA.S_mo_321712_c2

namespace W4hDiffeo

private lemma part1 (E H X S : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace H X]
    [TopologicalSpace S] [CompactSpace S] [T2Space S] (g : S × X → X) :
    (∃ f : S → Diffeomorph I I X X ∞, (letI := homeoTopology (X := X) I; Continuous f) ∧
        ∀ s x, f s x = g (s, x)) ↔
      Continuous g ∧ ∀ s, ∃ d : Diffeomorph I I X X ∞, ∀ x, d x = g (s, x) := by
  constructor
  · rintro ⟨f, hf, hfg⟩
    refine ⟨?_, fun s => ⟨f s, hfg s⟩⟩
    have h1 := continuous_fst.comp (continuous_induced_rng.mp hf)
    have h2 := ContinuousMap.continuous_uncurry_of_continuous ⟨_, h1⟩
    convert h2 using 1
    funext ⟨s, x⟩
    exact (hfg s x).symm
  · rintro ⟨hg, hd⟩
    choose f hf using hd
    refine ⟨f, ?_, hf⟩
    -- the shear (s, x) ↦ (s, g (s, x)) is a homeomorphism of a compact Hausdorff space
    let e : S × X ≃ S × X :=
      { toFun := fun p => (p.1, g p)
        invFun := fun p => (p.1, (f p.1).symm p.2)
        left_inv := fun p => by
          ext
          · rfl
          · change (f p.1).symm (g (p.1, p.2)) = p.2
            rw [← hf]; exact (f p.1).symm_apply_apply _
        right_inv := fun p => by
          ext
          · rfl
          · change g (p.1, (f p.1).symm p.2) = p.2
            rw [← hf]; exact (f p.1).apply_symm_apply _ }
    have he : Continuous e := continuous_fst.prodMk hg
    have hinv : Continuous e.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 he
    refine continuous_induced_rng.mpr (Continuous.prodMk ?_ ?_)
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      convert hg using 1
      funext ⟨s, x⟩
      exact hf s x
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact continuous_snd.comp hinv

private noncomputable def w (s x : ℝ) : ℝ := x + s / 2 * Real.sin (x / s)

private lemma w_cont : Continuous fun p : ℝ × ℝ => w p.1 p.2 := by
  refine continuous_snd.add (continuous_iff_continuousAt.mpr fun ⟨s, x⟩ => ?_)
  by_cases hs : s = 0
  · subst hs
    rw [ContinuousAt, zero_div, zero_mul]
    refine squeeze_zero_norm (a := fun p : ℝ × ℝ => |p.1| / 2) (fun p => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_two]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    · have : Continuous fun p : ℝ × ℝ => |p.1| / 2 := by fun_prop
      simpa using this.tendsto (0, x)
  · have h1 : ContinuousAt (fun p : ℝ × ℝ => p.2 / p.1) (s, x) :=
      continuousAt_snd.div continuousAt_fst hs
    exact (continuousAt_fst.div_const 2).mul (Real.continuous_sin.continuousAt.comp h1)

private lemma w_deriv (s x : ℝ) (hs : s ≠ 0) :
    HasDerivAt (w s) (1 + Real.cos (x / s) / 2) x := by
  have h := (hasDerivAt_id x).add
    ((((hasDerivAt_id x).div_const s).sin).const_mul (s / 2))
  have e : 1 + Real.cos (x / s) / 2 = 1 + s / 2 * (Real.cos (id x / s) * (1 / s)) := by
    simp only [id]; field_simp
  rw [e]
  exact h

private lemma w_diffeo (s : ℝ) :
    ∃ d : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞, ∀ x, d x = w s x := by
  by_cases hs : s = 0
  · exact ⟨Diffeomorph.refl _ _ _, fun x => by simp [w, hs]⟩
  have hc : Continuous (w s) := w_cont.comp (Continuous.prodMk_right s)
  have hpos : ∀ x, 0 < 1 + Real.cos (x / s) / 2 := fun x => by
    linarith [Real.neg_one_le_cos (x / s)]
  have hm : StrictMono (w s) := strictMono_of_deriv_pos fun x => by
    rw [(w_deriv s x hs).deriv]; exact hpos x
  have hb : ∀ x, |s / 2 * Real.sin (x / s)| ≤ |s / 2| := fun x => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hsurj : Function.Surjective (w s) := by
    refine hc.surjective ?_ ?_
    · refine Filter.tendsto_atTop_mono (f := fun x => x + -|s / 2|) (fun x => ?_)
        (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id)
      have := (abs_le.mp (hb x)).1
      simp only [w]; linarith
    · refine Filter.tendsto_atBot_mono (f := fun x => x + |s / 2|) (g := w s) (fun x => ?_)
        (Filter.tendsto_atBot_add_const_right _ _ Filter.tendsto_id)
      have := (abs_le.mp (hb x)).2
      simp only [w]; linarith
  let h : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective (w s) hm hsurj).toHomeomorph
  have hh : ∀ x, h x = w s x := fun x => rfl
  have hsm : ContDiff ℝ ∞ (w s) := by unfold w; fun_prop
  have hsm' : ContDiff ℝ ∞ h.symm :=
    h.contDiff_symm_deriv (fun x => (hpos x).ne') (fun x => w_deriv s x hs) hsm
  exact ⟨⟨h.toEquiv, hsm.contMDiff, hsm'.contMDiff⟩, hh⟩

end W4hDiffeo

open W4hDiffeo in
theorem OMA.solution : type_of% @OMA.S_mo_321712_c2.main := by
  refine ⟨fun E H X S _ _ _ _ I _ _ _ _ _ _ _ _ g => part1 E H X S I g, ?_⟩
  refine ⟨fun p => w p.1 p.2, ?_, fun s => w_diffeo s, ?_⟩
  · exact w_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · rintro τ hτ ⟨f, hf, hfg⟩
    have hc : Continuous fun s : unitInterval => deriv (f s) 0 :=
      @Continuous.comp _ _ _ _ τ _ _ _ hτ hf
    have hval : ∀ s : unitInterval, deriv (f s) 0 = if (s : ℝ) = 0 then 1 else 3 / 2 := by
      intro s
      have hfun : (f s : ℝ → ℝ) = w s := funext (hfg s)
      rw [hfun]
      split_ifs with h
      · have : w s = id := by funext x; simp [w, h]
        rw [this, deriv_id]
      · rw [(w_deriv s 0 h).deriv]; norm_num
    have hconn := isPreconnected_range hc
    have h0 : (1 : ℝ) ∈ Set.range fun s : unitInterval => deriv (f s) 0 :=
      ⟨0, by simp only [hval]; simp⟩
    have h1 : (3 / 2 : ℝ) ∈ Set.range fun s : unitInterval => deriv (f s) 0 :=
      ⟨1, by simp only [hval]; simp⟩
    obtain ⟨s, hs⟩ := hconn.Icc_subset h0 h1 (show (5 / 4 : ℝ) ∈ Set.Icc 1 (3 / 2) by norm_num)
    simp only [hval] at hs
    split_ifs at hs <;> norm_num at hs
