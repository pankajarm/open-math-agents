import OMAStatements.S_mo_282155_c2
import Mathlib

namespace HamTorus
open scoped ContDiff
open OMA.S_mo_282155_c2 MeasureTheory Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma fstD {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → F × G} {f' : F × G} {s : ℝ} (h : HasDerivAt f f' s) : HasDerivAt (fun s => (f s).1) f'.1 s :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := f s)).comp_hasDerivAt s h

/-- a function with periodic differential changes by a constant under a translation -/
lemma shift_const (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (γ : E)
    (h : ∀ q, fderiv ℝ g (q + γ) = fderiv ℝ g q) (x y : E) : g (x + γ) - g x = g (y + γ) - g y := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have h1 : Differentiable ℝ fun q => g (q + γ) - g q :=
    (hd.comp (differentiable_id.add_const γ)).sub hd
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) h1 (fun q => ?_) x y
  have h2 : HasFDerivAt (fun q => g (q + γ)) (fderiv ℝ g (q + γ)) q := by
    have := (hd (q + γ)).hasFDerivAt.comp q ((hasFDerivAt_id q).add_const γ)
    simpa [Function.comp_def] using this
  have h3 : HasFDerivAt (fun q => g (q + γ) - g q) _ q := h2.sub (hd q).hasFDerivAt
  rw [h3.fderiv, h, sub_self]

/-- conservation of the action over a path whose end points differ by a translation -/
lemma action (H : ℝ × (E × (E →L[ℝ] ℝ)) → ℝ) (y : ℝ × ℝ → E × (E →L[ℝ] ℝ))
    (hH : ContDiff ℝ ∞ H) (hy : ContDiff ℝ ∞ y)
    (ham : ∀ x : ℝ × ℝ, ∀ w : E × (E →L[ℝ] ℝ), fderiv ℝ (fun w => H (x.1, w)) (y x) w =
      w.2 (fderiv ℝ y x (1, 0)).1 - (fderiv ℝ y x (1, 0)).2 w.1)
    (hper : ∀ t, H (t, y (t, 1)) - (y (t, 1)).2 (fderiv ℝ y (t, 1) (1, 0)).1 =
      H (t, y (t, 0)) - (y (t, 0)).2 (fderiv ℝ y (t, 0) (1, 0)).1) :
    (∫ s in (0:ℝ)..1, (y (1, s)).2 (fderiv ℝ y (1, s) (0, 1)).1) =
      ∫ s in (0:ℝ)..1, (y (0, s)).2 (fderiv ℝ y (0, s) (0, 1)).1 := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ y) := hy.fderiv_right (by simp)
  have hyd : ∀ x, HasFDerivAt y (fderiv ℝ y x) x := fun x => (hy.differentiable (by simp) x).hasFDerivAt
  have hDd : ∀ x, HasFDerivAt (fderiv ℝ y) (fderiv ℝ (fderiv ℝ y) x) x :=
    fun x => (hD.differentiable (by simp) x).hasFDerivAt
  have hHd : ∀ x, HasFDerivAt H (fderiv ℝ H x) x := fun x => (hH.differentiable (by simp) x).hasFDerivAt
  let L : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] ℝ) := fun w x =>
    ((y x).2).comp ((ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).comp ((fderiv ℝ (fderiv ℝ y) x).flip w)) +
      ((ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).comp (fderiv ℝ y x)).flip (fderiv ℝ y x w).1
  have hL : ∀ w x, HasFDerivAt (fun x => (y x).2 (fderiv ℝ y x w).1) (L w x) x := by
    intro w x
    have h1 : HasFDerivAt (fun x => (y x).2) ((ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).comp (fderiv ℝ y x)) x :=
      (hyd x).snd
    have h2 : HasFDerivAt (fun x => (fderiv ℝ y x w).1)
        ((ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).comp ((fderiv ℝ (fderiv ℝ y) x).flip w)) x := by
      have h3 := (hDd x).clm_apply (hasFDerivAt_const w x)
      have h4 := h3.fst
      refine h4.congr_fderiv ?_
      ext <;> simp
    exact h1.clm_apply h2
  let K : (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] ℝ) := fun x =>
    (fderiv ℝ H (x.1, y x)).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ y x))
  have hK : ∀ x, HasFDerivAt (fun x => H (x.1, y x)) (K x) x := by
    intro x
    exact (hHd (x.1, y x)).comp x ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).prodMk (hyd x))
  have hKs : ∀ x : ℝ × ℝ, K x (0, 1) = fderiv ℝ (fun w => H (x.1, w)) (y x) (fderiv ℝ y x (0, 1)) := by
    intro x
    have h1 : HasFDerivAt (fun w => H (x.1, w))
        ((fderiv ℝ H (x.1, y x)).comp (ContinuousLinearMap.inr ℝ ℝ (E × (E →L[ℝ] ℝ)))) (y x) :=
      (hHd (x.1, y x)).comp (y x) (hasFDerivAt_prodMk_right x.1 (y x))
    rw [h1.fderiv]
    simp [K]
  have hsymm : ∀ x, fderiv ℝ (fderiv ℝ y) x (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ y) x (0, 1) (1, 0) := by
    intro x
    have : IsSymmSndFDerivAt ℝ y x := (hy.contDiffAt (x := x)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    exact this.eq _ _
  have hzero : ∀ x : ℝ × ℝ, L (0, 1) x (1, 0) + (K x - L (1, 0) x) (0, 1) = 0 := by
    intro x
    rw [sub_apply, hKs, ham]
    simp only [L, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [hsymm]
    ring
  have hF : ∀ x, HasFDerivAt (fun x => (y x).2 (fderiv ℝ y x (0, 1)).1) (L (0, 1) x) x := hL (0, 1)
  have hG : ∀ x, HasFDerivAt (fun x : ℝ × ℝ => H (x.1, y x) - (y x).2 (fderiv ℝ y x (1, 0)).1)
      (K x - L (1, 0) x) x := fun x => (hK x).sub (hL (1, 0) x)
  have green := integral2_divergence_prod_of_hasFDerivAt_off_countable _ _ _ _ 0 0 1 1 ∅ countable_empty
    (fun x _ => (hF x).continuousAt.continuousWithinAt) (fun x _ => (hG x).continuousAt.continuousWithinAt)
    (fun x _ => hF x) (fun x _ => hG x) (by simp only [hzero]; exact integrableOn_zero)
  simp only [hzero, hper, intervalIntegral.integral_zero, sub_self, zero_add] at green
  linarith

theorem forward (Γ : AddSubgroup E) (g h : E → ℝ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hgp : ∀ γ ∈ Γ, ∀ q, fderiv ℝ g (q + γ) = fderiv ℝ g q) (hhp : ∀ γ ∈ Γ, ∀ q, fderiv ℝ h (q + γ) = fderiv ℝ h q)
    (hi : HamIsotopic Γ (fderiv ℝ g) (fderiv ℝ h)) (γ : E) (hγ : γ ∈ Γ) : h γ - h 0 = g γ - g 0 := by
  obtain ⟨H, Φ, hH, hΦ, hHp, hΦp, h0, ham, him⟩ := hi
  have hdg : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  let u : ℝ → E × (E →L[ℝ] ℝ) := fun s => (s • γ, fderiv ℝ g (s • γ))
  have hc : ContDiff ℝ ∞ fun s : ℝ => s • γ := contDiff_id.smul contDiff_const
  have hu : ContDiff ℝ ∞ u := hc.prodMk (hdg.comp hc)
  let y : ℝ × ℝ → E × (E →L[ℝ] ℝ) := fun x => Φ (x.1, u x.2)
  have hy : ContDiff ℝ ∞ y := hΦ.comp (contDiff_fst.prodMk (hu.comp contDiff_snd))
  have hyd : ∀ x, HasFDerivAt y (fderiv ℝ y x) x := fun x => (hy.differentiable (by simp) x).hasFDerivAt
  have ht : ∀ t s, HasDerivAt (fun t => y (t, s)) (fderiv ℝ y (t, s) (1, 0)) t := fun t s =>
    (hyd (t, s)).comp_hasDerivAt (f := fun t => (t, s)) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))
  have hs : ∀ t s, HasDerivAt (fun s => y (t, s)) (fderiv ℝ y (t, s) (0, 1)) s := fun t s =>
    (hyd (t, s)).comp_hasDerivAt (f := fun s => (t, s)) s ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
  have hend : ∀ t, y (t, 1) = y (t, 0) + (γ, 0) := by
    intro t
    have h1 : u 1 = (0 + γ, fderiv ℝ g 0) := by
      simp only [u, one_smul, zero_add]
      rw [← hgp γ hγ 0, zero_add]
    have h2 : u 0 = (0, fderiv ℝ g 0) := by simp [u]
    show Φ (t, u 1) = Φ (t, u 0) + _
    rw [h1, h2, hΦp t γ hγ]
  have act := action H y hH hy ?_ ?_
  · have e0 : ∀ s, (y (0, s)).2 (fderiv ℝ y (0, s) (0, 1)).1 = fderiv ℝ g (s • γ) γ := by
      intro s
      have h1 : (fun s => y (0, s)) = u := funext fun s => h0 _
      have h2 := hs 0 s
      rw [h1] at h2
      have h3 : HasDerivAt (fun s : ℝ => s • γ) γ s := by simpa using (hasDerivAt_id s).smul_const γ
      have h4 : (fderiv ℝ y (0, s) (0, 1)).1 = γ := (fstD h2).unique h3
      rw [h4]
      have h5 : y (0, s) = u s := h0 _
      rw [h5]
    have e1 : ∀ s, (y (1, s)).2 (fderiv ℝ y (1, s) (0, 1)).1 =
        fderiv ℝ h (y (1, s)).1 (fderiv ℝ y (1, s) (0, 1)).1 := by
      intro s
      have h1 : y (1, s) ∈ graph (fderiv ℝ h) := by
        rw [← him]; exact ⟨u s, ⟨s • γ, rfl⟩, rfl⟩
      obtain ⟨q, hq⟩ := h1
      rw [← hq]
    have hcont : Continuous fun x : ℝ × ℝ => (y x).2 (fderiv ℝ y x (0, 1)).1 := by
      have h1 : Continuous (fderiv ℝ y) := hy.continuous_fderiv (by simp)
      exact (continuous_snd.comp hy.continuous).clm_apply (continuous_fst.comp (h1.clm_apply continuous_const))
    have i0 : (∫ s in (0:ℝ)..1, (y (0, s)).2 (fderiv ℝ y (0, s) (0, 1)).1) = g γ - g 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => g (s • γ))]
      · simp
      · intro s _
        rw [e0]
        have h3 : HasDerivAt (fun s : ℝ => s • γ) γ s := by simpa using (hasDerivAt_id s).smul_const γ
        exact ((hg.differentiable (by simp) (s • γ)).hasFDerivAt).comp_hasDerivAt s h3
      · exact (hcont.comp (Continuous.prodMk_right 0)).intervalIntegrable _ _
    have i1 : (∫ s in (0:ℝ)..1, (y (1, s)).2 (fderiv ℝ y (1, s) (0, 1)).1) = h (y (1, 1)).1 - h (y (1, 0)).1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => h (y (1, s)).1)]
      · intro s _
        rw [e1]
        exact ((hh.differentiable (by simp) (y (1, s)).1).hasFDerivAt).comp_hasDerivAt s (fstD (hs 1 s))
      · exact (hcont.comp (Continuous.prodMk_right 1)).intervalIntegrable _ _
    rw [i0, i1, hend 1] at act
    have := shift_const h hh γ (hhp γ hγ) (y (1, 0)).1 0
    rw [zero_add] at this
    rw [← this, ← act]
    rfl
  · rintro ⟨t, s⟩ w
    obtain ⟨X, hX, hX2⟩ := ham t (u s)
    have : X = fderiv ℝ y (t, s) (1, 0) := hX.unique (ht t s)
    rw [← this]
    exact hX2 w.1 w.2
  · intro t
    have h1 : fderiv ℝ y (t, 1) (1, 0) = fderiv ℝ y (t, 0) (1, 0) := by
      have h2 : (fun t => y (t, 1)) = fun t => y (t, 0) + (γ, 0) := funext hend
      have h3 := ht t 1
      rw [h2] at h3
      exact h3.unique ((ht t 0).add_const _)
    rw [h1, hend t]
    have h4 := hHp t γ hγ (y (t, 0)).1 (y (t, 0)).2
    have h5 : y (t, 0) + (γ, 0) = ((y (t, 0)).1 + γ, (y (t, 0)).2) := by
      ext <;> simp
    rw [h5, h4]

theorem backward (Γ : AddSubgroup E) (g h f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfp : ∀ γ ∈ Γ, ∀ q, f (q + γ) = f q) (hd : ∀ q, fderiv ℝ h q - fderiv ℝ g q = fderiv ℝ f q) :
    HamIsotopic Γ (fderiv ℝ g) (fderiv ℝ h) := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hfp' : ∀ γ ∈ Γ, ∀ q, fderiv ℝ f (q + γ) = fderiv ℝ f q := by
    intro γ hγ q
    have h1 : (fun q => f (q + γ)) = f := funext (hfp γ hγ)
    have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := q) γ
    rw [← h2, h1]
  refine ⟨fun x => - f x.2.1, fun x => (x.2.1, x.2.2 + x.1 • fderiv ℝ f x.2.1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hf.comp (contDiff_fst.comp contDiff_snd)).neg
  · exact (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).add
      (contDiff_fst.smul (hdf.comp (contDiff_fst.comp contDiff_snd))))
  · intro t γ hγ q p; simp [hfp γ hγ]
  · intro t γ hγ q p; simp [hfp' γ hγ]
  · intro z; simp
  · rintro t ⟨q, p⟩
    refine ⟨(0, fderiv ℝ f q), ?_, ?_⟩
    · refine (hasDerivAt_const t q).prodMk ?_
      simpa using ((hasDerivAt_id t).smul_const (fderiv ℝ f q)).const_add p
    · intro v ξ
      have h1 : HasFDerivAt (fun w : E × (E →L[ℝ] ℝ) => - f w.1)
          (-((fderiv ℝ f q).comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)))) (q, p + t • fderiv ℝ f q) :=
        (((hf.differentiable (by simp) q).hasFDerivAt).comp (q, p + t • fderiv ℝ f q) hasFDerivAt_fst).neg
      show fderiv ℝ (fun w : E × (E →L[ℝ] ℝ) => - f w.1) (q, p + t • fderiv ℝ f q) (v, ξ) = _
      rw [h1.fderiv]
      simp
  · ext ⟨q, p⟩
    simp only [graph, mem_image, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨q', rfl⟩, h1, h2⟩
      refine ⟨q', h1, ?_⟩
      rw [← h2, ← hd]; simp
    · rintro ⟨q', rfl, h2⟩
      refine ⟨_, ⟨q', rfl⟩, rfl, ?_⟩
      rw [← h2, ← hd]; simp

end HamTorus

theorem OMA.solution : type_of% @OMA.S_mo_282155_c2.main := by
  intro E _ _ _ Γ g h hg hh hgp hhp
  constructor
  · intro hi
    refine ⟨fun q => h q - g q, hh.sub hg, ?_, ?_⟩
    · intro γ hγ q
      have h1 := HamTorus.forward Γ g h hg hh hgp hhp hi γ hγ
      have h2 := HamTorus.shift_const h hh γ (hhp γ hγ) q 0
      have h3 := HamTorus.shift_const g hg γ (hgp γ hγ) q 0
      rw [zero_add] at h2 h3
      show h (q + γ) - g (q + γ) = h q - g q
      linarith
    · intro q
      exact (fderiv_fun_sub (hh.differentiable (by simp) q) (hg.differentiable (by simp) q)).symm
  · rintro ⟨f, hf, hfp, hd⟩
    exact HamTorus.backward Γ g h f hf hfp hd
