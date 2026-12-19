import OMAStatements.S_mo_209604
import Mathlib

namespace OMA.W3005.C

open OMA.S_mo_209604
open scoped ContDiff

theorem mem_sf {n r : ℕ} (f : Spacetime n → Spinor r) :
    f ∈ smoothFields n r ↔ ContDiff ℝ ∞ f := Iff.rfl

theorem dirac_smooth {n r : ℕ} (gamma : Fin (n + 1) → Spinor r →L[ℂ] Spinor r)
    (f : Spacetime n → Spinor r) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (diracValue gamma f) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.1 hf).2
  unfold diracValue
  apply ContDiff.sum
  intro i _
  have h1 : ContDiff ℝ ∞ (fun x => fderiv ℝ f x (axis i)) := hd.clm_apply contDiff_const
  exact ((gamma i).restrictScalars ℝ).contDiff.comp h1

theorem diff_of {n r : ℕ} (f : Spacetime n → Spinor r) (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ f := (contDiff_infty_iff_fderiv.1 hf).1

noncomputable def Dmap {n r : ℕ} (gamma : Fin (n + 1) → Spinor r →L[ℂ] Spinor r) :
    (smoothFields n r) →ₗ[ℂ] (smoothFields n r) where
  toFun f := ⟨diracValue gamma f.val, dirac_smooth gamma f.val f.2⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    have hf := diff_of f.val f.2
    have hg := diff_of g.val g.2
    have e : fderiv ℝ (f.val + g.val) x = fderiv ℝ f.val x + fderiv ℝ g.val x :=
      ((hf x).hasFDerivAt.add (hg x).hasFDerivAt).fderiv
    simp only [diracValue, Submodule.coe_add, Pi.add_apply, e, _root_.add_apply,
      map_add, Finset.sum_add_distrib]
  map_smul' c f := by
    apply Subtype.ext
    funext x
    have hf := diff_of f.val f.2
    have e : fderiv ℝ (c • f.val) x = c • fderiv ℝ f.val x :=
      ((hf x).hasFDerivAt.const_smul c).fderiv
    simp only [diracValue, Submodule.coe_smul, Pi.smul_apply, e, _root_.smul_apply,
      map_smul, Finset.smul_sum, RingHom.id_apply]

theorem Dmap_apply {n r : ℕ} (gamma : Fin (n + 1) → Spinor r →L[ℂ] Spinor r)
    (f : smoothFields n r) (x : Spacetime n) : (Dmap gamma f).val x = diracValue gamma f.val x :=
  rfl

theorem fd {n r : ℕ} (g g' : ℝ → ℝ) (hg : ∀ s, HasDerivAt g (g' s) s) (u : Spinor r)
    (x : Spacetime n) (v : Spacetime n) :
    fderiv ℝ (fun y : Spacetime n => g (y 0) • u) x v = (v 0 * g' (x 0)) • u := by
  have h1 : HasDerivAt (fun s => g s • u) (g' (x 0) • u) (x 0) := (hg _).smul_const u
  have h2 : HasFDerivAt (fun y : Spacetime n => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0) x :=
    hasFDerivAt_apply 0 x
  have h3 := h1.hasFDerivAt.comp x h2
  rw [show (fun y : Spacetime n => g (y 0) • u) = (fun s => g s • u) ∘ (fun y : Spacetime n => y 0)
    from rfl, h3.fderiv]
  simp [smul_smul]

theorem dirac_line {n r : ℕ} (gamma : Fin (n + 1) → Spinor r →L[ℂ] Spinor r)
    (g g' : ℝ → ℝ) (hg : ∀ s, HasDerivAt g (g' s) s) (u : Spinor r) (x : Spacetime n) :
    diracValue gamma (fun y : Spacetime n => g (y 0) • u) x = g' (x 0) • gamma 0 u := by
  unfold diracValue
  rw [Finset.sum_eq_single 0]
  · rw [fd g g' hg u x, ContinuousLinearMap.map_smul_of_tower]
    simp [axis]
  · intro i _ hi
    rw [fd g g' hg u x]
    have : axis i 0 = (0 : ℝ) := by
      simp only [axis]
      rw [if_neg (Ne.symm hi)]
    rw [this, zero_mul, zero_smul, map_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem aux :
    ∀ (n r : ℕ) (gamma : Fin (n + 1) → Spinor r →L[ℂ] Spinor r),
    CliffordRelations gamma →
    ∃ D : (smoothFields n r) →ₗ[ℂ] (smoothFields n r),
      (∀ f x, (D f).val x = diracValue gamma f.val x) ∧
      (∃ f, D (D f) ≠ 0) ∧
      ∃ δ : LinearMap.ker (D.comp D) →ₗ[ℂ] LinearMap.ker (D.comp D),
        (∀ f, (δ f).val = D f.val) ∧ LinearMap.range δ ≤ LinearMap.ker δ := by
  intro n r gamma hcl
  refine ⟨Dmap gamma, Dmap_apply gamma, ?_, ?_⟩
  · let w : Spinor r := fun _ => 1
    have hw : w ≠ 0 := by
      intro h
      have := congrFun h 0
      simp [w] at this
    have hsm : ContDiff ℝ ∞ (fun y : Spacetime n => (y 0) ^ 2 • w) :=
      ((contDiff_apply ℝ ℝ (0 : Fin (n + 1))).pow 2).smul contDiff_const
    refine ⟨⟨fun y => (y 0) ^ 2 • w, hsm⟩, ?_⟩
    intro h
    have h1 : (Dmap gamma ⟨fun y => (y 0) ^ 2 • w, hsm⟩).val =
        fun y : Spacetime n => (2 * y 0) • gamma 0 w := by
      funext y
      rw [Dmap_apply]
      exact dirac_line gamma (fun s => s ^ 2) (fun s => 2 * s)
        (fun s => by simpa using hasDerivAt_pow 2 s) w y
    have h2 := congrArg (fun F : smoothFields n r => F.val 0) h
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply] at h2
    rw [Dmap_apply] at h2
    have h3 : diracValue gamma (Dmap gamma ⟨fun y => (y 0) ^ 2 • w, hsm⟩).val 0 =
        (2 : ℝ) • gamma 0 (gamma 0 w) := by
      rw [h1]
      rw [dirac_line gamma (fun s => 2 * s) (fun _ => 2)
        (fun s => by simpa using (hasDerivAt_id s).const_mul 2) (gamma 0 w) 0]
    rw [h3] at h2
    have hc := hcl 0 0 w
    simp [metric] at hc
    apply hw
    rw [← hc, ← two_smul ℝ (gamma 0 (gamma 0 w))]
    exact h2
  · have hk : ∀ x ∈ LinearMap.ker ((Dmap gamma).comp (Dmap gamma)),
        Dmap gamma x ∈ LinearMap.ker ((Dmap gamma).comp (Dmap gamma)) := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [LinearMap.comp_apply] at hx ⊢
      rw [hx, map_zero]
    refine ⟨(Dmap gamma).restrict hk, fun f => rfl, ?_⟩
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    have hf := f.2
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at hf
    simp only [LinearMap.restrict_apply, ZeroMemClass.coe_zero]
    exact hf

end OMA.W3005.C

theorem OMA.solution : type_of% @OMA.S_mo_209604.main := OMA.W3005.C.aux
