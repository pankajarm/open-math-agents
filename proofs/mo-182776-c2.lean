import OMAStatements.S_mo_182776_c2
import Mathlib

namespace MS182776
open OMA.S_mo_182776_c2 Complex

variable {g : ℕ}

/-- ω(·, v) as a linear map -/
noncomputable def L (v : V g) : V g →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => form x v
      map_add' := fun x y => by
        simp only [form, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      map_smul' := fun a x => by
        simp only [form, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }

lemma L_apply (v x : V g) : L v x = form x v := rfl

lemma anti (x v : V g) : form v x = -form x v := by
  simp only [form, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma form_add (x y v : V g) : form (x + y) v = form x v + form y v := (L v).map_add x y

lemma dform (v x : V g) : HasFDerivAt (fun x => form x v) (L v) x := (L v).hasFDerivAt

lemma I0 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]

lemma form_per (γ δ : (Fin g → ℤ) × (Fin g → ℤ)) :
    form (per γ) (per δ) = (2 * Real.pi * I) ^ 2 * ((∑ j, (γ.1 j * δ.2 j - γ.2 j * δ.1 j) : ℤ) : ℂ) := by
  simp only [form, per]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma per_add (γ δ : (Fin g → ℤ) × (Fin g → ℤ)) : per (γ + δ) = per γ + per δ := by
  ext j <;> simp [per] <;> ring

theorem p0 : Function.Surjective (hol (g := g)) ∧
      ∀ x y : V g, hol x = hol y ↔ ∃ γ, y = x + per γ := by
  constructor
  · rintro ⟨a, b⟩
    refine ⟨(fun j => log (a j), fun j => log (b j)), ?_⟩
    ext j <;> simp [hol, exp_log]
  · intro x y
    constructor
    · intro h
      have h1 : ∀ j, ∃ n : ℤ, y.1 j = x.1 j + n * (2 * Real.pi * I) := fun j => by
        have := congrArg (fun z => ((z.1 j : ℂˣ) : ℂ)) h
        exact exp_eq_exp_iff_exists_int.1 this.symm
      have h2 : ∀ j, ∃ n : ℤ, y.2 j = x.2 j + n * (2 * Real.pi * I) := fun j => by
        have := congrArg (fun z => ((z.2 j : ℂˣ) : ℂ)) h
        exact exp_eq_exp_iff_exists_int.1 this.symm
      choose a ha using h1
      choose b hb using h2
      refine ⟨(a, b), ?_⟩
      ext j
      · simp [per, ha]; ring
      · simp [per, hb]; ring
    · rintro ⟨γ, rfl⟩
      ext j
      · simp only [hol, per, Units.val_mk0, Prod.fst_add, Pi.add_apply]
        exact exp_eq_exp_iff_exists_int.2 ⟨-γ.1 j, by push_cast; ring⟩
      · simp only [hol, per, Units.val_mk0, Prod.snd_add, Pi.add_apply]
        exact exp_eq_exp_iff_exists_int.2 ⟨-γ.2 j, by push_cast; ring⟩

/-- x ↦ exp(a ω(w, x)) -/
lemma dexp (a : ℂ) (w x : V g) : HasFDerivAt (fun x => exp (a * form w x))
    (exp (a * form w x) • (-a) • L w) x := by
  have e : (fun x : V g => exp (a * form w x)) = fun x => exp (((-a) • L w) x) := by
    funext x
    congr 1
    rw [anti x w, ContinuousLinearMap.smul_apply, L_apply, smul_eq_mul]
    ring
  have h := ((-a) • L w).hasFDerivAt (x := x)
  have h2 := h.cexp
  have e' : exp (a * form w x) = exp (((-a) • L w) x) := congrFun e x
  rw [e, e']
  exact h2

noncomputable def fac (k : ℤ) (γ : (Fin g → ℤ) × (Fin g → ℤ)) (x : V g) : ℂ :=
  exp (Real.pi * I * ((k * ∑ j, γ.1 j * γ.2 j : ℤ) : ℂ)) *
    exp (-((k : ℂ) / (2 * Real.pi * I)) / 2 * form (per γ) x)

lemma fac_ok (k : ℤ) : IsFactor (g := g) ((k : ℂ) / (2 * Real.pi * I)) (fac k) := by
  have hd : ∀ γ x, HasFDerivAt (fac (g := g) k γ) _ x := fun γ x =>
    (dexp (-((k : ℂ) / (2 * Real.pi * I)) / 2) (per γ) x).const_mul
      (exp (Real.pi * I * ((k * ∑ j, γ.1 j * γ.2 j : ℤ) : ℂ)))
  refine ⟨fun γ x => mul_ne_zero (exp_ne_zero _) (exp_ne_zero _),
    fun γ x => (hd γ x).differentiableAt, fun γ δ x => ?_, fun γ x v => ?_⟩
  · simp only [fac]
    rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, exp_eq_exp_iff_exists_int]
    have h1 : form (per γ) (x + per δ) = form (per γ) x + form (per γ) (per δ) := by
      rw [anti (x + per δ), anti x, anti (per δ), form_add]; ring
    refine ⟨k * ∑ j, γ.1 j * δ.2 j, ?_⟩
    rw [per_add, form_add, h1, form_per]
    have h2 : ((∑ j, (γ + δ).1 j * (γ + δ).2 j : ℤ)) = (∑ j, γ.1 j * γ.2 j) + (∑ j, δ.1 j * δ.2 j) +
        (∑ j, γ.1 j * δ.2 j) + ∑ j, γ.2 j * δ.1 j := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp; ring
    rw [h2, Finset.sum_sub_distrib]
    have h0 := I0
    have hpi : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hI := I_ne_zero
    push_cast
    field_simp
    ring
  · rw [(hd γ x).fderiv]
    simp only [ContinuousLinearMap.smul_apply, L_apply, smul_eq_mul, fac]
    rw [anti (per γ) v]
    ring

lemma factor_form {c : ℂ} {e : (Fin g → ℤ) × (Fin g → ℤ) → V g → ℂ} (h : IsFactor c e)
    (γ : (Fin g → ℤ) × (Fin g → ℤ)) (x : V g) :
    e γ x = e γ 0 * exp (-(c / 2) * form (per γ) x) := by
  obtain ⟨-, hd, -, h4⟩ := h
  have hF : ∀ x, HasFDerivAt (fun x => e γ x * exp (c / 2 * form (per γ) x)) (0 : V g →L[ℂ] ℂ) x := by
    intro x
    refine ((hd γ x).hasFDerivAt.mul (dexp (c / 2) (per γ) x)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, L_apply, smul_eq_mul,
      ContinuousLinearMap.zero_apply, h4]
    rw [anti (per γ) v]
    ring
  have hc := is_const_of_fderiv_eq_zero (𝕜 := ℂ) (fun x => (hF x).differentiableAt)
    (fun x => (hF x).fderiv) x 0
  have h0 : form (per γ) (0 : V g) = 0 := by simp [form]
  simp only [h0, mul_zero, exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← exp_add]
  simp

theorem p1 (hg : 0 < g) (c : ℂ) : (∃ e : (Fin g → ℤ) × (Fin g → ℤ) → V g → ℂ, IsFactor c e) ↔
      ∃ k : ℤ, c = k / (2 * Real.pi * I) := by
  constructor
  · rintro ⟨e, h⟩
    let o : Fin g := ⟨0, hg⟩
    let γ : (Fin g → ℤ) × (Fin g → ℤ) := (Pi.single o 1, 0)
    let δ : (Fin g → ℤ) × (Fin g → ℤ) := (0, Pi.single o 1)
    have h1 := h.2.2.1 γ δ 0
    have h2 := h.2.2.1 δ γ 0
    rw [add_comm δ γ, h1, zero_add, zero_add, factor_form h γ (per δ), factor_form h δ (per γ),
      anti (per γ) (per δ)] at h2
    have hf : form (per γ) (per δ) = (2 * Real.pi * I) ^ 2 := by
      rw [form_per]
      have : (∑ j, (γ.1 j * δ.2 j - γ.2 j * δ.1 j) : ℤ) = 1 := by
        simp [γ, δ, Pi.single_apply]
      rw [this]; simp
    have n1 := h.1 γ 0
    have n2 := h.1 δ 0
    have h3 : exp (-(c / 2) * form (per γ) (per δ)) = exp (-(c / 2) * -form (per γ) (per δ)) := by
      apply mul_left_cancel₀ (mul_ne_zero n1 n2)
      linear_combination h2
    rw [hf, exp_eq_exp_iff_exists_int] at h3
    obtain ⟨n, hn⟩ := h3
    refine ⟨-n, ?_⟩
    rw [eq_div_iff I0]
    apply mul_right_cancel₀ I0
    push_cast
    linear_combination -hn
  · rintro ⟨k, rfl⟩
    exact ⟨fac k, fac_ok k⟩

theorem p2 (c : ℂ) (e : (Fin g → ℤ) × (Fin g → ℤ) → V g → ℂ) (h : IsFactor c e)
      (s : V g → ℂ) (hs : Differentiable ℂ s) (hq : ∀ γ x, s (x + per γ) = e γ x * s x)
      (γ : (Fin g → ℤ) × (Fin g → ℤ)) (x v : V g) :
      nabla c s (x + per γ) v = e γ x * nabla c s x v := by
  have h1 : fderiv ℂ s (x + per γ) = e γ x • fderiv ℂ s x + s x • fderiv ℂ (e γ) x := by
    rw [← fderiv_comp_add_right]
    have : (fun y => s (y + per γ)) = fun y => e γ y * s y := funext (hq γ)
    rw [this]
    exact ((h.2.1 γ x).hasFDerivAt.mul (hs x).hasFDerivAt).fderiv
  simp only [nabla]
  rw [h1, hq, form_add]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, h.2.2.2]
  ring

theorem p3 (c : ℂ) (s : V g → ℂ) (hs : ContDiff ℂ 2 s) (x u v : V g) :
      nabla c (fun y => nabla c s y v) x u - nabla c (fun y => nabla c s y u) x v =
        c * form u v * s x := by
  have hd : Differentiable ℂ s := hs.differentiable (by norm_num)
  have hd2 : Differentiable ℂ (fderiv ℂ s) :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have key : ∀ v u : V g, fderiv ℂ (fun y => nabla c s y v) x u =
      fderiv ℂ (fderiv ℂ s) x u v + c / 2 * (form x v * fderiv ℂ s x u + s x * form u v) := by
    intro v u
    have a1 : HasFDerivAt (fun y => fderiv ℂ s y v)
        ((ContinuousLinearMap.apply ℂ ℂ v).comp (fderiv ℂ (fderiv ℂ s) x)) x :=
      (ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp x (hd2 x).hasFDerivAt
    have a2 := ((dform v x).const_mul (c / 2)).mul (hd x).hasFDerivAt
    have a3 := a1.add a2
    have a4 : fderiv ℂ (fun y => nabla c s y v) x = _ := a3.fderiv
    rw [a4]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, L_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    ring
  have sym : fderiv ℂ (fderiv ℂ s) x u v = fderiv ℂ (fderiv ℂ s) x v u :=
    (hs.contDiffAt.isSymmSndFDerivAt (by simp)) u v
  have e1 : nabla c (fun y => nabla c s y v) x u = fderiv ℂ (fun y => nabla c s y v) x u +
    c / 2 * form x u * nabla c s x v := rfl
  have e2 : nabla c (fun y => nabla c s y u) x v = fderiv ℂ (fun y => nabla c s y u) x v +
    c / 2 * form x v * nabla c s x u := rfl
  rw [e1, e2, key, key, sym]
  simp only [nabla]
  rw [anti u v]
  ring

end MS182776

theorem OMA.solution : type_of% @OMA.S_mo_182776_c2.main := fun _ =>
  ⟨MS182776.p0, MS182776.p1, MS182776.p2, MS182776.p3⟩
