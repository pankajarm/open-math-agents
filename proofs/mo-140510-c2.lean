import OMAStatements.S_mo_140510_c2
import Mathlib

namespace CartanPull
open OMA.S_mo_140510_c2

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (μ : V [⋀^Fin 2]→L[ℝ] ℝ)

lemma add_left (a b c : V) : μ ![a + b, c] = μ ![a, c] + μ ![b, c] := by
  have l : ∀ p q r : V, Function.update ![p, q] 0 r = ![r, q] := by
    intro p q r; ext i; fin_cases i <;> simp
  have := μ.map_update_add ![a, c] 0 a b
  rwa [l, l, l] at this

lemma swap (a b : V) : μ ![a, b] = - μ ![b, a] := by
  have := μ.toAlternatingMap.map_swap ![b, a] (show (0 : Fin 2) ≠ 1 by decide)
  have e : (![b, a] ∘ Equiv.swap (0 : Fin 2) 1) = ![a, b] := by
    ext i; fin_cases i <;> simp
  rw [e] at this
  exact this

lemma neg_left (a c : V) : μ ![-a, c] = - μ ![a, c] := by
  have := add_left μ a (-a) c
  rw [add_neg_cancel] at this
  have h0 : μ ![0, c] = 0 := μ.map_coord_zero 0 rfl
  rw [h0] at this; linarith

lemma sub_left (a b c : V) : μ ![a - b, c] = μ ![a, c] - μ ![b, c] := by
  rw [sub_eq_add_neg, add_left, neg_left]; ring

lemma diff_pull {φ : E → E →L[ℝ] V} {x : E} (h : DifferentiableAt ℝ φ x) :
    DifferentiableAt ℝ (pull μ φ) x :=
  (differentiableAt_const μ).continuousAlternatingMapCompContinuousLinearMap h

lemma pull_apply (φ : E → E →L[ℝ] V) (x a b : E) : pull μ φ x ![a, b] = μ ![φ x a, φ x b] := by
  unfold pull
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; ext i; fin_cases i <;> rfl

lemma fderiv_pull {φ : E → E →L[ℝ] V} {x : E} (h : DifferentiableAt ℝ φ x) (t a b : E) :
    fderiv ℝ (fun y => pull μ φ y ![a, b]) x t = μ ![fderiv ℝ φ x t a, φ x b] + μ ![φ x a, fderiv ℝ φ x t b] := by
  have ha := h.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  have hb := h.hasFDerivAt.clm_apply (hasFDerivAt_const b x)
  have hp : HasFDerivAt (fun y => (![φ y a, φ y b] : Fin 2 → V))
      (ContinuousLinearMap.pi ![(fderiv ℝ φ x).flip a, (fderiv ℝ φ x).flip b]) x := by
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · exact ha.congr_fderiv (by ext; simp)
    · exact hb.congr_fderiv (by ext; simp)
  have h2 := (μ.toContinuousMultilinearMap.hasFDerivAt ![φ x a, φ x b]).comp x hp
  have e : (fun y => pull μ φ y ![a, b]) =
      (⇑μ.toContinuousMultilinearMap ∘ fun y => (![φ y a, φ y b] : Fin 2 → V)) := by
    funext y; exact pull_apply μ φ y a b
  rw [e, h2.fderiv]
  have l1 : ∀ p q r : V, Function.update ![p, q] 0 r = ![r, q] := by
    intro p q r; ext i; fin_cases i <;> simp
  have l2 : ∀ p q r : V, Function.update ![p, q] 1 r = ![p, r] := by
    intro p q r; ext i; fin_cases i <;> simp
  simpa [ContinuousMultilinearMap.linearDeriv_apply, Fin.sum_univ_two, l1, l2] using add_comm _ _

theorem formula (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (hμ : IsCocycle B μ) {φ : E → E →L[ℝ] V} {x : E}
    (h : DifferentiableAt ℝ φ x) (u v w : E) :
    extDeriv (pull μ φ) x ![u, v, w] = contr B μ φ x u v w := by
  rw [extDeriv_apply (diff_pull μ h), Fin.sum_univ_three]
  have r0 : Fin.removeNth 0 ![u, v, w] = ![v, w] := by ext i; fin_cases i <;> rfl
  have r1 : Fin.removeNth 1 ![u, v, w] = ![u, w] := by ext i; fin_cases i <;> rfl
  have r2 : Fin.removeNth 2 ![u, v, w] = ![u, v] := by ext i; fin_cases i <;> rfl
  have hc := hμ (φ x u) (φ x v) (φ x w)
  simp only [r0, r1, r2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [fderiv_pull μ h, fderiv_pull μ h, fderiv_pull μ h]
  unfold contr curv
  simp only [add_left, sub_left]
  rw [swap μ (φ x v) (fderiv ℝ φ x u w), swap μ (φ x u) (fderiv ℝ φ x v w),
    swap μ (φ x u) (fderiv ℝ φ x w v)]
  norm_num
  linarith

theorem closed_iff (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (hμ : IsCocycle B μ) {φ : E → E →L[ℝ] V}
    (h : Differentiable ℝ φ) :
    extDeriv (pull μ φ) = 0 ↔ ∀ x u v w, contr B μ φ x u v w = 0 := by
  constructor
  · intro h0 x u v w
    rw [← formula μ B hμ (h x), h0]; rfl
  · intro h0
    funext x; ext m
    have e : m = ![m 0, m 1, m 2] := by ext i; fin_cases i <;> rfl
    rw [e, formula μ B hμ (h x), h0]; rfl

end

section example3
abbrev W := Fin 3 → ℝ

/-- The form `dx ∧ dy`. -/
noncomputable def m0 : W [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  (Matrix.detRowAlternating (n := Fin 2) (R := ℝ) : (Fin 2 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ).compLinearMap
    (LinearMap.funLeft ℝ ℝ (![0, 1] : Fin 2 → Fin 3))

lemma m0_apply (a b : W) : m0 ![a, b] = a 0 * b 1 - a 1 * b 0 := by
  have e := Matrix.det_fin_two (Matrix.of fun i j : Fin 2 => (![a, b] : Fin 2 → W) i ((![0, 1] : Fin 2 → Fin 3) j))
  refine Eq.trans (b := _) rfl (e.trans ?_)
  simp

noncomputable def m : W [⋀^Fin 2]→L[ℝ] ℝ :=
  { toContinuousMultilinearMap := ⟨m0.toMultilinearMap, by
      change Continuous fun v : Fin 2 → W => Matrix.det (fun i j => v i ((![0, 1] : Fin 2 → Fin 3) j))
      apply Continuous.matrix_det
      fun_prop⟩
    map_eq_zero_of_eq' := m0.map_eq_zero_of_eq' }

lemma m_apply (a b : W) : m ![a, b] = a 0 * b 1 - a 1 * b 0 := m0_apply a b

/-- The projection to the first axis. -/
noncomputable def P : W →L[ℝ] W :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).smulRight (Pi.single 0 1)

lemma P_apply (v : W) (i : Fin 3) : P v i = if i = 0 then v 0 else 0 := by
  simp [P, Pi.single_apply]

noncomputable def ph (x : W) : W →L[ℝ] W := ContinuousLinearMap.id ℝ W + (Real.exp (x 2) - 1) • P

lemma ph_apply (x v : W) (i : Fin 3) : ph x v i = if i = 0 then Real.exp (x 2) * v 0 else v i := by
  simp only [ph, add_apply, smul_apply, Pi.add_apply,
    Pi.smul_apply, P_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · simp

lemma ph_deriv (x : W) : HasFDerivAt ph
    ((Real.exp (x 2) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)).smulRight P) x := by
  have h1 : HasFDerivAt (fun y : W => y 2) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) x :=
    hasFDerivAt_apply 2 x
  exact ((h1.exp.sub_const 1).smul_const P).const_add _

lemma fderiv_ph (x u v : W) (i : Fin 3) :
    fderiv ℝ ph x u v i = Real.exp (x 2) * u 2 * (if i = 0 then v 0 else 0) := by
  rw [(ph_deriv x).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, Pi.smul_apply, P_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

lemma ph_bij (x : W) : Function.Bijective (ph x) := by
  have he := Real.exp_ne_zero (x 2)
  constructor
  · intro a b h
    have h' : ∀ i, ph x a i = ph x b i := fun i => by rw [h]
    simp only [ph_apply] at h'
    ext i
    have := h' i
    split_ifs at this with hi
    · subst hi; exact mul_left_cancel₀ he this
    · exact this
  · intro b
    refine ⟨fun i => if i = 0 then (Real.exp (x 2))⁻¹ * b 0 else b i, ?_⟩
    ext i
    rw [ph_apply]
    by_cases hi : i = 0
    · subst hi; simp [he]
    · simp [hi]

lemma m_cocycle : IsCocycle (0 : W →ₗ[ℝ] W →ₗ[ℝ] W) m := by
  intro a b c; simp [m_apply]

lemma not_closed (x : W) : extDeriv (pull m ph) x ≠ 0 := by
  intro h0
  have h := formula m 0 m_cocycle (ph_deriv x).differentiableAt (Pi.single 2 1) (Pi.single 0 1) (Pi.single 1 1)
  rw [h0] at h
  unfold contr curv at h
  simp [m_apply, ph_apply, fderiv_ph] at h
  exact Real.exp_ne_zero _ h.symm

end example3
end CartanPull

open CartanPull OMA.S_mo_140510_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_140510_c2.main := by
  refine ⟨fun E V _ _ _ _ B μ φ _ hμ => ⟨fun x hx u v w => formula μ B hμ hx u v w, fun hφ =>
    ⟨closed_iff μ B hμ hφ, fun hK => (closed_iff μ B hμ hφ).2 fun x u v w => ?_⟩⟩,
    0, m, ph, ⟨by simp, by simp⟩, m_cocycle, fun x => (ph_deriv x).differentiableAt, ph_bij, not_closed⟩
  have h0 : ∀ c : V, μ ![0, c] = 0 := fun c => μ.map_coord_zero 0 rfl
  simp [contr, hK, h0]
