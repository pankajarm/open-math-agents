import OMAStatements.S_mo_290277
import Mathlib
-- Credit: @pankajarm

namespace OMA.X290277

open OMA.S_mo_290277

theorem part1 (a b : ℝ) (ha : a ≠ 0) :
      (∀ c d : ℝ, c ≠ 0 → ∀ z, act a b (act c d z) = act (a*c) (a*d+b) z) ∧
      (∀ z, act 1 0 z = z ∧ act a⁻¹ (-b/a) (act a b z) = z) ∧
      ((∀ z, act a b z = z) → a = 1 ∧ b = 0) ∧
      (∀ u v, omega (act a 0 u) (act a 0 v) = omega u v) ∧
      (∀ z, J (act a b z) = ((J z).1 + (b/a)*(J z).2,(J z).2/a)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c d hc z
    simp only [act, Prod.mk.injEq, and_true]
    constructor
    · ring
    · field_simp
  · intro z
    simp only [act]
    refine ⟨by simp, ?_⟩
    ext <;> simp
    · field_simp; ring
    · field_simp
  · intro h
    have h1 := h ((0, 1), (0, 0))
    simp only [act, Prod.mk.injEq] at h1
    obtain ⟨⟨h2, h3⟩, -⟩ := h1
    refine ⟨?_, by simpa using h2⟩
    have : (1:ℝ) / a = 1 := h3
    field_simp at this
    exact this.symm
  · intro u v
    simp only [omega, act]
    field_simp
    ring
  · intro z
    simp only [J, act, Prod.mk.injEq]
    constructor
    · field_simp
    · trivial

theorem part2 (r s : ℝ) (z u : Phase) :
      let X : Phase := ((r*z.1.1+s,-r*z.1.2),(0,0))
      HasDerivAt (fun t : ℝ => act (1+t*r) (t*s) z) X 0 ∧
      HasDerivAt (fun t : ℝ => r*(J (z + t • u)).1 + s*(J (z + t • u)).2)
        (omega X u) 0 := by
  intro X
  constructor
  · simp only [act, X]
    refine HasDerivAt.prodMk (HasDerivAt.prodMk ?_ ?_) (hasDerivAt_const _ _)
    · have h1 : HasDerivAt (fun t : ℝ => (1 + t * r) * z.1.1 + t * s) ((0 + 1 * r) * z.1.1 + 1 * s) 0 :=
        (((hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_id (0:ℝ)).mul_const r)).mul_const z.1.1).add
          ((hasDerivAt_id (0:ℝ)).mul_const s)
      refine h1.congr_deriv ?_
      ring
    · have h0 : HasDerivAt (fun t : ℝ => 1 + t * r) (0 + 1 * r) 0 :=
        (hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_id (0:ℝ)).mul_const r)
      have h1 := (hasDerivAt_const (0:ℝ) z.1.2).div h0 (by simp)
      refine h1.congr_deriv ?_
      simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, one_pow, div_one, zero_sub]
      ring
  · simp only [J, X, omega, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hx : HasDerivAt (fun t : ℝ => z.1.1 + t * u.1.1) (0 + 1 * u.1.1) 0 :=
      (hasDerivAt_const _ _).add ((hasDerivAt_id (0:ℝ)).mul_const _)
    have hy : HasDerivAt (fun t : ℝ => z.1.2 + t * u.1.2) (0 + 1 * u.1.2) 0 :=
      (hasDerivAt_const _ _).add ((hasDerivAt_id (0:ℝ)).mul_const _)
    have h := ((hx.mul hy).const_mul r).add (hy.const_mul s)
    refine h.congr_deriv ?_
    ring

theorem part3 (z : Phase) (hz : z.1.2 ≠ 0) :
      let u := gradient (fun p => (J p).1) z
      let v := gradient (fun p => (J p).2) z
      independent u v ∧ omega u v = z.1.2 := by
  intro u v
  have hu : u = ((z.1.2, z.1.1), (0, 0)) := by
    simp only [u, S_mo_290277.gradient, J]
    ext <;> simp
  have hv : v = ((0, 1), (0, 0)) := by
    simp only [v, S_mo_290277.gradient, J]
    ext <;> simp
  rw [hu, hv]
  constructor
  · intro r s h
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero, mul_zero, add_zero, mul_one] at h
    obtain ⟨⟨h1, h2⟩, -⟩ := h
    have hr : r = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h hz
    subst hr
    simpa using h2
  · simp [omega]

theorem grad_snd (F : ℝ × ℝ → ℝ) (z : Phase) :
    (S_mo_290277.gradient (F ∘ J) z).2 = (0, 0) := by
  simp [S_mo_290277.gradient, J, Function.comp]

theorem part4 (F G : ℝ × ℝ → ℝ) (z : Phase) :
      let u := gradient (F ∘ J) z
      let v := gradient (G ∘ J) z
      omega u v = 0 → ¬ independent u v := by
  intro u v h hind
  have hu : u.2 = (0, 0) := grad_snd F z
  have hv : v.2 = (0, 0) := grad_snd G z
  obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩ := u
  obtain ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩ := v
  simp only [Prod.mk.injEq] at hu hv
  obtain ⟨rfl, rfl⟩ := hu
  obtain ⟨rfl, rfl⟩ := hv
  simp only [omega] at h
  by_cases h1 : v1 = 0 ∧ u1 = 0
  · obtain ⟨rfl, rfl⟩ := h1
    by_cases h2 : v2 = 0 ∧ u2 = 0
    · obtain ⟨rfl, rfl⟩ := h2
      have := hind 1 0 (by ext <;> simp)
      exact one_ne_zero this.1
    · have := hind v2 (-u2) (by ext <;> simp <;> ring)
      exact h2 ⟨this.1, neg_eq_zero.mp this.2⟩
  · have := hind v1 (-u1) (by ext <;> simp <;> linarith)
    exact h1 ⟨this.1, neg_eq_zero.mp this.2⟩

end OMA.X290277

theorem OMA.solution : type_of% @OMA.S_mo_290277.main :=
  ⟨OMA.X290277.part1, OMA.X290277.part2, OMA.X290277.part3, OMA.X290277.part4⟩
