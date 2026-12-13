import OMAStatements.S_mo_247677
import Mathlib
-- Credit: @pankajarm

namespace OMA.X247677

theorem p3 (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
      let s : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, ω]]
      let t : Matrix (Fin 2) (Fin 2) ℂ :=
        ![![(2 * ω + 1) / 3, (1 - ω) / 3], ![2 * (1 - ω) / 3, (ω + 2) / 3]]
      s ^ 3 = 1 ∧ t ^ 3 = 1 ∧ s ≠ 1 ∧ t ≠ 1 ∧
      s * t * s = t * s * t ∧
      (∀ v : Fin 2 → ℂ, s.mulVec v = v ↔ v 1 = 0) ∧
      (∀ v : Fin 2 → ℂ, t.mulVec v = v ↔ v 1 = 2 * v 0) := by
  intro s t
  have hw1 : ω - 1 ≠ 0 := by
    intro h
    have : ω = 1 := by linear_combination h
    rw [this] at hω; norm_num at hω
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_succ, pow_succ, pow_one]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [s]
    linear_combination (ω - 1) * hω
  · rw [pow_succ, pow_succ, pow_one]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [t]
    · linear_combination (2 * ω / 3 - 2 / 3) * hω
    · linear_combination (1 / 3 - ω / 3) * hω
    · linear_combination (2 / 3 - 2 * ω / 3) * hω
    · linear_combination (ω / 3 - 1 / 3) * hω
  · intro h
    have := congrFun (congrFun h 1) 1
    simp [s] at this
    exact hw1 (by rw [this]; ring)
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [t] at this
    exact hw1 (by linear_combination -this)
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [s, t]
    · linear_combination (2 / 9 - 2 * ω / 9) * hω
    · linear_combination (ω / 9 - 1 / 9) * hω
    · linear_combination (2 * ω / 9 - 2 / 9) * hω
    · linear_combination (2 * ω / 9 - 2 / 9) * hω
  · intro v
    constructor
    · intro h
      have := congrFun h 1
      simp [s, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
      have h2 : (ω - 1) * v 1 = 0 := by linear_combination this
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 hw1
      · exact h3
    · intro h
      funext a; fin_cases a <;> simp [s, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]
  · intro v
    constructor
    · intro h
      have := congrFun h 0
      simp [t, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
      have h2 : (ω - 1) * (v 1 - 2 * v 0) = 0 := by linear_combination -3 * this
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 hw1
      · linear_combination h3
    · intro h
      funext a; fin_cases a <;> simp [t, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h] <;> ring

theorem p1 : ∀ (n : ℕ) (i j : Fin n), i ≠ j → ∀ (ζ : ℂ), ζ ≠ 0 →
      let s : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
        { toFun := fun x k => if k = i then ζ * x j else if k = j then ζ⁻¹ * x i else x k
          map_add' := fun x y => by
            ext k
            simp only [Pi.add_apply]
            split_ifs <;> simp [mul_add]
          map_smul' := fun c x => by
            ext k
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            split_ifs <;> simp [mul_left_comm] }
      s.comp s = LinearMap.id ∧
      (∀ x : Fin n → ℂ, s x = x ↔ x i = ζ * x j) := by
  intro n i j hij ζ hζ s
  constructor
  · apply LinearMap.ext; intro x; funext k
    simp only [s, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
    by_cases hk : k = i
    · subst hk; simp [hij.symm]; field_simp
    · by_cases hk2 : k = j
      · subst hk2; simp [hk]; field_simp
      · simp [hk, hk2]
  · intro x
    constructor
    · intro h
      have := congrFun h i
      simp only [s, LinearMap.coe_mk, AddHom.coe_mk, if_true] at this
      exact this.symm
    · intro h
      funext k
      simp only [s, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hk : k = i
      · subst hk; simp [h]
      · by_cases hk2 : k = j
        · subst hk2; simp [hk, h]; field_simp
        · simp [hk, hk2]

theorem p2 : ∀ (n : ℕ) (i : Fin n) (r : ℕ) (η : ℂ), η ^ r = 1 → η ≠ 1 →
      let t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
        { toFun := fun x k => if k = i then η * x i else x k
          map_add' := fun x y => by
            ext k
            simp only [Pi.add_apply]
            split_ifs <;> simp [mul_add]
          map_smul' := fun c x => by
            ext k
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            split_ifs <;> simp [mul_left_comm] }
      (t ^ r = 1) ∧
      (∀ x : Fin n → ℂ, t x = x ↔ x i = 0) := by
  intro n i r η hr hη t
  have key : ∀ m : ℕ, ∀ x : Fin n → ℂ, (t ^ m) x = fun k => if k = i then η ^ m * x i else x k := by
    intro m
    induction m with
    | zero =>
      intro x; funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    | succ m ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, ih]
      funext k
      simp only [t, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hk : k = i
      · subst hk; simp; ring
      · simp [hk]
  constructor
  · apply LinearMap.ext; intro x
    rw [key, hr]
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  · intro x
    constructor
    · intro h
      have := congrFun h i
      simp only [t, LinearMap.coe_mk, AddHom.coe_mk, if_true] at this
      have h2 : (η - 1) * x i = 0 := by linear_combination this
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd (by linear_combination h3) hη
      · exact h3
    · intro h
      funext k
      simp only [t, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hk : k = i
      · subst hk; simp [h]
      · simp [hk]

end OMA.X247677

theorem OMA.solution : type_of% @OMA.S_mo_247677.main :=
  ⟨OMA.X247677.p1, OMA.X247677.p2, OMA.X247677.p3⟩
