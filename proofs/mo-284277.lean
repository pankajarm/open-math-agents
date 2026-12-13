import OMAStatements.S_mo_284277
import Mathlib
-- Credit: @pankajarm

theorem OMA.x203w7_orth (n r : ℕ) (u : Circle) (v : Fin r → EuclideanSpace ℂ (Fin n))
    (hv : Orthonormal ℂ v) : Orthonormal ℂ (fun i => (u : ℂ) • v i) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · simp only
    rw [norm_smul, Circle.norm_coe, one_mul, hv.1 i]
  · simp only
    rw [inner_smul_left, inner_smul_right, hv.2 hij, mul_zero, mul_zero]

theorem OMA.x203w7_free (n r : ℕ) (hr : 1 ≤ r) (u : Circle)
    (v : Fin r → EuclideanSpace ℂ (Fin n)) (hv : Orthonormal ℂ v)
    (h : (fun i => (u : ℂ) • v i) = v) : u = 1 := by
  have h0 := congrFun h ⟨0, hr⟩
  have hne : v ⟨0, hr⟩ ≠ 0 := by
    intro hz
    have := hv.1 ⟨0, hr⟩
    rw [hz, norm_zero] at this
    exact zero_ne_one this
  have h1 : ((u : ℂ) - 1) • v ⟨0, hr⟩ = 0 := by
    rw [sub_smul, one_smul, h0, sub_self]
  rcases smul_eq_zero.mp h1 with h2 | h2
  · apply Subtype.ext
    simpa [sub_eq_zero] using h2
  · exact absurd h2 hne

noncomputable def OMA.x203w7_e (n : ℕ) :
    OMA.S_mo_284277.ComplexStiefel n 1 ≃ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 where
  toFun v := ⟨v.1 0, by simp [v.2.1 0]⟩
  invFun x := ⟨fun _ => x.1, by
    refine ⟨fun _ => by simp, fun i j h => (h (Subsingleton.elim i j)).elim⟩⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    simp only
    rw [Subsingleton.elim i 0]
  right_inv x := rfl

theorem OMA.solution : type_of% @OMA.S_mo_284277.main := by
  refine ⟨fun n r u v => OMA.x203w7_orth n r u v.1 v.2,
    fun n r hr u v h => OMA.x203w7_free n r hr u v.1 v.2 h, fun n => ⟨OMA.x203w7_e n, ?_⟩⟩
  intro u v
  rfl
