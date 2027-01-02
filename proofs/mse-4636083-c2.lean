import OMAStatements.S_mse_4636083_c2
import Mathlib

namespace OMA.P_mse_4636083_c2

open Polynomial

noncomputable def phi (f : ℚ[X] →+* ℚ[X]) : ℚ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp f

theorem hphi (f : ℚ[X] →+* ℚ[X]) (hf : Function.Injective f) :
    nonZeroDivisors ℚ[X] ≤ (nonZeroDivisors (RatFunc ℚ)).comap (phi f) := by
  intro p hp
  simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero] at hp ⊢
  exact RatFunc.algebraMap_ne_zero (fun h => hp (hf (by simpa using h)))

noncomputable def sq : ℚ[X] →+* ℚ[X] := (expand ℚ 2).toRingHom
noncomputable def ng : ℚ[X] →+* ℚ[X] := (aeval (-Polynomial.X : ℚ[X])).toRingHom

theorem sq_inj : Function.Injective sq := expand_injective (by norm_num)

theorem ng_inj : Function.Injective ng := by
  have key : ∀ r : ℚ[X], ng (ng r) = r := by
    intro r
    have : ng.comp ng = RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · intro a; simp [ng]
      · simp [ng]
    exact congrArg (fun f => f r) this
  intro p q h
  rw [← key p, ← key q, h]

noncomputable def σ : RatFunc ℚ →+* RatFunc ℚ := RatFunc.liftRingHom (phi sq) (hphi sq sq_inj)
noncomputable def τ : RatFunc ℚ →+* RatFunc ℚ := RatFunc.liftRingHom (phi ng) (hphi ng ng_inj)

theorem τσ : τ.comp σ = σ := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X])
  apply Polynomial.ringHom_ext
  · intro a; simp [σ, τ, phi, sq, ng]
  · simp [σ, τ, phi, sq, ng]

theorem not_surj : ∀ a, σ a ≠ RatFunc.X := by
  intro a h
  have h1 : τ (σ a) = σ a := congrArg (fun f => f a) τσ
  rw [h] at h1
  have h2 : τ RatFunc.X = -RatFunc.X := by
    simp [τ, phi, ng, ← RatFunc.algebraMap_X]
  rw [h2] at h1
  have : (2 : RatFunc ℚ) * RatFunc.X = 0 := by linear_combination -h1
  simp [RatFunc.X_ne_zero] at this

theorem slpart : ∀ n : ℕ, 2 ≤ n →
      ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin n) (RatFunc ℚ)),
        H < ⊤ ∧ Nonempty (H ≃* Matrix.SpecialLinearGroup (Fin n) (RatFunc ℚ)) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let m' : Matrix.SpecialLinearGroup (Fin (m + 2)) (RatFunc ℚ) →*
      Matrix.SpecialLinearGroup (Fin (m + 2)) (RatFunc ℚ) := Matrix.SpecialLinearGroup.map σ
  have minj : Function.Injective m' := by
    intro g k e
    ext i j
    exact σ.injective (by simpa [m'] using congrArg (fun g : Matrix.SpecialLinearGroup (Fin (m + 2)) (RatFunc ℚ) => g.1 i j) e)
  refine ⟨m'.range, lt_top_iff_ne_top.2 fun h => ?_, ⟨(MonoidHom.ofInjective minj).symm⟩⟩
  let d : Matrix.SpecialLinearGroup (Fin (m + 2)) (RatFunc ℚ) :=
    ⟨Matrix.transvection 0 1 RatFunc.X, Matrix.det_transvection_of_ne 0 1 (by simp) _⟩
  obtain ⟨g, e⟩ := h ▸ Subgroup.mem_top d
  have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin (m + 2)) (RatFunc ℚ) => g.1 0 1) e
  exact not_surj _ (by simpa [m', d, Matrix.transvection, Matrix.one_apply] using this)

open Matrix GeneralLinearGroup
theorem glpart : ∀ n : ℕ, 2 ≤ n →
      ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ),
        H < ⊤ ∧ Nonempty (H ≃* Matrix.GeneralLinearGroup (Fin n) ℚ) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let φ : GL (Fin (m + 2)) ℚ →* GL (Fin (m + 2)) ℚ :=
    MonoidHom.mk' (fun g => mkOfDetNeZero (g.1.det ^ 2 • g.1) (by simp [g.det_ne_zero]))
    fun g k => Units.ext (by simp [mkOfDetNeZero, det_mul, smul_smul, mul_pow, mul_comm])
  have h3 : ∀ g, (φ g).1.det = g.1.det ^ (2 * (m + 2) + 1) := fun g => by
    simp [φ, mkOfDetNeZero]; ring
  have hinj : Function.Injective φ := by
    intro g k e
    have d : g.1.det = k.1.det :=
      (Odd.pow_inj (by exact ⟨m + 2, by ring⟩ : Odd (2 * (m + 2) + 1))).1 ((h3 g).symm.trans (e ▸ h3 k))
    apply Units.ext
    have := congrArg Units.val e
    simp only [φ, MonoidHom.mk'_apply, mkOfDetNeZero, d, val_mk'] at this
    exact smul_right_injective _ (pow_ne_zero 2 k.det_ne_zero) this
  refine ⟨φ.range, lt_top_iff_ne_top.2 fun h => ?_, ⟨(MonoidHom.ofInjective hinj).symm⟩⟩
  let D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℚ := Matrix.diagonal (fun i => if i = 0 then 2 else 1)
  have hD : D.det = 2 := by simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
  obtain ⟨g, e⟩ := h ▸ Subgroup.mem_top (mkOfDetNeZero D (by simp [hD]))
  have e2 : g.1.det ^ (2 * (m + 2) + 1) = 2 := by
    rw [← h3, e]; simpa [mkOfDetNeZero] using hD
  have v := congrArg (padicValRat 2) e2
  have t := padicValRat.self (p := 2) one_lt_two
  rw [padicValRat.pow _] at v
  simp only [Nat.cast_ofNat] at t
  rw [t] at v
  have := Int.eq_one_of_mul_eq_one_right (by positivity) v
  omega


end OMA.P_mse_4636083_c2

theorem OMA.solution : type_of% @OMA.S_mse_4636083_c2.main :=
  ⟨⟨ℚ, inferInstance, inferInstance, 2, le_rfl, OMA.P_mse_4636083_c2.glpart 2 le_rfl⟩,
    OMA.P_mse_4636083_c2.glpart, OMA.P_mse_4636083_c2.slpart⟩
