import OMAStatements.S_mo_203763_c2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Lifting

open OMA.S_mo_203763_c2

theorem OMA.solution : type_of% @OMA.S_mo_203763_c2.main := by
  intro q η
  let p : Pieces q → Circle := Sum.elim Prod.fst (fun c => (η.symm c.1).1)
  have hp : Continuous p := by
    apply continuous_sum_dom.2
    exact ⟨continuous_fst, continuous_fst.comp (η.symm.continuous.comp continuous_fst)⟩
  have hs : ∀ a b, seam η a b → p a = p b := by
    rintro a b ⟨u, rfl, rfl⟩
    exact congrArg Prod.fst (η.symm_apply_apply u).symm
  let r : C(Complement η, Circle) := ⟨Quot.lift p hs, continuous_quot_lift hs hp⟩
  have hr (z : Circle) : r (core η z) = z := rfl
  refine ⟨?_, ⟨r, hr⟩, ?_⟩
  · exact continuous_quot_mk.comp
      (continuous_inl.comp (continuous_id.prodMk continuous_const))
  · intro X _ _ _ i
    rintro ⟨F, hF⟩
    let f := r.comp F
    have hf (z : Circle) : f (i z) = z := by
      change r (F (i z)) = z
      rw [hF, hr]
    obtain ⟨L, ⟨h₀, he⟩, _⟩ :=
      Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (i 1) 0
        (Circle.exp_zero.trans (hf 1).symm)
    have h : (fun t => L (i (Circle.exp t))) = id := by
      apply Circle.isCoveringMap_exp.eq_of_comp_eq
        (L.continuous.comp (i.continuous.comp Circle.exp.continuous)) continuous_id _ (0 : ℝ)
      · simp [h₀]
      · funext t
        exact (congrFun he (i (Circle.exp t))).trans (hf _)
    have hπ : L (i (Circle.exp (2 * Real.pi))) = 2 * Real.pi := congrFun h _
    rw [Circle.exp_two_pi, h₀] at hπ
    exact (mul_pos (show (0 : ℝ) < 2 by norm_num) Real.pi_pos).ne hπ
