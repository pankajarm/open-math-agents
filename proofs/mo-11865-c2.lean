import OMAStatements.S_mo_11865_c2
import Mathlib

namespace W11865c2

open OMA.S_mo_11865_c2

variable {X : Type} {H : X → Type} [∀ x, NormedAddCommGroup (H x)]
    [∀ x, InnerProductSpace ℂ (H x)] [DecidableEq X]

theorem fiber_bound (T : lp H 2 →L[ℂ] lp H 2) (x : X) (v : H x) :
    ‖fiber T x v‖ ≤ ‖T‖ * ‖v‖ := by
  unfold fiber
  calc ‖T (lp.single 2 x v) x‖ ≤ ‖T (lp.single 2 x v)‖ :=
        lp.norm_apply_le_norm (by norm_num) _ x
    _ ≤ ‖T‖ * ‖lp.single 2 x v‖ := T.le_opNorm _
    _ = ‖T‖ * ‖v‖ := by rw [lp.norm_single (by norm_num)]

/-- The fibre operator as a bounded linear map. -/
noncomputable def fiberCLM (T : lp H 2 →L[ℂ] lp H 2) (x : X) : H x →L[ℂ] H x :=
  LinearMap.mkContinuous
    { toFun := fun v => fiber T x v
      map_add' := by
        intro a b
        unfold fiber
        rw [lp.single_add, map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := by
        intro c a
        unfold fiber
        rw [lp.single_smul, map_smul, lp.coeFn_smul, Pi.smul_apply]
        rfl }
    ‖T‖ (fun v => fiber_bound T x v)

theorem fiberCLM_apply (T : lp H 2 →L[ℂ] lp H 2) (x : X) (v : H x) :
    fiberCLM T x v = fiber T x v := rfl

theorem decomp_formula (T : lp H 2 →L[ℂ] lp H 2) (hT : IsDecomposable T)
    (f : lp H 2) (x : X) : T f x = fiber T x (f x) := by
  classical
  let φ : X → ℂ := fun y => if y = x then 1 else 0
  have hφ : ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C := by
    refine ⟨1, fun y => ?_⟩
    by_cases h : y = x
    · simp [φ, h]
    · simp [φ, h]
  have hg : ∀ y, (lp.single 2 x (f x)) y = φ y • f y := by
    intro y
    by_cases h : y = x
    · subst h
      simp [φ, lp.single_apply_self]
    · rw [lp.single_apply_ne 2 x (f x) h]
      simp [φ, h]
  have key := hT φ hφ f (lp.single 2 x (f x)) hg x
  have hx : φ x = 1 := by simp [φ]
  rw [hx, one_smul] at key
  unfold fiber
  exact key.symm

theorem decomp_of_field (T : lp H 2 →L[ℂ] lp H 2) (S : ∀ x, H x →L[ℂ] H x)
    (hS : ∀ f x, T f x = S x (f x)) : IsDecomposable T := by
  intro φ _ f g hfg x
  rw [hS g x, hfg x, (S x).map_smul, hS f x]

theorem field_unique (T : lp H 2 →L[ℂ] lp H 2) (S : ∀ x, H x →L[ℂ] H x)
    (hS : ∀ f x, T f x = S x (f x)) (x : X) (v : H x) : S x v = fiber T x v := by
  unfold fiber
  rw [hS (lp.single 2 x v) x, lp.single_apply_self]

end W11865c2

open W11865c2 in
theorem OMA.solution : type_of% @OMA.S_mo_11865_c2.main := by
  intro X H _ _ _ _ T
  refine ⟨⟨fun hT => ⟨fiberCLM T, fun f x => ?_⟩, fun ⟨S, hS⟩ => decomp_of_field T S hS⟩,
    fun hT f x => decomp_formula T hT f x,
    fun S hS x v => field_unique T S hS x v,
    fun x v => fiber_bound T x v⟩
  rw [fiberCLM_apply]
  exact decomp_formula T hT f x
