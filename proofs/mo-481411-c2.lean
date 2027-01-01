import OMAStatements.S_mo_481411_c2
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_481411_c2

theorem OMA.solution : type_of% @OMA.S_mo_481411_c2.main := by
  intro X B _ _ _ q D r hD hr onto short lifts diam
  let G : C(B,C(X,ℝ)) :=
    (⟨fun z : B × X => dist z.1 (q z.2) + D/2,
      (continuous_fst.dist (q.continuous.comp continuous_snd)).add continuous_const⟩ :
        C(B × X,ℝ)).curry
  have bound (x : X) : ‖G (q x) - kur x‖ ≤ D/2 := by
    apply (ContinuousMap.norm_le _ (by linarith : 0 ≤ D/2)).mpr
    intro z
    change ‖dist (q x) (q z) + D/2 - dist x z‖ ≤ D/2
    obtain ⟨y,hy,hxy⟩ := lifts x (q z)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith only [hxy, diam y z hy, dist_triangle x y z]
    · linarith only [short x z]
  let f : C(X,tube X r) :=
    ⟨fun x => ⟨kur x, x, by rw [sub_self, norm_zero]; linarith⟩,
      kur.continuous.subtype_mk _⟩
  have near (b : B) : ∃ x, ‖G b - kur x‖ < r := by
    obtain ⟨x,rfl⟩ := onto b
    exact ⟨x,(bound x).trans_lt hr⟩
  let g : C(B,tube X r) := ⟨fun b => ⟨G b, near b⟩, G.continuous.subtype_mk _⟩
  let H (p : unitInterval × X) :=
    kur p.2 + (p.1.val : ℝ) • (G (q p.2) - kur p.2)
  have hc : Continuous H := by
    unfold H
    fun_prop
  have ht (p : unitInterval × X) : ∃ x, ‖H p - kur x‖ < r := by
    refine ⟨p.2, ?_⟩
    unfold H
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2).trans_lt
      ((bound p.2).trans_lt hr)
  refine ⟨f,g,fun _ => rfl,bound,⟨⟨⟨fun p => ⟨H p, ht p⟩, hc.subtype_mk _⟩, ?_, ?_⟩⟩⟩
  · intro x
    apply Subtype.ext
    change H (0,x) = kur x
    simp [H]
  · intro x
    apply Subtype.ext
    change H (1,x) = G (q x)
    simp [H]
