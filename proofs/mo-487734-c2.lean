import OMAStatements.S_mo_487734_c2
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Strip487734
open OMA.S_mo_487734_c2 unitInterval Real ContinuousMap
noncomputable section
variable {M : Type} [TopologicalSpace M]
variable (H : Isotopy M)

def shift (u : C(I,M)) : C(I,M) :=
  ⟨fun t => H.φ t (u t), H.move.comp (continuous_id.prodMk u.continuous)⟩

def back (u : C(I,M)) : C(I,M) :=
  ⟨fun t => (H.φ t).symm (u t), H.back.comp (continuous_id.prodMk u.continuous)⟩

theorem shift_loop (u : C(I,M)) : LoopEq (shift H u) ↔ Seam H u := by
  change H.φ 0 (u 0) = H.φ 1 (u 1) ↔ _
  rw [H.start]
  rfl

theorem left (u : C(I,M)) : back H (shift H u) = u :=
  ContinuousMap.ext fun t => (H.φ t).symm_apply_apply (u t)

theorem right (u : C(I,M)) : shift H (back H u) = u :=
  ContinuousMap.ext fun t => (H.φ t).apply_symm_apply (u t)

def identify : {v : C(I,M) // Seam H v} ≃ {u : C(I,M) // LoopEq u} where
  toFun v := ⟨shift H v.val, (shift_loop H _).mpr v.property⟩
  invFun u := ⟨back H u.val, (shift_loop H _).mp (by rw [right]; exact u.property)⟩
  left_inv _ := Subtype.ext (left H _)
  right_inv _ := Subtype.ext (right H _)

theorem maps {v w : C(I,M)} :
    HomotopicWith v w (Seam H) ↔ HomotopicWith (shift H v) (shift H w) LoopEq := by
  constructor
  · rintro ⟨F⟩
    exact ⟨{
      toFun := fun z => H.φ z.2 (F z)
      continuous_toFun := H.move.comp (continuous_snd.prodMk F.continuous)
      map_zero_left := fun t => congrArg (H.φ t) (F.apply_zero t)
      map_one_left := fun t => congrArg (H.φ t) (F.apply_one t)
      prop' := fun s => (shift_loop H (F.toHomotopy.curry s)).mpr (F.prop s) }⟩
  · rintro ⟨F⟩
    refine ⟨{
      toFun := fun z => (H.φ z.2).symm (F z)
      continuous_toFun := H.back.comp (continuous_snd.prodMk F.continuous)
      map_zero_left := fun t => (congrArg (H.φ t).symm (F.apply_zero t)).trans
        ((H.φ t).symm_apply_apply _)
      map_one_left := fun t => (congrArg (H.φ t).symm (F.apply_one t)).trans
        ((H.φ t).symm_apply_apply _)
      prop' := ?_ }⟩
    intro s
    change Seam H (back H (F.toHomotopy.curry s))
    rw [← shift_loop, right]
    exact F.prop s

theorem horizontal (v : {v : C(I,M) // Seam H v}) :
    (∀ t, v.val t = v.val 0) ↔ ∃! x : Fixed H, shift H v.val = orbit H x.val := by
  constructor
  · intro hv
    have h : H.φ 1 (v.val 0) = v.val 0 := by
      simpa only [hv 1] using v.property.symm
    refine ⟨⟨_,h⟩, ContinuousMap.ext fun t => congrArg (H.φ t) (hv t), ?_⟩
    intro y hy
    exact Subtype.ext ((H.φ 0).injective (DFunLike.congr_fun hy.symm 0))
  · rintro ⟨x,hx,_⟩
    have e (t : I) : v.val t = x.val := (H.φ t).injective (DFunLike.congr_fun hx t)
    exact fun t => (e t).trans (e 0).symm

theorem preserves (x y : Fixed H)
    (h : HomotopicWith (ContinuousMap.const I x.val) (ContinuousMap.const I y.val) (Seam H)) :
    classicalPart H x ↔ classicalPart H y := by
  have e : HomotopicWith (orbit H x.val) (orbit H y.val) LoopEq := (maps H).mp h
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p,e.symm.trans hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨p,e.trans hp⟩

theorem splitD (D : Chains H →ₗ[ℤ] Chains H)
    (hD : ∀ x y : Fixed H, D (Finsupp.single x 1) y ≠ 0 →
        HomotopicWith (ContinuousMap.const I x.val) (ContinuousMap.const I y.val) (Seam H))
    (c : Chains H) : project H (D c) = D (project H c) := by
  classical
  induction c using Finsupp.induction with
  | zero =>
    have z : project H 0 = 0 := by
      ext x
      simp [project, Finsupp.filter_apply]
    rw [map_zero,z,map_zero]
  | single_add x b f _ _ ih =>
    unfold project at *
    rw [map_add, Finsupp.filter_add, Finsupp.filter_add, map_add, ih]
    congr 1
    have hs : Finsupp.single x b = (b : ℤ) • Finsupp.single x (1 : ℤ) := by
      simp
    by_cases hx : classicalPart H x
    · rw [Finsupp.filter_single_of_pos _ hx, hs, map_smul]
      ext y
      rw [Finsupp.filter_apply]
      split
      · rfl
      · rename_i hy
        have hz : D (Finsupp.single x 1) y = 0 := by
          by_contra hn
          exact hy ((preserves H x y (hD x y hn)).mp hx)
        simp [Finsupp.smul_apply,hz]
    · rw [Finsupp.filter_single_of_neg _ hx, hs, map_smul, map_zero]
      ext y
      rw [Finsupp.filter_apply]
      split
      · rename_i hy
        have hz : D (Finsupp.single x 1) y = 0 := by
          by_contra hn
          exact hx ((preserves H x y (hD x y hn)).mpr hy)
        simp [Finsupp.smul_apply,hz]
      · rfl

theorem idem (c : Chains H) : project H (project H c) = project H c := by
  classical
  ext x
  by_cases h : classicalPart H x <;> simp [project,h]

def motion : Isotopy Cylinder where
  φ t := {
    toFun := shear t
    invFun := fun x => ((Circle.exp (t.val * x.2 * (2 * π)))⁻¹ * x.1, x.2)
    left_inv := by intro x; simp [shear]
    right_inv := by intro x; simp [shear] }
  move := by
    change Continuous (fun z : I × Cylinder => shear z.1 z.2)
    unfold shear
    fun_prop
  back := by
    change Continuous (fun z : I × Cylinder =>
      ((Circle.exp (z.1.val * z.2.2 * (2 * π)))⁻¹ * z.2.1, z.2.2))
    fun_prop
  start := by
    intro x
    change shear 0 x = x
    simp [shear]

theorem fixed (x : Cylinder) : motion.φ 1 x = x ↔ ∃ k : ℤ, x.2 = (k : ℝ) := by
  change shear 1 x = x ↔ _
  have h : shear 1 x = x ↔ Circle.exp (x.2 * (2 * π)) = 1 := by
    simp [shear, Prod.ext_iff]
  rw [h, Circle.exp_eq_one]
  exact exists_congr fun k => mul_left_inj' (by positivity : (2:ℝ) * π ≠ 0)

theorem contract (x : Cylinder) : NullLoop (orbit motion x) ↔ x.2 = 0 := by
  constructor
  · rintro ⟨y,⟨F⟩⟩
    let A : C(I × I, Circle) := ⟨fun z => (F z).1, F.continuous.fst⟩
    let f : C(I, ℝ) := ⟨fun t => t.val * x.2 * (2 * π) + Complex.arg x.1, by fun_prop⟩
    have hf (t : I) : A (0,t) = Circle.exp (f t) := by
      change (F (0,t)).1 = Circle.exp (t.val * x.2 * (2 * π) + Complex.arg x.1)
      rw [Circle.exp_add, Circle.exp_arg, F.apply_zero]
      rfl
    let cov := Circle.isCoveringMap_exp
    let L := cov.liftHomotopy A f hf
    have hL (z : I × I) : Circle.exp (L z) = (F z).1 :=
      congr_fun (cov.liftHomotopy_lifts A f hf) z
    let d : I → ℝ := fun s => L (s,1) - L (s,0)
    have hd (s : I) : Circle.exp (d s) = 1 := by
      have e : F (s,0) = F (s,1) := F.prop s
      rw [show d s = _ from rfl, Circle.exp_sub, hL, hL, e, div_self']
    have he : d 0 = d 1 := cov.const_of_comp (g := d) (by unfold d; fun_prop)
      (fun s t => (hd s).trans (hd t).symm) 0 1
    have hc : L (1,1) = L (1,0) := by
      apply cov.const_of_comp (g := fun t => L (1,t)) (by fun_prop) _ 1 0
      intro a b
      simp only [hL, F.apply_one, ContinuousMap.const_apply]
    have h0 (t : I) : L (0,t) = f t := cov.liftHomotopy_zero A f hf t
    have hp : x.2 * (2 * π) = 0 := by
      unfold d at he
      rw [h0,h0,hc,sub_self] at he
      simpa [f] using he
    exact (mul_eq_zero.mp hp).resolve_right (by positivity)
  · intro hx
    have hf : orbit motion x = ContinuousMap.const I x := by
      ext t : 1
      change shear t x = x
      simp [shear, Prod.ext_iff, hx]
    rw [hf]
    exact ⟨x,HomotopicWith.refl _ rfl⟩
end
end Strip487734

open Strip487734 OMA.S_mo_487734_c2 Real

theorem OMA.solution : type_of% @OMA.S_mo_487734_c2.main := by
  refine ⟨?_,?_,motion,fun _ _ => rfl, fun x => ⟨fixed x,contract x⟩⟩
  · intro M _ H
    refine ⟨⟨identify H, fun _ _ => rfl, fun _ _ => maps H, horizontal H⟩, preserves H, ?_⟩
    intro D hD c
    exact ⟨idem H c, splitD H D hD c, fun h => ⟨_, idem H c, (splitD H D hD c).symm.trans h⟩⟩
  · intro p
    constructor
    · have h : HasDerivAt (fun y : ℝ => π * y^2) (π * ((2 : ℕ) * p ^ (2-1) * 1)) p :=
        ((hasDerivAt_id' p).pow 2).const_mul π
      rw [show π * ((2 : ℕ) * p ^ (2-1) * 1) = 2 * π * p by norm_num; ring] at h
      exact h
    · intro t
      have h : HasDerivAt (fun s : ℝ => s * p * (2 * π)) (1 * p * (2 * π)) t :=
        ((hasDerivAt_id' t).mul_const p).mul_const (2*π)
      rw [show (1 : ℝ) * p * (2 * π) = 2 * π * p by ring] at h
      exact h
