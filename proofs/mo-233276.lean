import OMAStatements.S_mo_233276
import Mathlib
-- Credit: @pankajarm

open scoped commutatorElement

namespace OMA.S_mo_233276.Pf
open OMA.S_mo_233276

lemma part1 (v : Column) :
    raiseShort (raiseShort (raiseShort v)) = 0 ∧ raiseLong (raiseLong v) = 0 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := v
  constructor <;> simp [raiseShort, raiseLong]

lemma x_apply (t : ℂ) (v : Column) : x t v = shortStep t v := rfl
lemma y_apply (t : ℂ) (v : Column) : y t v = longStep t v := rfl
lemma x_inv_apply (t : ℂ) (v : Column) : (x t)⁻¹ v = shortStep (-t) v := rfl
lemma y_inv_apply (t : ℂ) (v : Column) : (y t)⁻¹ v = longStep (-t) v := rfl

lemma rootShort : rootElements raiseShort = Set.range x := by
  ext u
  constructor
  · rintro ⟨t, h⟩
    refine ⟨t, Equiv.ext fun v => ?_⟩
    rw [h, x_apply]
    obtain ⟨a,b,c,d,e,f,g⟩ := v
    simp only [shortStep, raiseShort, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> ring
  · rintro ⟨t, rfl⟩
    refine ⟨t, fun v => ?_⟩
    rw [x_apply]
    obtain ⟨a,b,c,d,e,f,g⟩ := v
    simp only [shortStep, raiseShort, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> ring

lemma rootLong : rootElements raiseLong = Set.range y := by
  ext u
  constructor
  · rintro ⟨t, h⟩
    refine ⟨t, Equiv.ext fun v => ?_⟩
    rw [h, y_apply]
    obtain ⟨a,b,c,d,e,f,g⟩ := v
    simp only [longStep, raiseLong, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> ring
  · rintro ⟨t, rfl⟩
    refine ⟨t, fun v => ?_⟩
    rw [y_apply]
    obtain ⟨a,b,c,d,e,f,g⟩ := v
    simp only [longStep, raiseLong, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> ring

def yHom : Multiplicative ℂ →* Equiv.Perm Column where
  toFun t := y t.toAdd
  map_one' := by
    ext v
    · obtain ⟨a,b,c,d,e,f,g⟩ := v
      simp [y_apply, longStep]
    all_goals obtain ⟨a,b,c,d,e,f,g⟩ := v; simp [y_apply, longStep]
  map_mul' s t := by
    refine Equiv.ext fun v => ?_
    rw [Equiv.Perm.mul_apply, y_apply, y_apply, y_apply]
    obtain ⟨a,b,c,d,e,f,g⟩ := v
    simp only [longStep, toAdd_mul, Prod.mk.injEq, and_true, true_and]
    constructor <;> ring

lemma yHom_inj : Function.Injective yHom := by
  intro s t h
  have := congrArg (fun p : Equiv.Perm Column => p (0,0,1,0,0,0,0)) h
  simp [yHom, y_apply, longStep] at this
  exact this

lemma range_yHom : yHom.range = radicalA1 := by
  have h : Set.range y = (yHom.range : Set (Equiv.Perm Column)) := by
    rw [MonoidHom.coe_range]
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Multiplicative.ofAdd t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t.toAdd, rfl⟩
  rw [radicalA1, h, Subgroup.closure_eq]
  
lemma sd_comm {A H : Type*} [CommGroup A] [Group H] (hH : ∀ a b : H, a * b = b * a)
    (φ : H →* MulAut A) (p q r s : A ⋊[φ] H) : ⁅⁅p, q⁆, ⁅r, s⁆⁆ = 1 := by
  have hr : ∀ u v : A ⋊[φ] H, (⁅u, v⁆).right = 1 := by
    intro u v
    simp only [commutatorElement_def, SemidirectProduct.mul_right, SemidirectProduct.inv_right]
    rw [hH u.right v.right]; group
  rw [commutatorElement_eq_one_iff_commute]
  have h1 := hr p q
  have h2 := hr r s
  ext
  · simp [h1, h2, mul_comm]
  · simp [h1, h2]

lemma noncomm : ⁅⁅x 1, y 1⁆, ⁅x 1, ⁅x 1, y 1⁆⁆⁆ ≠ (1 : Equiv.Perm Column) := by
  intro h
  have := congrArg (fun p : Equiv.Perm Column => p (0,0,0,0,0,1,0)) h
  simp only [commutatorElement_def, Equiv.Perm.mul_apply, mul_inv_rev, inv_inv, x_apply, y_apply,
    x_inv_apply, y_inv_apply, Equiv.Perm.one_apply] at this
  norm_num [shortStep, longStep] at this

noncomputable def isoA1 : Multiplicative ℂ ≃* radicalA1 :=
  (MonoidHom.ofInjective yHom_inj).trans (MulEquiv.subgroupCongr range_yHom)

lemma isoA1_apply (t : ℂ) : (isoA1 (Multiplicative.ofAdd t)).val = y t := rfl

lemma A1_comm (a b : radicalA1) : a * b = b * a := by
  obtain ⟨m, rfl⟩ := isoA1.surjective a
  obtain ⟨n, rfl⟩ := isoA1.surjective b
  rw [← map_mul, ← map_mul, mul_comm]

lemma no_sd (A : Type) [CommGroup A] (φ : radicalA1 →* MulAut A) :
    ¬ Nonempty (radicalG2 ≃* SemidirectProduct A radicalA1 φ) := by
  rintro ⟨f⟩
  have key : ∀ a b c d : radicalG2, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = 1 := by
    intro a b c d
    apply f.injective
    rw [map_commutatorElement, map_commutatorElement, map_commutatorElement, map_one]
    exact sd_comm A1_comm φ _ _ _ _
  have hx : x 1 ∈ radicalG2 := Subgroup.subset_closure (Or.inl ⟨1, rfl⟩)
  have hy : y 1 ∈ radicalG2 := Subgroup.subset_closure (Or.inr ⟨1, rfl⟩)
  have h := congrArg Subtype.val (key ⟨x 1, hx⟩ ⟨y 1, hy⟩ ⟨x 1, hx⟩ ⁅(⟨x 1, hx⟩ : radicalG2), ⟨y 1, hy⟩⁆)
  apply noncomm
  simpa only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one] using h

end OMA.S_mo_233276.Pf

open OMA.S_mo_233276 in
theorem OMA.solution : type_of% @OMA.S_mo_233276.main := by
  refine ⟨Pf.part1, ?_, ?_, ⟨Pf.isoA1, Pf.isoA1_apply⟩, Pf.no_sd⟩
  · rw [Pf.rootShort, Pf.rootLong]; rfl
  · rw [Pf.rootLong]; rfl
