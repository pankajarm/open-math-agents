import OMAStatements.S_mo_118892_c2
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Group

open OMA.S_mo_118892_c2

theorem OMA.solution : type_of% @OMA.S_mo_118892_c2.main := by
  intro U G _ _ p sur cen T scale inv tw x hx
  have separate (y z : U) (hy : T y = T x) (hz : T z = T x)
      (e : p y = p z) : y = z := by
    have hk : p (y*z⁻¹) = 1 := by rw [map_mul, map_inv, e, mul_inv_cancel]
    obtain ⟨hs,hf⟩ := tw _ hk
    have he : scale (y*z⁻¹) = 1 := by
      apply mul_right_cancel₀ hx
      rw [one_mul, ← hz, ← hs, inv_mul_cancel_right, hy, hz]
    exact mul_inv_eq_one.mp (hf he)
  have cmp (a b : U) :
      (p a)⁻¹*p x*p a = (p b)⁻¹*p x*p b ↔ a⁻¹*x*a = b⁻¹*x*b := by
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul]
    exact ⟨separate _ _ (inv a x) (inv b x), congrArg p⟩
  refine ⟨fun a => by simpa using cmp a 1, ?_, ?_, ?_⟩
  · intro y hy
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨b,rfl⟩ := sur a
      exact ⟨b,separate _ _ (inv b x) hy (by simpa only [map_mul,map_inv] using ha)⟩
    · rintro ⟨b,rfl⟩
      exact ⟨p b,by simp only [map_mul,map_inv]⟩
  · constructor
    · rintro ⟨y,a,rfl⟩ ⟨z,b,rfl⟩ he
      exact Subtype.ext (separate _ _ (inv a x) (inv b x) (congrArg Subtype.val he))
    · rintro ⟨y,a,rfl⟩
      obtain ⟨b,rfl⟩ := sur a
      exact ⟨⟨_,b,rfl⟩,Subtype.ext (by simp [project])⟩
  intro L K lifts
  refine ⟨?_,?_,?_⟩
  · intro a b
    constructor
    · rintro ⟨t,ht,he⟩
      exact ⟨p t,(lifts _).mpr ⟨t,ht,rfl⟩,by rw [← map_mul]; exact (cmp _ _).mpr he⟩
    · rintro ⟨g,hg,he⟩
      obtain ⟨t,ht,rfl⟩ := (lifts _).mp hg
      exact ⟨t,ht,(cmp _ _).mp (by rw [map_mul]; exact he)⟩
  · intro a g
    constructor
    · rintro ⟨hg,he⟩
      obtain ⟨t,ht,rfl⟩ := (lifts _).mp hg
      exact ⟨t,⟨ht,(cmp _ _).mp (by rw [map_mul]; exact he)⟩,rfl⟩
    · rintro ⟨t,⟨ht,he⟩,rfl⟩
      exact ⟨(lifts _).mpr ⟨t,ht,rfl⟩,by rw [← map_mul]; exact (cmp _ _).mpr he⟩
  · intro a t u ht hu
    constructor
    · intro e
      have hz : p (u*t⁻¹) = 1 := by rw [map_mul,map_inv,e,mul_inv_cancel]
      exact ⟨_,L.mul_mem hu.1 (L.inv_mem ht.1),hz,inv_mul_cancel_right _ _,
        by rw [← cen _ hz t, inv_mul_cancel_right]⟩
    · rintro ⟨z,_,hz,rfl,_⟩
      rw [map_mul,hz,one_mul]
