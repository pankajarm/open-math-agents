import OMAStatements.S_mo_364550_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_364550_c2

theorem OMA.solution : type_of% @OMA.S_mo_364550_c2.main := by
  intro I K _ _ a b c d det
  constructor
  · intro x y hx t
    refine ⟨fun i => div_ne_zero (hx i).1 (hx i).2,?_,?_⟩
    · intro s hs
      funext i
      have e (p q : I → K) :
          lin p q (fun j => s j*x j) (fun j => s j*y j) i = s i * lin p q x y i := by
        simp only [lin]
        ring
      unfold chart
      rw [e,e,mul_div_mul_left _ _ (hs i)]
      rfl
    · refine ⟨fun i => (a i*d i-b i*c i) / lin c d x y i,?_⟩
      intro i
      have den := (hx i).2
      have ht : t i * lin c d x y i = lin a b x y i := div_mul_cancel₀ _ den
      refine ⟨div_ne_zero (det i) den,?_,?_⟩
      · apply mul_right_cancel₀ den
        rw [u,sub_mul,mul_assoc,ht,mul_right_comm (_ / _) (x i),div_mul_cancel₀ _ den]
        simp only [lin]
        ring
      · apply mul_right_cancel₀ den
        rw [v,sub_mul,mul_assoc,ht,mul_right_comm (_ / _) (y i),div_mul_cancel₀ _ den]
        simp only [lin]
        ring
  · intro t ht x y
    have hx (i : I) : lin a b x y i = t i*(a i*d i-b i*c i) := by
      simp only [lin,x,y,u,v]
      ring
    have hy (i : I) : lin c d x y i = a i*d i-b i*c i := by
      simp only [lin,x,y,u,v]
      ring
    constructor
    · intro i
      rw [hx,hy]
      exact ⟨mul_ne_zero (ht i) (det i),det i⟩
    · funext i
      rw [chart,hx,hy]
      exact (div_eq_iff (det i)).mpr rfl
