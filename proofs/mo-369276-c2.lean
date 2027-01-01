import OMAStatements.S_mo_369276_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_369276_c2

private lemma jensen {A B : Type} [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B]
    (S : Spectral A) (T : Spectral B) (e : A ≃ₗ[ℝ] B)
    (unit : e 1 = 1) (sa : ∀ x, S.sa x → T.sa (e x))
    (pull : ∀ f, T.state f → S.state (f.comp e.toLinearMap))
    (x : A) (hx : S.sa x) (f : B →ₗ[ℝ] ℝ) (hf : T.state f) :
    f (e x * e x) ≤ f (e (x*x)) := by
  obtain ⟨n,p,t,hp,one,m1,m2⟩ := S.resolve x hx
  have h0 : (∑ i, e (p i)) = 1 := by rw [← map_sum,one,unit]
  have h1 : (∑ i, t i • e (p i)) = e x := by
    simpa only [map_sum,map_smul] using congrArg e m1
  have h2 : (∑ i, (t i * t i) • e (p i)) = e (x*x) := by
    simpa only [map_sum,map_smul] using congrArg e m2
  let d := fun i => (t i • (1 : B) - e x) * e (p i) * (t i • (1 : B) - e x)
  have positive : 0 ≤ f (∑ i, d i) := by
    rw [map_sum]
    apply Finset.sum_nonneg
    intro i _
    apply T.sandwich _ _ (sa x hx) (sa _ (hp i).1) _ _ f hf
    intro g hg
    exact (hp i).2 _ (pull g hg)
  have expand : ∀ i, d i =
      ((t i * t i) • e (p i) - e x * (t i • e (p i))) -
      ((t i • e (p i)) * e x - e x * e (p i) * e x) := by
    intro i
    simp only [d,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,
      mul_one,smul_sub,smul_smul]
  have total : (∑ i, d i) = e (x*x) - e x * e x := by
    simp only [expand,Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, h0,h1,h2,mul_one,sub_self,sub_zero]
  rw [total,map_sub] at positive
  exact sub_nonneg.mp positive

theorem OMA.solution : type_of% @OMA.S_mo_369276_c2.main := by
  intro A B _ _ _ _ S T e unit sa pull push
  have inverse : ∀ y, T.sa y → S.sa (e.symm y) := by
    intro y hy
    exact (sa _).mpr (by simpa using hy)
  have invUnit : e.symm 1 = 1 := by
    apply e.injective
    rw [e.apply_symm_apply,unit]
  have sq : ∀ x, S.sa x → e (x*x) = e x * e x := by
    intro x hx
    apply T.separate _ _ ((sa _).mp (S.square x hx)) (T.square _ ((sa _).mp hx))
    intro f hf
    apply le_antisymm
    · have a := jensen T S e.symm invUnit inverse push (e x) ((sa _).mp hx)
        (f.comp e.toLinearMap) (pull _ hf)
      simpa using a
    · exact jensen S T e unit (fun x => (sa x).mp) pull x hx f hf
  refine ⟨sq,?_⟩
  intro x y hx hy
  have pol : x*y+y*x = (x+y)*(x+y)-x*x-y*y := by
    simp only [mul_add,add_mul]
    abel
  rw [pol,map_sub,map_sub,sq _ (S.add _ _ hx hy),sq x hx,sq y hy,map_add]
  simp only [mul_add,add_mul]
  abel
