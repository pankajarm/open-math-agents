import OMAStatements.S_mo_211303_c2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_211303_c2

private lemma radical {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (m : V →ₗ[K] Mat K) (hm : Function.Surjective m) (z : V) :
    (∀ y, quad m (z+y) = quad m z + quad m y) ↔ z ∈ LinearMap.ker m := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have e (y : Mat K) :
        ((m z).1.1 + y.1.1) * ((m z).2.2 + y.2.2) -
          ((m z).1.2 + y.1.2) * ((m z).2.1 + y.2.1) =
        (m z).1.1 * (m z).2.2 - (m z).1.2 * (m z).2.1 + (y.1.1 * y.2.2 - y.1.2 * y.2.1) := by
      obtain ⟨a,rfl⟩ := hm y
      simpa [quad] using h a
    have h1 := e ((0,0),(0,1))
    have h2 := e ((0,0),(1,0))
    have h3 := e ((0,1),(0,0))
    have h4 := e ((1,0),(0,0))
    dsimp at h1 h2 h3 h4
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · change (m z).1.1 = 0
      linear_combination h1
    · change (m z).1.2 = 0
      linear_combination -h2
    · change (m z).2.1 = 0
      linear_combination -h3
    · change (m z).2.2 = 0
      linear_combination h4
  · intro h y
    simp [quad,h]

theorem OMA.solution : type_of% @OMA.S_mo_211303_c2.main := by
  intro K V _ _ _ _ dim C W p v D u s M hD norm base sep onto ev tr
  constructor
  · intro A
    refine ⟨?_,?_,?_,radical _ (onto A)⟩
    · intro h
      obtain ⟨z,hz⟩ := onto A ((0,0),(1,0))
      have g := tr A z
      simp [h,hz] at g
    · intro x
      simp only [quad, ev]
      ring
    · have h := (M A).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (onto A), finrank_top, dim] at h
      simp [Mat,Module.finrank_prod] at h
      omega
  intro A B
  constructor
  · rintro ⟨c,_,eq⟩
    have mark (P : W) : M P (v p) = ((1,0),(0,0)) := by
      simp [ev,(norm P).1,(norm P).2,(norm (D P)).1,(norm (D P)).2]
    have locus (z : V) (h : (M A z).2 = 0) :
        (M B z).2.2 = 0 ∧ ((M B z).1.2 = 0 ∨ (M B z).2.1 = 0) := by
      have f : quad (M B) z = 0 := by
        rw [eq]
        simp [quad,h]
      have g : quad (M B) (z+v p) = 0 := by
        rw [eq]
        simp [quad,mark,h]
      simp only [quad,map_add,mark,Prod.fst_add,Prod.snd_add,add_zero,add_mul,one_mul] at g
      unfold quad at f
      have hd : (M B z).2.2 = 0 := by
        rw [add_sub_right_comm,f,zero_add] at g
        exact g
      rw [hd,mul_zero,zero_sub,neg_eq_zero,mul_eq_zero] at f
      exact ⟨hd,f⟩
    have union (z : V) (h : (M A z).2 = 0) := (locus z h).2
    by_cases h : B = A
    · exact Or.inl h
    right
    have w : ∃ x, s A x = 0 ∧ s B x ≠ 0 := by
      by_contra! hh
      exact h (sep _ _ hh).symm
    obtain ⟨x,hx,hxb⟩ := w
    have left (y : C) (hy : s A y = 0) : (M A (v y)).2 = 0 := by
      simp [ev,hy]
    have nb : (M B (v x)).2.1 ≠ 0 := by
      rw [ev]
      refine mul_ne_zero hxb ?_
      intro h0
      have hz := (locus (v x) (left x hx)).1
      rw [ev] at hz
      exact (mul_ne_zero hxb (base _ _ h0)) hz
    have ax := (union (v x) (left x hx)).resolve_right nb
    have same : A = D B := by
      apply sep
      intro y hy
      by_contra ny
      have ny' : (M B (v y)).1.2 ≠ 0 := by
        rw [ev]
        refine mul_ne_zero ?_ ny
        intro h0
        have hz := (locus (v y) (left y hy)).1
        rw [ev] at hz
        exact (mul_ne_zero (base _ _ h0) ny) hz
      have ay := (union (v y) (left y hy)).resolve_left ny'
      have t := union (v x + v y) (by simp [left x hx,left y hy])
      simp [ax,ay,nb,ny'] at t
    exact (congrArg D same).trans (hD B) |>.symm
  · rintro (rfl|rfl)
    · exact ⟨1,one_ne_zero,fun z => (one_mul _).symm⟩
    · refine ⟨1,one_ne_zero,fun z => ?_⟩
      simp [quad,tr,mul_comm]
