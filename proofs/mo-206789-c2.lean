import OMAStatements.S_mo_206789_c2
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

open OMA.S_mo_206789_c2

private theorem freeObstruction (P : Type) [Monoid P] (vert : P → P → P)
    (h : splitLoops P vert) (s : FreeGroup Bool →* P) :
    ¬ ∃ r : P → FreeGroup Bool, Function.LeftInverse r s := by
  rintro ⟨r,hr⟩
  have comm (x y : P) : x*y = y*x := by
    have ha := h.2.2 x 1 1 y
    have hb := h.2.2 1 x y 1
    simp only [one_mul,mul_one,h.1,h.2.1] at ha hb
    exact ha.symm.trans hb
  have he : FreeGroup.of true * FreeGroup.of false =
      FreeGroup.of false * FreeGroup.of true := by
    apply hr.injective
    rw [map_mul,map_mul,comm]
  let ρ : Bool → Equiv.Perm (Fin 3) := fun b =>
    if b then Equiv.swap 0 1 else Equiv.swap 1 2
  have bad := congrArg (FreeGroup.lift ρ) he
  rw [map_mul,map_mul,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of] at bad
  have hb := DFunLike.congr_fun bad 0
  have hh : (ρ true * ρ false) 0 ≠ (ρ false * ρ true) 0 := by decide
  exact hh hb

theorem OMA.solution : type_of% @OMA.S_mo_206789_c2.main := by
  classical
  intro G K _ _ _ _ _
  let trans := ∀ i j : K, ∃ g : G, g • i = j
  have obs : ¬trans → ∃ v : K → ℝ, fixedComplement G v ∧ v ≠ 0 := by
    intro h
    unfold trans at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    obtain ⟨j,hj⟩ := not_forall.mp hi
    let u : K → ℝ := fun k => if ∃ g : G, g • i = k then 1 else 0
    let N := (Fintype.card K : ℝ)
    let c := ∑ k, u k
    let v := fun k => N * u k - c
    refine ⟨v, ⟨?_, ?_⟩, ?_⟩
    · intro g k
      have he : (∃ t : G, t • i = g • k) ↔ ∃ t : G, t • i = k := by
        constructor
        · rintro ⟨t,ht⟩
          exact ⟨g⁻¹*t, by rw [mul_smul, ht, inv_smul_smul]⟩
        · rintro ⟨t,rfl⟩
          exact ⟨g*t, mul_smul g t i⟩
      simp [v,u,he]
    · simp [v, Finset.sum_sub_distrib, ← Finset.mul_sum, c, N]
    · intro hv
      have hi' : u i = 1 := if_pos ⟨1, one_smul G i⟩
      have hj' : u j = 0 := if_neg hj
      have hn : N ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
      have hx := congrFun hv i
      have hy := congrFun hv j
      simp only [v,hi',hj',mul_one,mul_zero,Pi.zero_apply] at hx hy
      apply hn
      exact (sub_eq_zero.mp hx).trans (sub_eq_zero.mp hy).symm
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro X a b c d
    funext x y
    by_cases h : 2*x ≤ 1 <;> by_cases k : 2*y ≤ 1 <;> simp [vertical,horiz,h,k]
  · intro ht v hv
    funext k
    have hc (j : K) : v j = v k := by
      obtain ⟨g, rfl⟩ := ht k j
      exact hv.1 g k
    have hz := hv.2
    rw [Finset.sum_congr rfl (fun j _ => hc j)] at hz
    simpa [Fintype.card_ne_zero] using hz
  · intro h
    by_contra ht
    obtain ⟨v,hv,hne⟩ := obs ht
    exact hne (h v hv)
  · intro h
    obtain ⟨v,hv,hne⟩ := obs h
    exact ⟨v,hv,hne,freeObstruction⟩
