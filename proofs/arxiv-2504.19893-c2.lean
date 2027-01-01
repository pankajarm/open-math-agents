import OMAStatements.S_arxiv_2504_19893_c2
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Prime.Defs
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2504_19893_c2 Finset

private theorem product {I S : Type} [CommRing S] (f : I → S)
    (pr : ∀ i, Prime (f i)) (sep : ∀ i j, i ≠ j → ¬f i ∣ f j)
    (s : Finset I) (z : S) (h : ∀ i ∈ s, f i ∣ z) : (∏ i ∈ s, f i) ∣ z := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨a,rfl⟩ := h i (mem_insert_self _ _)
    rw [prod_insert hi]
    apply mul_dvd_mul_left
    apply ih
    intro j hj
    have ne : j ≠ i := fun e => hi (e ▸ hj)
    exact ((pr j).dvd_or_dvd (h j (mem_insert_of_mem hj))).resolve_left (sep j i ne)

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19893_c2.main := by
  classical
  intro I R S _ _ _ _ _ u v w q onto ker pr sep qr qs P
  have joint : q u = q v := by
    have h := (ker (u-v)).mpr dvd_rfl
    rwa [map_sub,sub_eq_zero] at h
  have dp : ∀ i, u-w i ∣ P := fun i =>
    Finset.dvd_prod_of_mem (fun j => u-w j) (mem_univ i)
  have need : ∀ F G H, logarithmic u v w F G H → q P ∣ q (F-G) := by
    intro F G H h
    unfold P
    rw [map_prod]
    apply product _ qr qs
    intro i _
    obtain ⟨a,ha⟩ := (h i).1
    obtain ⟨b,hb⟩ := (h i).2
    refine ⟨q a - q b,?_⟩
    rw [show F-G = (F-H i)-(G-H i) by ring,ha,hb]
    simp only [map_sub,map_mul,joint]
    ring
  refine ⟨?_,?_,?_⟩
  · intro F G H
    constructor
    · intro h
      obtain ⟨s,hs⟩ := need F G H h
      obtain ⟨C,rfl⟩ := onto s
      have hd : u-v ∣ F-G-P*C := by
        apply (ker _).mp
        rw [map_sub,map_mul,hs,sub_self]
      obtain ⟨B,hB⟩ := hd
      let A := G-v*B
      have he : F = A+u*B+P*C := by unfold A; linear_combination hB
      have hg : G = A+v*B := by unfold A; ring
      have leaf : ∀ i, ∃ d, H i = A+w i*B+(u-w i)*(v-w i)*d := by
        intro i
        have hu : u-w i ∣ H i-(A+w i*B) := by
          rw [show H i-(A+w i*B) = (u-w i)*B+P*C-(F-H i) by
            linear_combination he]
          exact dvd_sub (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dp i) _)) (h i).1
        have hv : v-w i ∣ H i-(A+w i*B) := by
          rw [show H i-(A+w i*B) = (v-w i)*B-(G-H i) by linear_combination hg]
          exact dvd_sub (dvd_mul_right _ _) (h i).2
        obtain ⟨d,hd⟩ := hu
        rw [hd] at hv
        obtain ⟨e,rfl⟩ := ((pr i).dvd_or_dvd hv).resolve_left (sep i)
        exact ⟨e,by linear_combination hd⟩
      choose D hD using leaf
      exact ⟨A,B,C,D,he,hg,hD⟩
    · rintro ⟨A,B,C,D,rfl,rfl,h⟩ i
      obtain ⟨e,he⟩ := dp i
      rw [h,he]
      exact ⟨⟨B+e*C-(v-w i)*D i,by ring⟩,⟨B-(u-w i)*D i,by ring⟩⟩
  · unfold P
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (qr i).ne_zero)
  · intro z
    constructor
    · rintro ⟨F,G,H,h,rfl⟩
      exact need _ _ _ h
    · rintro ⟨b,rfl⟩
      obtain ⟨a,rfl⟩ := onto b
      refine ⟨P*a,0,fun _ => 0,?_,by simp⟩
      intro i
      rw [sub_zero,sub_zero]
      exact ⟨dvd_mul_of_dvd_left (dp i) _,dvd_zero _⟩
