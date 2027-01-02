import OMAStatements.S_mo_56267_c2
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_56267_c2 Finset

namespace PairRealization

private lemma split {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    {m n : ℕ} {f : X →+ Y} {g : Y →+ Z}
    {b : Free m →+ Y} {c : Free n →+ Z}
    (hb : imageBasis f b) (hc : imageBasis g c) (he : isExact f g) :
    ∃ e : Free m × Free n ≃+ Y, (∀ u, e (u,0) = b u) ∧
      ∀ u v, g (e (u,v)) = c v := by
  let δ (i : Fin n) : Free n := fun j => if i = j then 1 else 0
  have hh (i : Fin n) : ∃ y, g y = c (δ i) := (hc.2 _).mpr ⟨_,rfl⟩
  choose t ht using hh
  let L : Free n →+ Y :=
    { toFun := fun v => ∑ i, v i • t i
      map_zero' := by simp
      map_add' := by intros; simp [add_zsmul, sum_add_distrib] }
  have lg (v : Free n) : g (L v) = c v := by
    have hd : (∑ i, v i • δ i) = v := by
      funext j
      simp [sum_apply, δ]
    change g (∑ i, v i • t i) = _
    conv => rhs; rw [← hd]
    simp only [map_sum, map_zsmul, ht]
  have gb (u : Free m) : g (b u) = 0 :=
    (he _).mpr ((hb.2 _).mpr ⟨_,rfl⟩)
  let E : Free m × Free n →+ Y :=
    { toFun := fun p => b p.1 + L p.2
      map_zero' := by simp
      map_add' := by intros; simp; abel }
  have ge (u v) : g (E (u,v)) = c v := by
    change g (b u + L v) = _
    rw [map_add, gb, lg, zero_add]
  have hi : Function.Injective E := by
    rintro ⟨u,v⟩ ⟨w,z⟩ h
    have hh := congrArg g h
    rw [ge,ge] at hh
    have hv := hc.1 hh
    subst z
    change b u + L v = b w + L v at h
    exact Prod.ext (hb.1 (add_right_cancel h)) rfl
  have hs : Function.Surjective E := by
    intro y
    obtain ⟨v,hv⟩ := (hc.2 (g y)).mp ⟨y,rfl⟩
    have hk : g (y - L v) = 0 := by rw [map_sub, lg, hv, sub_self]
    obtain ⟨u,hu⟩ := (hb.2 _).mp ((he _).mp hk)
    refine ⟨(u,v), ?_⟩
    change b u + L v = y
    rw [hu, sub_add_cancel]
  refine ⟨AddEquiv.ofBijective E ⟨hi,hs⟩, ?_, ge⟩
  intro u
  change b u + L 0 = b u
  simp

end PairRealization

theorem OMA.solution : type_of% @OMA.S_mo_56267_c2.main := by
  intro X0 X1 X2 X3 X4 X5 i0 i1 i2 i3 i4 i5 n0 n1 n2 n3 n4 n5
  intro f0 b0 f1 b1 f2 b2 f3 b3 f4 b4 f5 b5
  intro h0 a0 h1 a1 h2 a2 h3 a3 h4 a4 h5 a5
  obtain ⟨e0,l0,r0⟩ := PairRealization.split h5 h0 a5
  obtain ⟨e1,l1,r1⟩ := PairRealization.split h0 h1 a0
  obtain ⟨e2,l2,r2⟩ := PairRealization.split h1 h2 a1
  obtain ⟨e3,l3,r3⟩ := PairRealization.split h2 h3 a2
  obtain ⟨e4,l4,r4⟩ := PairRealization.split h3 h4 a3
  obtain ⟨e5,l5,r5⟩ := PairRealization.split h4 h5 a4
  refine ⟨e0,e1,e2,e3,e4,e5,?_,?_,?_,?_,?_,?_⟩
  · intro u v; rw [r0,l1]
  · intro u v; rw [r1,l2]
  · intro u v; rw [r2,l3]
  · intro u v; rw [r3,l4]
  · intro u v; rw [r4,l5]
  · intro u v; rw [r5,l0]
