import OMAStatements.S_mo_324409_c2
import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

open OMA.S_mo_324409_c2

private theorem cardinal (r : Bool → Nat) (A : Type) [Fintype A] :
    Fintype.card (Values r A) = Fintype.card A ^ (r false + r true) := by
  unfold Values
  rw [Fintype.card_pi, Fintype.prod_bool]
  simp only [Fintype.card_fun, Fintype.card_fin, pow_add]
  exact Nat.mul_comm _ _

theorem OMA.solution : type_of% @OMA.S_mo_324409_c2.main := by
  intro k r φ hi hs
  have ht (G : Type) [Group G] [Finite G] (v : Values r G)
      (hv : compatible φ v) (i : Bool) (x : Fin (r i)) : v i x = 1 := by
    let f : ∀ b : Bool, F (r b) →* G := fun b => FreeGroup.lift (v b)
    let g := (f true).comp (φ true)
    have hg : ∀ b, (f b).comp (φ b) = g := by
      intro b
      cases b
      · exact hv
      · rfl
    let e : Monoid.PushoutI φ →* G := Monoid.PushoutI.lift f g hg
    have hzero : e = 1 := by
      have hn : e.ker.Normal := inferInstance
      rcases hn.eq_bot_or_eq_top with h | h
      · exact (hi.not_finite (Finite.of_injective e ((MonoidHom.ker_eq_bot_iff e).mp h))).elim
      · exact MonoidHom.ker_eq_top_iff.mp h
    have he : e (Monoid.PushoutI.of i (FreeGroup.of x)) = v i x := by
      unfold e
      rw [Monoid.PushoutI.lift_of]
      exact FreeGroup.lift_apply_of
    rw [hzero] at he
    exact he.symm
  have hin (A : Type) [CommGroup A] [Fintype A] : Function.Injective (difference φ A) := by
    intro v w h
    let q (b : Bool) := FreeGroup.lift (v b) / FreeGroup.lift (w b)
    let u : Values r A := fun b x => q b (FreeGroup.of x)
    have hu (b : Bool) : FreeGroup.lift (u b) = q b := FreeGroup.lift.apply_symm_apply (q b)
    have hc : compatible φ u := by
      unfold compatible
      rw [hu, hu]
      apply FreeGroup.lift.symm.injective
      funext x
      change q false (φ false (FreeGroup.of x)) = q true (φ true (FreeGroup.of x))
      unfold q
      rw [MonoidHom.div_apply, MonoidHom.div_apply, div_eq_div_iff_mul_eq_mul]
      have e := div_eq_div_iff_mul_eq_mul.mp (congrFun h x)
      exact e.trans (mul_comm _ _)
    funext b x
    simpa [u, q, div_eq_one] using ht A u hc b x
  refine ⟨ht, fun A _ _ => ⟨hin A, ?_⟩, ?_⟩
  · intro hr
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨hin A, ?_⟩
    rw [cardinal, hr, Fintype.card_fun, Fintype.card_fin]
  · have rank (A : Type) [CommGroup A] [Fintype A] (ha : 1 < Fintype.card A) :
        r false + r true ≤ k := by
      have hc := Fintype.card_le_of_injective _ (hin A)
      rw [cardinal, Fintype.card_fun, Fintype.card_fin] at hc
      exact (Nat.pow_le_pow_iff_right ha).mp hc
    letI : Fintype (Multiplicative (ZMod 2)) :=
      Fintype.ofEquiv (ZMod 2) Multiplicative.ofAdd
    exact rank (Multiplicative (ZMod 2)) (by
      rw [Fintype.card_congr (Multiplicative.ofAdd : ZMod 2 ≃ Multiplicative (ZMod 2)).symm, ZMod.card]
      decide)
