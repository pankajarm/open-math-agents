import OMAStatements.S_mo_109695
import Mathlib
-- Credit: @pankajarm
namespace OMA.X213w7_109695
open OMA.S_mo_109695

noncomputable def toN (o : Ordinal.{0}) : ℕ :=
  if h : o < Ordinal.omega0 then Classical.choose (Ordinal.lt_omega0.1 h) else 0

theorem toN_spec {o : Ordinal.{0}} (h : o < Ordinal.omega0) : ((toN o : ℕ) : Ordinal) = o := by
  unfold toN
  rw [dif_pos h]
  exact (Classical.choose_spec (Ordinal.lt_omega0.1 h)).symm

theorem toN_nat (n : ℕ) : toN (n : Ordinal.{0}) = n := by
  have := toN_spec (Ordinal.natCast_lt_omega0 n)
  exact_mod_cast this

theorem finite_Iio {α : Ordinal.{0}} (h : α < Ordinal.omega0) : Finite (Set.Iio α) := by
  have hα := toN_spec h
  refine Finite.of_injective (fun x : Set.Iio α => (⟨toN x.1, ?_⟩ : Fin (toN α))) ?_
  · have hx : x.1 < Ordinal.omega0 := lt_trans x.2 h
    have h1 := toN_spec hx
    have h2 : ((toN x.1 : ℕ) : Ordinal) < ((toN α : ℕ) : Ordinal) := by
      rw [h1, hα]; exact x.2
    exact_mod_cast h2
  · intro x y hxy
    simp only [Fin.mk.injEq] at hxy
    have hx := toN_spec (lt_trans x.2 h)
    have hy := toN_spec (lt_trans y.2 h)
    apply Subtype.ext
    rw [← hx, ← hy, hxy]

theorem part1 : ∀ (α β : Ordinal.{0}) (h : β ≤ α) (f : Set.Iio α → Bool),
      f ∈ TLevel α → (fun x : Set.Iio β => f ⟨x.1, lt_of_lt_of_le x.2 h⟩) ∈ TLevel β := by
  intro α β h f hf hβ x
  exact hf (le_trans hβ h) _

theorem countable_level (α : Ordinal.{0}) : (TLevel α).Countable := by
  by_cases h : α < Ordinal.omega0
  · have := finite_Iio h
    exact Set.countable_univ.mono (Set.subset_univ _)
  · push Not at h
    refine (Set.countable_singleton (fun _ : Set.Iio α => false)).mono ?_
    intro f hf
    funext x
    exact hf h x

theorem part2 : ∀ α : Ordinal.{0}, α < (Order.succ Cardinal.aleph0.{0}).ord →
      (TLevel α).Nonempty ∧ Cardinal.mk (TLevel α) < Order.succ Cardinal.aleph0.{1} := by
  intro α _
  refine ⟨⟨fun _ => false, fun _ _ => rfl⟩, ?_⟩
  have : Cardinal.mk (TLevel α) ≤ Cardinal.aleph0.{1} :=
    Cardinal.mk_le_aleph0_iff.2 (countable_level α).to_subtype
  exact lt_of_le_of_lt this (Order.lt_succ_of_not_isMax (not_isMax _))

def nb (n : ℕ) : Set.Iio Ordinal.omega0.{0} := ⟨(n : Ordinal), Ordinal.natCast_lt_omega0 n⟩

noncomputable def toFun (s : InvLimitAtOmega) : ℕ → Bool :=
  fun n => (s.1 (nb (n + 1))).1 ⟨(n : Ordinal), by
    show (n : Ordinal) < ((n + 1 : ℕ) : Ordinal); exact_mod_cast Nat.lt_succ_self n⟩

noncomputable def invFun (b : ℕ → Bool) : InvLimitAtOmega :=
  ⟨fun β => ⟨fun x => b (toN x.1), fun hβ => absurd β.2 (not_lt.2 hβ)⟩, by
    intro β₁ β₂ h x
    rfl⟩

noncomputable def equivN : InvLimitAtOmega ≃ (ℕ → Bool) where
  toFun := toFun
  invFun := invFun
  left_inv := by
    intro s
    apply Subtype.ext
    funext β
    apply Subtype.ext
    funext x
    show (s.1 (nb (toN x.1 + 1))).1 _ = (s.1 β).1 x
    have hx : x.1 < Ordinal.omega0 := lt_trans x.2 β.2
    have hk := toN_spec hx
    have hle : (nb (toN x.1 + 1)).1 ≤ β.1 := by
      show (((toN x.1 + 1 : ℕ)) : Ordinal) ≤ β.1
      push_cast
      rw [hk]
      exact Order.add_one_le_of_lt x.2
    have := s.2 (nb (toN x.1 + 1)) β hle ⟨(toN x.1 : Ordinal), by
      show (toN x.1 : Ordinal) < ((toN x.1 + 1 : ℕ) : Ordinal)
      exact_mod_cast Nat.lt_succ_self _⟩
    rw [← this]
    exact congrArg (s.1 β).1 (Subtype.ext hk)
  right_inv := by
    intro b
    funext n
    show b (toN (n : Ordinal)) = b n
    rw [toN_nat]

theorem part3 : Cardinal.mk InvLimitAtOmega = 2 ^ Cardinal.aleph0.{1} ∧
      Order.succ Cardinal.aleph0.{1} ≤ Cardinal.mk InvLimitAtOmega := by
  have h : Cardinal.mk InvLimitAtOmega = 2 ^ Cardinal.aleph0.{1} := by
    rw [Cardinal.mk_congr (equivN.trans Equiv.ulift.symm)]
    simp
  refine ⟨h, ?_⟩
  rw [h]
  exact Order.succ_le_of_lt (Cardinal.cantor _)

end OMA.X213w7_109695

theorem OMA.solution : type_of% @OMA.S_mo_109695.main :=
  ⟨OMA.X213w7_109695.part1, OMA.X213w7_109695.part2, OMA.X213w7_109695.part3⟩
