import OMAStatements.S_arxiv_2202_08169_c2
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic

open OMA.S_arxiv_2202_08169_c2

private theorem idx {G H : Type} [Group G] [Group H]
    (f : G →* H) (h : Function.Surjective f) : f.ker.index = Nat.card H := by
  rw [Subgroup.index_ker, f.range_eq_top_of_surjective h, Subgroup.card_top]

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08169_c2.main := by
  intro G D _ _ _ n _ d r v s dv rv hs f g
  have hf : Function.Surjective f := by
    intro u
    refine ⟨⟨v ^ u.toAdd.val, ?_⟩, ?_⟩
    · change d (v ^ u.toAdd.val) = 1
      rw [map_pow, dv, one_pow]
    · change r (v ^ u.toAdd.val) = u
      rw [map_pow, rv]
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow]
      change u.toAdd.val • (1 : ZMod n) = u.toAdd
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hg : Function.Surjective g := by
    intro u
    exact ⟨⟨s u, (hs u).2⟩, (hs u).1⟩
  refine ⟨?_, idx g hg, ?_⟩
  · rw [idx f hf, Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n),
      Nat.card_eq_fintype_card, ZMod.card]
  · exact ⟨{
      toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun y => ⟨⟨y.val.val, y.property⟩, y.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
    }⟩
