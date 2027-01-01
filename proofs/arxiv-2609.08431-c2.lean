import OMAStatements.S_arxiv_2609_08431_c2
import Mathlib

namespace Lane5Ke1Sha577

open OMA.S_arxiv_2609_08431_c2

instance fact577 : Fact (Nat.Prime 577) := ⟨by norm_num⟩

def hh (a : ZMod 577) : ℤ := if a = 0 then 0 else if a ^ 288 = 1 then 1 else -1

set_option maxRecDepth 100000 in
theorem sum_hh : ∑ x : ZMod 577, hh (x ^ 3 + 34 * x) = 2 := by decide

theorem ringChar_ne : ringChar (ZMod 577) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; norm_num

theorem chi_eq (a : ZMod 577) : quadraticChar (ZMod 577) a = hh a := by
  unfold hh
  by_cases ha : a = 0
  · simp [ha]
  · rw [if_neg ha, quadraticChar_eq_pow_of_char_ne_two ringChar_ne ha, ZMod.card]

theorem card_fiber (c : ZMod 577) :
    ((Finset.univ.filter fun y : ZMod 577 => y ^ 2 = c).card : ℤ) = hh c + 1 := by
  rw [← chi_eq, ← quadraticChar_card_sqrts ringChar_ne c, Set.toFinset_ofPred]

theorem card_points : affinePointsMod577.card = 579 := by
  have h : (affinePointsMod577.card : ℤ) = 579 := by
    unfold affinePointsMod577
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    have h2 : ∀ x : ZMod 577,
        (∑ y : ZMod 577, if y ^ 2 = x ^ 3 + 34 * x then (1 : ℤ) else 0) =
          hh (x ^ 3 + 34 * x) + 1 := by
      intro x
      rw [← card_fiber, Finset.card_filter]
      push_cast
      rfl
    simp only [h2, Finset.sum_add_distrib, sum_hh]
    simp [ZMod.card]
  exact_mod_cast h

theorem delta : E.Δ = -(2 ^ 9 * 17 ^ 3) := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, E]

end Lane5Ke1Sha577

open Lane5Ke1Sha577 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_08431_c2.main := by
  have hc := card_points
  have ha : OMA.S_arxiv_2609_08431_c2.a577 = -2 := by
    unfold OMA.S_arxiv_2609_08431_c2.a577
    rw [hc]; norm_num
  refine ⟨by norm_num, by norm_num, delta, ?_, hc, ha, ?_⟩
  · rw [delta]; norm_num
  · rw [ha]; norm_num
