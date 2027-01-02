import OMAStatements.S_mo_221660_c2
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel

open OMA.S_mo_221660_c2

theorem OMA.solution : type_of% @OMA.S_mo_221660_c2.main := by
  intro A M _ _ d δ f U V R u v k dd ee chain commute cu cv ck
  let h : M →+ M := u + v.comp R + k
  have contract (m : M) : δ (h m) + h (δ m) = m := by
    calc
      _ = (δ (u m) + u (δ m)) + (δ (v (R m)) + v (δ (R m))) +
          (δ (k m) + k (δ m)) := by
        simp only [h, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, commute]
        abel
      _ = m := by rw [← cu, ← cv, ← ck]; abel
  refine ⟨?_, h, contract, ?_, ?_⟩
  · rintro ⟨m,a⟩
    apply Prod.ext
    · change δ (δ m + f a) + f (-d a) = 0
      rw [map_add,ee,chain,map_neg]
      abel
    · change -d (-d a) = 0
      simp [dd]
  · intro a
    refine ⟨rfl, Prod.ext ?_ rfl⟩
    change δ (-h (f a)) + f a = -h (f (-d a))
    rw [map_neg,map_neg,map_neg,neg_neg,← chain]
    calc
      _ = -δ (h (f a)) + (δ (h (f a)) + h (δ (f a))) := by rw [contract]
      _ = _ := by abel
  · rintro ⟨m,a⟩
    refine ⟨rfl, Prod.ext ?_ ?_⟩
    · change (δ (h m) + f 0) + h (δ m + f a) = m - -h (f a)
      rw [map_zero, add_zero, map_add, ← add_assoc, contract, sub_neg_eq_add]
    · change -d 0 + 0 = a - a
      simp
