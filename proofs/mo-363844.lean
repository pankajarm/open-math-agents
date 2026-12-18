import OMAStatements.S_mo_363844
import Mathlib.Tactic.SplitIfs

open OMA.S_mo_363844

namespace OMA_mo_363844

private lemma cyclicPow_eq (A : E1Algebra) {n : Nat} (x : CycBar A n) :
    ∀ k : Nat, k ≤ n + 1 → ∀ j : Fin (n + 1),
      cyclicPow A k x j = x ⟨(j.val + (n + 1 - k)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
  intro k
  induction k with
  | zero =>
    intro _ j
    simp only [cyclicPow, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    intro hk j
    rw [cyclicPow]
    unfold cyclicOp
    split_ifs with hj0
    · rw [ih (by omega)]
      congr 1
      apply Fin.ext
      dsimp only
      have h1 : n + (n + 1 - k) = (n + 1) + (n - k) := by omega
      have h2 : j.val + (n + 1 - (k + 1)) = n - k := by omega
      rw [h1, h2, Nat.add_mod_left]
    · rw [ih (by omega)]
      congr 1
      apply Fin.ext
      dsimp only
      have h1 : j.val - 1 + (n + 1 - k) = j.val + (n + 1 - (k + 1)) := by omega
      rw [h1]

private def freeBoolAlg : E1Algebra where
  Carrier := List Bool
  one := []
  mul := List.append
  mul_assoc := List.append_assoc
  one_mul := List.nil_append
  mul_one := List.append_nil

end OMA_mo_363844

theorem OMA.solution : type_of% @OMA.S_mo_363844.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B n
    refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro i x
      apply Prod.ext <;> funext j <;> simp only [cycPhi, face, tensorAlg]
      · by_cases h1 : i.val < n + 1
        · by_cases h2 : j.val < i.val
          · simp [h1, h2]
          · by_cases h3 : j.val = i.val <;> simp [h1, h2, h3]
        · by_cases h2 : j.val = 0 <;> simp [h1, h2]
      · by_cases h1 : i.val < n + 1
        · by_cases h2 : j.val < i.val
          · simp [h1, h2]
          · by_cases h3 : j.val = i.val <;> simp [h1, h2, h3]
        · by_cases h2 : j.val = 0 <;> simp [h1, h2]
    · intro i x
      apply Prod.ext <;> funext j <;> simp only [cycPhi, degen, tensorAlg] <;>
        (split_ifs <;> simp_all)
      all_goals (split_ifs <;> simp_all)
    · intro x
      apply Prod.ext <;> funext j <;> simp only [cycPhi, cyclicOp] <;> split_ifs <;> simp_all
    · intro x
      funext j
      rw [OMA_mo_363844.cyclicPow_eq A x (n + 1) (Nat.le_refl _)]
      simp only [Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt j.isLt]
  · intro A B
    let f : HH0 (tensorAlg A B) → HH0 A × HH0 B :=
      Quot.lift (fun p => (Quot.mk (HH0Rel A) p.1, Quot.mk (HH0Rel B) p.2)) (by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩, h1, h2⟩
        simp only [tensorAlg, Prod.mk.injEq] at h1 h2
        exact Prod.ext (Quot.sound ⟨u₁, v₁, h1.1, h2.1⟩) (Quot.sound ⟨u₂, v₂, h1.2, h2.2⟩))
    let gAux : A.Carrier → HH0 B → HH0 (tensorAlg A B) := fun a =>
      Quot.lift (fun b => Quot.mk (HH0Rel (tensorAlg A B)) (a, b)) (by
        rintro b₁ b₂ ⟨u, v, hb1, hb2⟩
        exact Quot.sound ⟨(a, u), (A.one, v),
          Prod.ext (A.mul_one a).symm hb1,
          Prod.ext (A.one_mul a).symm hb2⟩)
    let g : HH0 A × HH0 B → HH0 (tensorAlg A B) := fun p =>
      Quot.lift (fun a => gAux a p.2) (by
        rintro a₁ a₂ ⟨u, v, ha1, ha2⟩
        induction p.2 using Quot.ind with
        | _ b =>
          exact Quot.sound ⟨(u, b), (v, B.one),
            Prod.ext ha1 (B.mul_one b).symm,
            Prod.ext ha2 (B.one_mul b).symm⟩) p.1
    refine ⟨f, ⟨g, ?_, ?_⟩, fun _ _ => rfl⟩
    · refine Quot.ind (fun ⟨a, b⟩ => rfl)
    · rintro ⟨qa, qb⟩
      induction qa using Quot.ind with
      | _ a =>
        induction qb using Quot.ind with
        | _ b => rfl
  · refine ⟨OMA_mo_363844.freeBoolAlg, [true], [false], ?_⟩
    intro h
    have h1 := congrArg List.head? h
    exact Bool.noConfusion (Option.some.inj h1)
