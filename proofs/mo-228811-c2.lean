import OMAStatements.S_mo_228811_c2
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open OMA.S_mo_228811_c2 Finset

private theorem idCycles (n : ℕ) : cycles (1 : Sn n) = n := by
  classical
  unfold cycles
  rw [Finset.card_image_of_injective]
  · simp
  · intro x y h
    have mem : x ∈ Set.range (fun k : ℤ => ((1 : Sn n)^k) x) :=
      ⟨0, by simp⟩
    dsimp only at h
    rw [h] at mem
    obtain ⟨k,hk⟩ := mem
    simpa using hk.symm

private theorem shift {n : ℕ} {R : Type} [CommSemiring R] (g : Sn n) (x : R) :
    (∑ u : Sn n, x ^ cycles (u*g)) = ordinary n x := by
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)

theorem OMA.solution : type_of% @OMA.S_mo_228811_c2.main := by
  intro n
  refine ⟨idCycles n, ?_⟩
  intro R _ p x y
  refine ⟨?_,?_,?_⟩
  · intro q
    unfold index
    apply Fintype.sum_equiv (Equiv.mulRight p)
    intro g
    change _ = ∑ s : Sn n, if (g*p)⁻¹*s = p⁻¹*q then x^cycles (g*p) * y^cycles s else 0
    have h : ∀ s : Sn n, ((g*p)⁻¹*s = p⁻¹*q) ↔ s = g*q := by
      intro s
      rw [inv_mul_eq_iff_eq_mul]
      simp [mul_assoc]
    simp only [h]
    simp
  · unfold index
    simp_rw [← mul_pow]
    exact shift p (x*y)
  · unfold index
    rw [Finset.sum_comm]
    have h : ∀ g : Sn n, (∑ q : Sn n, y ^ cycles (g*q)) = ordinary n y := by
      intro g
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
    simp_rw [← Finset.mul_sum, h]
    rw [← Finset.sum_mul, shift]
