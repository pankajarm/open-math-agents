import OMAStatements.S_mo_120589_c2
import Mathlib

namespace ResPrimes
open Polynomial

lemma res_ne {f g : ℤ[X]} (h : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    resultant f g ≠ 0 := by
  intro h0
  have := resultant_ne_zero _ _ h
  rw [resultant_map_map] at this
  have e1 : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  have e2 : (g.map (Int.castRingHom ℚ)).natDegree = g.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) g
  rw [e1, e2, h0, map_zero] at this
  exact this rfl

lemma dvd_res {f g : ℤ[X]} (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hm : m ≠ 0)
    {p x : ℤ} (h1 : p ∣ f.eval x) (h2 : p ∣ g.eval x) : p ∣ resultant f g m n := by
  obtain ⟨a, b, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg (Or.inl hm)
  have := congrArg (eval x) e
  rw [eval_add, eval_mul, eval_mul, eval_C] at this
  rw [← this]
  exact dvd_add (h1.mul_right _) (h2.mul_right _)

end ResPrimes

open ResPrimes Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_120589_c2.main := by
  intro f g hf hg hcop
  have hR := res_ne hcop
  have part : ∀ (p : ℕ) (n : ℤ), p.Prime → (p : ℤ) ∣ f.eval n → (p : ℤ) ∣ g.eval n →
      (p : ℤ) ∣ resultant f g ∧ (p : ℤ) ∣ (f * g).leadingCoeff * discr (f * g) := by
    intro p n _ h1 h2
    refine ⟨dvd_res _ _ le_rfl le_rfl hf.ne' h1 h2, ?_⟩
    have hf0 : f ≠ 0 := fun h => by rw [h, natDegree_zero] at hf; exact lt_irrefl 0 hf
    have hg0 : g ≠ 0 := fun h => by rw [h, natDegree_zero] at hg; exact lt_irrefl 0 hg
    have hdeg : (f * g).natDegree = f.natDegree + g.natDegree := natDegree_mul hf0 hg0
    have hF : (p : ℤ) ∣ (f * g).eval n := by rw [eval_mul]; exact h1.mul_right _
    have hF' : (p : ℤ) ∣ (derivative (f * g)).eval n := by
      rw [derivative_mul, eval_add, eval_mul, eval_mul]
      exact dvd_add (dvd_mul_of_dvd_right h2 _) (h1.mul_right _)
    have key := dvd_res ((f * g).natDegree) ((f * g).natDegree - 1) le_rfl
      (natDegree_derivative_le _) (by omega) hF hF'
    have hpos : 0 < (f * g).degree := by
      rw [← natDegree_pos_iff_degree_pos]; omega
    rw [resultant_deriv hpos, mul_assoc] at key
    exact (Units.dvd_mul_left (u := (-1 : ℤˣ) ^ ((f * g).natDegree * ((f * g).natDegree - 1) / 2))).1
      (by push_cast; exact key)
  refine ⟨hR, part, ?_⟩
  refine (Set.finite_le_nat (resultant f g).natAbs).subset ?_
  rintro p ⟨hp, n, h1, h2⟩
  have := (part p n hp h1 h2).1
  exact Nat.le_of_dvd (Int.natAbs_pos.2 hR) (Int.natCast_dvd.1 this)
