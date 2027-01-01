import OMAStatements.S_mo_239175_c2
import Mathlib

open Polynomial

namespace NXFact

theorem coeff_le (q r : ℕ[X]) (i : ℕ) :
    q.coeff i * r.coeff r.natDegree ≤ (q * r).coeff (i + r.natDegree) := by
  rw [coeff_mul]
  have hm : (i, r.natDegree) ∈ Finset.HasAntidiagonal.antidiagonal (i + r.natDegree) := by simp
  exact Finset.single_le_sum (f := fun x : ℕ × ℕ => q.coeff x.1 * r.coeff x.2)
    (fun _ _ => Nat.zero_le _) hm

theorem coeff_bound (q r : ℕ[X]) (hr : r ≠ 0) (i : ℕ) :
    q.coeff i ≤ (q * r).coeff (i + r.natDegree) := by
  have h1 : 1 ≤ r.coeff r.natDegree := by
    have : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr
    exact Nat.one_le_iff_ne_zero.mpr this
  calc q.coeff i = q.coeff i * 1 := (mul_one _).symm
    _ ≤ q.coeff i * r.coeff r.natDegree := Nat.mul_le_mul_left _ h1
    _ ≤ _ := coeff_le q r i

theorem deg_bound (q r : ℕ[X]) (hr : r ≠ 0) : q.natDegree ≤ (q * r).natDegree := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [natDegree_mul hq hr]; omega

end NXFact

theorem OMA.solution : type_of% @OMA.S_mo_239175_c2.main := by
  refine ⟨?_, ?_⟩
  · rintro p q r rfl hr
    exact ⟨NXFact.deg_bound q r hr, fun i => NXFact.coeff_bound q r hr i⟩
  · intro p hp
    set N := p.natDegree
    set M := (Finset.range (N + 1)).sup p.coeff
    have hsub : {q : ℕ[X] | q ∣ p} ⊆ {q : ℕ[X] | q.natDegree ≤ N ∧ ∀ i, q.coeff i ≤ M} := by
      rintro q ⟨r, rfl⟩
      have hr : r ≠ 0 := by rintro rfl; simp at hp
      refine ⟨NXFact.deg_bound q r hr, fun i => ?_⟩
      refine le_trans (NXFact.coeff_bound q r hr i) ?_
      by_cases hi : i + r.natDegree ≤ N
      · exact Finset.le_sup (f := (q * r).coeff) (Finset.mem_range.mpr (by omega))
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact Nat.zero_le _
    refine Set.Finite.subset ?_ hsub
    let f : ℕ[X] → (Fin (N + 1) → ℕ) := fun q i => q.coeff i
    have hinj : Set.InjOn f {q : ℕ[X] | q.natDegree ≤ N ∧ ∀ i, q.coeff i ≤ M} := by
      intro a ha b hb hab
      have ha' := ha.1; have hb' := hb.1
      ext i
      by_cases hi : i ≤ N
      · have := congrFun hab ⟨i, by omega⟩
        simpa [f] using this
      · rw [coeff_eq_zero_of_natDegree_lt (by simp only [N] at *; omega), coeff_eq_zero_of_natDegree_lt (by simp only [N] at *; omega)]
    refine Set.Finite.of_finite_image ?_ hinj
    refine Set.Finite.subset (Set.Finite.pi (t := fun _ => Set.Iic M) (fun _ => Set.finite_Iic M)) ?_
    rintro _ ⟨q, hq, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_const]
    exact fun i => hq.2 i
