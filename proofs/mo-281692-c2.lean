import OMAStatements.S_mo_281692_c2
import Mathlib

namespace OMA.W5_mo_281692

open OMA.S_mo_281692_c2 MvPolynomial

theorem finrank_planeForms (K : Type) [Field K] (m : ℕ) :
    Module.finrank K (planeForms K m) = Nat.choose (m + 2) 2 := by
  have h1 : planeForms K m = AddMonoidAlgebra.supported K K
      (↑(Finset.univ.finsuppAntidiag m : Finset (Fin 3 →₀ ℕ)) : Set (Fin 3 →₀ ℕ)) := by
    rw [planeForms, homogeneousSubmodule_eq_finsupp_supported]
    congr 1
    ext d
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [h1, LinearEquiv.finrank_eq (AddMonoidAlgebra.supportedEquivFinsupp _)]
  rw [Module.finrank_finsupp_self]
  simp only [Finset.coe_sort_coe, Fintype.card_coe]
  rw [Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [show 3 + m - 1 = m + 2 by omega, Nat.choose_symm_of_eq_add]
  omega


noncomputable def crossForm {K : Type} [Field K] (q : Fin 3 → K) :
    Fin 3 → MvPolynomial (Fin 3) K :=
  ![C (q 2) * X 1 - C (q 1) * X 2, C (q 0) * X 2 - C (q 2) * X 0,
    C (q 1) * X 0 - C (q 0) * X 1]

theorem crossForm_hom {K : Type} [Field K] (q : Fin 3 → K) (k : Fin 3) :
    (crossForm q k).IsHomogeneous 1 := by
  fin_cases k <;>
  exact (homogeneousSubmodule (Fin 3) K 1).sub_mem (isHomogeneous_C_mul_X _ _)
    (isHomogeneous_C_mul_X _ _)

theorem eval_crossForm_self {K : Type} [Field K] (q : Fin 3 → K) (k : Fin 3) :
    eval q (crossForm q k) = 0 := by
  fin_cases k <;> simp [crossForm] <;> ring

theorem exists_sep {K : Type} [Field K] (a b : Fin 3 → K) (hb : b ≠ 0)
    (hab : ∀ c : K, a ≠ c • b) : ∃ k, eval a (crossForm b k) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have e0 := hcon 0
  have e1 := hcon 1
  have e2 := hcon 2
  simp [crossForm] at e0 e1 e2
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hb
  apply hab (a l / b l)
  funext t
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl ⊢
  fin_cases l <;> fin_cases t <;> simp at hl ⊢ <;> field_simp <;>
  first
  | linear_combination
  | linear_combination e0 | linear_combination -e0
  | linear_combination e1 | linear_combination -e1
  | linear_combination e2 | linear_combination -e2

theorem interp {K : Type} [Field K] (m n : ℕ) (p : Fin n → Fin 3 → K) (hn : n ≤ m + 1)
    (hp : ∀ i, p i ≠ 0) (hd : ∀ i j, i ≠ j → ∀ c : K, p i ≠ c • p j) (v : Fin n → K) :
    ∃ F ∈ planeForms K m, ∀ i, eval (p i) F = v i := by
  classical
  have hk : ∀ i j, i ≠ j → ∃ k, eval (p i) (crossForm (p j) k) ≠ 0 :=
    fun i j hij => exists_sep _ _ (hp j) (hd i j hij)
  choose! k hk using hk
  have hl : ∀ i, ∃ l, p i l ≠ 0 := fun i => Function.ne_iff.mp (hp i)
  choose l hl using hl
  let G : Fin n → MvPolynomial (Fin 3) K := fun i =>
    (∏ j ∈ Finset.univ.erase i, crossForm (p j) (k i j)) * X (l i) ^ (m + 1 - n)
  have hG : ∀ i, G i ∈ planeForms K m := by
    intro i
    have h1 := IsHomogeneous.prod (Finset.univ.erase i) (fun j => crossForm (p j) (k i j))
      (fun _ => 1) (fun j _ => crossForm_hom _ _)
    have h2 := h1.mul (isHomogeneous_X_pow (R := K) (l i) (m + 1 - n))
    have hc : ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) = n - 1 := by
      simp [Finset.card_erase_of_mem]
    rw [hc] at h2
    have hi := i.2
    rw [show n - 1 + (m + 1 - n) = m by omega] at h2
    exact h2
  have hGi : ∀ i, eval (p i) (G i) ≠ 0 := by
    intro i
    simp only [G, map_mul, map_prod, map_pow, eval_X]
    refine mul_ne_zero ?_ (pow_ne_zero _ (hl i))
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact hk i j (Finset.ne_of_mem_erase hj).symm
  have hGj : ∀ i j, i ≠ j → eval (p j) (G i) = 0 := by
    intro i j hij
    simp only [G, map_mul, map_prod]
    rw [Finset.prod_eq_zero (i := j) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
      (eval_crossForm_self _ _), zero_mul]
  refine ⟨∑ i, (v i / eval (p i) (G i)) • G i, ?_, ?_⟩
  · exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hG i))
  · intro t
    rw [map_sum, Finset.sum_eq_single t]
    · simp only [smul_eval]
      field_simp [hGi t]
    · intro i _ hit
      simp [smul_eval, hGj i t hit]
    · simp


theorem mainP : type_of% @OMA.S_mo_281692_c2.main := by
  intro K _ d n p hd hn hp hdist
  have hsurj : Function.Surjective (evalAt K (d - 3) n p) := by
    intro v
    obtain ⟨F, hF, hFv⟩ := interp (d - 3) n p (by omega) hp hdist v
    refine ⟨⟨F, hF⟩, ?_⟩
    funext i
    exact hFv i
  have : FiniteDimensional K (planeForms K (d - 3)) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 3) K (d - 3))
  have hrk := LinearMap.finrank_range_add_finrank_ker (evalAt K (d - 3) n p)
  have hr : Module.finrank K (LinearMap.range (evalAt K (d - 3) n p)) = n := by
    rw [LinearMap.range_eq_top.mpr hsurj]
    simp
  rw [hr, finrank_planeForms, show d - 3 + 2 = d - 1 by omega] at hrk
  have hker : Module.finrank K (LinearMap.ker (evalAt K (d - 3) n p)) =
      Nat.choose (d - 1) 2 - n := by omega
  refine ⟨hsurj, hker, ?_⟩
  have hle : n ≤ Nat.choose (d - 1) 2 := by omega
  rw [hker, Nat.cast_sub hle]
  ring

end OMA.W5_mo_281692

theorem OMA.solution : type_of% @OMA.S_mo_281692_c2.main := OMA.W5_mo_281692.mainP
