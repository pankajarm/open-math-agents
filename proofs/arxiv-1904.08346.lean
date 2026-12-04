import OMAStatements.S_arxiv_1904_08346
import Mathlib

namespace OMA.W207S1904

open OMA.S_arxiv_1904_08346

theorem rel_gen {n : ℕ} (i : Fin n) :
    generator i * generator i =
      -(2 * ∑ j ∈ Finset.univ.filter (· < i), generator j * generator i) := by
  have h : Ideal.Quotient.mk (relations n) (MvPolynomial.X i ^ 2 + 2 * MvPolynomial.X i *
      ∑ j ∈ Finset.univ.filter (· < i), MvPolynomial.X j) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i, rfl⟩
  simp only [map_add, map_mul, map_pow, map_sum, map_ofNat] at h
  simp only [generator]
  have h2 : (Ideal.Quotient.mk (relations n)) (MvPolynomial.X i) ^ 2 =
      -(2 * (Ideal.Quotient.mk (relations n)) (MvPolynomial.X i) *
        ∑ j ∈ Finset.univ.filter (· < i), (Ideal.Quotient.mk (relations n)) (MvPolynomial.X j)) :=
    eq_neg_of_add_eq_zero_left h
  rw [← pow_two, h2, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem gen_mul_mem {n : ℕ} : ∀ (k : ℕ) (i : Fin n), i.val = k → ∀ s : Finset (Fin n),
    generator i * squarefree s ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i hik s
  by_cases hs : i ∈ s
  · have hsq : squarefree s = generator i * squarefree (s.erase i) := by
      simp only [squarefree]
      rw [← Finset.mul_prod_erase s _ hs]
    have : generator i * squarefree s =
        -(2 * ∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree s) := by
      have e : ∑ j ∈ Finset.univ.filter (· < i), generator j * (generator i * squarefree (s.erase i))
          = (∑ j ∈ Finset.univ.filter (· < i), generator j * generator i) *
            squarefree (s.erase i) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsq, ← mul_assoc, rel_gen, e]
      ring
    rw [this, two_mul]
    have hsum : ∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree s ∈
        Submodule.span ℂ (Set.range (squarefree (n := n))) := by
      refine Submodule.sum_mem _ fun j hj => ?_
      have hj' : j < i := (Finset.mem_filter.mp hj).2
      exact ih j.val (hik ▸ hj') j rfl s
    exact Submodule.neg_mem _ (Submodule.add_mem _ hsum hsum)
  · have : generator i * squarefree s = squarefree (insert i s) := by
      simp only [squarefree]
      rw [Finset.prod_insert hs]
    rw [this]
    exact Submodule.subset_span ⟨_, rfl⟩

theorem gen_mul_mem' {n : ℕ} (i : Fin n) (v : DotLine n)
    (hv : v ∈ Submodule.span ℂ (Set.range (squarefree (n := n)))) :
    generator i * v ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact gen_mul_mem _ i rfl s
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem all_mem {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Ideal.Quotient.mk (relations n) p ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : Ideal.Quotient.mk (relations n) (MvPolynomial.C a) = a • squarefree ∅ := by
      simp only [squarefree, Finset.prod_empty]
      exact Algebra.algebraMap_eq_smul_one (A := DotLine n) a
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul, mul_comm]
    exact gen_mul_mem' i _ hp

end OMA.W207S1904

open OMA.S_arxiv_1904_08346 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08346.main := by
  intro n _
  have h : Submodule.span ℂ (Set.range (squarefree (n := n))) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact OMA.W207S1904.all_mem p
  refine ⟨h, ?_⟩
  have h2 := finrank_range_le_card (R := ℂ) (b := squarefree (n := n))
  rw [Set.finrank, h, finrank_top] at h2
  simpa [Fintype.card_finset] using h2
