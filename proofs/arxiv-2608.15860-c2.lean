import OMAStatements.S_arxiv_2608_15860_c2
import Mathlib

namespace SplitLattice
open OMA.S_arxiv_2608_15860_c2

/-- Ten interesting pairs. -/
def e : Fin 10 → Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  ![(0, 2, 1, 3), (0, 5, 1, 2), (0, 5, 1, 4), (1, 2, 3, 5), (1, 4, 0, 2), (2, 4, 0, 3), (2, 4, 0, 5),
    (2, 4, 3, 5), (2, 5, 1, 4), (3, 4, 2, 5)]

/-- The ten partitions. -/
def pt : Fin 10 → X :=
  ![⟨{0, 1, 2}, by decide⟩, ⟨{0, 1, 3}, by decide⟩, ⟨{0, 1, 4}, by decide⟩, ⟨{0, 1, 5}, by decide⟩,
    ⟨{0, 2, 3}, by decide⟩, ⟨{0, 2, 4}, by decide⟩, ⟨{0, 2, 5}, by decide⟩, ⟨{0, 3, 4}, by decide⟩,
    ⟨{0, 3, 5}, by decide⟩, ⟨{0, 4, 5}, by decide⟩]

/-- The values of the ten functions on the ten partitions. -/
def M : Fin 10 → Fin 10 → ℤ :=
  ![![0, 0, 0, 0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, -1, -1],
    ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1, 0, -1, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 1, 0],
    ![0, 0, -1, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0]]

lemma e_interesting : ∀ k, Interesting (e k).1 (e k).2.1 (e k).2.2.1 (e k).2.2.2 := by
  decide +kernel

lemma v_eq : ∀ k l, v (e k).1 (e k).2.1 (e k).2.2.1 (e k).2.2.2 (pt l) = M k l := by
  decide +kernel

lemma pt_bij : Function.Bijective pt := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor <;> decide +kernel

lemma even_v : ∀ i j p q, Interesting i j p q → Even (∑ x, v i j p q x) := by
  decide +kernel

lemma sum_eq (φ : X → ℤ) : ∑ x, φ x = ∑ l, φ (pt l) :=
  (pt_bij.sum_comp φ).symm

lemma comb_iff (φ : X → ℤ) (c : Fin 10 → ℤ) :
    φ = ∑ k, c k • v (e k).1 (e k).2.1 (e k).2.2.1 (e k).2.2.2 ↔
      ∀ l, φ (pt l) = ∑ k, c k * M k l := by
  constructor
  · intro h l
    rw [h, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, v_eq, smul_eq_mul]
  · intro h
    funext x
    obtain ⟨l, rfl⟩ := pt_bij.2 x
    rw [h l, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, v_eq, smul_eq_mul]

/-- The ten linear equations, written out. -/
lemma system (f c : Fin 10 → ℤ) : (∀ l, f l = ∑ k, c k * M k l) ↔
    f 0 = -c 3 ∧ f 1 = -c 5 ∧ f 2 = -c 8 ∧ f 3 = c 6 ∧ f 4 = c 4 ∧ f 5 = c 0 + c 7 ∧
    f 6 = c 0 + c 2 - c 4 - c 8 + c 9 ∧ f 7 = c 9 ∧
    f 8 = -c 1 + c 2 + c 3 + c 5 - c 6 + c 7 ∧ f 9 = -c 1 := by
  simp only [Fin.forall_fin_succ, Fin.sum_univ_succ, M]
  simp [Fin.succ, sub_eq_add_neg, add_assoc]

lemma exists_unique_comb (φ : X → ℤ) (h : Even (∑ x, φ x)) :
    ∃! c : Fin 10 → ℤ, φ = ∑ k, c k • v (e k).1 (e k).2.1 (e k).2.2.1 (e k).2.2.2 := by
  simp only [comb_iff]
  rw [sum_eq] at h
  generalize hf : (fun l => φ (pt l)) = f
  have hf' : ∀ l, φ (pt l) = f l := fun l => congrFun hf l
  simp only [hf', system] at h ⊢
  obtain ⟨m, hm⟩ := h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hm
  have hm : f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + 0))))))))) = m + m := hm
  refine ⟨![m - f 0 - f 1 - f 2 - f 3 - f 7 - f 8, -f 9,
    m - f 2 - f 5 - f 7 - f 9, -f 0, f 4, -f 1, f 3, m - f 4 - f 6 - f 9, -f 2, f 7], ?_, ?_⟩
  · beta_reduce
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val] <;> omega
  · intro c hc
    funext k
    fin_cases k <;> simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;> omega

end SplitLattice

open OMA.S_arxiv_2608_15860_c2 SplitLattice in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15860_c2.main := by
  have mem_even : ∀ φ : X → ℤ, Even (∑ x, φ x) → φ ∈ realizable := by
    intro φ h
    obtain ⟨c, hc, -⟩ := exists_unique_comb φ h
    have hc : φ = ∑ k, c k • v (e k).1 (e k).2.1 (e k).2.2.1 (e k).2.2.2 := hc
    rw [hc]
    refine AddSubgroup.sum_mem _ fun k _ => AddSubgroup.zsmul_mem _ ?_ _
    exact AddSubgroup.subset_closure ⟨_, _, _, _, e_interesting k, rfl⟩
  refine ⟨fun φ => ⟨fun h => ?_, mem_even φ⟩, ⟨e, e_interesting, exists_unique_comb⟩, ?_⟩
  · refine AddSubgroup.closure_induction (p := fun φ _ => Even (∑ x, φ x)) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨i, j, p, q, hI, rfl⟩
      exact even_v i j p q hI
    · simp
    · intro a b _ _ ha hb
      simpa [Finset.sum_add_distrib] using ha.add hb
    · intro a _ ha
      simpa using ha
  · rintro L ⟨φ₀, h₀⟩ hodd hcl
    have shift : ∀ w ∈ realizable, ∀ φ ∈ L, φ + w ∈ L ∧ φ - w ∈ L := by
      intro w hw
      refine AddSubgroup.closure_induction (p := fun w _ => ∀ φ ∈ L, φ + w ∈ L ∧ φ - w ∈ L)
        ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨i, j, p, q, hI, rfl⟩ φ hφ
        exact hcl φ hφ i j p q hI
      · intro φ hφ
        simpa using hφ
      · intro a b _ _ ha hb φ hφ
        refine ⟨?_, ?_⟩
        · rw [← add_assoc]; exact (hb _ (ha φ hφ).1).1
        · rw [← sub_sub]; exact (hb _ (ha φ hφ).2).2
      · intro a _ ha φ hφ
        rw [← sub_eq_add_neg, sub_neg_eq_add]
        exact (ha φ hφ).symm
    refine Set.Subset.antisymm hodd fun ψ hψ => ?_
    have hψ : Odd (∑ x, ψ x) := hψ
    have h1 : ψ - φ₀ ∈ realizable := by
      refine mem_even _ ?_
      simpa [Finset.sum_sub_distrib] using hψ.sub_odd (hodd _ h₀)
    simpa using (shift _ h1 _ h₀).1
