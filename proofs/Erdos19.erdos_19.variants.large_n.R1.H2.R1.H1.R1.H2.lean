import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1

/-!
Double-counting proof of `OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1.H2`:
through a 2-edge `A = {i, j}` of degree at least `n` in a linear pair-covering family,
at least four (hence at least two) further 2-edges meet `A`.
-/

open Finset

private lemma side_bound {n : ℕ} (K : Finset (Finset (Fin n)))
    (hcard : ∀ B ∈ K, 2 ≤ B.card)
    (hunique : ∀ x y : Fin n, x ≠ y → ∃! B, B ∈ K ∧ x ∈ B ∧ y ∈ B)
    (i j : Fin n) (hij : i ≠ j)
    (M : Finset (Finset (Fin n)))
    (hMK : ∀ B ∈ M, B ∈ K)
    (hi : ∀ B ∈ M, i ∈ B)
    (hj : ∀ B ∈ M, j ∉ B) :
    2 * M.card ≤ (n - 2) + (M.filter (fun B => B.card = 2)).card := by
  classical
  have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase i) := by
    intro B₁ hB₁ B₂ hB₂ hne
    change Disjoint (B₁.erase i) (B₂.erase i)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_erase] at hx₁ hx₂
    have huniq := hunique i x (Ne.symm hx₁.1)
    exact hne (huniq.unique ⟨hMK B₁ hB₁, hi B₁ hB₁, hx₁.2⟩ ⟨hMK B₂ hB₂, hi B₂ hB₂, hx₂.2⟩)
  have hsub : M.biUnion (fun B => B.erase i) ⊆ (Finset.univ.erase i).erase j := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨B, hBM, hxB⟩ := hx
    rw [Finset.mem_erase] at hxB
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨?_, hxB.1, Finset.mem_univ x⟩
    intro hxj
    subst hxj
    exact hj B hBM hxB.2
  have hbi_card : (M.biUnion (fun B => B.erase i)).card ≤ n - 2 := by
    calc (M.biUnion (fun B => B.erase i)).card
        ≤ ((Finset.univ.erase i).erase j).card := Finset.card_le_card hsub
      _ = n - 2 := by
        have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        omega
  have hsum_le : ∑ B ∈ M, (B.erase i).card ≤ n - 2 := by
    rwa [← Finset.card_biUnion hdisj]
  have hpart :
      ∑ B ∈ M, (B.erase i).card =
      ∑ B ∈ M.filter (fun B => B.card = 2), (B.erase i).card +
      ∑ B ∈ M.filter (fun B => ¬ B.card = 2), (B.erase i).card :=
    (Finset.sum_filter_add_sum_filter_not M (fun B => B.card = 2) (fun B => (B.erase i).card)).symm
  have h1 : (M.filter (fun B => B.card = 2)).card ≤
      ∑ B ∈ M.filter (fun B => B.card = 2), (B.erase i).card := by
    calc (M.filter (fun B => B.card = 2)).card
        = ∑ _B ∈ M.filter (fun B => B.card = 2), 1 := by simp
      _ ≤ ∑ B ∈ M.filter (fun B => B.card = 2), (B.erase i).card := by
          refine Finset.sum_le_sum fun B hB => ?_
          rw [Finset.mem_filter] at hB
          rw [Finset.card_erase_of_mem (hi B hB.1), hB.2]
  have h2 : 2 * (M.filter (fun B => ¬ B.card = 2)).card ≤
      ∑ B ∈ M.filter (fun B => ¬ B.card = 2), (B.erase i).card := by
    calc 2 * (M.filter (fun B => ¬ B.card = 2)).card
        = ∑ _B ∈ M.filter (fun B => ¬ B.card = 2), 2 := by simp [mul_comm]
      _ ≤ ∑ B ∈ M.filter (fun B => ¬ B.card = 2), (B.erase i).card := by
          refine Finset.sum_le_sum fun B hB => ?_
          rw [Finset.mem_filter] at hB
          have hge2 := hcard B (hMK B hB.1)
          rw [Finset.card_erase_of_mem (hi B hB.1)]
          omega
  have hcard_split : M.card =
      (M.filter (fun B => B.card = 2)).card + (M.filter (fun B => ¬ B.card = 2)).card := by
    simpa using (Finset.sum_filter_add_sum_filter_not M (fun B => B.card = 2) (fun _ => (1 : ℕ))).symm
  omega

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1.H2 := by
  classical
  intro n K hcard hunique S hsub hdeg A hAS hA2
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hA2
  have hn2 : 2 ≤ n := by
    have hcard_fin : 2 ≤ (Finset.univ : Finset (Fin n)).card := by
      have : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hc := Finset.card_le_card this
      rwa [Finset.card_pair hij] at hc
    simpa [Fintype.card_fin] using hcard_fin
  set N := (S.erase {i, j}).filter (fun B => ({i, j} ∩ B).Nonempty)
  have hN_ge : n ≤ N.card := hdeg {i, j} hAS
  set Ni := N.filter (fun B => i ∈ B)
  set Nj := N.filter (fun B => j ∈ B)
  have hno_both : ∀ B ∈ N, ¬ (i ∈ B ∧ j ∈ B) := by
    intro B hBN ⟨hiB, hjB⟩
    have hBS : B ∈ S.erase {i, j} := (Finset.mem_filter.mp hBN).1
    have hne : B ≠ {i, j} := (Finset.mem_erase.mp hBS).1
    have hBK : B ∈ K := hsub (Finset.mem_erase.mp hBS).2
    have hAK : ({i, j} : Finset (Fin n)) ∈ K := hsub hAS
    exact hne ((hunique i j hij).unique ⟨hBK, hiB, hjB⟩ ⟨hAK, by simp, by simp⟩)
  have hNj_eq : Nj = N.filter (fun B => ¬ i ∈ B) := by
    ext B
    simp only [Nj, Finset.mem_filter]
    constructor
    · rintro ⟨hBN, hjB⟩
      exact ⟨hBN, fun hiB => hno_both B hBN ⟨hiB, hjB⟩⟩
    · rintro ⟨hBN, hniB⟩
      refine ⟨hBN, ?_⟩
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hBN).2
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx.1 with rfl | rfl
      · exact absurd hx.2 hniB
      · exact hx.2
  have hN_split : N.card = Ni.card + Nj.card := by
    rw [hNj_eq]
    simpa [Ni] using (Finset.sum_filter_add_sum_filter_not N (fun B => i ∈ B) (fun _ => (1 : ℕ))).symm
  have hbi := side_bound K hcard hunique i j hij Ni
    (fun B hB => hsub (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1).2)
    (fun B hB => (Finset.mem_filter.mp hB).2)
    (fun B hB hjB => hno_both B (Finset.mem_filter.mp hB).1 ⟨(Finset.mem_filter.mp hB).2, hjB⟩)
  have hbj := side_bound K hcard hunique j i hij.symm Nj
    (fun B hB => hsub (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1).2)
    (fun B hB => (Finset.mem_filter.mp hB).2)
    (fun B hB hiB => hno_both B (Finset.mem_filter.mp hB).1 ⟨hiB, (Finset.mem_filter.mp hB).2⟩)
  set T := (S.erase {i, j}).filter (fun B => ({i, j} ∩ B).Nonempty ∧ B.card = 2)
  have hT_eq : T = N.filter (fun B => B.card = 2) := by
    ext B
    simp only [T, N, Finset.mem_filter]
    tauto
  have hdisj_T : Disjoint (Ni.filter (fun B => B.card = 2)) (Nj.filter (fun B => B.card = 2)) := by
    rw [Finset.disjoint_left]
    intro B hBi hBj
    exact hno_both B (Finset.mem_filter.mp (Finset.mem_filter.mp hBi).1).1
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hBi).1).2,
       (Finset.mem_filter.mp (Finset.mem_filter.mp hBj).1).2⟩
  have hsub_T : Ni.filter (fun B => B.card = 2) ∪ Nj.filter (fun B => B.card = 2) ⊆ T := by
    rw [hT_eq]
    intro B hB
    rw [Finset.mem_union] at hB
    rcases hB with hBi | hBj
    · exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hBi).1).1, (Finset.mem_filter.mp hBi).2⟩
    · exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hBj).1).1, (Finset.mem_filter.mp hBj).2⟩
  have hT_ge : (Ni.filter (fun B => B.card = 2)).card + (Nj.filter (fun B => B.card = 2)).card ≤ T.card := by
    rw [← Finset.card_union_of_disjoint hdisj_T]
    exact Finset.card_le_card hsub_T
  omega
