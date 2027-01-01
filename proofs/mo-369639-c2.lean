import OMAStatements.S_mo_369639_c2
import Mathlib

namespace W4P369639

open Finset

lemma inter_le_one {v b : ℕ} (B : Fin b → Finset (Fin v))
    (hu : ∀ p q : Fin v, p ≠ q → ∃! i, p ∈ B i ∧ q ∈ B i) (i j : Fin b) (hij : i ≠ j) :
    (B i ∩ B j).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  by_contra hpq
  rw [Finset.mem_inter] at hp hq
  obtain ⟨k, _, hk⟩ := hu p q hpq
  exact hij ((hk i ⟨hp.1, hq.1⟩).trans (hk j ⟨hp.2, hq.2⟩).symm)

lemma count {v b : ℕ} (B : Fin b → Finset (Fin v)) (h3 : ∀ i, (B i).card = 3)
    (hu : ∀ p q : Fin v, p ≠ q → ∃! i, p ∈ B i ∧ q ∈ B i) (p : Fin v) :
    2 * (Finset.univ.filter fun i => p ∈ B i).card = v - 1 := by
  have hcover : (Finset.univ.erase p) =
      (Finset.univ.filter fun i => p ∈ B i).biUnion (fun i => (B i).erase p) := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion,
      Finset.mem_filter, true_and]
    constructor
    · intro hq
      obtain ⟨i, ⟨hp, hq'⟩, _⟩ := hu p q (Ne.symm hq)
      exact ⟨i, hp, hq, hq'⟩
    · rintro ⟨i, _, hq, _⟩
      exact hq
  have hdisj : ((Finset.univ.filter fun i => p ∈ B i) : Set (Fin b)).PairwiseDisjoint
      (fun i => (B i).erase p) := by
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    rw [Function.onFun, Finset.disjoint_left]
    intro q hqi hqj
    rw [Finset.mem_erase] at hqi hqj
    obtain ⟨k, _, hk⟩ := hu p q (Ne.symm hqi.1)
    exact hij ((hk i ⟨hi, hqi.2⟩).trans (hk j ⟨hj, hqj.2⟩).symm)
  have hc := congrArg Finset.card hcover
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ p),
    Finset.card_univ, Fintype.card_fin] at hc
  rw [hc, Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, smul_eq_mul, mul_comm]
  intro i hi
  rw [Finset.mem_filter] at hi
  rw [Finset.card_erase_of_mem hi.2, h3]

/-- The neighbours of block `i`, split by the point of `B i` they pass through. -/
lemma nbrs {v b : ℕ} (B : Fin b → Finset (Fin v)) (h3 : ∀ i, (B i).card = 3)
    (hu : ∀ p q : Fin v, p ≠ q → ∃! i, p ∈ B i ∧ q ∈ B i) (i : Fin b) :
    2 * (Finset.univ.filter fun j => i ≠ j ∧ (B i ∩ B j).Nonempty).card = 3 * (v - 3) := by
  have hcover : (Finset.univ.filter fun j => i ≠ j ∧ (B i ∩ B j).Nonempty) =
      (B i).biUnion (fun p => (Finset.univ.filter fun j => p ∈ B j).erase i) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_biUnion,
      Finset.mem_filter, true_and]
    constructor
    · rintro ⟨hij, p, hp⟩
      rw [Finset.mem_inter] at hp
      exact ⟨p, hp.1, hij.symm, hp.2⟩
    · rintro ⟨p, hp, hij, hpj⟩
      exact ⟨hij.symm, p, Finset.mem_inter.mpr ⟨hp, hpj⟩⟩
  have hdisj : ((B i : Finset (Fin v)) : Set (Fin v)).PairwiseDisjoint
      (fun p => (Finset.univ.filter fun j => p ∈ B j).erase i) := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj hj'
    rw [Finset.mem_erase, Finset.mem_filter] at hj hj'
    obtain ⟨k, _, hk⟩ := hu p q hpq
    exact hj.1 ((hk j ⟨hj.2.2, hj'.2.2⟩).trans (hk i ⟨hp, hq⟩).symm)
  have hv : 3 ≤ v := by
    have := Finset.card_le_univ (B i)
    rwa [h3, Fintype.card_fin] at this
  have hterm : ∀ p ∈ B i, ((Finset.univ.filter fun j => p ∈ B j).erase i).card = (v - 1) / 2 - 1 := by
    intro p hp
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)]
    have := count B h3 hu p
    omega
  obtain ⟨p, hp⟩ : (B i).Nonempty := Finset.card_pos.mp (by rw [h3]; norm_num)
  have hc := count B h3 hu p
  rw [hcover, Finset.card_biUnion hdisj, Finset.sum_congr rfl hterm, Finset.sum_const, h3,
    smul_eq_mul]
  omega

/-- Counting incidences gives seven blocks on seven points. -/
lemma seven {b : ℕ} (B : Fin b → Finset (Fin 7)) (h3 : ∀ i, (B i).card = 3)
    (hu : ∀ p q : Fin 7, p ≠ q → ∃! i, p ∈ B i ∧ q ∈ B i) : b = 7 := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset (Fin 7))) (t := (Finset.univ : Finset (Fin b))) (fun p i => p ∈ B i)
  have h1 : ∀ p ∈ (Finset.univ : Finset (Fin 7)),
      (Finset.bipartiteAbove (fun p i => p ∈ B i) Finset.univ p).card = 3 := by
    intro p _
    have := count B h3 hu p
    change (Finset.univ.filter fun i => p ∈ B i).card = 3
    omega
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin b)),
      (Finset.bipartiteBelow (fun p i => p ∈ B i) Finset.univ i).card = 3 := by
    intro i _
    rw [← h3 i]
    congr 1
    ext p
    simp [Finset.bipartiteBelow]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2] at h
  simp at h
  omega

end W4P369639

open OMA.S_mo_369639_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_369639_c2.main := by
  classical
  intro v b B h3 hu
  have hN : ∀ i, (blockGraph B).neighborSet i =
      ((Finset.univ.filter fun j => i ≠ j ∧ (B i ∩ B j).Nonempty : Finset (Fin b)) : Set (Fin b)) := by
    intro i
    ext j
    simp [blockGraph, SimpleGraph.mem_neighborSet]
  refine ⟨fun i => ?_, fun p => ⟨?_, ?_⟩, ?_⟩
  · rw [hN, Set.ncard_coe_finset]
    exact W4P369639.nbrs B h3 hu i
  · intro i hi j hj hij
    exact ⟨hij, p, Finset.mem_inter.mpr ⟨hi, hj⟩⟩
  · have e : {i | p ∈ B i} = ((Finset.univ.filter fun i => p ∈ B i : Finset (Fin b)) : Set (Fin b)) := by
      ext i; simp
    rw [e, Set.ncard_coe_finset]
    exact W4P369639.count B h3 hu p
  · rintro rfl
    have hb := W4P369639.seven B h3 hu
    refine ⟨hb, ?_⟩
    ext i j
    rw [SimpleGraph.top_adj]
    refine ⟨fun h => h.1, fun hij => ?_⟩
    have hsub : (Finset.univ.filter fun j => i ≠ j ∧ (B i ∩ B j).Nonempty) ⊆ Finset.univ.erase i := by
      intro k hk
      rw [Finset.mem_filter] at hk
      exact Finset.mem_erase.mpr ⟨hk.2.1.symm, Finset.mem_univ k⟩
    have hcard := W4P369639.nbrs B h3 hu i
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega)
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← heq, Finset.mem_filter] at hj
    exact hj.2
