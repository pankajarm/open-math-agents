import OMAStatements.S_oeis_a000276_c2
import Mathlib

/-! Proof of oeis-a000276-c2. The recurrences for `a` are proved by the tactic of the proof on
upstream main by @jacksundaynature (PR #33965). The count of permutations with no fixed point and
two cycles uses the count of permutations of a given cycle type; summing the multiplicities over
the possible cycle lengths i gives twice the count as a sum of n!/(i(n-i)). -/

namespace OMA.A276C2

open OMA.S_oeis_a000276_c2 Equiv Finset


lemma mem_D {n : ℕ} (σ : Perm (Fin n)) :
    σ ∈ twoCycleDerangements n ↔ σ.cycleType.sum = n ∧ σ.cycleType.card = 2 := by
  have hs : (∀ x, σ x ≠ x) ↔ σ.cycleType.sum = n := by
    rw [Perm.sum_cycleType]
    constructor
    · intro h
      have : σ.support = Finset.univ := by
        ext x; simp [h x]
      rw [this]; simp
    · intro h x
      have : σ.support = Finset.univ := by
        apply Finset.eq_univ_of_card; simpa using h
      have hx : x ∈ σ.support := by rw [this]; exact Finset.mem_univ x
      exact Perm.mem_support.mp hx
  simp [twoCycleDerangements, hs]

lemma count_mul (n i : ℕ) (hi : 2 ≤ i) (hin : i + 2 ≤ n) :
    (Finset.card ({g | g.cycleType = ({i, n - i} : Multiset ℕ)} : Finset (Perm (Fin n))) *
      Multiset.count i ({i, n - i} : Multiset ℕ)) * (i * (n - i)) = Nat.factorial n := by
  have h := Perm.card_of_cycleType_mul_eq (α := Fin n) ({i, n - i} : Multiset ℕ)
  have hsum : ({i, n - i} : Multiset ℕ).sum = n := by simp; omega
  have hc : (∀ a ∈ ({i, n - i} : Multiset ℕ), 2 ≤ a) := by
    intro a ha; simp at ha; omega
  rw [if_pos (by simp only [Fintype.card_fin, hsum]; exact ⟨le_rfl, hc⟩)] at h
  simp only [Fintype.card_fin, hsum, Nat.sub_self, Nat.factorial_zero, one_mul] at h
  rw [← h]
  by_cases he : i = n - i
  · rw [← he]
    have : ({i, i} : Multiset ℕ).toFinset = {i} := by ext; simp
    rw [this]
    simp
    ring
  · have : ({i, n - i} : Multiset ℕ).toFinset = {i, n - i} := by ext; simp
    rw [this, Finset.prod_pair he]
    have h1 : Multiset.count i ({i, n - i} : Multiset ℕ) = 1 := by
      simp [Multiset.count_cons, he]
    have h2 : Multiset.count (n - i) ({i, n - i} : Multiset ℕ) = 1 := by
      simp [Multiset.count_cons, Ne.symm he]
    rw [h1, h2]; simp


lemma ct_eq {n : ℕ} {g : Perm (Fin n)} (hg : g ∈ twoCycleDerangements n) {i : ℕ}
    (hi : i ∈ g.cycleType) : g.cycleType = ({i, n - i} : Multiset ℕ) := by
  rw [mem_D] at hg
  obtain ⟨hs, hc⟩ := hg
  obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.mp hc
  rw [hxy] at hs hi ⊢
  simp at hs hi
  rcases hi with rfl | rfl
  · congr 2; omega
  · rw [Multiset.pair_comm]; congr 2; omega

lemma sum_count {n i : ℕ} (_hi : 2 ≤ i) (hin : i + 2 ≤ n) :
    ∑ g ∈ twoCycleDerangements n, Multiset.count i g.cycleType =
      Finset.card ({g | g.cycleType = ({i, n - i} : Multiset ℕ)} : Finset (Perm (Fin n))) *
      Multiset.count i ({i, n - i} : Multiset ℕ) := by
  have hsub : ({g | g.cycleType = ({i, n - i} : Multiset ℕ)} : Finset (Perm (Fin n))) ⊆ twoCycleDerangements n := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [mem_D, hg]; simp; omega
  rw [← Finset.sum_subset hsub, Finset.card_eq_sum_ones, Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [hg, one_mul]
  · intro g hgD hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    by_contra h
    exact hg (ct_eq hgD (Multiset.count_ne_zero.mp h))

lemma two_card {n : ℕ} :
    2 * Finset.card (twoCycleDerangements n) = ∑ i ∈ Finset.Icc 2 (n - 2), ∑ g ∈ twoCycleDerangements n, Multiset.count i g.cycleType := by
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  rw [Multiset.sum_count_eq_card]
  · rw [(mem_D g).mp hg |>.2]; norm_num
  · intro a ha
    have h2 := Perm.two_le_of_mem_cycleType ha
    have he := ct_eq hg ha
    have hb : n - a ∈ g.cycleType := by rw [he]; simp
    have h3 := Perm.two_le_of_mem_cycleType hb
    simp only [Finset.mem_Icc]; omega


lemma harm_Icc (m : ℕ) :
    ∑ i ∈ Finset.Icc 2 (m + 1), (1 / (i : ℚ)) = harmonic (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ (m + 1)]
    push_cast; ring

lemma reflect (n : ℕ) :
    ∑ i ∈ Finset.Icc 2 (n - 2), (1 / ((n - i : ℕ) : ℚ)) =
      ∑ i ∈ Finset.Icc 2 (n - 2), (1 / (i : ℚ)) := by
  apply Finset.sum_nbij' (fun i => n - i) (fun i => n - i)
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i hi; rfl

theorem card_D (m : ℕ) :
    (Finset.card (twoCycleDerangements (m + 3)) : ℚ) = (Nat.factorial (m + 2) : ℚ) * (harmonic (m + 1) - 1) := by
  set n := m + 3 with hn
  have h2 : (2 : ℚ) * Finset.card (twoCycleDerangements n) = ∑ i ∈ Finset.Icc 2 (n - 2),
      (Nat.factorial (m + 2) : ℚ) * (1 / (i : ℚ) + 1 / ((n - i : ℕ) : ℚ)) := by
    have := congrArg (fun k : ℕ => (k : ℚ)) (two_card (n := n))
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at this
    rw [this]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hc := count_mul n i hi.1 (by omega)
    rw [← Nat.cast_sum, sum_count hi.1 (by omega)]
    have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
    have hni0 : ((n - i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show n - i ≠ 0 by omega)
    have hcq := congrArg (fun k : ℕ => (k : ℚ)) hc
    simp only [Nat.cast_mul] at hcq
    have hf : (Nat.factorial n : ℚ) = (n : ℚ) * Nat.factorial (m + 2) := by
      rw [hn, Nat.factorial_succ]; push_cast; ring
    have hsub : ((n - i : ℕ) : ℚ) = (n : ℚ) - i := by
      rw [Nat.cast_sub (by omega)]
    rw [hf] at hcq
    push_cast
    field_simp
    rw [hsub] at hcq hni0 ⊢
    linear_combination hcq
  rw [← Finset.mul_sum, Finset.sum_add_distrib, reflect, show n - 2 = m + 1 by omega,
    harm_Icc] at h2
  linarith


theorem count_eq (n : ℕ) (hn : 4 ≤ n) : c n = a n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
  rw [c, card_D m, a, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]

end OMA.A276C2

theorem OMA.solution : type_of% @OMA.S_oeis_a000276_c2.main := by
  have hP : ∀ n : ℕ, 4 ≤ n → OMA.S_oeis_a000276_c2.c n = OMA.S_oeis_a000276_c2.a n :=
    OMA.A276C2.count_eq
  refine ⟨?_, hP, ?_, ?_⟩
  · constructor <;> intro n hn <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn <;>
    simp [OMA.S_oeis_a000276_c2.a, Nat.factorial_succ, harmonic_succ] <;> field_simp <;> ring
  · intro n hn
    rw [hP n (by omega), hP (n - 1) (by omega), hP (n - 2) (by omega)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [OMA.S_oeis_a000276_c2.a, Nat.factorial_succ, harmonic_succ]
    field_simp
    ring
  · intro n hn
    rw [hP n (by omega), hP (n - 1) (by omega), hP (n - 2) (by omega), hP (n - 3) (by omega)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [OMA.S_oeis_a000276_c2.a, Nat.factorial_succ, harmonic_succ]
    field_simp
    ring
