import OMAStatements.S_mo_70882_c2
import Mathlib

namespace W12Ann70882
open OMA.S_mo_70882_c2

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : ι → Type) [∀ i, CommRing (R i)]
  [∀ i, IsDomain (R i)]

lemma mem_proj (i : ι) (x : ∀ j, R j) : x ∈ proj ι R i ↔ x i = 0 := by
  rw [proj, RingHom.mem_ker]
  exact Iff.rfl

lemma ann (i : ι) (x : ∀ j, R j) : x * Pi.single i 1 = 0 ↔ x ∈ proj ι R i := by
  rw [mem_proj]
  constructor
  · intro h
    have := congrFun h i
    simpa using this
  · intro h
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [h]
    · simp [Pi.single_apply, hj]

lemma single_notMem (i : ι) : (Pi.single i 1 : ∀ j, R j) ∉ proj ι R i := by
  rw [mem_proj]
  simp

lemma le_of_le (i : ι) (Q : Ideal (∀ j, R j)) (hQ : Q.IsPrime) (hle : Q ≤ proj ι R i) :
    proj ι R i ≤ Q := by
  intro x hx
  have h0 : x * Pi.single i 1 = 0 := (ann R i x).2 hx
  have hmem : x * Pi.single i 1 ∈ Q := by rw [h0]; exact Q.zero_mem
  rcases hQ.mem_or_mem hmem with h | h
  · exact h
  · exact absurd (hle h) (single_notMem R i)

lemma exists_index (Q : Ideal (∀ j, R j)) (hQ : Q.IsPrime)
    (hmin : ∀ Q' : Ideal (∀ j, R j), Q'.IsPrime → Q' ≤ Q → Q' = Q) :
    ∃ i : ι, Q = proj ι R i := by
  have hone : ∃ i : ι, (Pi.single i 1 : ∀ j, R j) ∉ Q := by
    by_contra hc
    push_neg at hc
    have : (1 : ∀ j, R j) ∈ Q := by
      have hsum : ∑ i : ι, (Pi.single i 1 : ∀ j, R j) = 1 := by
        funext j
        rw [Finset.sum_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [Pi.single_apply, Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [← hsum]
      exact Ideal.sum_mem _ fun i _ => hc i
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 this)
  obtain ⟨i, hi⟩ := hone
  have hsub : proj ι R i ≤ Q := by
    intro x hx
    have h0 : x * Pi.single i 1 = 0 := (ann R i x).2 hx
    have hmem : x * Pi.single i 1 ∈ Q := by rw [h0]; exact Q.zero_mem
    rcases hQ.mem_or_mem hmem with h | h
    · exact h
    · exact absurd h hi
  exact ⟨i, (hmin _ (RingHom.ker_isPrime (Pi.evalRingHom R i)) hsub).symm⟩

lemma inj (i j : ι) (h : proj ι R i = proj ι R j) : i = j := by
  by_contra hne
  have hmem : (Pi.single j 1 : ∀ k, R k) ∈ proj ι R i := by
    rw [mem_proj]
    simp [Pi.single_apply, Ne.symm hne]
  rw [h] at hmem
  exact single_notMem R j hmem

end W12Ann70882

theorem OMA.solution : type_of% @OMA.S_mo_70882_c2.main := by
  intro ι _ _ R _ _
  refine ⟨fun i => ⟨RingHom.ker_isPrime (Pi.evalRingHom R i), fun x => W12Ann70882.ann R i x,
    fun Q hQ hle => le_antisymm hle (W12Ann70882.le_of_le R i Q hQ hle)⟩,
    fun i j h => W12Ann70882.inj R i j h, fun Q hQ hmin => W12Ann70882.exists_index R Q hQ hmin⟩
