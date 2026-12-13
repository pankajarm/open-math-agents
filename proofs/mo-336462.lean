import OMAStatements.S_mo_336462
import Mathlib
-- Credit: @pankajarm
namespace OMA.X213w7_336462
open OMA.S_mo_336462

theorem dist_one {A : Type} (x y : ℤ → A) (h : x 0 ≠ y 0) : shiftDist x y = 1 := by
  classical
  have hex : ∃ k : ℕ, ∃ z : ℤ, z.natAbs = k ∧ x z ≠ y z := ⟨0, 0, rfl, h⟩
  unfold shiftDist
  rw [dif_pos hex]
  have : Nat.find hex = 0 := (Nat.find_eq_zero hex).2 ⟨0, rfl, h⟩
  convert zpow_zero (2 : ℝ)
  simp [this]

theorem dist_le {A : Type} (x y : ℤ → A) (K : ℕ)
    (h : ∀ z : ℤ, z.natAbs < K → x z = y z) : shiftDist x y ≤ (2 : ℝ) ^ (-(K : ℤ)) := by
  classical
  unfold shiftDist
  split_ifs with hex
  · apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hK : K ≤ Nat.find hex := by
      rw [Nat.le_find_iff]
      rintro m hm ⟨z, hz, hne⟩
      exact hne (h z (by omega))
    omega
  · positivity

theorem char {A : Type} (x y : ℤ → A) : DoubleTail x y ↔ {k : ℤ | x k ≠ y k}.Finite := by
  constructor
  · intro hT
    by_contra hD
    obtain ⟨N, hN⟩ := hT 1 one_pos
    have hfin : {z : ℤ | z.natAbs < N}.Finite := by
      refine (Set.finite_Ioo (-(N : ℤ)) N).subset ?_
      intro z hz
      simp only [Set.mem_ofPred_eq] at hz
      simp only [Set.mem_Ioo]
      omega
    obtain ⟨d, hd1, hd2⟩ := ((Set.Infinite.sdiff hD hfin).nonempty)
    simp only [Set.mem_ofPred_eq, not_lt] at hd1 hd2
    have := hN d hd2
    rw [dist_one] at this
    · exact lt_irrefl _ this
    · simpa [shift] using hd1
  · intro hD ε hε
    obtain ⟨M, hM⟩ := (hD.image Int.natAbs).bddAbove
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨M + K, fun n hn => ?_⟩
    refine lt_of_le_of_lt (dist_le _ _ K ?_) ?_
    · intro z hz
      by_contra hne
      have hmem : z + n ∈ {k : ℤ | x k ≠ y k} := hne
      have := hM (Set.mem_image_of_mem _ hmem)
      omega
    · rw [zpow_neg, zpow_natCast]
      rw [one_div, inv_pow] at hK
      exact hK

theorem countable_class {A : Type} [Finite A] (x : ℤ → A) :
    {y : ℤ → A | DoubleTail x y}.Countable := by
  classical
  have hsub : {y : ℤ → A | DoubleTail x y} ⊆
      ⋃ s : Finset ℤ, Set.range (fun f : s → A => fun k => if h : k ∈ s then f ⟨k, h⟩ else x k) := by
    intro y hy
    rw [Set.mem_ofPred_eq, char] at hy
    refine Set.mem_iUnion.2 ⟨hy.toFinset, fun k => y k.1, ?_⟩
    funext k
    show (if h : k ∈ hy.toFinset then y k else x k) = y k
    split_ifs with h
    · rfl
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
      exact h
  refine Set.Countable.mono hsub (Set.countable_iUnion fun s => Set.countable_range _)

theorem solution' : ∀ (A : Type) [Finite A],
      (∀ x y : ℤ → A, DoubleTail x y ↔ {k : ℤ | x k ≠ y k}.Finite) ∧
      Equivalence (@DoubleTail A) ∧
      (∀ (n : ℤ) (x y : ℤ → A), DoubleTail x y ↔ DoubleTail (shift n x) (shift n y)) ∧
      (∀ x : ℤ → A, {y : ℤ → A | DoubleTail x y}.Countable) := by
  intro A _
  refine ⟨char, ⟨?_, ?_, ?_⟩, ?_, countable_class⟩
  · intro x
    rw [char]
    simp
  · intro x y h
    rw [char] at h ⊢
    simpa [ne_comm] using h
  · intro x y z h1 h2
    rw [char] at h1 h2 ⊢
    refine (h1.union h2).subset ?_
    intro k hk
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    exact hk (hc.1.trans hc.2)
  · intro n x y
    rw [char, char]
    have : {k : ℤ | shift n x k ≠ shift n y k} = (fun k => k + n) ⁻¹' {k : ℤ | x k ≠ y k} := rfl
    rw [this]
    constructor
    · intro h
      exact h.preimage (fun a _ b _ hab => add_right_cancel hab)
    · intro h
      have h2 := h.image (fun k => k + n)
      refine h2.subset ?_
      intro k hk
      exact ⟨k - n, by simpa [Set.mem_preimage] using hk, by ring⟩

end OMA.X213w7_336462

theorem OMA.solution : type_of% @OMA.S_mo_336462.main := OMA.X213w7_336462.solution'
