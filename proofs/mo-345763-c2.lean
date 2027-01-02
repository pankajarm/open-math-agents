import OMAStatements.S_mo_345763_c2
import Mathlib

namespace SBound
open OMA.S_mo_345763_c2

/-- The points in normalized form. -/
noncomputable def pt (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then (n : ℝ) + 1 - d (n / 2) / 2 else (n : ℝ) + d (n / 2) / 2

lemma pt_even (d : ℕ → ℝ) (n : ℕ) : pt d (2 * n) = 2 * n + 1 - d n / 2 := by
  have h1 : 2 * n % 2 = 0 := by omega
  have h2 : 2 * n / 2 = n := by omega
  simp [pt]

lemma pt_odd (d : ℕ → ℝ) (n : ℕ) : pt d (2 * n + 1) = 2 * n + 1 + d n / 2 := by
  have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [pt, if_neg h1, h2]
  push_cast
  ring

lemma pt_mem (d : ℕ → ℝ) (hd : ∀ n, 0 < d n ∧ d n < 2) (n : ℕ) :
    (n : ℝ) < pt d n ∧ pt d n < n + 1 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [pt_even]
    push_cast
    constructor <;> linarith [(hd m).1, (hd m).2]
  · rw [pt_odd]
    push_cast
    constructor <;> linarith [(hd m).1, (hd m).2]

lemma part1 (M : ℝ ≃o ℝ) (d : ℕ → ℝ) (hd : ∀ n, 0 < d n ∧ d n < 2) :
    ∃ γ : ℕ → ℝ, StrictMono γ ∧ Filter.Tendsto γ Filter.atTop Filter.atTop ∧
        (∀ t, 0 ≤ M t → |S M γ t| ≤ 1) ∧
        ∀ n, M (γ (2 * n + 1)) - M (γ (2 * n)) = d n := by
  have hm : StrictMono (pt d) := strictMono_nat_of_lt_succ fun n => by
    have h1 := (pt_mem d hd n).2
    have h2 := (pt_mem d hd (n + 1)).1
    push_cast at h2
    linarith
  have ht : Filter.Tendsto (pt d) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => (pt_mem d hd n).1.le) tendsto_natCast_atTop_atTop
  refine ⟨fun n => M.symm (pt d n), M.symm.strictMono.comp hm, M.symm.tendsto_atTop.comp ht, ?_, ?_⟩
  · intro t h0
    have hset : {n : ℕ | M.symm (pt d n) ≤ t} = {n : ℕ | pt d n ≤ M t} := by
      ext n
      exact M.symm_apply_le
    have h1 : Set.Iio ⌊M t⌋₊ ⊆ {n : ℕ | pt d n ≤ M t} := by
      intro n hn
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ M t := (Nat.le_floor_iff h0).1 hn
      push_cast at h2
      exact (pt_mem d hd n).2.le.trans h2
    have h3 : {n : ℕ | pt d n ≤ M t} ⊆ Set.Iio ⌈M t⌉₊ := by
      intro n hn
      exact Nat.lt_ceil.2 ((pt_mem d hd n).1.trans_le hn)
    have h4 := Set.ncard_le_ncard h3 (Set.finite_Iio _)
    have h5 := Set.ncard_le_ncard h1 ((Set.finite_Iio _).subset h3)
    have hI : ∀ k : ℕ, (Set.Iio k).ncard = k := fun k => by
      rw [Set.ncard_eq_toFinset_card']; simp
    rw [hI] at h4 h5
    have h6 : ((Set.ncard {n : ℕ | pt d n ≤ M t} : ℕ) : ℝ) ≤ ⌈M t⌉₊ := by exact_mod_cast h4
    have h7 : (⌊M t⌋₊ : ℝ) ≤ (Set.ncard {n : ℕ | pt d n ≤ M t} : ℕ) := by exact_mod_cast h5
    have h8 := Nat.ceil_lt_add_one h0
    have h9 := Nat.lt_floor_add_one (M t)
    unfold S count
    rw [hset, abs_le]
    constructor <;> linarith
  · intro n
    simp only [OrderIso.apply_symm_apply]
    rw [pt_even, pt_odd]
    ring

lemma count_eq (γ : ℕ → ℝ) (h : StrictMono γ) (n : ℕ) (t : ℝ) (h1 : γ n ≤ t) (h2 : t < γ (n + 1)) :
    count γ t = n + 1 := by
  have hset : {m : ℕ | γ m ≤ t} = Set.Iio (n + 1) := by
    ext m
    constructor
    · intro hm
      exact h.lt_iff_lt.1 (lt_of_le_of_lt hm h2)
    · intro hm
      exact (h.monotone (Nat.lt_succ_iff.1 hm)).trans h1
  unfold count
  rw [hset, Set.ncard_eq_toFinset_card']
  simp

lemma part2 (M : ℝ ≃o ℝ) (γ : ℕ → ℝ) (B : ℝ) (h : StrictMono γ)
    (hB : ∀ t, 0 ≤ M t → |S M γ t| ≤ B) (n : ℕ) (h0 : 0 ≤ M (γ n)) :
    M (γ (n + 1)) - M (γ n) ≤ 2 * B := by
  have hlt : γ n < γ (n + 1) := h (Nat.lt_succ_self n)
  have h1 := hB (γ n) h0
  unfold S at h1
  rw [count_eq γ h n _ le_rfl hlt] at h1
  have h2 : M (γ (n + 1)) ≤ (n + 1 : ℕ) + B := by
    refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
    by_cases hc : y ≤ M (γ n)
    · have := (abs_le.1 h1).1
      linarith
    · have hc' := not_le.1 hc
      have h3 : γ n ≤ M.symm y := (M.le_symm_apply).2 hc'.le
      have h4 : M.symm y < γ (n + 1) := by
        rw [← M.lt_iff_lt, M.apply_symm_apply]; exact hy
      have h5 := hB (M.symm y) (by rw [M.apply_symm_apply]; linarith)
      unfold S at h5
      rw [count_eq γ h n _ h3 h4, M.apply_symm_apply] at h5
      have := (abs_le.1 h5).1
      linarith
  have := (abs_le.1 h1).2
  linarith

end SBound

theorem OMA.solution : type_of% @OMA.S_mo_345763_c2.main :=
  ⟨SBound.part1, SBound.part2⟩
