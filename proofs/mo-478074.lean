import OMAStatements.S_mo_478074
import Mathlib

open MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_478074.main := by
  intro σ hmono hσ μ _ hcyl
  set E : Set (ℕ → Bool) := {x | ∃ N, ∀ i, N ≤ i → x i = false} with hE
  have hEc : E.Countable := by
    have : E ⊆ ⋃ N : ℕ, Set.range (fun f : Fin N → Bool =>
        fun i => if h : i < N then f ⟨i, h⟩ else false) := by
      rintro x ⟨N, hN⟩
      refine Set.mem_iUnion.mpr ⟨N, fun i => x i, ?_⟩
      funext i
      by_cases h : i < N
      · simp [h]
      · simp [h, hN i (not_lt.mp h)]
    exact (Set.countable_iUnion fun N => Set.countable_range _).mono this
  have hz : ∀ z ∈ E, μ {z} = 0 := by
    rintro z ⟨N, hN⟩
    set c := σ (OMA.S_mo_478074.theta σ z N) with hc
    have hc0 : 0 < c := (hσ _).1
    have hc1 : c < 1 := (hσ _).2
    have hth : ∀ k, OMA.S_mo_478074.theta σ z N ≤ OMA.S_mo_478074.theta σ z (N + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc, OMA.S_mo_478074.theta, hN (N + k) (by omega)]
        have := (hσ (OMA.S_mo_478074.theta σ z (N + k))).1
        simp only [Bool.false_eq_true, if_false]
        linarith
    have hbound : ∀ k, μ.real (OMA.S_mo_478074.cylinder z (N + k)) ≤ (1 - c) ^ k := by
      intro k
      induction k with
      | zero => simp only [add_zero, pow_zero]; exact measureReal_le_one
      | succ k ih =>
        rw [← add_assoc, hcyl, hN (N + k) (by omega)]
        simp only [Bool.false_eq_true, if_false]
        have h1 : c ≤ σ (OMA.S_mo_478074.theta σ z (N + k)) := hmono (hth k)
        have h2 := (hσ (OMA.S_mo_478074.theta σ z (N + k))).2
        have h3 : 0 ≤ μ.real (OMA.S_mo_478074.cylinder z (N + k)) := measureReal_nonneg
        rw [pow_succ]
        exact mul_le_mul ih (by linarith) (by linarith) (pow_nonneg (by linarith) _)
    have hsing : ∀ k, μ.real {z} ≤ (1 - c) ^ k := by
      intro k
      refine le_trans (measureReal_mono ?_) (hbound k)
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      intro i _
      rfl
    have hlim : Tendsto (fun k : ℕ => (1 - c) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    have : μ.real {z} ≤ 0 := ge_of_tendsto' hlim hsing
    have h0 : μ.real {z} = 0 := le_antisymm this measureReal_nonneg
    exact (measureReal_eq_zero_iff).mp h0
  have hEnull : μ E = 0 := by
    have : E ⊆ ⋃ z ∈ E, {z} := fun x hx => Set.mem_biUnion hx rfl
    exact measure_mono_null this ((measure_biUnion_null_iff hEc).mpr hz)
  rw [ae_iff]
  refine measure_mono_null ?_ hEnull
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  by_contra hxE
  apply hx
  have hmon : Monotone (OMA.S_mo_478074.total x) := by
    intro a b hab
    unfold OMA.S_mo_478074.total
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hab)
  rw [hmon.tendsto_atTop_atTop_iff]
  intro b
  induction b with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨a, ha⟩ := ih
    have : ∃ i, a ≤ i ∧ x i = true := by
      by_contra hcon
      push Not at hcon
      exact hxE ⟨a, fun i hi => by simpa using hcon i hi⟩
    obtain ⟨i, hai, hi⟩ := this
    refine ⟨i + 1, ?_⟩
    have : OMA.S_mo_478074.total x (i + 1) = OMA.S_mo_478074.total x i + 1 := by
      unfold OMA.S_mo_478074.total
      rw [Finset.sum_range_succ, if_pos hi]
    have := hmon hai
    omega
