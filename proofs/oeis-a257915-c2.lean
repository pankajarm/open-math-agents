import OMAStatements.S_oeis_a257915_c2
import Mathlib

namespace KP
open OMA.S_oeis_a257915_c2

theorem bound_ok (s : State) : bound s ∉ s.D ∧ s.a + bound s ∉ s.A ∧ 1 ≤ bound s := by
  have hA : ∀ x ∈ s.A, |x| ≤ ∑ y ∈ s.A, |y| := fun x hx =>
    Finset.single_le_sum (f := fun y => |y|) (fun y _ => abs_nonneg y) hx
  have hD : ∀ x ∈ s.D, |x| ≤ ∑ y ∈ s.D, |y| := fun x hx =>
    Finset.single_le_sum (f := fun y => |y|) (fun y _ => abs_nonneg y) hx
  have h0A : 0 ≤ ∑ y ∈ s.A, |y| := Finset.sum_nonneg fun y _ => abs_nonneg y
  have h0D : 0 ≤ ∑ y ∈ s.D, |y| := Finset.sum_nonneg fun y _ => abs_nonneg y
  have ha := abs_nonneg s.a
  have ha' := neg_abs_le s.a
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := hD _ h; have := le_abs_self (bound s); unfold bound at *; linarith
  · have := hA _ h; have := le_abs_self (s.a + bound s); unfold bound at *; linarith
  · unfold bound; linarith

theorem next_spec (s : State) :
    next s ∉ s.D ∧ s.a + next s ∉ s.A ∧
      (0 ≤ next s → ¬ (downSet s).Nonempty) ∧ ((next s < 0 ∧ 1 - s.a ≤ next s) ∨ 1 ≤ next s) := by
  unfold next
  split_ifs with h1 h2
  · have hall : ∀ x ∈ downSet s, (1 - s.a ≤ x ∧ x < 0) ∧ x ∉ s.D ∧ s.a + x ∉ s.A := fun x hx => by
      simpa [downSet] using hx
    have hm := hall _ (Finset.max'_mem _ h1)
    exact ⟨hm.2.1, hm.2.2, fun h => by omega, Or.inl ⟨hm.1.2, hm.1.1⟩⟩
  · have hall : ∀ x ∈ upSet s, (1 ≤ x ∧ x ≤ bound s) ∧ x ∉ s.D ∧ s.a + x ∉ s.A := fun x hx => by
      simpa [upSet] using hx
    have hm := hall _ (Finset.min'_mem _ h2)
    exact ⟨hm.2.1, hm.2.2, fun _ => h1, Or.inr hm.1.1⟩
  · have := bound_ok s
    exact ⟨this.1, this.2.1, fun _ => h1, Or.inr this.2.2⟩

theorem card_le (s : State) (h : ¬ (downSet s).Nonempty) :
    (s.a - 1).toNat ≤ (s.D.filter (· < 0)).card + s.A.card := by
  have hsub : Finset.Ico (1 - s.a) 0 ⊆ (s.D.filter (· < 0)) ∪ s.A.image (fun x => x - s.a) := by
    intro x hx
    have hx' := Finset.mem_Ico.mp hx
    by_cases hD : x ∈ s.D
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD, hx'.2⟩)
    · by_cases hA : s.a + x ∈ s.A
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hA, by ring⟩)
      · exact absurd ⟨x, Finset.mem_filter.mpr ⟨hx, hD, hA⟩⟩ h
  have := Finset.card_le_card hsub
  rw [Int.card_Ico] at this
  have h2 := Finset.card_union_le (s.D.filter (· < 0)) (s.A.image (fun x => x - s.a))
  have h3 := Finset.card_image_le (s := s.A) (f := fun x => x - s.a)
  have : (0 - (1 - s.a)).toNat = (s.a - 1).toNat := by congr 1; ring
  omega

section
variable (a1 d1 : ℤ)

noncomputable def aS (n : ℕ) : ℤ := (orbit a1 d1 n).a
noncomputable def dS (n : ℕ) : ℤ := (orbit a1 d1 n).d

theorem aS_succ (n : ℕ) : aS a1 d1 (n + 1) = aS a1 d1 n + dS a1 d1 (n + 1) := rfl

theorem dS_succ (n : ℕ) : dS a1 d1 (n + 1) = next (orbit a1 d1 n) := rfl

theorem sets (n : ℕ) : (orbit a1 d1 n).A = (Finset.range (n + 1)).image (aS a1 d1) ∧
    (orbit a1 d1 n).D = (Finset.range (n + 1)).image (dS a1 d1) := by
  induction n with
  | zero => simp [orbit, aS, dS]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.image_insert, Finset.image_insert, ← ih.1, ← ih.2]
    exact ⟨rfl, rfl⟩

theorem fresh (n : ℕ) : ∀ i ≤ n, aS a1 d1 (n + 1) ≠ aS a1 d1 i ∧ dS a1 d1 (n + 1) ≠ dS a1 d1 i := by
  intro i hi
  have hs := next_spec (orbit a1 d1 n)
  rw [(sets a1 d1 n).1, (sets a1 d1 n).2] at hs
  refine ⟨fun h => hs.2.1 ?_, fun h => hs.1 ?_⟩
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), h.symm⟩
  · exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), h.symm⟩

theorem inj_of (f : ℕ → ℤ) (hf : ∀ n, ∀ i ≤ n, f (n + 1) ≠ f i) : Function.Injective f := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact hf k i (by omega) hij.symm
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact hf k j (by omega) hij

theorem aS_inj : Function.Injective (aS a1 d1) := inj_of _ fun n i hi => (fresh a1 d1 n i hi).1

theorem dS_inj : Function.Injective (dS a1 d1) := inj_of _ fun n i hi => (fresh a1 d1 n i hi).2

theorem dS_ne (n : ℕ) (hn : 1 ≤ n) : dS a1 d1 n ≠ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [dS_succ]
  rcases (next_spec (orbit a1 d1 k)).2.2.2 with h | h <;> omega

theorem aS_nonneg (h1 : 0 ≤ a1) (n : ℕ) : 0 ≤ aS a1 d1 n := by
  induction n with
  | zero => exact h1
  | succ n ih =>
    rw [aS_succ, dS_succ]
    have : (orbit a1 d1 n).a = aS a1 d1 n := rfl
    rcases (next_spec (orbit a1 d1 n)).2.2.2 with h | h <;> omega

theorem inf_pos (h1 : 0 ≤ a1) (N : ℕ) : ∃ n, N ≤ n ∧ 0 < dS a1 d1 n := by
  by_contra hc
  push Not at hc
  set M := max N 1
  have hdec : ∀ j, aS a1 d1 (M + j) ≤ aS a1 d1 M - j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show M + (j + 1) = M + j + 1 by omega, aS_succ]
      have h1 := hc (M + j + 1) (by omega)
      have h2 := dS_ne a1 d1 (M + j + 1) (by omega)
      push_cast
      omega
  have := hdec ((aS a1 d1 M).toNat + 1)
  have := aS_nonneg a1 d1 h1 (M + ((aS a1 d1 M).toNat + 1))
  omega

theorem inf_neg (ha1 : 0 ≤ a1) (N : ℕ) : ∃ n, N ≤ n ∧ dS a1 d1 n < 0 := by
  by_contra hc
  push Not at hc
  have hup : ∀ k, N ≤ k → aS a1 d1 k ≤ k + N + 2 := by
    intro k hk
    have hnd : ¬ (downSet (orbit a1 d1 k)).Nonempty :=
      (next_spec (orbit a1 d1 k)).2.2.1 (by rw [← dS_succ]; exact hc (k + 1) (by omega))
    have hc1 := card_le _ hnd
    have hA : (orbit a1 d1 k).A.card ≤ k + 1 := by
      rw [(sets a1 d1 k).1]; exact Finset.card_image_le.trans (by simp)
    have hD : ((orbit a1 d1 k).D.filter (· < 0)).card ≤ N := by
      rw [(sets a1 d1 k).2]
      calc _ ≤ ((Finset.range N).image (dS a1 d1)).card := by
            apply Finset.card_le_card
            intro x hx
            obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx1
            refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr ?_, rfl⟩
            by_contra hi'
            have := hc i (by omega)
            exact absurd hx2 (not_lt.mpr this)
        _ ≤ N := Finset.card_image_le.trans (by simp)
    have : (orbit a1 d1 k).a = aS a1 d1 k := rfl
    omega
  obtain ⟨K, hK, hK2⟩ : ∃ K, N ≤ K ∧ ∀ k, K ≤ k → 2 ≤ dS a1 d1 (k + 1) := by
    by_cases hm : ∃ m, dS a1 d1 m = 1
    · obtain ⟨m, hm⟩ := hm
      refine ⟨max N m, le_max_left _ _, fun k hk => ?_⟩
      have h1 := hc (k + 1) (by omega)
      have h2 := dS_ne a1 d1 (k + 1) (by omega)
      have h3 : dS a1 d1 (k + 1) ≠ 1 := fun h =>
        absurd (dS_inj a1 d1 (h.trans hm.symm)) (by omega)
      omega
    · push Not at hm
      refine ⟨N, le_rfl, fun k hk => ?_⟩
      have h1 := hc (k + 1) (by omega)
      have h2 := dS_ne a1 d1 (k + 1) (by omega)
      have h3 := hm (k + 1)
      omega
  have hlow : ∀ j : ℕ, aS a1 d1 K + 2 * j ≤ aS a1 d1 (K + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show K + (j + 1) = K + j + 1 by omega, aS_succ]
      have := hK2 (K + j) (by omega)
      push_cast
      omega
  have h1 := hlow (K + N + 3)
  have h2 := hup (K + (K + N + 3)) (by omega)
  have h3 := aS_nonneg a1 d1 ha1 K
  push_cast at h1 h2
  omega

end
end KP

open OMA.S_oeis_a257915_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a257915_c2.main :=
  ⟨KP.aS_inj _ _, KP.aS_nonneg _ _ le_rfl, KP.dS_inj _ _, fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [orbit]
    · exact KP.dS_ne _ _ n hn,
    KP.inf_neg _ _ le_rfl, KP.inf_pos _ _ le_rfl⟩
