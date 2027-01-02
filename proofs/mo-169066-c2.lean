import OMAStatements.S_mo_169066_c2
import Mathlib

namespace P169066
open OMA.S_mo_169066_c2

lemma shrink (D : Set (Finset ℕ × Set ℕ)) (hD : OpenSet D) (T : Finset (Finset ℕ)) (Y : Set ℕ)
    (hY : Y.Infinite) : ∃ Z ⊆ Y, Z.Infinite ∧
      ∀ u ∈ T, (∃ Y' ⊆ Z, Y'.Infinite ∧ (u, Y') ∈ D) → (u, Z) ∈ D := by
  induction T using Finset.induction_on with
  | empty => exact ⟨Y, subset_rfl, hY, by simp⟩
  | insert v T _ ih =>
    obtain ⟨Z, hZ, hZi, h⟩ := ih
    by_cases hv : ∃ Y' ⊆ Z, Y'.Infinite ∧ (v, Y') ∈ D
    · obtain ⟨W, hW, hWi, hWD⟩ := hv
      refine ⟨W, hW.trans hZ, hWi, fun u hu hex => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hWD
      · obtain ⟨Y', h1, h2, h3⟩ := hex
        have h4 := h u hu ⟨Y', h1.trans hW, h2, h3⟩
        exact hD.2 _ _ h4 ⟨hWi, fun x hx y hy => (hD.1 _ h4).2 x hx y (hW hy)⟩
          ⟨subset_rfl, hW, fun x hx hn => absurd hx hn⟩
    · refine ⟨Z, hZ, hZi, fun u hu hex => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact absurd hex hv
      · exact h u hu hex

/-- the explicit dense open set of part (1) -/
def D0 : Set (Finset ℕ × Set ℕ) :=
  {p | IsCond p ∧ (p.1 = ∅ → ∀ y ∈ p.2, 0 < y ∧ y % 2 = 0) ∧ (p.1 = {0} → ∀ y ∈ p.2, y % 2 = 1)}

lemma D0_open : OpenSet D0 := by
  refine ⟨fun p hp => hp.1, ?_⟩
  rintro ⟨s, A⟩ ⟨t, B⟩ ⟨_, h1, h2⟩ hp ⟨h3, h4, h5⟩
  simp only at h1 h2 h3 h4 h5
  refine ⟨hp, ?_, ?_⟩
  · intro hs y hy
    simp only at hs hy
    subst hs
    exact h1 (Finset.subset_empty.1 h3) y (h4 hy)
  · intro hs y hy
    simp only at hs hy
    subst hs
    rcases Finset.subset_singleton_iff.1 h3 with ht | ht
    · have := (h1 ht 0 (h5 0 (by simp) (by simp [ht]))).1
      omega
    · exact h2 ht y (h4 hy)

lemma D0_dense : DenseSet D0 := by
  rintro ⟨t, B⟩ ⟨h1, h2⟩
  simp only at h1 h2
  obtain ⟨b, hb, hb0⟩ := h1.exists_gt 0
  have hbs : b ∈ insert b t := Finset.mem_insert_self _ _
  refine ⟨(insert b t, {y ∈ B | b < y}), ⟨⟨?_, ?_⟩, ?_, ?_⟩, Finset.subset_insert _ _,
    Set.sep_subset _ _, ?_⟩
  · refine (h1.diff (Set.finite_Iic b)).mono ?_
    rintro y ⟨hy, hy2⟩
    exact ⟨hy, by simpa using hy2⟩
  · rintro x hx y ⟨hy, hy2⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hy2
    · exact h2 x hx y hy
  · intro h
    simp only at h
    rw [h] at hbs; simp at hbs
  · intro h
    simp only at h
    rw [h] at hbs
    have : b = 0 := by simpa using hbs
    omega
  · intro x hx hn
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hb
    · exact absurd hx hn

lemma part1 : ∃ D : Set (Finset ℕ × Set ℕ), OpenSet D ∧ DenseSet D ∧
      (∀ t ⊆ ({0} : Finset ℕ), ∃ Y ⊆ (Set.univ \ {0} : Set ℕ), Y.Infinite ∧ (t, Y) ∈ D) ∧
      ¬ ∃ Y₁ : Set ℕ, Y₁.Infinite ∧ ∀ t ⊆ ({0} : Finset ℕ), (t, Y₁) ∈ D := by
  refine ⟨D0, D0_open, D0_dense, ?_, ?_⟩
  · intro t ht
    rcases Finset.subset_singleton_iff.1 ht with rfl | rfl
    · have hi : (Set.range fun n : ℕ => 2 * n + 2).Infinite :=
        Set.infinite_range_of_injective fun a b h => by omega
      refine ⟨_, ?_, hi, ⟨hi, by simp⟩, ?_, ?_⟩
      · rintro _ ⟨n, rfl⟩; simp
      · rintro - _ ⟨n, rfl⟩; dsimp only; omega
      · intro h; exact absurd h (by simp)
    · have hi : (Set.range fun n : ℕ => 2 * n + 1).Infinite :=
        Set.infinite_range_of_injective fun a b h => by omega
      refine ⟨_, ?_, hi, ⟨hi, ?_⟩, ?_, ?_⟩
      · rintro _ ⟨n, rfl⟩; simp
      · rintro x hx _ ⟨n, rfl⟩
        have : x = 0 := by simpa using hx
        simp only; omega
      · intro h; exact absurd h (by simp)
      · rintro - _ ⟨n, rfl⟩; dsimp only; omega
  · rintro ⟨Y, hY, h⟩
    obtain ⟨y, hy⟩ := hY.nonempty
    have h1 := (h ∅ (by simp)).2.1 rfl y hy
    have h2 := (h {0} subset_rfl).2.2 rfl y hy
    omega

end P169066

open P169066 OMA.S_mo_169066_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_169066_c2.main := by
  refine ⟨part1, ?_⟩
  intro D hD s A hA
  choose f hf1 hf2 hf3 using shrink D hD
  let step : Finset ℕ × {Y : Set ℕ // Y.Infinite} → Finset ℕ × {Y : Set ℕ // Y.Infinite} :=
    fun q => (insert (sInf q.2.1) q.1,
      ⟨f ((insert (sInf q.2.1) q.1).powerset.image (s ∪ ·)) (q.2.1 \ {sInf q.2.1})
        (q.2.2.diff (Set.finite_singleton _)), hf2 _ _ _⟩)
  have hY0 : {a ∈ A | ∀ x ∈ s, x < a}.Infinite := by
    refine (hA.diff (Set.finite_Iic (s.sup id))).mono ?_
    rintro a ⟨ha, ha2⟩
    refine ⟨ha, fun x hx => ?_⟩
    have h1 : x ≤ s.sup id := Finset.le_sup (f := id) hx
    have h2 : ¬ a ≤ s.sup id := ha2
    omega
  let q : ℕ → Finset ℕ × {Y : Set ℕ // Y.Infinite} := fun n => step^[n] (∅, ⟨_, hY0⟩)
  have hq : ∀ n, q (n + 1) = step (q n) := fun n => Function.iterate_succ_apply' _ _ _
  have hF : ∀ n, (q n).1 = (Finset.range n).image (fun i => sInf (q i).2.1) := by
    intro n
    induction n with
    | zero => simp [q]
    | succ n ih =>
      rw [hq, Finset.range_add_one, Finset.image_insert, ← ih]
  refine ⟨fun n => (q n).2.1, rfl, fun n => ⟨(q n).2.2, ?_, ?_⟩⟩
  · simp only [hq n]
    exact hf1 _ _ _
  · intro t ht hex
    have e := hF (n + 1)
    rw [← e, hq n] at ht
    simp only [hq n] at hex ⊢
    exact hf3 _ _ _ _ (Finset.mem_image_of_mem _ (Finset.mem_powerset.2 ht)) hex
