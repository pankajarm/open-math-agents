import OMAStatements.S_mo_214810_c2
import Mathlib

namespace GameProof

open Set MeasureTheory OMA.S_mo_214810_c2

/-- The history already contains a paradoxical subfamily. -/
private def Won (h : List (Set E)) : Prop :=
  ∃ (k : ℕ) (s : Fin k ↪ ℕ), (∀ i, s i < h.length) ∧ Paradoxical fun i => h.getD (s i) ∅

/-- Positions from which Alice can force a win in finitely many rounds. -/
private inductive Forced (B : Set E) : List (Set E) → Prop
  | now (h : List (Set E)) : Won h → Forced B h
  | step (h : List (Set E)) (X : Set E) :
      Forced B (h ++ [B ∩ X]) → Forced B (h ++ [B \ X]) → Forced B h

private lemma hist_succ (Y : ℕ → Set E) (n : ℕ) : hist Y (n + 1) = hist Y n ++ [Y n] := by
  simp [hist, List.range_succ]

private lemma hist_length (Y : ℕ → Set E) (n : ℕ) : (hist Y n).length = n := by simp [hist]

private lemma hist_getD (Y : ℕ → Set E) {n i : ℕ} (hi : i < n) : (hist Y n).getD i ∅ = Y i := by
  simp [hist, List.getD, hi]

private lemma won_hist {Y : ℕ → Set E} {n : ℕ} (h : Won (hist Y n)) : AliceWins Y := by
  obtain ⟨k, s, hs, hp⟩ := h
  refine ⟨k, s, ?_⟩
  have : (fun i => (hist Y n).getD (s i) ∅) = fun i => Y (s i) :=
    funext fun i => hist_getD Y (by simpa [hist_length] using hs i)
  rwa [this] at hp

private lemma hist_won {Y : ℕ → Set E} (h : AliceWins Y) : ∃ n, Won (hist Y n) := by
  obtain ⟨k, s, hp⟩ := h
  have hlt : ∀ i, s i < (Finset.univ.sup s) + 1 := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := s) (Finset.mem_univ i))
  refine ⟨Finset.univ.sup s + 1, k, s, fun i => by rw [hist_length]; exact hlt i, ?_⟩
  have : (fun i => (hist Y (Finset.univ.sup s + 1)).getD (s i) ∅) = fun i => Y (s i) :=
    funext fun i => hist_getD Y (hlt i)
  rwa [this]

private lemma hist_initial (Y : ℕ → Set E) {m n : ℕ} (h : m ≤ n) : hist Y m <+: hist Y n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [hist_succ]; exact ih.trans (List.prefix_append _ _)

/-- A forced win gives a strategy, glued from the strategies for the two answers of Bob. -/
private lemma forced_strategy {B : Set E} {h : List (Set E)} (hf : Forced B h) :
    ∃ σ : List (Set E) → Set E, ∀ (Y : ℕ → Set E) (m : ℕ), hist Y m = h →
      (∀ n, m ≤ n → Y n = B ∩ σ (hist Y n) ∨ Y n = B \ σ (hist Y n)) → AliceWins Y := by
  classical
  induction hf with
  | now h hw => exact ⟨fun _ => ∅, fun Y m hm _ => won_hist (hm ▸ hw)⟩
  | step h X _ _ ih1 ih2 =>
    obtain ⟨σ₁, h₁⟩ := ih1
    obtain ⟨σ₂, h₂⟩ := ih2
    refine ⟨fun l => if l = h then X else if h ++ [B ∩ X] <+: l then σ₁ l else σ₂ l, ?_⟩
    intro Y m hm hY
    beta_reduce at hY
    have hne : ∀ n, m + 1 ≤ n → hist Y n ≠ h := fun n hn he => by
      have := congrArg List.length (he.trans hm.symm)
      rw [hist_length, hist_length] at this
      omega
    have h0 := hY m le_rfl
    rw [if_pos hm] at h0
    by_cases hc : Y m = B ∩ X
    · have hh : hist Y (m + 1) = h ++ [B ∩ X] := by rw [hist_succ, hm, hc]
      refine h₁ Y (m + 1) hh fun n hn => ?_
      have := hY n (by omega)
      rwa [if_neg (hne n hn), if_pos (hh ▸ hist_initial Y hn)] at this
    · have hc' := h0.resolve_left hc
      have hh : hist Y (m + 1) = h ++ [B \ X] := by rw [hist_succ, hm, hc']
      refine h₂ Y (m + 1) hh fun n hn => ?_
      have := hY n (by omega)
      have hnp : ¬ h ++ [B ∩ X] <+: hist Y n := fun hp => by
        have e : h ++ [B ∩ X] = hist Y (m + 1) :=
          (List.prefix_of_prefix_length_le hp (hist_initial Y hn)
            (by rw [hh]; simp)).eq_of_length (by rw [hh]; simp)
        rw [hist_succ, hm] at e
        exact hc (by simpa using e.symm)
      rwa [if_neg (hne n hn), if_neg hnp] at this

private lemma alice_of_forced {B : Set E} (h : Forced B []) : AliceHasStrategy B := by
  obtain ⟨σ, hσ⟩ := forced_strategy h
  exact ⟨σ, fun Y hY => hσ Y 0 rfl fun n _ => hY n⟩

/-- If Alice cannot force a win, Bob can keep it that way for ever. -/
private lemma bob_of_not_forced {B : Set E} (h : ¬ Forced B []) : BobHasStrategy B := by
  classical
  refine ⟨fun l X => if Forced B (l ++ [B ∩ X]) then B \ X else B ∩ X, fun l X => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro X Y hY hw
    have inv : ∀ n, ¬ Forced B (hist Y n) := by
      intro n
      induction n with
      | zero => exact h
      | succ n ih =>
        rw [hist_succ, hY n]
        dsimp only
        split_ifs with hc
        · exact fun hd => ih (.step _ _ hc hd)
        · exact hc
    obtain ⟨n, hn⟩ := hist_won hw
    exact inv n (.now _ hn)

/-- Playing two winning strategies against each other is absurd. -/
private lemma not_both {B : Set E} : ¬ (AliceHasStrategy B ∧ BobHasStrategy B) := by
  rintro ⟨⟨σ, hσ⟩, τ, hτ, hw⟩
  let L : ℕ → List (Set E) := fun n => n.rec [] fun _ l => l ++ [τ l (σ l)]
  let Y : ℕ → Set E := fun n => τ (L n) (σ (L n))
  have hL : ∀ n, hist Y n = L n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hist_succ, ih]
  have hY : ∀ n, Y n = τ (hist Y n) (σ (hist Y n)) := fun n => by rw [hL]
  exact hw (fun n => σ (hist Y n)) Y hY (hσ Y fun n => by
    have := hτ (hist Y n) (σ (hist Y n))
    rwa [← hY n] at this)

private lemma determined (B : Set E) : Xor (AliceHasStrategy B) (BobHasStrategy B) := by
  by_cases h : Forced B []
  · exact Or.inl ⟨alice_of_forced h, fun hb => not_both ⟨alice_of_forced h, hb⟩⟩
  · exact Or.inr ⟨bob_of_not_forced h, fun ha => not_both ⟨ha, bob_of_not_forced h⟩⟩

private lemma image_null (f : E ≃ᵢ E) {Z : Set E} (h : volume Z = 0) : volume (f '' Z) = 0 := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h ⊢
  rw [f.isometry.euclideanHausdorffMeasure_image, h]

private lemma null_game {B : Set E} (hB : volume B = 0) (Y : ℕ → Set E) (hY : ∀ n, Y n ⊆ B) :
    ¬ AliceWins Y := by
  rintro ⟨k, s, -, f, g, -, -, -, -, hne⟩
  have hz : ∀ f : Fin k → (E ≃ᵢ E), volume (⋃ i, f i '' Y (s i)) = 0 := fun f =>
    measure_iUnion_null fun i => image_null (f i) (measure_mono_null (hY _) hB)
  exact hne ((hz f).trans (hz g).symm)

private lemma null_bob {B : Set E} (hB : volume B = 0) : BobHasStrategy B :=
  ⟨fun _ X => B ∩ X, fun _ _ => Or.inl rfl, fun _ Y hY =>
    null_game hB Y fun n => by rw [hY n]; exact inter_subset_left⟩

end GameProof

open GameProof MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_214810_c2.main :=
  ⟨determined, fun _ hB => ⟨null_game hB, null_bob hB⟩,
    null_bob (Measure.addHaar_sphere volume 0 1)⟩
