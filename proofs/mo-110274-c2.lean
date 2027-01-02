import OMAStatements.S_mo_110274_c2
import Mathlib

namespace BousC
open OMA.S_mo_110274_c2

section
variable {L : Type} [CompleteLattice L] {m : L → L → L} {s : L}

lemma msup (hd : ∀ x (S : Set L), m x (sSup S) = sSup (m x '' S)) (x a b : L) :
    m x (a ⊔ b) = m x a ⊔ m x b := by
  have := hd x {a, b}
  simpa [Set.image_pair, sSup_pair] using this

lemma mmono (hd : ∀ x (S : Set L), m x (sSup S) = sSup (m x '' S)) (x : L) {a b : L} (h : a ≤ b) :
    m x a ≤ m x b := by
  have := msup hd x a b
  rw [sup_eq_right.mpr h] at this
  rw [this]; exact le_sup_left

lemma miSup (hd : ∀ x (S : Set L), m x (sSup S) = sSup (m x '' S)) (x : L) {ι : Type} (f : ι → L) :
    m x (⨆ i, f i) = ⨆ i, m x (f i) := by
  rw [iSup, hd, ← Set.range_comp]; rfl

lemma compl_unique (hc : ∀ x y, m x y = m y x)
    (hd : ∀ x (S : Set L), m x (sSup S) = sSup (m x '' S))
    (ho : ∀ x y, (∀ z, m y z = ⊥ → m x z = ⊥) → x ≤ y) (hu : ∀ x, m s x = x)
    (x y : L) (h0 : m x y = ⊥) (h1 : x ⊔ y = s) : bcomp m x = y := by
  have hbot : ∀ x, m x ⊥ = ⊥ := by intro x; simpa using hd x ∅
  have htop : ∀ z, z ≤ s := by
    intro z; apply ho; intro w hw
    rw [hu] at hw; rw [hw, hbot]
  apply le_antisymm
  · apply sSup_le
    intro z hz
    have hz' : m x z = ⊥ := hz
    have e : z = m y z := by
      calc z = m s z := (hu z).symm
        _ = m z (x ⊔ y) := by rw [← h1, hc]
        _ = m y z := by rw [msup hd, hc z x, hz', bot_sup_eq, hc]
    calc z = m y z := e
      _ ≤ m y s := mmono hd y (htop z)
      _ = y := by rw [hc, hu]
  · exact le_sSup h0
end

end BousC

open BousC in
theorem OMA.solution : type_of% @OMA.S_mo_110274_c2.main := by
  intro L _ m s hc hd ho hu
  have hU := compl_unique hc hd ho hu
  refine ⟨hU, fun n T F hT hF hs => ?_⟩
  have split : ∀ i, T i ⊔ ((⨆ j, ⨆ (_ : j ≠ i), T j) ⊔ F) = s := by
    intro i
    rw [← hs, ← sup_assoc]
    congr 1
    apply le_antisymm
    · exact sup_le (le_iSup T i) (iSup_le fun j => iSup_le fun _ => le_iSup T j)
    · refine iSup_le fun j => ?_
      by_cases h : j = i
      · subst h; exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le j h le_rfl)
  have ann : ∀ i, m (T i) ((⨆ j, ⨆ (_ : j ≠ i), T j) ⊔ F) = ⊥ := by
    intro i
    rw [msup hd, hF, sup_bot_eq, miSup hd, iSup_eq_bot]
    intro j
    by_cases h : j = i
    · have : m (T i) ⊥ = ⊥ := by simpa using hd (T i) ∅
      simpa [h] using this
    · simpa [h] using hT i j (Ne.symm h)
  refine ⟨fun i => hU _ _ (ann i) (split i), fun i K A hKA h0 => hU _ _ ?_ ?_⟩
  · rw [msup hd, h0, bot_sup_eq, eq_bot_iff, ← ann i, hc K, hc (T i)]
    exact mmono hd _ (hKA ▸ le_sup_left)
  · rw [← sup_assoc, hKA, split i]
