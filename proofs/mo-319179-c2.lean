import OMAStatements.S_mo_319179_c2
import Mathlib.Data.Set.Basic
import Mathlib.Data.Fin.Basic

open OMA.S_mo_319179_c2

theorem OMA.solution : type_of% @OMA.S_mo_319179_c2.main := by
  intro V E A
  let M : Set V := {x | ∀ B : Set V, A ⊆ B → TransitiveSet E B → x ∈ B}
  have trans : TransitiveSet E M := by
    intro y hy x hxy B hA hB
    exact hB y (hy B hA hB) x hxy
  refine ⟨M, ?_, trans, ?_, ?_⟩
  · intro x hx B hA _
    exact hA hx
  · intro B hA hB x hx
    exact hx B hA hB
  · intro D hMD n p
    have closed {m : ℕ} (s : Fin m → V) (hs : ∀ i, s i ∈ M) (x : V) (hx : x ∈ M) :
        ∀ i, extend s x i ∈ M := by
      intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ k => exact hs k
    induction p with
    | bot | eq | mem => intro s _; exact Iff.rfl
    | conj p q hp hq =>
      intro s hs
      exact and_congr (hp s hs) (hq s hs)
    | disj p q hp hq =>
      intro s hs
      exact or_congr (hp s hs) (hq s hs)
    | impl p q hp hq =>
      intro s hs
      exact ⟨fun f h => (hq s hs).mp (f ((hp s hs).mpr h)),
        fun f h => (hq s hs).mpr (f ((hp s hs).mp h))⟩
    | ball i p hp =>
      intro s hs
      constructor
      · intro h x hx hxi
        exact (hp _ (closed s hs x hx)).mp (h x (hMD hx) hxi)
      · intro h x _ hxi
        have hx := trans _ (hs i) x hxi
        exact (hp _ (closed s hs x hx)).mpr (h x hx hxi)
    | bex i p hp =>
      intro s hs
      constructor
      · intro h
        obtain ⟨x, _, hxi, hy⟩ := h
        have hx := trans _ (hs i) x hxi
        exact ⟨x, hx, hxi, (hp _ (closed s hs x hx)).mp hy⟩
      · intro h
        obtain ⟨x, hx, hxi, hy⟩ := h
        exact ⟨x, hMD hx, hxi, (hp _ (closed s hs x hx)).mpr hy⟩
