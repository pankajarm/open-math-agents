import OMAStatements.S_mo_61689_c2
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Algebraic.Integral

open OMA.S_mo_61689_c2

private theorem sectionsOnPatch {K : Type} [Field K] (s : Set K) (f : Patch s → K) :
    Section s f ↔ ∃ x : K, IsIntegral (Subring.closure s) x ∧ ∀ V, f V = x := by
  let η : Patch s := ⟨⊤, fun a _ => ValuationSubring.mem_top a⟩
  have hcriterion (x : K) :
      IsIntegral (Subring.closure s) x ↔ ∀ W : Patch s, x ∈ W.val := by
    change x ∈ (integralClosure (Subring.closure s) K).toSubring ↔ _
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rfl
  constructor
  · intro h
    have hη (V : Patch s) : f V = f η ∧ f η ∈ V.val := by
      obtain ⟨t, x, ht, hrep⟩ := h V
      have hx := (hrep η (fun a _ => ValuationSubring.mem_top a)).1
      rw [hx]
      exact hrep V ht
    exact ⟨f η, (hcriterion _).mpr fun V => (hη V).2, fun V => (hη V).1⟩
  · rintro ⟨x, hx, h⟩ V
    exact ⟨∅, x, by simp, fun W _ => ⟨h W, (hcriterion x).mp hx W⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_61689_c2.main := by
  intro K _ k
  have global (f : Patch (k : Set K) → K) :
      Section _ f ↔ ∃ x : K, IsAlgebraic k x ∧ ∀ V, f V = x := by
    rw [sectionsOnPatch]
    have he : Subring.closure (k : Set K) = k.toSubring := Subring.closure_eq k.toSubring
    rw [he]
    simp only [isAlgebraic_iff_isIntegral]
    rfl
  refine ⟨fun _ f => sectionsOnPatch _ f, global, ?_⟩
  constructor
  · intro h x
    exact (global _).mpr ⟨x, h.1 x, fun _ => rfl⟩
  · intro h
    constructor
    intro x
    obtain ⟨y, hy, heq⟩ := (global _).mp (h x)
    have hxy : x = y := heq ⟨⊤, fun a _ => ValuationSubring.mem_top a⟩
    exact hxy.symm ▸ hy
