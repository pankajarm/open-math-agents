import OMAStatements.S_mo_395930_c2
import Mathlib.Init

open OMA.S_mo_395930_c2

private theorem weaken {Γ : List Formula} {A : Formula} (d : ND Γ A) :
    ∀ Δ : List Formula, (∀ B ∈ Γ, B ∈ Δ) → ND Δ A := by
  induction d with
  | hyp h => exact fun _ e => ND.hyp (e _ h)
  | arrI _ ih =>
    intro Δ e
    apply ND.arrI
    apply ih
    intro B hb
    rcases List.mem_cons.mp hb with rfl | ht
    · exact List.mem_cons_self ..
    · exact List.mem_cons.mpr (Or.inr (e _ ht))
  | arrE _ _ ihf ihx =>
    exact fun Δ e => ND.arrE (ihf Δ e) (ihx Δ e)

theorem OMA.solution : type_of% @OMA.S_mo_395930_c2.main := by
  have sub (Γ Δ : List Formula) (A : Formula) (d : ND Γ A) :
      (∀ B ∈ Γ, ND Δ B) → ND Δ A := by
    induction d generalizing Δ with
    | hyp h => exact fun e => e _ h
    | arrI _ ih =>
      intro e
      apply ND.arrI
      apply ih
      intro B hb
      rcases List.mem_cons.mp hb with rfl | ht
      · exact ND.hyp (List.mem_cons_self ..)
      · exact weaken (e _ ht) _ (fun _ h => List.mem_cons.mpr (Or.inr h))
    | arrE _ _ ihf ihx =>
      exact fun e => ND.arrE (ihf Δ e) (ihx Δ e)
  refine ⟨sub, ?_⟩
  intro Γ A
  refine ⟨?_, Extended.base⟩
  intro d
  induction d with
  | base h => exact h
  | arrI _ ih => exact ND.arrI ih
  | arrE _ _ ihf ihx => exact ND.arrE ihf ihx
  | cut _ _ iha ihb =>
    apply sub _ _ _ ihb
    intro B hb
    rcases List.mem_cons.mp hb with rfl | ht
    · exact iha
    · exact ND.hyp ht
