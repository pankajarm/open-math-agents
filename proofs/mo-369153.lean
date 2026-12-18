import OMAStatements.S_mo_369153
import Mathlib.Tactic

open OMA.S_mo_369153 in
theorem W40_chart_eq {R : Type} [Zero R] {d e : Int} (a : ChartIso (R:=R) d e) :
    d = e ∧ a.a 0 = a.b 0 ∧ ∀ i, i ≠ 0 → a.a i = 0 ∧ a.b i = 0 := by
  have h1 : d ≤ e := by
    by_contra hlt
    have := a.glue d
    rw [sub_self] at this
    exact a.aUnit (this.trans (a.bZero _ (by omega)))
  have h2 : e ≤ d := by
    by_contra hlt
    have := a.invGlue e
    rw [sub_self] at this
    exact a.invAUnit (this.trans (a.invBZero _ (by omega)))
  have hde : d = e := le_antisymm h1 h2
  subst hde
  have hab : ∀ i, a.a i = a.b i := by
    intro i
    have := a.glue (i + d)
    simpa using this
  refine ⟨rfl, hab 0, fun i hi => ?_⟩
  rcases lt_or_gt_of_ne hi with h | h
  · exact ⟨a.aZero i h, (hab i).symm.trans (a.aZero i h)⟩
  · exact ⟨(hab i).trans (a.bZero i h), a.bZero i h⟩

open OMA.S_mo_369153 in
theorem OMA.solution : type_of% @OMA.S_mo_369153.main := by
  intro R _ u hu
  refine ⟨fun a => W40_chart_eq a, ?_, ?_, ?_, ?_⟩
  · refine ⟨@fun d e a i x => (⟨x.val, fun h => x.property
        (fun h' => h (h'.trans (W40_chart_eq a).1))⟩ : {y : R // i ≠ e → y = 0}), ?_, ?_⟩
    · intro d e a i x
      rfl
    · intro d e f a b c i x
      rfl
  · intro d i h x
    exact x.property h
  · intro d
    exact ⟨fun x => (⟨x, fun h => absurd rfl h⟩ : {y : R // d ≠ d → y = 0}), fun x => rfl⟩
  · rintro B H hH ⟨φ, hφ⟩
    have h1 := hφ (B+1) (B+1) (⟨0, fun _ => rfl⟩ : {y : R // B + 1 ≠ B + 1 → y = 0})
      (⟨u, fun h => absurd rfl h⟩ : {y : R // B + 1 ≠ B + 1 → y = 0})
      (hH (B+1) (B+1) (by omega) _ _)
    exact hu (congrArg Subtype.val h1).symm
