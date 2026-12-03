import OMAStatements.S_mo_487307
import Mathlib

namespace OMA.P487307

def W : Type := Bool

instance instMW : MeasurableSpace W := ⊥

theorem msW (s : Set W) : MeasurableSet s ↔ s = ∅ ∨ s = Set.univ :=
  MeasurableSpace.measurableSet_bot_iff

noncomputable def mu : MeasureTheory.Measure W := MeasureTheory.Measure.dirac true

theorem mu_univ : mu Set.univ = 1 := by
  exact MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _)

theorem mu_eq_zero (s : Set W) (h : mu s = 0) : s = ∅ := by
  by_contra hne
  have hm := MeasureTheory.measurableSet_toMeasurable mu s
  have hsub := MeasureTheory.subset_toMeasurable mu s
  have heq := MeasureTheory.measure_toMeasurable (μ := mu) s
  rcases (msW _).mp hm with h1 | h1
  · rw [h1] at hsub; exact hne (Set.subset_eq_empty hsub rfl)
  · rw [h1, mu_univ, h] at heq; exact one_ne_zero heq

theorem ae_iff_all (p : W → Prop) : (∀ᵐ ω ∂mu, p ω) ↔ ∀ ω, p ω := by
  constructor
  · intro h ω
    have h0 := mu_eq_zero _ (MeasureTheory.ae_iff.mp h)
    by_contra hp
    have : ω ∈ {a | ¬ p a} := hp
    rw [h0] at this; exact this
  · intro h; exact MeasureTheory.ae_of_all _ h

theorem pre_univ (s : Set W) (hs : MeasurableSet s) (f : W → W) : MeasurableSet (f ⁻¹' s) := by
  rcases (msW _).mp hs with h | h <;> subst h
  · exact MeasurableSet.empty
  · exact MeasurableSet.univ

def T : W ≃ᵐ W where
  toEquiv := ⟨fun b => (! (b : Bool) : W), fun b => (! (b : Bool) : W), Bool.not_not, Bool.not_not⟩
  measurable_toFun := fun s hs => pre_univ s hs _
  measurable_invFun := fun s hs => pre_univ s hs _

theorem not_sep : ¬ MeasurableSpace.CountablySeparated W := by
  intro h
  have := MeasurableSpace.measurableSingletonClass_of_countablySeparated (α := W)
  rcases (msW {true}).mp (measurableSet_singleton _) with h1 | h1
  · have : (true : W) ∈ ({true} : Set W) := rfl
    rw [h1] at this; exact this
  · have : (false : W) ∈ ({true} : Set W) := by rw [h1]; trivial
    exact Bool.false_ne_true this

theorem fix_empty : {ω : W | T ω = ω} = ∅ := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  have h' : (! (ω : Bool)) = ω := h
  revert h'
  cases (ω : Bool) <;> decide

theorem lp_const (g : MeasureTheory.Lp ℂ ⊤ mu) : ∃ c : ℂ, ∀ ω, g ω = c := by
  obtain ⟨g', hg', hgg'⟩ := MeasureTheory.Lp.aestronglyMeasurable g
  obtain ⟨c, hc⟩ := (stronglyMeasurable_bot_iff (f := g')).mp hg'
  refine ⟨c, fun ω => ?_⟩
  have := (ae_iff_all _).mp hgg' ω
  rw [this, hc]

theorem null_pres (s : Set W) (hs : MeasurableSet s) : (mu (T ⁻¹' s) = 0 ↔ mu s = 0) := by
  rcases (msW _).mp hs with h | h <;> subst h <;> simp

end OMA.P487307

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_487307.main := by
  refine ⟨OMA.P487307.W, OMA.P487307.instMW, OMA.P487307.mu, OMA.P487307.T,
    OMA.P487307.not_sep, OMA.P487307.null_pres, ?_, ?_, ?_⟩
  · rw [OMA.P487307.fix_empty]; exact MeasurableSet.empty
  · rw [OMA.P487307.fix_empty]; exact measure_empty
  refine ⟨MemLp.toLp (fun _ => (1:ℂ)) (memLp_top_const 1), ?_, ?_⟩
  · intro h
    have h1 := MemLp.coeFn_toLp (μ := OMA.P487307.mu) (memLp_top_const (1:ℂ))
    rw [h] at h1
    have h2 := (Lp.coeFn_zero ℂ ⊤ OMA.P487307.mu).symm.trans h1
    have h3 := (OMA.P487307.ae_iff_all _).mp h2 true
    exact zero_ne_one h3
  · intro g
    obtain ⟨c, hc⟩ := OMA.P487307.lp_const g
    refine (OMA.P487307.ae_iff_all _).mpr fun ω => ?_
    dsimp only
    rw [hc, hc, mul_comm]
