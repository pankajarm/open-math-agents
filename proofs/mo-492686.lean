import OMAStatements.S_mo_492686
import Mathlib

namespace OMA_H_O
open MeasureTheory

lemma ex : ∃ E : Set ℝ, E ⊆ Set.Ico 0 1 ∧ (∀ x : ℝ, ∃ q : ℚ, x + q ∈ E) ∧
    ∀ x ∈ E, ∀ y ∈ E, ∀ q : ℚ, y = x + q → x = y := by
  let s : Setoid ℝ :=
    { r := fun x y => ∃ q : ℚ, y = x + q
      iseqv := ⟨fun x => ⟨0, by simp⟩, fun {x y} ⟨q, h⟩ => ⟨-q, by push_cast; linarith⟩,
        fun {x y z} ⟨q, h⟩ ⟨r, h'⟩ => ⟨q + r, by push_cast; linarith⟩⟩ }
  let f : Quotient s → ℝ := fun c => Int.fract c.out
  have hf : ∀ x : ℝ, ∃ q : ℚ, f (Quotient.mk s x) = x + q := by
    intro x
    obtain ⟨q, hq⟩ : ∃ q : ℚ, (Quotient.mk s x).out = x + q := s.symm (Quotient.mk_out (s := s) x)
    refine ⟨q - ⌊(Quotient.mk s x).out⌋, ?_⟩
    have h : f (Quotient.mk s x) = (Quotient.mk s x).out - ⌊(Quotient.mk s x).out⌋ := rfl
    rw [h]
    push_cast
    linarith
  refine ⟨Set.range f, ?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · intro x
    obtain ⟨q, hq⟩ := hf x
    exact ⟨q, _, hq⟩
  · rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ q h
    have key : ∀ c : Quotient s, Quotient.mk s (f c) = c := by
      intro c
      induction c using Quotient.inductionOn with
      | h x =>
        obtain ⟨r, hr⟩ := hf x
        exact (Quotient.sound (s := s) (show s.r x (f (Quotient.mk s x)) from ⟨r, hr⟩)).symm
    have : c = d := by
      rw [← key c, ← key d]
      exact Quotient.sound (s := s) (show s.r (f c) (f d) from ⟨q, h⟩)
    rw [this]

lemma main' : ∃ E : Set ℝ, ¬ NullMeasurableSet E (volume : Measure ℝ) := by
  obtain ⟨E, h1, h2, h3⟩ := ex
  refine ⟨E, fun hE => ?_⟩
  have tr : ∀ a : ℝ, volume ((fun x => x + a) ⁻¹' E) = volume E := fun a =>
    measure_preimage_add_right volume a E
  let T : ℕ → Set ℝ := fun n => (fun x => x + (((1 / ((n : ℚ) + 1) : ℚ)) : ℝ)) ⁻¹' E
  have hd : Pairwise (Function.onFun Disjoint T) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    have h := h3 _ hx _ hy (1 / ((n : ℚ) + 1) - 1 / ((m : ℚ) + 1)) (by push_cast; ring)
    have h' : (1 / ((m : ℚ) + 1)) = (1 / ((n : ℚ) + 1)) := by exact_mod_cast add_left_cancel h
    apply hmn
    have h5 : ((m : ℚ) + 1) = n + 1 := by simpa using h'
    exact_mod_cast add_right_cancel h5
  have hm : ∀ n, NullMeasurableSet (T n) volume := fun n =>
    hE.preimage (measurePreserving_add_right volume _).quasiMeasurePreserving
  have hu := measure_iUnion₀ (μ := (volume : Measure ℝ)) (hd.mono fun _ _ h => h.aedisjoint) hm
  have hs : (⋃ n, T n) ⊆ Set.Icc (-1) 1 := by
    refine Set.iUnion_subset fun n x hx => ?_
    have h := h1 hx
    have a : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have b : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h0 := h.1
    have h4 := h.2
    push_cast at h0 h4
    constructor <;> linarith
  have hE0 : volume E = 0 := by
    by_contra hne
    have t : ∑' n, volume (T n) = ⊤ := by
      simp only [T, tr]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hne
    have := measure_mono (μ := (volume : Measure ℝ)) hs
    rw [hu, t, Real.volume_Icc] at this
    exact ENNReal.ofReal_ne_top (top_le_iff.1 this)
  have hall : (Set.univ : Set ℝ) ⊆ ⋃ q : ℚ, (fun x => x + (q : ℝ)) ⁻¹' E := by
    intro x _
    obtain ⟨q, hq⟩ := h2 x
    exact Set.mem_iUnion.2 ⟨q, hq⟩
  have := measure_mono_null hall (measure_iUnion_null fun q => (tr q).trans hE0)
  simp at this

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_492686.main := by
  obtain ⟨E, hE⟩ := OMA_H_O.main'
  exact ⟨E, hE, fun h => hE h.nullMeasurableSet⟩
