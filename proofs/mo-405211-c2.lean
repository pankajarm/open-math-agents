import OMAStatements.S_mo_405211_c2
open MeasureTheory OMA.S_mo_405211_c2
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_405211_c2.main := by
  intro G _ _ μ _ n p
  have same (m : ℕ) : lp μ m p = cochains μ m := by
    ext f
    have : IsProbabilityMeasure (vol μ m) := by unfold vol; infer_instance
    constructor
    · rintro ⟨hf,h⟩
      exact ⟨hf.aestronglyMeasurable.aemeasurable,h⟩
    · rintro ⟨hf,h,hg⟩
      exact ⟨MemLp.of_bound hf.aestronglyMeasurable 1 (h.mono fun _ h₁ => h₁.le), h, hg⟩
  have face (i : Fin (n+2)) :
      Measure.QuasiMeasurePreserving (fun x : Fin (n+2) → G => x ∘ i.succAbove)
        (vol μ (n+1)) (vol μ n) := by
    exact Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_piFinSuccAbove (fun _ => μ) i).quasiMeasurePreserving
  have allFaces {P : (Fin (n+1) → G) → Prop} (h : ∀ᵐ x ∂vol μ n, P x) :
      ∀ᵐ x ∂vol μ (n+1), ∀ i : Fin (n+2), P (x ∘ i.succAbove) :=
    ae_all_iff.mpr fun i => (face i).ae h
  rw [same, same]
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · intro f g he
    filter_upwards [allFaces (P := fun x => f x = g x) he] with x hx
    unfold δ
    exact Finset.prod_congr rfl fun i _ => by rw [hx i]
  · rintro f ⟨hf,h1,hg⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold δ
      apply Finset.aemeasurable_fun_prod
      intro i _
      have hm := hf.comp_quasiMeasurePreserving (face i)
      by_cases hi : Even i.val
      · simp only [hi, if_true]
        exact hm
      · simp only [hi, if_false]
        exact hm.inv
    · filter_upwards [allFaces h1] with x hx
      unfold δ
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro i _
      split
      · exact hx i
      · rw [norm_inv, hx i, inv_one]
    · intro g
      filter_upwards [allFaces (hg g)] with x hx
      unfold δ
      apply Finset.prod_congr rfl
      intro i _
      change (if Even i.val then f (fun j => g * x (i.succAbove j))
        else (f (fun j => g * x (i.succAbove j)))⁻¹) = _
      rw [show f (fun j => g * x (i.succAbove j)) = f (x ∘ i.succAbove) from hx i]
