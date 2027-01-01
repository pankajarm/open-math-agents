import OMAStatements.S_mo_256632_c2
open OMA.S_mo_256632_c2
open scoped ComplexConjugate

variable {n : ℕ} {F : Set (MvPolynomial (Fin n) ℚ)}

private noncomputable def barSol (x : Sol F) : Sol F :=
  ⟨fun i => conj (x.val i), by
    obtain ⟨i,hi⟩ := x.property.1
    exact ⟨i, (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hi⟩, by
    intro p hp
    have he : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    have h := MvPolynomial.hom_eval₂ p (algebraMap ℚ ℂ) conj x.val
    rw [x.property.2 p hp, map_zero, he] at h
    exact h.symm⟩

private lemma bar_rel {x y : Sol F} (h : x ≈ y) : barSol x ≈ barSol y := by
  obtain ⟨c,hc,e⟩ := h
  refine ⟨conj c, (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hc, fun i => ?_⟩
  change conj (x.val i) = conj c * conj (y.val i)
  rw [e, map_mul]

private noncomputable def barRay (q : Variety F) : Variety F :=
  Quotient.map' barSol (fun _ _ => bar_rel) q

private lemma bar_fixed (x : Sol F) : barRay ⟦x⟧ = ⟦x⟧ ↔ RealRay F x := by
  change ⟦barSol x⟧ = ⟦x⟧ ↔ _
  rw [Quotient.eq]
  constructor
  · rintro ⟨c,hc,h⟩ i j _
    change ∀ k, conj (x.val k) = c * x.val k at h
    apply Complex.conj_eq_iff_im.mp
    rw [map_div₀, h, h, mul_div_mul_left _ _ hc]
  · intro h
    obtain ⟨i,hi⟩ := x.property.1
    have h' := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hi
    refine ⟨conj (x.val i) / x.val i, div_ne_zero h' hi, fun j => ?_⟩
    have he := Complex.conj_eq_iff_im.mpr (h i j hi)
    rw [map_div₀] at he
    change conj (x.val j) = _
    rw [(div_eq_iff h').mp he, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]

private lemma all_reps {X : Type} [TopologicalSpace X] (e : X ≃ₜ Variety F)
    (u : X) : ∃ x : Sol F, e.symm ⟦x⟧ = u := by
  obtain ⟨x,hx⟩ := Quotient.exists_rep (e u)
  exact ⟨x, by rw [hx, e.symm_apply_apply]⟩

theorem OMA.solution : type_of% @OMA.S_mo_256632_c2.main := by
  intro n F X _ e
  have c : Continuous (barSol : Sol F → Sol F) := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i =>
      Complex.continuous_conj.comp ((continuous_apply i).comp continuous_subtype_val)
  have hc : Continuous (barRay : Variety F → Variety F) :=
    c.quotient_map' (fun _ _ => bar_rel)
  have hi : Function.Involutive (barRay : Variety F → Variety F) := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      change ⟦barSol (barSol x)⟧ = ⟦x⟧
      apply congrArg Quotient.mk'
      apply Subtype.ext
      funext i
      exact star_star _
  let t : Variety F ≃ₜ Variety F := ⟨⟨barRay, barRay, hi, hi⟩, hc, hc⟩
  let τ := (e.trans t).trans e.symm
  have ht (u : X) : τ u = e.symm (barRay (e u)) := rfl
  have hf (x : Sol F) : τ (e.symm ⟦x⟧) = e.symm ⟦x⟧ ↔ RealRay F x := by
    rw [ht, e.apply_symm_apply, e.symm.injective.eq_iff, bar_fixed]
  refine ⟨τ, fun u => ?_, hf, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [ht, ht, e.apply_symm_apply, hi, e.symm_apply_apply]
  · rintro ⟨u,h⟩
    obtain ⟨x,rfl⟩ := all_reps e u
    exact ⟨x, mt (hf x).mpr h⟩
  · rintro ⟨x,h⟩
    exact ⟨_, mt (hf x).mp h⟩
  · intro h x
    exact mt (hf x).mpr (h _)
  · intro h u
    obtain ⟨x,rfl⟩ := all_reps e u
    exact mt (hf x).mp (h x)
