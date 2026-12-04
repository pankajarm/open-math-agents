import OMAStatements.S_mo_291281
import Mathlib

open IsLocalRing in
theorem OMA.solution : type_of% @OMA.S_mo_291281.main := by
  intro R _ _ _ p _
  have hloc : IsLocalRing (R ⧸ p) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hmap : (maximalIdeal R).map (Ideal.Quotient.mk p) = maximalIdeal (R ⧸ p) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hT := tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R ⧸ p)
  have hple : p ≤ maximalIdeal R := le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    have h5 : (maximalIdeal (R ⧸ p)).IsPrincipal := by
      refine ⟨⟨Ideal.Quotient.mk p x, ?_⟩⟩
      rw [← hmap, hx, Ideal.map_sup, Ideal.map_span, Ideal.map_quotient_self, bot_sup_eq,
        Set.image_singleton]
    have h4 := (hT.out 3 4).2 h5
    exact h4.1
  · intro h1 h2
    have h4 : IsIntegrallyClosed (R ⧸ p) ∧
        ∀ P : Ideal (R ⧸ p), P ≠ ⊥ → P.IsPrime → P = maximalIdeal (R ⧸ p) :=
      ⟨h2, fun P hP hPp => IsLocalRing.eq_maximalIdeal (hPp.isMaximal_of_ne_bot hP)⟩
    obtain ⟨⟨y, hy⟩⟩ := (hT.out 3 4).1 h4
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨x, ?_⟩
    have hc : (maximalIdeal (R ⧸ p)).comap (Ideal.Quotient.mk p) = maximalIdeal R := by
      rw [← hmap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 hple]
    rw [← hc, hy]
    have : (Ideal.span {Ideal.Quotient.mk p x} : Ideal (R ⧸ p)) =
        (Ideal.span {x}).map (Ideal.Quotient.mk p) := by
      rw [Ideal.map_span, Set.image_singleton]
    show Ideal.comap _ (Ideal.span {Ideal.Quotient.mk p x}) = _
    rw [this, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]

