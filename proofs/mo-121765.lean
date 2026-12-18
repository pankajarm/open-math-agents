import OMAStatements.S_mo_121765
import Mathlib.Tactic

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_121765.main := by
  intro t
  have hΔ : ∀ {F : Type} [Field F] (s : F), (2 : F) = 0 → s ≠ 0 →
      (OMA.S_mo_121765.E s).Δ ≠ 0 := by
    intro F _ s h2 hs
    have : (OMA.S_mo_121765.E s).Δ = -s - 216 * s ^ 2 * 2 := by
      simp only [OMA.S_mo_121765.E, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [this, h2, mul_zero, sub_zero, neg_ne_zero]
    exact hs
  have h2K : (2 : OMA.S_mo_121765.K) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) OMA.S_mo_121765.K) 2]
    rw [show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  have ht0 : t ≠ 0 := RatFunc.X_ne_zero
  have hX : ∀ r : OMA.S_mo_121765.K, r ^ 2 ≠ RatFunc.X := by
    intro r hr
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact RatFunc.X_ne_zero (by rw [← hr]; ring)
    have := RatFunc.intDegree_mul hr0 hr0
    rw [← sq, hr, RatFunc.intDegree_X] at this
    omega
  refine ⟨hΔ t h2K ht0, ?_⟩
  intro L _ _ _ _ a
  have h2L : (2 : L) = 0 := by rw [← map_ofNat a 2, h2K, map_zero]
  have hat : a t ≠ 0 := (map_ne_zero a).mpr ht0
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (a t) (by norm_num : 0 < 2)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hat (by rw [← hy]; ring)
  have hns : (OMA.S_mo_121765.E (a t)).Nonsingular 0 y := by
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
    refine ⟨?_, Or.inl ?_⟩
    · simp only [OMA.S_mo_121765.E]
      rw [hy]
      ring
    · simp only [OMA.S_mo_121765.E]
      ring_nf
      exact hy0
  refine ⟨hΔ (a t) h2L hat, y, hns, ?_⟩
  intro P
  have hPP : P + P = 0 := by
    apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
    simp only [WeierstrassCurve.Affine.negY, OMA.S_mo_121765.E]
    linear_combination y * h2L
  refine ⟨hy, ?_, hPP, ?_, ?_, ?_⟩
  · exact WeierstrassCurve.Affine.Point.some_ne_zero hns
  · have hadd : ∀ {x z : (OMA.S_mo_121765.E (a t)).Point}, (x = 0 ∨ x = P) → (z = 0 ∨ z = P) →
        (x + z = 0 ∨ x + z = P) := by
      rintro x z (rfl | rfl) (rfl | rfl)
      · left; simp
      · right; simp
      · right; simp
      · left; exact hPP
    have hneg : ∀ {x : (OMA.S_mo_121765.E (a t)).Point}, (x = 0 ∨ x = P) → (-x = 0 ∨ -x = P) := by
      rintro x (rfl | rfl)
      · left; simp
      · right; exact neg_eq_of_add_eq_zero_left hPP
    exact ⟨{ carrier := {Q | Q = 0 ∨ Q = P}
             add_mem' := hadd
             zero_mem' := Or.inl rfl
             neg_mem' := hneg }, fun Q => Iff.rfl⟩
  · intro σ
    have hs : (σ y) ^ 2 = a t := by
      rw [← map_pow, hy]
      exact σ.commutes t
    have h0 : (σ y - y) ^ 2 = 0 := by
      linear_combination hs + hy + (a t - σ y * y) * h2L
    exact sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0)
  · intro I hI
    obtain ⟨g, rfl⟩ : ∃ g, I = Ideal.span {g} :=
      ⟨Submodule.IsPrincipal.generator I, (Submodule.IsPrincipal.span_singleton_generator I).symm⟩
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_span_singleton] at hI
    have hdeg := Polynomial.degree_eq_degree_of_associated hI
    rw [Polynomial.degree_X_sub_C, Polynomial.coe_mapRingHom, Polynomial.degree_map] at hdeg
    have hroot : (Polynomial.map a g).IsRoot y := by
      rw [← Polynomial.dvd_iff_isRoot, ← Polynomial.coe_mapRingHom]
      exact hI.symm.dvd
    have hnat : g.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
    obtain ⟨c1, c0, hg⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hnat.le
    have hc1 : c1 ≠ 0 := by
      rintro rfl
      rw [hg] at hnat
      simp at hnat
    rw [hg] at hroot
    simp only [Polynomial.IsRoot, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hroot
    have hac1 : a c1 ≠ 0 := (map_ne_zero a).mpr hc1
    have hyv : y = a (-c0 / c1) := by
      rw [map_div₀, map_neg, eq_div_iff hac1]
      linear_combination hroot
    have : t = (-c0 / c1) ^ 2 := by
      apply a.injective
      rw [map_pow, ← hyv, hy]
    exact hX _ this.symm
