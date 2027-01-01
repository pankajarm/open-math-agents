import OMAStatements.S_mo_190557_c2
import Mathlib

namespace C2_190557
open Polynomial OMA.S_mo_190557_c2

lemma unit_of_etale (A : Type) [CommRing A] (x : A) (n : ℕ) (hx : IsUnit x) (hn : 1 ≤ n)
    (h : Algebra.Etale A (Kummer A x n)) : IsUnit (n : A) := by
  by_contra hnu
  obtain ⟨M, hM, hnM⟩ := exists_max_ideal_of_mem_nonunits hnu
  let _ : Field (A ⧸ M) := Ideal.Quotient.field M
  let K := AlgebraicClosure (A ⧸ M)
  let i : A →+* K := (algebraMap (A ⧸ M) K).comp (Ideal.Quotient.mk M)
  have hi0 : i (n : A) = 0 := by
    simp only [i, RingHom.comp_apply]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hnM, map_zero]
  have hnK : (n : K) = 0 := by rw [← hi0, map_natCast]
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (i x) (n := n) (by omega)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hs
    exact (hx.map i).ne_zero hs.symm
  let _ : Algebra A (DualNumber K) := ((TrivSqZeroExt.inlHom K K).comp i).toAlgebra
  have key : ∀ c : K, (TrivSqZeroExt.inl s + TrivSqZeroExt.inr (c * s) : DualNumber K) ^ n =
      TrivSqZeroExt.inl (i x) := by
    intro c
    ext
    · simp [hs]
    · rw [TrivSqZeroExt.snd_pow]
      simp [hnK]
  have hr : ∀ c : K, eval₂ (algebraMap A (DualNumber K))
      (TrivSqZeroExt.inl s + TrivSqZeroExt.inr (c * s)) (X ^ n - C x) = 0 := by
    intro c
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, key]
    exact sub_self _
  let g : K → (Kummer A x n →ₐ[A] DualNumber K) := fun c =>
    AdjoinRoot.liftAlgHom _ (Algebra.ofId A _) _ (hr c)
  have hgr : ∀ c, g c (AdjoinRoot.root _) =
      TrivSqZeroExt.inl s + TrivSqZeroExt.inr (c * s) := fun c =>
    AdjoinRoot.liftAlgHom_root _ _ _ _
  have hnil : IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom K K K).toRingHom) := by
    have hsq : ∀ I : Ideal (DualNumber K), (∀ a ∈ I, a.fst = 0) → I ^ 2 = 0 := by
      intro I hI
      rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      intro a ha b hb
      have ha' := hI a ha
      have hb' := hI b hb
      rw [Ideal.mem_bot]
      ext <;> simp [ha', hb']
    exact ⟨2, hsq _ (fun a ha => ha)⟩
  have hfs : ∀ c y, (TrivSqZeroExt.fstHom K K K).toRingHom (g c y) =
      AdjoinRoot.lift i s (by simp [hs]) y := by
    intro c y
    have : ((TrivSqZeroExt.fstHom K K K).toRingHom.comp (g c).toRingHom) =
      AdjoinRoot.lift i s (by simp [hs]) := by
      apply AdjoinRoot.ringHom_ext
      · ext a
        have h1 : g c (AdjoinRoot.of _ a) = algebraMap A (DualNumber K) a := (g c).commutes a
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, AdjoinRoot.lift_of]
        change TrivSqZeroExt.fst (g c (AdjoinRoot.of _ a)) = _
        rw [h1]
        rfl
      · rw [RingHom.comp_apply, AdjoinRoot.lift_root]
        change TrivSqZeroExt.fst (g c (AdjoinRoot.root _)) = _
        rw [hgr]
        simp
    exact DFunLike.congr_fun this y
  have := Algebra.FormallyUnramified.ext' (R := A) (TrivSqZeroExt.fstHom K K K).toRingHom hnil
    (g 0) (g 1) (fun y => by rw [hfs, hfs])
  have h2 := DFunLike.congr_fun this (AdjoinRoot.root _)
  have h3 := congrArg TrivSqZeroExt.snd h2
  rw [hgr, hgr] at h3
  simp at h3
  exact hs0 h3.symm

lemma etale_of_unit (A : Type) [CommRing A] (x : A) (n : ℕ) (hx : IsUnit x) (hn : 1 ≤ n)
    (h : IsUnit (n : A)) : Algebra.Etale A (Kummer A x n) := by
  obtain ⟨u, hu⟩ := h.mul hx
  let P : StandardEtalePair A :=
    { f := X ^ n - C x
      monic_f := monic_X_pow_sub_C x (by omega)
      g := 1
      cond := by
        refine ⟨C (↑u⁻¹ : A) * X, - C ((↑u⁻¹ : A) * n), 1, ?_⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have h1 : C (↑u⁻¹ : A) * C ((m + 1 : ℕ) : A) * C x = 1 := by
          rw [← C_mul, ← C_mul, mul_assoc, ← hu, Units.inv_mul, C_1]
        simp only [derivative_sub, derivative_X_pow, derivative_C, C_mul, Nat.add_sub_cancel]
        linear_combination h1 }
  let e : P.Ring ≃ₐ[A] Kummer A x n := by
    refine P.equivAwayAdjoinRoot.trans ?_
    have : IsLocalization.Away (AdjoinRoot.mk P.f P.g) (AdjoinRoot P.f) := by
      have : AdjoinRoot.mk P.f P.g = 1 := map_one _
      rw [this]
      exact IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
    exact ((IsLocalization.algEquiv (Submonoid.powers (AdjoinRoot.mk P.f P.g))
      (Localization.Away (AdjoinRoot.mk P.f P.g)) (AdjoinRoot P.f)).restrictScalars A)
  exact Algebra.Etale.of_equiv e

lemma part1 (A : Type) [CommRing A] (x : A) (n : ℕ) (hx : IsUnit x) (hn : 1 ≤ n) :
    Algebra.Etale A (Kummer A x n) ↔ IsUnit (n : A) :=
  ⟨unit_of_etale A x n hx hn, etale_of_unit A x n hx hn⟩

lemma xunit (R : Type) [CommRing R] : IsUnit (xvar R) := by
  refine IsUnit.of_mul_eq_one (HahnSeries.single (-1) 1) ?_
  rw [xvar, HahnSeries.single_mul_single]
  simp

lemma unit_iff (R : Type) [CommRing R] (n : ℕ) : IsUnit (n : LaurentSeries R) ↔ IsUnit (n : R) := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h.exists_right_inv
    refine IsUnit.of_mul_eq_one (y.coeff 0) ?_
    have := congrArg (fun z => HahnSeries.coeff z 0) hy
    have h2 : (n : LaurentSeries R) * y = (n : R) • y := by
      rw [← HahnSeries.C_mul_eq_smul, map_natCast]
    simpa [h2] using this
  · intro h
    have := h.map (HahnSeries.C : R →+* LaurentSeries R)
    rwa [map_natCast] at this

end C2_190557

open C2_190557 in
theorem OMA.solution : type_of% @OMA.S_mo_190557_c2.main := by
  refine ⟨fun A _ x n hx hn => part1 A x n hx hn, fun R _ n hn => ?_, fun n hn => ?_⟩
  · rw [part1 _ _ n (xunit R) hn, unit_iff]
  · rw [part1 _ _ n (xunit ℤ) hn, unit_iff, Int.isUnit_iff]
    omega
