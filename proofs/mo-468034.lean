import OMAStatements.S_mo_468034
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_468034

theorem p1 : ∀ {PrimeX PrimeY G : Type} [CommGroup G]
      (strict : PrimeX → PrimeY)
      (ordX : PrimeX → G → ℤ) (ordY : PrimeY → G → ℤ)
      (KX : PrimeX → ℤ) (hStarKX KY : PrimeY → ℤ),
      IsValFamily ordY →
      (∀ P f, ordY (strict P) f = ordX P f) →
      (∀ f, (∀ P, ordX P f = 0) → ∀ D, ordY D f = 0) →
      (∀ P, hStarKX (strict P) = KX P) →
      (∃ ωY : PrimeY → ℤ, LinearEquivDiv ordY ωY KY ∧ ∀ P, ωY (strict P) = KX P) →
      (∀ (u v : G),
        LinearEquivDiv ordY
          (fun D => (KY D + ordY D v) - (hStarKX D + ordY D u))
          (fun D => KY D - hStarKX D)) ∧
      (∃ E : PrimeY → ℤ,
        SupportedOnExc strict E ∧
        LinearEquivDiv ordY E (fun D => KY D - hStarKX D)) ∧
      (∀ E₁ E₂ : PrimeY → ℤ,
        SupportedOnExc strict E₁ →
        SupportedOnExc strict E₂ →
        LinearEquivDiv ordY E₁ (fun D => KY D - hStarKX D) →
        LinearEquivDiv ordY E₂ (fun D => KY D - hStarKX D) →
        E₁ = E₂) := by
  intro PrimeX PrimeY G _ strict ordX ordY KX hStarKX KY hval hstr hH hpull ⟨ωY, ⟨f0, hf0⟩, hω⟩
  have ord_inv : ∀ D (g : G), ordY D g⁻¹ = - ordY D g := by
    intro D g
    have h1 := hval D g g⁻¹
    have h2 := hval D 1 1
    rw [mul_inv_cancel] at h1
    simp only [mul_one] at h2
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    refine ⟨v * u⁻¹, fun D => ?_⟩
    rw [hval, ord_inv]
    ring
  · refine ⟨fun D => ωY D - hStarKX D, ?_, f0, fun D => ?_⟩
    · rintro D ⟨P, rfl⟩
      simp only [hω, hpull, sub_self]
    · have := hf0 D
      simp only
      omega
  · rintro E₁ E₂ h1 h2 ⟨f1, hf1⟩ ⟨f2, hf2⟩
    have key : ∀ D, E₁ D - E₂ D = ordY D (f1 * f2⁻¹) := by
      intro D
      rw [hval, ord_inv, ← hf1, ← hf2]
      ring
    have hz : ∀ P, ordX P (f1 * f2⁻¹) = 0 := by
      intro P
      rw [← hstr, ← key, h1 _ ⟨P, rfl⟩, h2 _ ⟨P, rfl⟩, sub_self]
    funext D
    have := key D
    rw [hH _ hz D] at this
    omega

/-- intermediate frames -/
def frameK {R : Type} [CommRing R] {d : ℕ} (u : Fin d → R) (k : ℕ) : Fin d → (Fin d → R) :=
  fun j => if j.1 < k then stdBasis d j else blowupPullback u j

theorem frame_step {R : Type} [CommRing R] (d : ℕ) (hd : 1 ≤ d)
    (ω : (Fin d → (Fin d → R)) → R) (u : Fin d → R) (hω : IsAltMultilinear d ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d) :
    ω (frameK u k) = u ⟨0, by omega⟩ * ω (frameK u (k + 1)) := by
  obtain ⟨hadd, hsmul, halt⟩ := hω
  have e1 : frameK u k = updateSlot (frameK u (k + 1)) ⟨k, hk⟩
      (vecAdd (vecSmul (u ⟨k, hk⟩) (stdBasis d ⟨0, by omega⟩))
        (vecSmul (u ⟨0, by omega⟩) (stdBasis d ⟨k, hk⟩))) := by
    funext j
    unfold frameK updateSlot
    by_cases hj : j = ⟨k, hk⟩
    · subst hj
      simp [blowupPullback, show k ≠ 0 by omega]
    · have hj' : j.1 ≠ k := fun h => hj (Fin.ext h)
      simp only [hj, if_false]
      by_cases hlt : j.1 < k
      · simp [hlt, show j.1 < k + 1 by omega]
      · simp [hlt, show ¬ j.1 < k + 1 by omega]
  have e2 : updateSlot (frameK u (k + 1)) ⟨k, hk⟩ (stdBasis d ⟨k, hk⟩) = frameK u (k + 1) := by
    funext j
    unfold updateSlot frameK
    by_cases hj : j = ⟨k, hk⟩
    · subst hj
      simp
    · simp [hj]
  have e3 : ω (updateSlot (frameK u (k + 1)) ⟨k, hk⟩ (stdBasis d ⟨0, by omega⟩)) = 0 := by
    apply halt _ ⟨0, by omega⟩ ⟨k, hk⟩ (by simp [Fin.ext_iff]; omega)
    have h0 : (⟨0, by omega⟩ : Fin d) ≠ ⟨k, hk⟩ := by simp [Fin.ext_iff]; omega
    simp [updateSlot, frameK, h0, show (0 : ℕ) < k + 1 by omega]
  rw [e1, hadd, hsmul, hsmul, e3, e2, mul_zero, zero_add]

theorem p2 {R : Type} [CommRing R] (d : ℕ) (hd : 1 ≤ d)
      (ω : (Fin d → (Fin d → R)) → R) (u : Fin d → R) (hω : IsAltMultilinear d ω) :
      ω (blowupPullback u) = (u ⟨0, by omega⟩) ^ (d - 1) * ω (stdBasis d) := by
  have base : frameK u 1 = blowupPullback u := by
    funext j
    unfold frameK
    by_cases h : j.1 < 1
    · simp [h, blowupPullback, show j.1 = 0 by omega]
    · simp [h]
  have top : frameK u d = stdBasis d := by
    funext j
    simp [frameK, j.2]
  have gen : ∀ i, i + 1 ≤ d → ω (frameK u 1) = u ⟨0, by omega⟩ ^ i * ω (frameK u (i + 1)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [ih (by omega), frame_step d hd ω u hω (i + 1) (by omega) (by omega), pow_succ, mul_assoc]
  have := gen (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega, top, base] at this
  exact this

theorem p3 : ∀ {R M N : Type} [CommRing R] [AddCommGroup N]
      (act : R → M → M) (actN : R → N → N) (η : M → M → N),
      (∀ r : R, actN r 0 = 0) →
      IsAltBilinear act actN η →
      (∃ g : M, ∀ x : M, ∃ r : R, x = act r g) →
      ∀ x y : M, η x y = 0 := by
  intro R M N _ _ act actN η h0 ⟨hl, hr, hxx⟩ ⟨g, hg⟩ x y
  obtain ⟨r, rfl⟩ := hg x
  obtain ⟨s, rfl⟩ := hg y
  rw [hl, hr, hxx, h0, h0]

end OMA.S_mo_468034

theorem OMA.solution : type_of% @OMA.S_mo_468034.main := ⟨OMA.S_mo_468034.p1, fun d hd ω u h => OMA.S_mo_468034.p2 d hd ω u h, OMA.S_mo_468034.p3⟩
