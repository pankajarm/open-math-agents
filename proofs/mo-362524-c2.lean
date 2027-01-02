import OMAStatements.S_mo_362524_c2

open OMA.S_mo_362524_c2

namespace HilbertCusp362524

variable {A K : Type} [CommRing A] [Field K] (C : RealQuadraticOrder A)

private lemma theta_coeff (ι : A →+* K) (n : ℕ) (h : qIndices C → K) (ξ : qIndices C) :
    (theta C ι)^[n] h ξ = (ι ξ.val) ^ n * h ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', theta, ih, pow_succ', mul_assoc]

private lemma along_prime (π : qIndices C) (g : qIndices C → K) (b : K)
    (hg : U C π g = (fun ξ => b * g ξ)) (η : qIndices C) (n : ℕ) :
    g (π ^ n * η) = b ^ n * g η := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, show g (π * (π ^ n * η)) = b * g (π ^ n * η)
      from congrFun hg _, ih, pow_succ', mul_assoc]

private lemma bounded_iff (v : AbsoluteValue K ℝ) (π : qIndices C)
    (g : qIndices C → K) (b : K) (hg : U C π g = (fun ξ => b * g ξ))
    (hn : g 1 = 1) (M : ℝ)
    (hreps : ∀ ξ : qIndices C, ∃ (n : ℕ) (η : qIndices C),
      ξ = π ^ n * η ∧ v (g η) ≤ M) :
    Bounded C v g ↔ v b ≤ 1 := by
  constructor
  · rintro ⟨B, hB⟩
    by_contra! hgt
    obtain ⟨n, hnB⟩ := pow_unbounded_of_one_lt B hgt
    have h := hB (π ^ n * 1)
    rw [along_prime C π g b hg, hn, mul_one, map_pow] at h
    exact hnB.not_ge h
  · intro hb
    refine ⟨M, fun ξ => ?_⟩
    obtain ⟨n, η, rfl, hη⟩ := hreps ξ
    rw [along_prime C π g b hg, map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) hb)) hη

end HilbertCusp362524

open HilbertCusp362524

theorem OMA.solution : type_of% @OMA.S_mo_362524_c2.main := by
  intro A K _ _ C ι v p k π f a hι _ _ _ hπ hfac hf h1 _ hU
  let m := k - 1
  let g : qIndices C → K := fun ξ => f ξ / (ι ξ.val) ^ m
  let b := a / (ι π.val) ^ m
  have hne (ξ : qIndices C) : (ι ξ.val) ^ m ≠ 0 := by
    apply pow_ne_zero
    intro hz
    have hz' : ξ.val = 0 := hι (hz.trans (map_zero ι).symm)
    have hpos : 0 < C.first ξ.val := ξ.property.1
    rw [hz', map_zero] at hpos
    exact lt_irrefl _ hpos
  have hg1 : g 1 = 1 := by simp [g, h1]
  have hgU : U C π g = fun ξ => b * g ξ := by
    funext ξ
    have h : f (π * ξ) = a * f ξ := congrFun hU ξ
    change f (π * ξ) / (ι (π * ξ).val) ^ m =
      a / (ι π.val) ^ m * (f ξ / (ι ξ.val) ^ m)
    rw [h, Submonoid.coe_mul, map_mul, mul_pow, div_mul_div_comm]
  have huniq (h : qIndices C → K) : (theta C ι)^[m] h = f ↔ h = g := by
    constructor
    · intro heq
      funext ξ
      have he := congrFun heq ξ
      rw [theta_coeff] at he
      exact (eq_div_iff (hne ξ)).mpr ((mul_comm _ _).trans he)
    · rintro rfl
      funext ξ
      rw [theta_coeff]
      exact mul_div_cancel₀ (f ξ) (hne ξ)
  obtain ⟨M, hM⟩ := hf
  have hbnd : Bounded C v g ↔ v b ≤ 1 := by
    apply bounded_iff C v π g b hgU hg1 M
    intro ξ
    obtain ⟨n, η, he, hη⟩ := hfac ξ
    refine ⟨n, η, he, ?_⟩
    change v (f η / (ι η.val) ^ m) ≤ M
    rw [map_div₀, map_pow, hη, one_pow, div_one]
    exact hM η
  have hb : v b = v a / ((p : ℝ)⁻¹) ^ m := by
    dsimp [b]
    rw [map_div₀, map_pow, hπ]
  have hp : 0 < ((p : ℝ)⁻¹) ^ m := by
    have h := v.pos (hne π)
    rw [map_pow, hπ] at h
    exact h
  refine ⟨hg1, hgU, huniq, ?_, ?_⟩
  · have hnorm : Bounded C v g ↔ v a ≤ ((p : ℝ)⁻¹) ^ m := by
      rw [hbnd, hb, div_le_one hp]
    constructor
    · rintro ⟨h, hh, heq⟩
      exact hnorm.mp ((huniq h).mp heq ▸ hh)
    · exact fun h => ⟨g, hnorm.mpr h, (huniq g).mpr rfl⟩
  · exact (div_eq_one_iff_eq hp.ne').symm.trans
      (show v a / ((p : ℝ)⁻¹) ^ m = 1 ↔ v b = 1 by rw [hb])
