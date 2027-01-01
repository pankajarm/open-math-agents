import OMAStatements.S_mo_218304_c2
import Mathlib

namespace X4_218304
open IsLocalRing Polynomial

/-- Hensel for the equation `y * w(y) = c` with `c` in the maximal ideal and `w(0)` a unit -/
theorem hensel {R : Type} [CommRing R] [HenselianLocalRing R] (w : R[X]) (c : R)
    (hc : c ∈ maximalIdeal R) (hw : IsUnit (w.coeff 0)) : ∃ y ∈ maximalIdeal R, y * w.eval y = c := by
  set e := w.natDegree
  set H : R[X] := ∑ j ∈ Finset.range (e + 1), C (w.coeff j * c ^ j) * X ^ (e - j) with hH
  have hdeg : H.degree ≤ e := by
    refine (degree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (degree_C_mul_X_pow_le _ _).trans ?_
    exact_mod_cast Nat.sub_le e j
  have hmon : (X ^ (e + 1) - H).Monic := monic_X_pow_sub (hdeg.trans_lt (by exact_mod_cast Nat.lt_succ_self e))
  have hc0 : residue R c = 0 := (residue_eq_zero_iff c).2 hc
  have hmap : H.map (residue R) = C (residue R (w.coeff 0)) * X ^ e := by
    rw [hH, Polynomial.map_sum, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [hc0, hj]
    · simp
  have hmapG : (X ^ (e + 1) - H).map (residue R) = X ^ (e + 1) - C (residue R (w.coeff 0)) * X ^ e := by
    rw [Polynomial.map_sub, hmap]; simp
  have hw0 : residue R (w.coeff 0) ≠ 0 := (residue_ne_zero_iff_isUnit _).2 hw
  obtain ⟨s, hs, hs'⟩ := HenselianLocalRing.is_henselian (X ^ (e + 1) - H) hmon (w.coeff 0) (by
      rw [← residue_eq_zero_iff, ← eval_map_apply, hmapG]
      rw [eval_sub, eval_mul, eval_pow, eval_pow, eval_X, eval_C]; ring) (by
      rw [← residue_ne_zero_iff_isUnit, ← eval_map_apply, ← derivative_map, hmapG]
      have : eval (residue R (w.coeff 0)) (derivative (X ^ (e + 1) - C (residue R (w.coeff 0)) * X ^ e))
          = residue R (w.coeff 0) ^ e := by
        rcases Nat.eq_zero_or_pos e with h | h
        · simp [h]
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
          rw [hk]; simp [pow_succ]; ring
      rw [this]; exact pow_ne_zero _ hw0)
  have hsu : IsUnit s := by
    rw [← residue_ne_zero_iff_isUnit]
    have := (residue_eq_zero_iff _).2 hs'
    rw [map_sub, sub_eq_zero] at this
    rwa [this]
  obtain ⟨v, rfl⟩ := hsu
  refine ⟨c * (v⁻¹ : Rˣ), Ideal.mul_mem_right _ _ hc, ?_⟩
  have h1 : (v : R) ^ (e + 1) = ∑ j ∈ Finset.range (e + 1), w.coeff j * c ^ j * (v : R) ^ (e - j) := by
    have := hs
    rw [IsRoot.def, eval_sub, sub_eq_zero, hH, eval_finsetSum] at this
    simpa using this
  have h2 : w.eval (c * (v⁻¹ : Rˣ)) = v := by
    have h3 : (v : R) ^ e * w.eval (c * (v⁻¹ : Rˣ)) = (v : R) ^ e * v := by
      rw [← pow_succ, h1, eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have h4 : (v : R) ^ e = (v : R) ^ (e - j) * (v : R) ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
      have h5 : (v : R) ^ j * ((v⁻¹ : Rˣ) : R) ^ j = 1 := by rw [← mul_pow]; simp
      rw [h4, mul_pow]
      linear_combination (w.coeff j * c ^ j * (v : R) ^ (e - j)) * h5
    exact (v.isUnit.pow e).mul_left_cancel h3
  rw [h2, mul_assoc]; simp

end X4_218304

open IsLocalRing in
theorem OMA.solution : type_of% @OMA.S_mo_218304_c2.main := by
  classical
  intro R _ _ _ _ n I u a xb ha hu hx
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hval : ∀ m : ℕ, (m : ℕ∞) ≤ IsDiscreteValuationRing.addVal R a ↔ π ^ m ∣ a := by
    intro m
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_uniformizer hπ]
    simp
  have hm : ∀ z : R, residue R z = 0 ↔ π ∣ z := by
    intro z
    rw [residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
  have hev : ∀ Q : Fin n → R, (∀ i, residue R (Q i) = xb i) →
      residue R (MvPolynomial.eval Q u) = MvPolynomial.eval₂ (residue R) xb u := by
    intro Q hQ
    rw [← MvPolynomial.eval₂_id, MvPolynomial.hom_eval₂]
    congr 1
    funext i; exact hQ i
  have hspl : ∀ Q : Fin n → R, ∏ i ∈ I, Q i =
      (∏ i ∈ I.filter (fun i => xb i = 0), Q i) * ∏ i ∈ I.filter (fun i => ¬ xb i = 0), Q i :=
    fun Q => (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  convert_to _ ↔ ((I.filter fun i => xb i = 0).card : ℕ∞) ≤ IsDiscreteValuationRing.addVal R a
  rw [hval]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    rw [hspl]
    refine Dvd.dvd.mul_left (Dvd.dvd.mul_right ?_ _) _
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i hi => ?_
    rw [← hm, hQ]; exact (Finset.mem_filter.1 hi).2
  · intro hd
    obtain ⟨i₀, hi₀, hz⟩ := Finset.prod_eq_zero_iff.1 hx
    set Z := I.filter (fun i => xb i = 0) with hZ
    have hiZ : i₀ ∈ Z := Finset.mem_filter.2 ⟨hi₀, hz⟩
    have hcard : Z.card = (Z.erase i₀).card + 1 := (Finset.card_erase_add_one hiZ).symm
    obtain ⟨b, hb⟩ := hd
    choose l hl using fun i => residue_surjective (R := R) (xb i)
    -- the lift with free coordinate `i₀`
    let q : Fin n → R := fun i => if xb i = 0 then π else l i
    have hq : ∀ i, residue R (q i) = xb i := by
      intro i
      by_cases h : xb i = 0
      · simp only [q, if_pos h, h]; exact (hm π).2 dvd_rfl
      · simp only [q, if_neg h, hl]
    let W : Polynomial R := MvPolynomial.eval₂ Polynomial.C
      (Function.update (fun i => Polynomial.C (q i)) i₀ Polynomial.X) u *
      Polynomial.C (∏ i ∈ I.filter (fun i => ¬ xb i = 0), q i)
    have hW : ∀ y : R, W.eval y = MvPolynomial.eval (Function.update q i₀ y) u *
        ∏ i ∈ I.filter (fun i => ¬ xb i = 0), q i := by
      intro y
      simp only [W, Polynomial.eval_mul, Polynomial.eval_C]
      congr 1
      rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂, ← MvPolynomial.eval₂_id]
      congr 1
      · ext; simp
      · funext i
        by_cases h : i = i₀
        · subst h; simp
        · simp [h]
    have hup : ∀ y : R, residue R y = 0 → ∀ i, residue R (Function.update q i₀ y i) = xb i := by
      intro y hy i
      by_cases h : i = i₀
      · subst h; simp [hy, hz]
      · simp [h, hq]
    have hunit : IsUnit (W.coeff 0) := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hW, ← residue_ne_zero_iff_isUnit, map_mul,
        hev _ (hup 0 (map_zero _)), map_prod]
      refine mul_ne_zero hu (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
      rw [hq]; exact (Finset.mem_filter.1 hi).2
    obtain ⟨y, hy, hyw⟩ := X4_218304.hensel W (π * b)
      (by rw [← residue_eq_zero_iff, hm]; exact dvd_mul_right _ _) hunit
    refine ⟨Function.update q i₀ y, hup y ((residue_eq_zero_iff y).2 hy), ?_⟩
    rw [hspl, ← Finset.mul_prod_erase Z _ hiZ]
    have e1 : ∏ i ∈ Z.erase i₀, Function.update q i₀ y i = π ^ (Z.erase i₀).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi => ?_
      have h1 := Finset.mem_erase.1 hi
      have h2 : xb i = 0 := (Finset.mem_filter.1 h1.2).2
      simp [h1.1, q, h2]
    have e2 : ∏ i ∈ I.filter (fun i => ¬ xb i = 0), Function.update q i₀ y i =
        ∏ i ∈ I.filter (fun i => ¬ xb i = 0), q i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have h : i ≠ i₀ := by rintro rfl; exact (Finset.mem_filter.1 hi).2 hz
      simp [h]
    rw [e1, e2, Function.update_self, hb, hcard]
    rw [hW] at hyw
    linear_combination (π ^ (Z.erase i₀).card) * hyw
