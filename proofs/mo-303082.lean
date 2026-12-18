import OMAStatements.S_mo_303082

open MvPowerSeries
open OMA.S_mo_303082

namespace OMA.P_mo_303082

private lemma subst_shift_comp {R : Type*} [CommRing R] {n : ℕ}
    (a b : Fin n → R) (ha : ∀ j, IsNilpotent (a j)) (hb : ∀ j, IsNilpotent (b j))
    (hab : ∀ j, a j + b j = 0) :
    let h1 : HasSubst (fun j : Fin n => (X j + C (a j) : MvPowerSeries (Fin n) R)) :=
      hasSubst_of_constantCoeff_nilpotent (by simpa using ha)
    let h2 : HasSubst (fun j : Fin n => (X j + C (b j) : MvPowerSeries (Fin n) R)) :=
      hasSubst_of_constantCoeff_nilpotent (by simpa using hb)
    ∀ f : MvPowerSeries (Fin n) R, substAlgHom h2 (substAlgHom h1 f) = f := by
  intro h1 h2 f
  have hcomp_alg := substAlgHom_comp_substAlgHom (R := R) (S := R) (T := R) h1 h2
  have happly : substAlgHom h2 (substAlgHom h1 f) =
      subst (fun j => subst (fun i => X i + C (b i)) (X j + C (a j))) f := by
    have := AlgHom.congr_fun hcomp_alg f
    simpa [AlgHom.comp_apply] using this
  rw [happly]
  have hcomp : (fun j : Fin n => subst (fun i => X i + C (b i)) (X j + C (a j))) = X := by
    funext j
    have hC : subst (fun i => X i + C (b i)) (C (a j)) = C (a j) := by
      have := (substAlgHom h2).commutes (a j)
      simpa [MvPowerSeries.algebraMap_apply] using this
    rw [← coe_substAlgHom h2, map_add, substAlgHom_X, coe_substAlgHom h2, hC,
      add_assoc, ← map_add, add_comm (b j), hab j, map_zero, add_zero]
  rw [hcomp, subst_self]
  rfl

private noncomputable def shiftEquiv {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (ha : ∀ j, IsNilpotent (a j)) :
    MvPowerSeries (Fin n) R ≃ₐ[R] MvPowerSeries (Fin n) R :=
  let h1 : HasSubst (fun j : Fin n => (X j + C (a j) : MvPowerSeries (Fin n) R)) :=
    hasSubst_of_constantCoeff_nilpotent (by simpa using ha)
  let h2 : HasSubst (fun j : Fin n => (X j + C (-a j) : MvPowerSeries (Fin n) R)) :=
    hasSubst_of_constantCoeff_nilpotent (by simpa using fun j => (ha j).neg)
  AlgEquiv.ofAlgHom (substAlgHom h1) (substAlgHom h2)
    (AlgHom.ext (subst_shift_comp (fun j => -a j) a (fun j => (ha j).neg) ha (fun j => neg_add_cancel (a j))))
    (AlgHom.ext (subst_shift_comp a (fun j => -a j) ha (fun j => (ha j).neg) (fun j => add_neg_cancel (a j))))

private lemma coeff_X_zero_mul {R : Type*} [CommRing R] (d : Fin 1 →₀ ℕ)
    (g : MvPowerSeries (Fin 1) R) :
    coeff (d + Finsupp.single 0 1) (X 0 * g) = coeff d g := by
  rw [X, coeff_monomial_mul]
  have hle : Finsupp.single (0 : Fin 1) 1 ≤ d + Finsupp.single 0 1 := le_add_self
  simp [hle]

private lemma ker_constantCoeff_one {R : Type*} [CommRing R] :
    RingHom.ker (constantCoeff (σ := Fin 1) (R := R)) = Ideal.span {X 0} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hf
    let g : MvPowerSeries (Fin 1) R := fun d => f (d + Finsupp.single 0 1)
    refine ⟨g, ?_⟩
    ext d
    by_cases h0 : d 0 = 0
    · have hd0 : d = 0 := Finsupp.ext fun i => by fin_cases i; exact h0
      subst hd0
      rw [coeff_zero_eq_constantCoeff, hf, map_mul, constantCoeff_X, zero_mul]
    · have hge : 1 ≤ d 0 := Nat.pos_of_ne_zero h0
      have hd_eq : d = (d - Finsupp.single (0 : Fin 1) 1) + Finsupp.single (0 : Fin 1) 1 := Finsupp.ext fun i => by
        fin_cases i
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        have h1 : (Finsupp.single (0 : Fin 1) (1 : ℕ)) (0 : Fin 1) = 1 := Finsupp.single_eq_same
        change d 0 = d 0 - (Finsupp.single (0 : Fin 1) (1 : ℕ)) 0 + (Finsupp.single (0 : Fin 1) (1 : ℕ)) 0
        rw [h1]
        omega
      rw [hd_eq, coeff_X_zero_mul]
      rfl
  · rintro ⟨g, rfl⟩
    rw [map_mul, constantCoeff_X, zero_mul]

private lemma mul_X_zero_injective {R : Type*} [CommRing R] :
    Function.Injective (fun f : MvPowerSeries (Fin 1) R => X 0 * f) := by
  intro f g hfg
  ext d
  have h := congrArg (coeff (d + Finsupp.single 0 1)) hfg
  simpa [coeff_X_zero_mul] using h

private lemma coeff_single_mul_of_const_zero {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin n) {g f : MvPowerSeries (Fin n) R} (hf : constantCoeff f = 0) :
    coeff (Finsupp.single i 1) (g * f) = constantCoeff g * coeff (Finsupp.single i 1) f := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single (0, Finsupp.single i 1)]
  · rw [coeff_zero_eq_constantCoeff]
  · intro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hb0 : b = 0
    · subst hb0
      rw [coeff_zero_eq_constantCoeff, hf, mul_zero]
    · exfalso
      have ha0 : a = 0 := Finsupp.ext fun j => by
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        have hj := congrArg (fun x : Fin n →₀ ℕ => x j) hab
        simp only [Finsupp.coe_add, Pi.add_apply] at hj
        by_cases hji : j = i
        · subst hji
          simp only [Finsupp.single_eq_same] at hj
          have hb_pos : 0 < b j := by
            by_contra h0
            have hb_zero : b = 0 := Finsupp.ext fun k => by
              simp only [Finsupp.coe_zero, Pi.zero_apply]
              by_cases hkj : k = j
              · subst hkj; omega
              · have hk := congrArg (fun x : Fin n →₀ ℕ => x k) hab
                simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hkj] at hk
                omega
            exact hb0 hb_zero
          omega
        · simp only [Finsupp.single_eq_of_ne hji] at hj
          omega
      subst ha0
      rw [zero_add] at hab
      exact hne (Prod.ext rfl hab)
  · intro hmem
    exfalso
    exact hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _))

end OMA.P_mo_303082

theorem OMA.solution : type_of% @OMA.S_mo_303082.main := by
  intro R _
  have hpart1 : ∀ (a : Fin 1 → R) (ha : ∀ j, IsNilpotent (a j)),
      sectionIdeal a ha = Ideal.span {sectionEquation a} ∧
      Function.Injective (fun f => sectionEquation a * f) := by
    intro a ha
    let e := OMA.P_mo_303082.shiftEquiv a ha
    have he_eq : e (sectionEquation a) = X 0 := by
      let h1 : HasSubst (fun j : Fin 1 => (X j + C (a j) : MvPowerSeries (Fin 1) R)) :=
        hasSubst_of_constantCoeff_nilpotent (by simpa using ha)
      change substAlgHom h1 (X 0 - algebraMap R (MvPowerSeries (Fin 1) R) (a 0)) = X 0
      rw [map_sub, substAlgHom_X, AlgHom.commutes]
      simp [MvPowerSeries.algebraMap_apply]
    constructor
    · ext f
      have hmem : f ∈ sectionIdeal a ha ↔ e f ∈ RingHom.ker (constantCoeff (σ := Fin 1) (R := R)) := by
        rfl
      rw [hmem, OMA.P_mo_303082.ker_constantCoeff_one, Ideal.mem_span_singleton,
        Ideal.mem_span_singleton]
      constructor
      · rintro ⟨g, hg⟩
        refine ⟨e.symm g, ?_⟩
        apply e.injective
        rw [map_mul, he_eq, e.apply_symm_apply, hg]
      · rintro ⟨g, rfl⟩
        exact ⟨e g, by rw [map_mul, he_eq]⟩
    · intro f g hfg
      apply e.injective
      apply OMA.P_mo_303082.mul_X_zero_injective
      have h := congrArg e hfg
      simpa [map_mul, he_eq] using h
  refine ⟨hpart1, ?_, ?_⟩
  · intro ι s a ha
    classical
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨by simp, fun f g h => by simpa using h⟩
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      obtain ⟨h1_id, h1_inj⟩ := hpart1 (a i) (ha i)
      obtain ⟨hs_id, hs_inj⟩ := ih
      constructor
      · rw [h1_id, hs_id, Ideal.span_singleton_mul_span_singleton]
      · intro f g hfg
        apply hs_inj
        apply h1_inj
        simpa [mul_assoc] using hfg
  · intro _ n hn a ha ⟨f, hf⟩
    let e := OMA.P_mo_303082.shiftEquiv a ha
    have hker : RingHom.ker (constantCoeff (σ := Fin n) (R := R)) = Ideal.span {e f} := by
      ext g
      have hmem : e.symm g ∈ sectionIdeal a ha ↔ g ∈ RingHom.ker (constantCoeff (σ := Fin n) (R := R)) := by
        change constantCoeff (e (e.symm g)) = 0 ↔ constantCoeff g = 0
        rw [e.apply_symm_apply]
      rw [← hmem, hf, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨e q, by rw [← map_mul, ← hq, e.apply_symm_apply]⟩
      · rintro ⟨q, hq⟩
        refine ⟨e.symm q, ?_⟩
        apply e.injective
        rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, hq]
    have hcf : constantCoeff (e f) = 0 := by
      have hmem : e f ∈ RingHom.ker (constantCoeff (σ := Fin n) (R := R)) := by
        rw [hker]
        exact Ideal.subset_span (Set.mem_singleton _)
      exact hmem
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      simp [i0, i1] at this
    have hX0 : X i0 ∈ Ideal.span {e f} := by
      rw [← hker, RingHom.mem_ker, constantCoeff_X]
    have hX1 : X i1 ∈ Ideal.span {e f} := by
      rw [← hker, RingHom.mem_ker, constantCoeff_X]
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hX0
    obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp hX1
    have h00 : constantCoeff g * coeff (Finsupp.single i0 1) (e f) = 1 := by
      have h1 := congrArg (coeff (Finsupp.single i0 1)) hg
      rw [mul_comm, OMA.P_mo_303082.coeff_single_mul_of_const_zero i0 hcf, coeff_X] at h1
      simpa using h1.symm
    have h01 : constantCoeff g * coeff (Finsupp.single i1 1) (e f) = 0 := by
      have h1 := congrArg (coeff (Finsupp.single i1 1)) hg
      rw [mul_comm, OMA.P_mo_303082.coeff_single_mul_of_const_zero i1 hcf, coeff_X] at h1
      have hne : Finsupp.single i1 (1 : ℕ) ≠ Finsupp.single i0 1 := by
        intro heq
        have := congrArg (fun x : Fin n →₀ ℕ => x i1) heq
        simp [Finsupp.single_eq_of_ne hi01.symm] at this
      simpa [hne] using h1.symm
    have h11 : constantCoeff h * coeff (Finsupp.single i1 1) (e f) = 1 := by
      have h1 := congrArg (coeff (Finsupp.single i1 1)) hh
      rw [mul_comm, OMA.P_mo_303082.coeff_single_mul_of_const_zero i1 hcf, coeff_X] at h1
      simpa using h1.symm
    have hcg : constantCoeff g = 0 := by
      calc constantCoeff g
          = constantCoeff g * (constantCoeff h * coeff (Finsupp.single i1 1) (e f)) := by
              rw [h11, mul_one]
        _ = constantCoeff h * (constantCoeff g * coeff (Finsupp.single i1 1) (e f)) := by ring
        _ = 0 := by rw [h01, mul_zero]
    rw [hcg, zero_mul] at h00
    exact zero_ne_one h00
