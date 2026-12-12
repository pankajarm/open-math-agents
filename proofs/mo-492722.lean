import OMAStatements.S_mo_492722
import Mathlib
-- Credit: @pankajarm

namespace OMA.P492722

open MvPowerSeries Finsupp

variable {Λ : Type*} [CommRing Λ] {n : ℕ}

noncomputable def gpart (f : MvPowerSeries (Fin n) Λ) (i : Fin n) : MvPowerSeries (Fin n) Λ :=
  fun m => if ∀ j < i, m j = 0 then coeff (m + single i 1) f else 0

theorem coeff_gpart (f : MvPowerSeries (Fin n) Λ) (i : Fin n) (m : Fin n →₀ ℕ) :
    coeff m (gpart f i) = if ∀ j < i, m j = 0 then coeff (m + single i 1) f else 0 := rfl

theorem const_gpart (f : MvPowerSeries (Fin n) Λ) (i : Fin n) :
    constantCoeff (gpart f i) = coeff (single i 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_gpart, if_pos (by intro j _; rfl), zero_add]

theorem coeff_X_mul_gpart (f : MvPowerSeries (Fin n) Λ) (i : Fin n) (m : Fin n →₀ ℕ) :
    coeff m (X i * gpart f i) = if (0 < m i ∧ ∀ j < i, m j = 0) then coeff m f else 0 := by
  classical
  rw [X, coeff_monomial_mul]
  by_cases h : single i 1 ≤ m
  · have hi : 0 < m i := by
      have := h i; simp at this; omega
    rw [if_pos h, one_mul, coeff_gpart]
    have e : m - single i 1 + single i 1 = m := tsub_add_cancel_of_le h
    have hj : (∀ j < i, (m - single i 1 : Fin n →₀ ℕ) j = 0) ↔ (∀ j < i, m j = 0) := by
      refine forall_congr' fun j => imp_congr_right fun hji => ?_
      have : j ≠ i := ne_of_lt hji
      simp [Finsupp.single_apply, this, Ne.symm this]
    by_cases hc : ∀ j < i, m j = 0
    · rw [if_pos (hj.2 hc), e, if_pos ⟨hi, hc⟩]
    · rw [if_neg (fun h' => hc (hj.1 h')), if_neg (fun h' => hc h'.2)]
  · rw [if_neg h, if_neg]
    rintro ⟨hi, -⟩
    apply h
    intro j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Finsupp.single_apply, hj, Ne.symm hj]

theorem decomp (f : MvPowerSeries (Fin n) Λ) :
    f = C (constantCoeff f) + ∑ i, X i * gpart f i := by
  classical
  ext m
  rw [map_add, map_sum, coeff_C]
  simp_rw [coeff_X_mul_gpart]
  by_cases hm : m = 0
  · subst hm
    rw [if_pos rfl, coeff_zero_eq_constantCoeff_apply]
    simp
  · rw [if_neg hm, zero_add]
    have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.2 hm
    set i0 := m.support.min' hne
    have hi0 : 0 < m i0 := by
      have := Finset.min'_mem m.support hne
      rw [Finsupp.mem_support_iff] at this; exact Nat.pos_of_ne_zero this
    have hlt : ∀ j < i0, m j = 0 := by
      intro j hj
      by_contra hc
      have := Finset.min'_le m.support j (Finsupp.mem_support_iff.2 hc)
      exact absurd hj (not_lt.2 this)
    rw [Finset.sum_eq_single i0]
    · rw [if_pos ⟨hi0, hlt⟩]
    · intro b _ hb
      rw [if_neg]
      rintro ⟨hb0, hbl⟩
      rcases lt_or_gt_of_ne hb with h | h
      · exact absurd (hlt b h) (by omega)
      · exact absurd (hbl i0 h) (by omega)
    · intro h; exact absurd (Finset.mem_univ _) h

theorem coeff_single_mul (f g : MvPowerSeries (Fin n) Λ) (i : Fin n) :
    coeff (single i 1) (f * g) =
      constantCoeff f * coeff (single i 1) g + coeff (single i 1) f * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

theorem coeff_single_C (r : Λ) (i : Fin n) : coeff (single i 1) (C r : MvPowerSeries (Fin n) Λ) = 0 := by
  classical
  rw [coeff_C, if_neg]
  exact Finsupp.single_ne_zero.2 one_ne_zero

theorem coeff_single_one (i : Fin n) : coeff (single i 1) (1 : MvPowerSeries (Fin n) Λ) = 0 := by
  rw [← map_one C]; exact coeff_single_C 1 i

variable {k : Type*} [Field k] [Algebra Λ k]

noncomputable def Dv (v : Fin n → k) : MvPowerSeries (Fin n) Λ →ₐ[Λ] TrivSqZeroExt k k where
  toFun f := TrivSqZeroExt.inl (algebraMap Λ k (constantCoeff f)) +
    TrivSqZeroExt.inr (∑ i, algebraMap Λ k (coeff (single i 1) f) * v i)
  map_one' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [coeff_single_one]
  map_mul' f g := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        add_zero, zero_add, coeff_single_mul, map_add, map_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
  map_zero' := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  map_add' f g := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [add_mul, Finset.sum_add_distrib]
  commutes' r := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [MvPowerSeries.algebraMap_apply, TrivSqZeroExt.algebraMap_eq_inl']
    · simp [MvPowerSeries.algebraMap_apply, coeff_single_C, TrivSqZeroExt.algebraMap_eq_inl']

theorem Dv_apply (v : Fin n → k) (f : MvPowerSeries (Fin n) Λ) :
    Dv (Λ := Λ) v f = TrivSqZeroExt.inl (algebraMap Λ k (constantCoeff f)) +
    TrivSqZeroExt.inr (∑ i, algebraMap Λ k (coeff (single i 1) f) * v i) := rfl

theorem formula (L : MvPowerSeries (Fin n) Λ →ₐ[Λ] TrivSqZeroExt k k)
    (hL : ∀ f, (L f).fst = algebraMap Λ k (constantCoeff f)) (f : MvPowerSeries (Fin n) Λ) :
    (L f).snd = ∑ i, algebraMap Λ k (coeff (single i 1) f) * (L (X i)).snd := by
  conv_lhs => rw [decomp f]
  rw [map_add, map_sum, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sum]
  have hC : (L (C (constantCoeff f))).snd = 0 := by
    have : (C (constantCoeff f) : MvPowerSeries (Fin n) Λ) = algebraMap Λ _ (constantCoeff f) := by
      rw [MvPowerSeries.algebraMap_apply]; rfl
    rw [this, AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.snd_inl]
  rw [hC, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, TrivSqZeroExt.snd_mul, hL, hL, const_gpart, constantCoeff_X, map_zero, zero_smul,
    zero_add, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_comm]

theorem Dv_fst (v : Fin n → k) (f : MvPowerSeries (Fin n) Λ) :
    (Dv (Λ := Λ) v f).fst = algebraMap Λ k (constantCoeff f) := by
  simp [Dv_apply]

theorem Dv_snd (v : Fin n → k) (f : MvPowerSeries (Fin n) Λ) :
    (Dv (Λ := Λ) v f).snd = ∑ i, algebraMap Λ k (coeff (single i 1) f) * v i := by
  simp [Dv_apply]

end OMA.P492722

namespace OMA.P492722

open MvPowerSeries Finsupp OMA.S_mo_492722

variable {Λ : Type*} [CommRing Λ] [IsLocalRing Λ] {R : Type*} [CommRing R] [Algebra Λ R]
  {n m : ℕ}

noncomputable def liftv (presentation : MvPowerSeries (Fin n) Λ →ₐ[Λ] R)
    (surjective : Function.Surjective presentation)
    (v : Fin n → IsLocalRing.ResidueField Λ)
    (hker : ∀ a ∈ RingHom.ker presentation, Dv (Λ := Λ) v a = 0) :
    R →ₐ[Λ] DualNumbers (IsLocalRing.ResidueField Λ) :=
  (Ideal.Quotient.liftₐ (RingHom.ker presentation) (Dv v) hker).comp
    (Ideal.quotientKerAlgEquivOfSurjective surjective).symm.toAlgHom

theorem liftv_apply (presentation : MvPowerSeries (Fin n) Λ →ₐ[Λ] R)
    (surjective : Function.Surjective presentation)
    (v : Fin n → IsLocalRing.ResidueField Λ)
    (hker : ∀ a ∈ RingHom.ker presentation, Dv (Λ := Λ) v a = 0) (f : MvPowerSeries (Fin n) Λ) :
    liftv presentation surjective v hker (presentation f) = Dv v f := by
  have : (Ideal.quotientKerAlgEquivOfSurjective surjective).symm (presentation f) =
      Ideal.Quotient.mk _ f := by
    rw [AlgEquiv.symm_apply_eq]; rfl
  show (Ideal.Quotient.liftₐ (RingHom.ker presentation) (Dv v) hker)
    ((Ideal.quotientKerAlgEquivOfSurjective surjective).symm (presentation f)) = _
  rw [this]
  rfl

theorem helper (point : R →ₐ[Λ] IsLocalRing.ResidueField Λ)
    (presentation : MvPowerSeries (Fin n) Λ →ₐ[Λ] R)
    (surjective : Function.Surjective presentation)
    (relations : Fin m → MvPowerSeries (Fin n) Λ)
    (relations_present : Ideal.span (Set.range relations) = RingHom.ker presentation.toRingHom)
    (origin : ∀ f, point (presentation f) = algebraMap Λ (IsLocalRing.ResidueField Λ)
      (MvPowerSeries.constantCoeff f)) :
    ∃ e : TangentPoints point ≃ { v // InJacobianKernel relations v },
      ∀ lift i, (e lift).val i = (lift.val (presentation (MvPowerSeries.X i))).snd := by
  have key : ∀ lift : TangentPoints point, ∀ f, (lift.val (presentation f)).snd =
      ∑ i, algebraMap Λ _ (coeff (single i 1) f) * (lift.val (presentation (X i))).snd := by
    intro lift f
    exact formula (lift.val.comp presentation) (fun g => by
      rw [AlgHom.comp_apply, lift.2, origin]) f
  have hrel : ∀ j, presentation (relations j) = 0 := by
    intro j
    have : relations j ∈ RingHom.ker presentation.toRingHom := by
      rw [← relations_present]; exact Ideal.subset_span ⟨j, rfl⟩
    exact this
  have fwd : ∀ lift : TangentPoints point,
      InJacobianKernel relations (fun i => (lift.val (presentation (X i))).snd) := by
    intro lift j
    rw [← key, hrel, map_zero]; rfl
  have hker : ∀ v : { v : Fin n → IsLocalRing.ResidueField Λ // InJacobianKernel relations v },
      ∀ a ∈ RingHom.ker presentation, Dv (Λ := Λ) v.1 a = 0 := by
    intro v a ha
    have ha' : a ∈ Ideal.span (Set.range relations) := by rw [relations_present]; exact ha
    have hle : Ideal.span (Set.range relations) ≤ RingHom.ker (Dv (Λ := Λ) v.1) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      show Dv (Λ := Λ) v.1 (relations j) = 0
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [Dv_fst, ← origin, hrel, map_zero]; rfl
      · rw [Dv_snd]; exact v.2 j
    exact hle ha'
  refine ⟨{ toFun := fun lift => ⟨fun i => (lift.val (presentation (X i))).snd, fwd lift⟩
            invFun := fun v => ⟨liftv presentation surjective v.1 (hker v), fun r => by
              obtain ⟨f, rfl⟩ := surjective r
              rw [liftv_apply, Dv_fst, origin]⟩
            left_inv := ?_
            right_inv := ?_ }, fun lift i => rfl⟩
  · intro lift
    apply Subtype.ext
    apply AlgHom.ext
    intro r
    obtain ⟨f, rfl⟩ := surjective r
    rw [liftv_apply]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [Dv_fst, lift.2, origin]
    · rw [Dv_snd, key]
  · intro v
    apply Subtype.ext
    funext i
    show (liftv presentation surjective v.1 (hker v) (presentation (X i))).snd = v.1 i
    classical
    rw [liftv_apply, Dv_snd]
    simp [coeff_index_single_X]

end OMA.P492722

theorem OMA.solution : type_of% @OMA.S_mo_492722.main :=
  by
  intro Λ _ _ _ _ R _ _ point _ n m presentation surjective relations relations_present origin
  exact OMA.P492722.helper point presentation surjective relations relations_present origin
