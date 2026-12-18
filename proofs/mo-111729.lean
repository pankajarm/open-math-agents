import OMAStatements.S_mo_111729

namespace OMA_mo_111729

open OMA.S_mo_111729
open scoped TensorProduct

private abbrev QSeries := PowerSeries ℚ
private abbrev S2 := PowerSeries QSeries

private noncomputable instance : Module S2 QSeries :=
  Module.compHom QSeries (PowerSeries.constantCoeff (R := QSeries))

private noncomputable instance : Module S2ᵐᵒᵖ QSeries :=
  { smul := fun s m => PowerSeries.constantCoeff (MulOpposite.unop s) * m
    one_smul := fun m => by change PowerSeries.constantCoeff (1 : S2) * m = m; simp
    mul_smul := fun s t m => by
      change PowerSeries.constantCoeff (MulOpposite.unop (s * t)) * m =
        PowerSeries.constantCoeff (MulOpposite.unop s) * (PowerSeries.constantCoeff (MulOpposite.unop t) * m)
      rw [MulOpposite.unop_mul, map_mul, mul_comm (PowerSeries.constantCoeff (MulOpposite.unop t)), mul_assoc]
    smul_zero := fun s => mul_zero _
    smul_add := fun s m₁ m₂ => mul_add _ _ _
    add_smul := fun s t m => by
      change PowerSeries.constantCoeff (MulOpposite.unop (s + t)) * m =
        PowerSeries.constantCoeff (MulOpposite.unop s) * m + PowerSeries.constantCoeff (MulOpposite.unop t) * m
      rw [MulOpposite.unop_add, map_add, add_mul]
    zero_smul := fun m => by change PowerSeries.constantCoeff (0 : S2) * m = 0; simp }

private instance : IsCentralScalar S2 QSeries where
  op_smul_eq_smul _ _ := rfl

private instance : IsScalarTower ℚ S2 QSeries where
  smul_assoc q s m := by
    change PowerSeries.constantCoeff (q • s) * m = q • (PowerSeries.constantCoeff s * m)
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, mul_assoc]
    congr 1

private abbrev R0 := TrivSqZeroExt S2 QSeries

private lemma isLocalRing_R0 : IsLocalRing R0 := by
  haveI : IsLocalRing QSeries := inferInstance
  haveI : IsLocalRing S2 := inferInstance
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x.fst with h | h
  · left
    rcases h with ⟨u, hu⟩
    let ui : S2 := (u⁻¹ : S2ˣ)
    refine isUnit_iff_exists_inv.mpr ⟨TrivSqZeroExt.inl ui + TrivSqZeroExt.inr (-(ui * ui) • x.snd), ?_⟩
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_one, ui]
      rw [← hu]; exact u.mul_inv
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        add_zero, zero_add, op_smul_eq_smul, TrivSqZeroExt.snd_one, ui]
      rw [← hu, neg_smul, smul_neg, smul_smul, ← mul_assoc, u.mul_inv, one_mul, neg_add_cancel]
  · right
    rcases h with ⟨u, hu⟩
    let ui : S2 := (u⁻¹ : S2ˣ)
    refine isUnit_iff_exists_inv.mpr ⟨TrivSqZeroExt.inl ui + TrivSqZeroExt.inr (-(ui * ui) • (-x.snd)), ?_⟩
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, ui]
      rw [← hu]; exact u.mul_inv
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        add_zero, zero_add, zero_sub, op_smul_eq_smul, ui]
      rw [← hu, smul_neg, smul_neg, neg_smul, smul_neg, smul_smul, ← mul_assoc, u.mul_inv, one_mul, neg_neg, smul_neg, add_neg_cancel]

private local instance : IsLocalRing R0 := isLocalRing_R0

private lemma isUnit_R0_iff (x : R0) : IsUnit x ↔ IsUnit x.fst := by
  constructor
  · intro h
    exact h.map (TrivSqZeroExt.fstHom S2 S2 QSeries)
  · rintro ⟨u, hu⟩
    let ui : S2 := (u⁻¹ : S2ˣ)
    refine isUnit_iff_exists_inv.mpr ⟨TrivSqZeroExt.inl ui + TrivSqZeroExt.inr (-(ui * ui) • x.snd), ?_⟩
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_one, ui]
      rw [← hu]; exact u.mul_inv
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
        add_zero, zero_add, op_smul_eq_smul, TrivSqZeroExt.snd_one, ui]
      rw [← hu, neg_smul, smul_neg, smul_smul, ← mul_assoc, u.mul_inv, one_mul, neg_add_cancel]

private lemma mem_maxIdeal_R0_iff (x : R0) :
    x ∈ IsLocalRing.maximalIdeal R0 ↔ x.fst ∈ IsLocalRing.maximalIdeal S2 := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
      isUnit_R0_iff]

private lemma mem_maxIdeal_S2_iff (s : S2) :
    s ∈ IsLocalRing.maximalIdeal S2 ↔
      PowerSeries.constantCoeff (PowerSeries.constantCoeff s) = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
      PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

private lemma mem_maxIdeal_R0_pow_imp {n : ℕ} {x : R0}
    (hx : x ∈ IsLocalRing.maximalIdeal R0 ^ n) :
    (∀ i j, i + j < n → (PowerSeries.coeff i x.fst).coeff j = 0) ∧
    (∀ j, j + 1 < n → x.snd.coeff j = 0) := by
  induction n generalizing x with
  | zero =>
    exact ⟨fun _ _ h => by omega, fun _ h => by omega⟩
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rcases ih ha with ⟨ha1, ha2⟩
      have hb0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff b.fst) = 0 :=
        (mem_maxIdeal_S2_iff b.fst).mp ((mem_maxIdeal_R0_iff b).mp hb)
      constructor
      · intro i j hij
        change (PowerSeries.coeff i (a.fst * b.fst)).coeff j = 0
        rw [PowerSeries.coeff_mul, map_sum]
        apply Finset.sum_eq_zero
        rintro ⟨i₁, i₂⟩ hi12
        simp at hi12
        rw [PowerSeries.coeff_mul]
        apply Finset.sum_eq_zero
        rintro ⟨j₁, j₂⟩ hj12
        simp at hj12
        by_cases h1 : i₁ + j₁ < n
        · rw [ha1 i₁ j₁ h1, zero_mul]
        · have hi2 : i₂ = 0 := by omega
          have hj2 : j₂ = 0 := by omega
          subst hi2; subst hj2
          have : (PowerSeries.coeff 0 b.fst).coeff 0 = 0 := by simpa using hb0
          rw [this, mul_zero]
      · intro j hj
        change (PowerSeries.constantCoeff a.fst * b.snd + PowerSeries.constantCoeff b.fst * a.snd).coeff j = 0
        rw [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        have hsum1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j,
            (PowerSeries.constantCoeff a.fst).coeff x.1 * b.snd.coeff x.2 = 0 := by
          apply Finset.sum_eq_zero
          rintro ⟨j₁, j₂⟩ hj12
          simp at hj12
          have h0 : (PowerSeries.coeff 0 a.fst).coeff j₁ = 0 := ha1 0 j₁ (by omega)
          simpa using congrArg (· * b.snd.coeff j₂) h0
        have hsum2 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j,
            (PowerSeries.constantCoeff b.fst).coeff x.1 * a.snd.coeff x.2 = 0 := by
          apply Finset.sum_eq_zero
          rintro ⟨j₁, j₂⟩ hj12
          simp at hj12
          by_cases h1 : j₁ = 0
          · subst h1
            have : (PowerSeries.constantCoeff b.fst).coeff 0 = 0 := by simpa using hb0
            rw [this, zero_mul]
          · rw [ha2 j₂ (by omega), mul_zero]
        exact by simp only [hsum1, hsum2, add_zero]
    · intro a b ha hb
      exact ⟨fun i j hij => by rw [TrivSqZeroExt.fst_add, map_add, map_add, ha.1 i j hij, hb.1 i j hij, add_zero],
             fun j hj => by rw [TrivSqZeroExt.snd_add, map_add, ha.2 j hj, hb.2 j hj, add_zero]⟩

private lemma inl_X_mem_maxIdeal :
    (TrivSqZeroExt.inl (PowerSeries.X : S2) : R0) ∈ IsLocalRing.maximalIdeal R0 := by
  rw [mem_maxIdeal_R0_iff, mem_maxIdeal_S2_iff]; simp

private lemma inl_CY_mem_maxIdeal :
    (TrivSqZeroExt.inl (PowerSeries.C (PowerSeries.X : QSeries) : S2) : R0) ∈ IsLocalRing.maximalIdeal R0 := by
  rw [mem_maxIdeal_R0_iff, mem_maxIdeal_S2_iff]; simp

private lemma inr_mem_maxIdeal (m : QSeries) :
    (TrivSqZeroExt.inr m : R0) ∈ IsLocalRing.maximalIdeal R0 := by
  rw [mem_maxIdeal_R0_iff, mem_maxIdeal_S2_iff]; simp

private lemma mem_maxIdeal_R0_pow_of_coeffs {n : ℕ} {x : R0}
    (h1 : ∀ i j, i + j < n → (PowerSeries.coeff i x.fst).coeff j = 0)
    (h2 : ∀ j, j + 1 < n → x.snd.coeff j = 0) :
    x ∈ IsLocalRing.maximalIdeal R0 ^ n := by
  have hx_split : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd := by
    apply TrivSqZeroExt.ext <;> simp
  rw [hx_split]
  apply Ideal.add_mem
  · -- inl x.fst ∈ m^n
    suffices hs : ∀ (k : ℕ) (s : S2), (∀ i j, i + j < k → (PowerSeries.coeff i s).coeff j = 0) →
        (TrivSqZeroExt.inl s : R0) ∈ IsLocalRing.maximalIdeal R0 ^ k from hs n x.fst h1
    intro k
    induction k with
    | zero => intro s _; simp
    | succ k ih =>
      intro s hs
      have hs0 : ∀ j < k + 1, (PowerSeries.coeff 0 s).coeff j = 0 := fun j hj => hs 0 j (by omega)
      -- Write s = C (coeff 0 s) + X * s'
      obtain ⟨s', hs'⟩ : ∃ s' : S2, s = PowerSeries.C (PowerSeries.coeff 0 s) + PowerSeries.X * s' := by
        refine ⟨PowerSeries.mk (fun i => PowerSeries.coeff (i + 1) s), ?_⟩
        ext i
        cases i with
        | zero => simp
        | succ i => simp [PowerSeries.coeff_succ_X_mul]
      rw [hs', TrivSqZeroExt.inl_add, TrivSqZeroExt.inl_mul]
      apply Ideal.add_mem
      · -- C (coeff 0 s) = (C Y)^k * C q where coeff 0 s = Y^k * q
        have hY : ∃ q : QSeries, PowerSeries.coeff 0 s = (PowerSeries.X : QSeries) ^ (k + 1) * q := by
          refine ⟨PowerSeries.mk (fun j => (PowerSeries.coeff 0 s).coeff (j + (k + 1))), ?_⟩
          ext j
          by_cases hj : j < k + 1
          · rw [hs0 j hj, PowerSeries.coeff_mul]
            symm; apply Finset.sum_eq_zero
            rintro ⟨a, b⟩ hab; simp at hab
            simp only [PowerSeries.coeff_X_pow, if_neg (show a ≠ k + 1 by omega), zero_mul]
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
            rw [add_comm, PowerSeries.coeff_X_pow_mul]; simp
        rcases hY with ⟨q, hq⟩
        rw [hq, map_mul, map_pow, TrivSqZeroExt.inl_mul]
        have hpow : (TrivSqZeroExt.inl ((PowerSeries.C (PowerSeries.X : QSeries) : S2) ^ (k + 1)) : R0) =
            (TrivSqZeroExt.inl (PowerSeries.C (PowerSeries.X : QSeries) : S2) : R0) ^ (k + 1) := by
          change TrivSqZeroExt.inlHom S2 QSeries ((PowerSeries.C (PowerSeries.X : QSeries) : S2) ^ (k + 1)) = _
          rw [map_pow]; rfl
        rw [hpow]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow inl_CY_mem_maxIdeal (k + 1))
      · -- X * s' ∈ m^(k+1) since inl X ∈ m and inl s' ∈ m^k
        rw [pow_succ']
        refine Ideal.mul_mem_mul inl_X_mem_maxIdeal (ih s' fun i j hij => ?_)
        have hcoeff : PowerSeries.coeff i s' = PowerSeries.coeff (i + 1) s := by
          have := congrArg (PowerSeries.coeff (i + 1)) hs'
          simp [PowerSeries.coeff_succ_X_mul] at this
          exact this.symm
        rw [hcoeff]
        exact hs (i + 1) j (by omega)
  · -- inr x.snd ∈ m^n
    cases n with
    | zero => simp
    | succ n =>
      have hY : ∃ q : QSeries, x.snd = (PowerSeries.X : QSeries) ^ n * q := by
        refine ⟨PowerSeries.mk (fun j => x.snd.coeff (j + n)), ?_⟩
        ext j
        by_cases hj : j < n
        · rw [h2 j (by omega), PowerSeries.coeff_mul]
          symm; apply Finset.sum_eq_zero
          rintro ⟨a, b⟩ hab; simp at hab
          simp only [PowerSeries.coeff_X_pow, if_neg (show a ≠ n by omega), zero_mul]
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
          rw [add_comm, PowerSeries.coeff_X_pow_mul]; simp
      rcases hY with ⟨q, hq⟩
      have heq : (TrivSqZeroExt.inr x.snd : R0) =
          (TrivSqZeroExt.inl (PowerSeries.C (PowerSeries.X : QSeries) : S2) : R0) ^ n * TrivSqZeroExt.inr q := by
        have hpow : (TrivSqZeroExt.inl (PowerSeries.C (PowerSeries.X : QSeries) : S2) : R0) ^ n =
            TrivSqZeroExt.inl ((PowerSeries.C (PowerSeries.X : QSeries) : S2) ^ n) := by
          change (TrivSqZeroExt.inlHom S2 QSeries (PowerSeries.C (PowerSeries.X : QSeries) : S2)) ^ n = _
          rw [← map_pow]; rfl
        rw [hpow]
        apply TrivSqZeroExt.ext
        · simp
        · simp only [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, smul_zero, add_zero]
          rw [hq]
          change (PowerSeries.X : QSeries) ^ n * q =
            PowerSeries.constantCoeff ((PowerSeries.C (PowerSeries.X : QSeries) : S2) ^ n) * q
          rw [map_pow, PowerSeries.constantCoeff_C]
      rw [heq, pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow inl_CY_mem_maxIdeal n) (inr_mem_maxIdeal q)

private lemma isAdicComplete_R0 : IsAdicComplete (IsLocalRing.maximalIdeal R0) R0 := by
  refine { toIsHausdorff := ?_, toIsPrecomplete := ?_ }
  · constructor
    intro x hx
    apply TrivSqZeroExt.ext
    · ext i j
      have hmem : x ∈ IsLocalRing.maximalIdeal R0 ^ (i + j + 1) := by
        simpa [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx (i + j + 1)
      exact (mem_maxIdeal_R0_pow_imp hmem).1 i j (by omega)
    · ext j
      have hmem : x ∈ IsLocalRing.maximalIdeal R0 ^ (j + 2) := by
        simpa [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx (j + 2)
      exact (mem_maxIdeal_R0_pow_imp hmem).2 j (by omega)
  · constructor
    intro f hf
    let Ls : S2 := PowerSeries.mk fun i =>
      PowerSeries.mk fun j => (PowerSeries.coeff i (f (i + j + 1)).fst).coeff j
    let Lm : QSeries := PowerSeries.mk fun j => (f (j + 2)).snd.coeff j
    refine ⟨TrivSqZeroExt.inl Ls + TrivSqZeroExt.inr Lm, fun n => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    apply mem_maxIdeal_R0_pow_of_coeffs
    · intro i j hij
      have hdiff : f n - f (i + j + 1) ∈ IsLocalRing.maximalIdeal R0 ^ (i + j + 1) := by
        have := hf (show i + j + 1 ≤ n by omega)
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
        simpa using Submodule.neg_mem _ this
      have h0 := (mem_maxIdeal_R0_pow_imp hdiff).1 i j (by omega)
      simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, map_sub, sub_eq_zero] at h0 ⊢
      simpa [Ls] using h0
    · intro j hj
      have hdiff : f n - f (j + 2) ∈ IsLocalRing.maximalIdeal R0 ^ (j + 2) := by
        have := hf (show j + 2 ≤ n by omega)
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
        simpa using Submodule.neg_mem _ this
      have h0 := (mem_maxIdeal_R0_pow_imp hdiff).2 j (by omega)
      simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, map_sub, sub_eq_zero] at h0 ⊢
      simpa [Lm] using h0

private noncomputable def A0 : Matrix (Fin 1) (Fin 1) R0 :=
  fun _ _ => TrivSqZeroExt.inl (PowerSeries.X : S2)

private lemma minors_A0_eq :
    minors 1 A0 = Ideal.span {(TrivSqZeroExt.inl (PowerSeries.X : S2) : R0)} := by
  unfold minors
  congr 1
  ext d
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, rfl⟩
    simp [A0]
  · rintro rfl
    exact ⟨Function.Embedding.refl _, Function.Embedding.refl _, by simp [A0]⟩

private lemma height_minors_A0 : (minors 1 A0).height = 1 := by
  rw [minors_A0_eq]
  let P : Ideal R0 := Ideal.span {(TrivSqZeroExt.inl (PowerSeries.X : S2) : R0)}
  change P.height = 1
  -- Show P is prime via the quotient R0 →+* QSeries sending ⟨s, m⟩ ↦ constantCoeff s
  let π : R0 →+* QSeries := (PowerSeries.constantCoeff (R := QSeries)).comp (TrivSqZeroExt.fstHom S2 S2 QSeries)
  have hker : RingHom.ker π = Ideal.span {(TrivSqZeroExt.inl (PowerSeries.X : S2) : R0)} ⊔
      RingHom.ker (TrivSqZeroExt.fstHom S2 S2 QSeries) := by
    ext x
    simp only [RingHom.mem_ker, π, RingHom.coe_comp, Function.comp_apply, TrivSqZeroExt.fstHom_apply]
    constructor
    · intro hx
      obtain ⟨s', hs'⟩ : ∃ s' : S2, x.fst = PowerSeries.X * s' := by
        refine ⟨PowerSeries.mk (fun i => PowerSeries.coeff (i + 1) x.fst), ?_⟩
        apply PowerSeries.ext; intro i
        cases i with
        | zero => simpa using hx
        | succ i => simp [PowerSeries.coeff_succ_X_mul]
      have hx_eq : x = TrivSqZeroExt.inl (PowerSeries.X : S2) * TrivSqZeroExt.inl s' + TrivSqZeroExt.inr x.snd := by
        apply TrivSqZeroExt.ext
        · simp [hs']
        · simp
      rw [hx_eq]
      exact Submodule.add_mem_sup
        (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
        (by simp [RingHom.mem_ker])
    · intro hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      rw [map_add, map_add]
      rw [RingHom.mem_ker] at hb
      rw [show (TrivSqZeroExt.fstHom S2 S2 QSeries : R0 →+* S2) b = 0 from hb, map_zero, add_zero]
      rw [Ideal.mem_span_singleton] at ha
      rcases ha with ⟨c, rfl⟩
      simp
  -- Every prime ideal Q of R0 contains ker(fstHom) since every element of ker(fstHom) has square 0
  have hnil : ∀ Q : Ideal R0, Q.IsPrime → RingHom.ker (TrivSqZeroExt.fstHom S2 S2 QSeries) ≤ Q := by
    intro Q hQ x hx
    have hx2 : x ^ 2 = 0 := by
      rw [sq]
      apply TrivSqZeroExt.ext
      · change x.fst * x.fst = 0; rw [show x.fst = 0 from hx, mul_zero]
      · change x.fst • x.snd + MulOpposite.op x.fst • x.snd = 0
        rw [show x.fst = 0 from hx, zero_smul, op_smul_eq_smul, zero_smul, add_zero]
    exact hQ.mem_of_pow_mem 2 (by rw [hx2]; exact Q.zero_mem)
  -- Prime ideal P1 = ker π contains P
  have hP1_prime : (RingHom.ker π).IsPrime := RingHom.ker_isPrime π
  have hP_le_P1 : P ≤ RingHom.ker π := by
    rw [hker]; exact le_sup_left
  -- Prime ideal P0 = ker(fstHom) is strictly contained in P1
  have hP0_prime : (RingHom.ker (TrivSqZeroExt.fstHom S2 S2 QSeries)).IsPrime :=
    RingHom.ker_isPrime (TrivSqZeroExt.fstHom S2 S2 QSeries)
  have hP0_lt_P1 : RingHom.ker (TrivSqZeroExt.fstHom S2 S2 QSeries) < RingHom.ker π := by
    refine lt_of_le_of_ne (by rw [hker]; exact le_sup_right) ?_
    intro heq
    have hmem : (TrivSqZeroExt.inl (PowerSeries.X : S2) : R0) ∈ RingHom.ker π := hP_le_P1 (Ideal.subset_span rfl)
    rw [← heq] at hmem
    have hX0 : (PowerSeries.X : S2) = 0 := hmem
    exact PowerSeries.X_ne_zero hX0
  -- P1 is minimal over P (in fact, any prime Q ≥ P contains P1 = P ⊔ ker(fstHom))
  have hP1_min : ∀ Q : Ideal R0, Q.IsPrime → P ≤ Q → RingHom.ker π ≤ Q := by
    intro Q hQ hPQ
    rw [hker]
    exact sup_le hPQ (hnil Q hQ)
  -- R0 is Noetherian? Even simpler: P1.primeHeight = 1 directly!
  -- Any prime Q < P1 must equal P0 = ker(fstHom), wait: in S2 = QSeries[[X]], (X) has height 1!
  -- Use Krull's principal ideal theorem on S2 (which is Noetherian) via PrimeSpectrum!
  haveI : IsNoetherianRing QSeries := inferInstance
  haveI : IsNoetherianRing S2 := inferInstance
  have hP1_height_le : Order.height (⟨RingHom.ker π, hP1_prime⟩ : PrimeSpectrum R0) ≤ 1 := by
    have hX_prime : (Ideal.span {(PowerSeries.X : S2)}).IsPrime := by
      have hkerX : RingHom.ker (PowerSeries.constantCoeff (R := QSeries)) = Ideal.span {(PowerSeries.X : S2)} := by
        ext s
        simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
        constructor
        · intro hs
          refine ⟨PowerSeries.mk (fun i => PowerSeries.coeff (i + 1) s), ?_⟩
          apply PowerSeries.ext; intro i
          cases i with
          | zero => simpa using hs
          | succ i => simp [PowerSeries.coeff_succ_X_mul]
        · rintro ⟨q, rfl⟩; simp
      rw [← hkerX]
      exact RingHom.ker_isPrime _
    have hX_ht : Order.height (⟨Ideal.span {(PowerSeries.X : S2)}, hX_prime⟩ : PrimeSpectrum S2) ≤ 1 := by
      have h1 : (Ideal.span {(PowerSeries.X : S2)}).height ≤ (Ideal.span {(PowerSeries.X : S2)}).spanRank.toENat :=
        Ideal.height_le_spanRank_toENat _ hX_prime.ne_top
      have h2 : (Ideal.span {(PowerSeries.X : S2)}).spanRank ≤ 1 := by
        simpa using Submodule.spanRank_span_le_card ({(PowerSeries.X : S2)} : Set S2)
      have h2' : (Ideal.span {(PowerSeries.X : S2)}).spanRank.toENat ≤ 1 := by
        simpa using OrderHomClass.mono Cardinal.toENat h2
      have h3 : (Ideal.span {(PowerSeries.X : S2)}).height ≤ 1 := le_trans h1 h2'
      have hminX : (Ideal.span {(PowerSeries.X : S2)}).IsMinimalPrime (Ideal.span {(PowerSeries.X : S2)}) :=
        ⟨⟨hX_prime, le_rfl⟩, fun _ ⟨_, hle⟩ _ => hle⟩
      have hle_ht : Order.height (⟨Ideal.span {(PowerSeries.X : S2)}, hX_prime⟩ : PrimeSpectrum S2) ≤
          (Ideal.span {(PowerSeries.X : S2)}).height := by
        rw [Ideal.height]
        refine le_iInf₂ fun J hJ => ?_
        have hJeq : J = Ideal.span {(PowerSeries.X : S2)} := le_antisymm (hJ.2 ⟨hX_prime, le_rfl⟩ hJ.1.2) hJ.1.2
        subst hJeq
        exact le_rfl
      exact le_trans hle_ht h3
    let inlH : S2 →+* R0 := TrivSqZeroExt.inlHom S2 QSeries
    have hstrict : ∀ Q₁ Q₂ : Ideal R0, Q₁.IsPrime → Q₂.IsPrime → Q₁ < Q₂ →
        Ideal.comap inlH Q₁ < Ideal.comap inlH Q₂ := by
      intro Q₁ Q₂ hQ₁ hQ₂ hlt
      refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) ?_
      intro heq
      apply hlt.ne
      apply le_antisymm hlt.le
      intro x hx
      have hfst : TrivSqZeroExt.inl x.fst ∈ Q₂ := by
        have hsub : x - TrivSqZeroExt.inr x.snd ∈ Q₂ :=
          Q₂.sub_mem hx (hnil Q₂ hQ₂ (by simp [RingHom.mem_ker]))
        have heqx : x - TrivSqZeroExt.inr x.snd = TrivSqZeroExt.inl x.fst := by
          apply TrivSqZeroExt.ext <;> simp
        rwa [heqx] at hsub
      have hfst1 : TrivSqZeroExt.inl x.fst ∈ Q₁ := by
        have : x.fst ∈ Ideal.comap inlH Q₂ := hfst
        rw [← heq] at this
        exact this
      have heqx : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd := by
        apply TrivSqZeroExt.ext <;> simp
      rw [heqx]
      exact Q₁.add_mem hfst1 (hnil Q₁ hQ₁ (by simp [RingHom.mem_ker]))
    have hcomap_P1 : Ideal.comap inlH (RingHom.ker π) = Ideal.span {(PowerSeries.X : S2)} := by
      ext s
      simp only [Ideal.mem_comap, RingHom.mem_ker, π, RingHom.coe_comp, Function.comp_apply,
        inlH, TrivSqZeroExt.inlHom_apply, Ideal.mem_span_singleton]
      constructor
      · intro hs
        refine ⟨PowerSeries.mk (fun i => PowerSeries.coeff (i + 1) s), ?_⟩
        apply PowerSeries.ext; intro i
        cases i with
        | zero => simpa using hs
        | succ i => simp [PowerSeries.coeff_succ_X_mul]
      · rintro ⟨q, rfl⟩; simp
    rw [Order.height]
    refine iSup_le fun s => iSup_le fun hs => ?_
    let s' : LTSeries (PrimeSpectrum S2) :=
      { length := s.length
        toFun := fun i => ⟨Ideal.comap inlH (s i).asIdeal, Ideal.comap_isPrime inlH (s i).asIdeal⟩
        step := fun i => hstrict _ _ (s i.castSucc).isPrime (s i.succ).isPrime (s.step i) }
    have hs' : s'.last ≤ ⟨Ideal.span {(PowerSeries.X : S2)}, hX_prime⟩ := by
      change Ideal.comap inlH s.last.asIdeal ≤ Ideal.span {(PowerSeries.X : S2)}
      rw [← hcomap_P1]
      exact Ideal.comap_mono hs
    calc (s.length : ℕ∞) = (s'.length : ℕ∞) := rfl
      _ ≤ Order.height (⟨Ideal.span {(PowerSeries.X : S2)}, hX_prime⟩ : PrimeSpectrum S2) := by
        rw [Order.height]
        exact le_iSup₂_of_le s' hs' le_rfl
      _ ≤ 1 := hX_ht
  have hP1_height_ge : 1 ≤ Order.height (⟨RingHom.ker π, hP1_prime⟩ : PrimeSpectrum R0) := by
    let p0 : PrimeSpectrum R0 := ⟨RingHom.ker (TrivSqZeroExt.fstHom S2 S2 QSeries), hP0_prime⟩
    let p1 : PrimeSpectrum R0 := ⟨RingHom.ker π, hP1_prime⟩
    let s0 : LTSeries (PrimeSpectrum R0) :=
      { length := 1
        toFun := ![p0, p1]
        step := fun i => by fin_cases i; exact hP0_lt_P1 }
    rw [Order.height]
    exact le_iSup₂_of_le s0 le_rfl (by simp [s0])
  have hP1_height : Order.height (⟨RingHom.ker π, hP1_prime⟩ : PrimeSpectrum R0) = 1 :=
    le_antisymm hP1_height_le hP1_height_ge
  have hP_min_eq : P.minimalPrimes = {RingHom.ker π} := by
    ext Q
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hQ
      exact le_antisymm (hQ.2 ⟨hP1_prime, hP_le_P1⟩ (hP1_min Q hQ.1.1 hQ.1.2)) (hP1_min Q hQ.1.1 hQ.1.2)
    · rintro rfl
      exact ⟨⟨hP1_prime, hP_le_P1⟩, fun Q ⟨hQ, hPQ⟩ _ => hP1_min Q hQ hPQ⟩
  have hP_height : P.height = Order.height (⟨RingHom.ker π, hP1_prime⟩ : PrimeSpectrum R0) := by
    simp only [Ideal.height, hP_min_eq, Set.mem_singleton_iff, iInf_iInf_eq_left]
    rfl
  rw [hP_height, hP1_height]

private lemma lid_rTensor_mulLeft {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (r : A) (z : A ⊗[A] M) :
    TensorProduct.lid A M (LinearMap.rTensor M (LinearMap.mulLeft A r) z) =
      r • TensorProduct.lid A M z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_smul]
  | add x y hx hy => simp [hx, hy]

private lemma ker_mulLeft_eq_range_of_flat {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Module.Flat A M] (r : A) (hexact : Function.Exact (LinearMap.mulLeft A r) (LinearMap.mulLeft A r))
    (w : M) (hrw : r • w = 0) : ∃ m : M, r • m = w := by
  have hmem_ker : (1 : A) ⊗ₜ[A] w ∈ LinearMap.ker (LinearMap.rTensor M (LinearMap.mulLeft A r)) := by
    rw [LinearMap.mem_ker, LinearMap.rTensor_tmul]
    change (r * 1) ⊗ₜ[A] w = 0
    rw [← smul_eq_mul, TensorProduct.smul_tmul, hrw, TensorProduct.tmul_zero]
  have hexactM := Module.Flat.rTensor_exact M hexact
  obtain ⟨t, ht⟩ := (hexactM _).mp hmem_ker
  refine ⟨TensorProduct.lid A M t, ?_⟩
  have hlid := congrArg (TensorProduct.lid A M) ht
  simp only [TensorProduct.lid_tmul, one_smul] at hlid
  rwa [lid_rTensor_mulLeft] at hlid

private lemma not_flat_for_N (N : ℕ) :
    ¬ flatDeformation (K := ℚ) 1 A0 (fun _ _ => TrivSqZeroExt.inl (PowerSeries.C ((PowerSeries.X : QSeries) ^ N))) := by
  intro hflat
  set B : Matrix (Fin 1) (Fin 1) R0 := fun _ _ => TrivSqZeroExt.inl (PowerSeries.C ((PowerSeries.X : QSeries) ^ N))
  set J : Ideal (DualNumber R0) := minors 1 (deformation A0 B)
  letI instAlg : Algebra (DualNumber ℚ) (DualNumber R0 ⧸ J) :=
    ((Ideal.Quotient.mk J).comp (dualBase ℚ R0)).toAlgebra
  let gen : DualNumber R0 :=
    TrivSqZeroExt.inl (TrivSqZeroExt.inl (PowerSeries.X : S2)) +
      TrivSqZeroExt.inr (TrivSqZeroExt.inl (PowerSeries.C ((PowerSeries.X : QSeries) ^ N)))
  have hJ : J = Ideal.span {gen} := by
    unfold J minors
    congr 1
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, j, rfl⟩
      apply TrivSqZeroExt.ext <;> simp [deformation, A0, B, gen]
    · rintro rfl
      refine ⟨Function.Embedding.refl _, Function.Embedding.refl _, ?_⟩
      apply TrivSqZeroExt.ext <;> simp [deformation, A0, B, gen]
  -- Let ε = DualNumber.eps in DualNumber ℚ
  let ε : DualNumber ℚ := DualNumber.eps
  let mulEps : DualNumber ℚ →ₗ[DualNumber ℚ] DualNumber ℚ := LinearMap.mulLeft (DualNumber ℚ) ε
  have hexact : Function.Exact mulEps mulEps := by
    intro x
    change mulEps x = 0 ↔ x ∈ Set.range mulEps
    constructor
    · intro hx
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
      apply TrivSqZeroExt.ext
      · change (0 : ℚ) * x.snd = x.fst
        have h1 := congrArg TrivSqZeroExt.snd hx
        change (0 : ℚ) * x.snd + (1 : ℚ) * x.fst = 0 at h1
        simpa using h1.symm
      · change (0 : ℚ) * 0 + (1 : ℚ) * x.snd = x.snd; simp
    · rintro ⟨y, rfl⟩
      apply TrivSqZeroExt.ext
      · change (0 : ℚ) * (0 * y.fst) = 0; simp
      · change (0 : ℚ) * (0 * y.snd + 1 * y.fst) + 1 * (0 * y.fst) = 0; simp
  -- The element w = mk ⟨⟨0, T^N⟩, 0⟩ ∈ Q satisfies ε • w = 0
  let w0 : DualNumber R0 := TrivSqZeroExt.inl (TrivSqZeroExt.inr ((PowerSeries.X : QSeries) ^ N))
  let w : DualNumber R0 ⧸ J := Ideal.Quotient.mk J w0
  have hε_base : dualBase ℚ R0 ε = TrivSqZeroExt.inr 1 := by
    apply TrivSqZeroExt.ext
    · change algebraMap ℚ R0 0 = 0; simp
    · change algebraMap ℚ R0 1 = 1; simp
  have hεw : ε • w = 0 := by
    change Ideal.Quotient.mk J (dualBase ℚ R0 ε * w0) = 0
    rw [hε_base, Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_span_singleton]
    refine ⟨TrivSqZeroExt.inl (TrivSqZeroExt.inr 1), ?_⟩
    apply TrivSqZeroExt.ext
    · apply TrivSqZeroExt.ext
      · simp [w0, gen]
      · simp only [w0, gen, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
          TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, add_zero, smul_zero, zero_smul, zero_mul]
        change 0 = PowerSeries.constantCoeff (PowerSeries.X : S2) * 1
        simp
    · apply TrivSqZeroExt.ext
      · simp [w0, gen]
      · simp only [w0, gen, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
          TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, zero_add, add_zero, smul_zero, zero_smul,
          op_smul_eq_smul, smul_eq_mul, mul_one]
        change (PowerSeries.X : QSeries) ^ N =
          PowerSeries.constantCoeff (PowerSeries.C ((PowerSeries.X : QSeries) ^ N) : S2) * 1
        simp
  obtain ⟨m, hm⟩ := @ker_mulLeft_eq_range_of_flat (DualNumber ℚ) (DualNumber R0 ⧸ J) _ _ instAlg.toModule hflat ε hexact w hεw
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective m
  rw [← hu] at hm
  have hdiff : w0 - dualBase ℚ R0 ε * u ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    exact sub_eq_zero.mpr hm.symm
  rw [hJ, Ideal.mem_span_singleton] at hdiff
  rcases hdiff with ⟨v, hv⟩
  have hfst := congrArg (fun z : DualNumber R0 => z.fst.snd) hv
  rw [hε_base] at hfst
  simp only [w0, gen, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub,
    TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
    TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, add_zero, zero_smul, smul_zero, sub_zero] at hfst
  have hX0 : (PowerSeries.X : S2) • v.fst.snd = 0 := by
    change PowerSeries.constantCoeff (PowerSeries.X : S2) * v.fst.snd = 0
    simp
  rw [hX0] at hfst
  exact pow_ne_zero N PowerSeries.X_ne_zero hfst

end OMA_mo_111729

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_111729.main) := by
  intro h
  have : IsLocalRing OMA_mo_111729.R0 := OMA_mo_111729.isLocalRing_R0
  have : IsAdicComplete (IsLocalRing.maximalIdeal OMA_mo_111729.R0) OMA_mo_111729.R0 :=
    OMA_mo_111729.isAdicComplete_R0
  obtain ⟨N, hN⟩ := h ℚ OMA_mo_111729.R0 1 1 1 (by decide) (by decide) (by decide)
    OMA_mo_111729.A0 (by simpa using OMA_mo_111729.height_minors_A0)
  have hB : ∀ i j : Fin 1,
      (TrivSqZeroExt.inl (PowerSeries.C ((PowerSeries.X : OMA_mo_111729.QSeries) ^ N)) : OMA_mo_111729.R0) ∈
        IsLocalRing.maximalIdeal OMA_mo_111729.R0 ^ N := by
    intro _ _
    rw [map_pow]
    change TrivSqZeroExt.inlHom OMA_mo_111729.S2 OMA_mo_111729.QSeries
      ((PowerSeries.C (PowerSeries.X : OMA_mo_111729.QSeries) : OMA_mo_111729.S2) ^ N) ∈ _
    rw [map_pow]
    exact Ideal.pow_mem_pow OMA_mo_111729.inl_CY_mem_maxIdeal N
  exact OMA_mo_111729.not_flat_for_N N (hN _ hB)
