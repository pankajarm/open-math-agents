import OMAStatements.S_mo_418405
import Mathlib

namespace OMA.W294

open OMA.S_mo_418405

theorem cellCoeff {K : Type*} [Field K] [CharZero K] (w a b : K) (k : ℕ) :
    PowerSeries.coeff k (cell w a b) =
      ∑ h : Fin (k+1), cellWeight w k h * (a ^ (h:ℕ) * b ^ (k - h)) := by
  simp only [cell, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul,
    mul_one]
  rw [neg_pow, add_pow,
    Fin.sum_univ_eq_sum_range (fun h => cellWeight w k h * (a ^ h * b ^ (k - h))) (k+1)]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  unfold cellWeight
  ring

theorem expand {K : Type*} [Field K] [CharZero K] {m n : ℕ} (d : ℕ) (w : K)
    (x : Fin m → K) (y : Fin n → K) :
    productCoeff d w x y = ∑ a : Atom m n d,
      weight w a * ((∏ i, x i ^ rowDegree a i) * ∏ j, y j ^ colDegree a j) := by
  unfold productCoeff
  rw [PowerSeries.coeff_prod]
  simp only [cellCoeff]
  simp only [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [Fintype.sum_sigma]
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun H _ => ?_))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have e1 : (∏ c : Grid m n, x c.1 ^ (H c : ℕ)) = ∏ i, x i ^ (∑ j, (H (i, j) : ℕ)) := by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl (fun i _ => by dsimp only; exact Finset.prod_pow_eq_pow_sum _ _ _)
  have e2 : (∏ c : Grid m n, y c.2 ^ ((k.1 c : ℕ) - (H c : ℕ))) =
      ∏ j, y j ^ (∑ i, (k.1 (i, j) - (H (i, j) : ℕ))) := by
    rw [Fintype.prod_prod_type_right]
    exact Finset.prod_congr rfl (fun j _ => by dsimp only; exact Finset.prod_pow_eq_pow_sum _ _ _)
  rw [e1, e2]
  rfl

theorem antisym {K : Type*} [Field K] {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → K)
    (e : ι → Fin n → ℕ) (f : (Fin n → K) → K)
    (hf : ∀ x, f x = ∑ a ∈ s, c a * ∏ i, x i ^ e a i)
    (hsym : ∀ (x : Fin n → K) (σ : Equiv.Perm (Fin n)), f (x ∘ σ) = f x) (x : Fin n → K) :
    alternant x stair * f x = ∑ a ∈ s, c a * alternant x (shifted (e a)) := by
  unfold alternant
  simp only [Matrix.det_apply', Matrix.of_apply]
  rw [Finset.sum_mul]
  calc ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : K) * (∏ i, x (σ i) ^ stair i) * f x
      = ∑ σ : Equiv.Perm (Fin n), ∑ a ∈ s,
          c a * (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, x (σ i) ^ shifted (e a) i) := by
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [← hsym x σ, hf, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        simp only [Function.comp, shifted, stair, pow_add, Finset.prod_mul_distrib]
        ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]

theorem alt_sort {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) :
    alternant x e = sortSign e * alternant x (sorted e) := by
  unfold alternant sorted sortSign sgn
  have h : (Matrix.of fun i j => x i ^ (e ∘ Tuple.sort e) j) =
      (Matrix.of fun i j => x i ^ e j).submatrix id (Tuple.sort e) := by
    ext i j; rfl
  rw [h, Matrix.det_permute', Equiv.Perm.sign_symm, ← mul_assoc]
  have h2 : ((Equiv.Perm.sign (Tuple.sort e) : ℤ) : K) * ((Equiv.Perm.sign (Tuple.sort e) : ℤ) : K)
      = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  rw [h2, one_mul]

theorem alt_zero {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ)
    (he : ¬ Function.Injective e) : alternant x e = 0 := by
  unfold Function.Injective at he
  push Not at he
  obtain ⟨i, j, hij, hne⟩ := he
  unfold alternant
  exact Matrix.det_zero_of_column_eq hne (fun k => by simp [hij])

theorem symx {K : Type*} [Field K] [CharZero K] {m n : ℕ} (d : ℕ) (w : K)
    (x : Fin m → K) (y : Fin n → K) (σ : Equiv.Perm (Fin m)) :
    productCoeff d w (x ∘ σ) y = productCoeff d w x y := by
  unfold productCoeff
  congr 1
  exact Fintype.prod_equiv (Equiv.prodCongr σ (Equiv.refl _)) _ _ (fun c => rfl)

theorem symy {K : Type*} [Field K] [CharZero K] {m n : ℕ} (d : ℕ) (w : K)
    (x : Fin m → K) (y : Fin n → K) (σ : Equiv.Perm (Fin n)) :
    productCoeff d w x (y ∘ σ) = productCoeff d w x y := by
  unfold productCoeff
  congr 1
  exact Fintype.prod_equiv (Equiv.prodCongr (Equiv.refl _) σ) _ _ (fun c => rfl)

theorem vander_ne {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) (hx : Function.Injective x) :
    alternant x stair ≠ 0 := by
  have h : alternant x stair = (Matrix.vandermonde x).det := rfl
  rw [h]
  intro h0
  rw [Matrix.det_vandermonde_eq_zero_iff] at h0
  obtain ⟨i, j, hij, hne⟩ := h0
  exact hne (hx hij)

theorem map_weight {m n d : ℕ} {F : Type*} [Field F] [CharZero F] [Algebra ℂ F] (w : ℂ)
    (a : Atom m n d) : algebraMap ℂ F (weight w a) = weight (algebraMap ℂ F w) a := by
  unfold weight cellWeight
  rw [map_prod]
  refine Finset.prod_congr rfl (fun c _ => ?_)
  rw [map_mul, map_mul, map_pow, map_neg, map_one, Ring.map_choose, map_neg, map_natCast]

theorem map_sortSign {n : ℕ} {F : Type*} [Field F] [Algebra ℂ F] (e : Fin n → ℕ) :
    algebraMap ℂ F (sortSign e) = sortSign e := by
  unfold sortSign sgn
  exact map_intCast _ _

theorem strictMono_sorted {n : ℕ} (e : Fin n → ℕ) (he : Function.Injective e) :
    StrictMono (sorted e) := by
  unfold sorted
  exact (Tuple.monotone_sort e).strictMono_of_injective (he.comp (Tuple.sort e).injective)

end OMA.W294

open OMA.S_mo_418405 in
theorem OMA.solution : type_of% @OMA.S_mo_418405.main := by
  intro m n d w
  classical
  constructor
  · intro l hl
    unfold labels at hl
    rw [Finset.mem_image] at hl
    obtain ⟨a, ha, rfl⟩ := hl
    unfold terms at ha
    rw [Finset.mem_filter] at ha
    exact ⟨OMA.W294.strictMono_sorted _ ha.2.1, OMA.W294.strictMono_sorted _ ha.2.2⟩
  · set F := CoordinateField m n
    set φ := algebraMap ℂ F
    set X := xvar m n
    set Y := yvar m n
    set w' := φ w
    have hinj : Function.Injective (fun i : Fin m ⊕ Fin n => (variableAt i : F)) := by
      intro i j hij
      have h1 := IsFractionRing.injective (CoordinateRing m n) (CoordinateField m n) hij
      exact MvPolynomial.X_injective h1
    have hX : Function.Injective X := fun i j h => Sum.inl_injective (hinj h)
    have hY : Function.Injective Y := fun i j h => Sum.inr_injective (hinj h)
    have hAx := OMA.W294.vander_ne X hX
    have hAy := OMA.W294.vander_ne Y hY
    have step2 : ∀ y : Fin n → F, alternant X stair * productCoeff d w' X y =
        ∑ a : Atom m n d, (weight w' a * ∏ j, y j ^ colDegree a j) *
          alternant X (shifted (rowDegree a)) := by
      intro y
      refine OMA.W294.antisym Finset.univ _ (fun a => rowDegree a)
        (fun x => productCoeff d w' x y) ?_ (fun x σ => OMA.W294.symx d w' x y σ) X
      intro x
      rw [OMA.W294.expand]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      ring
    have step3 : alternant Y stair * (alternant X stair * productCoeff d w' X Y) =
        ∑ a : Atom m n d, (weight w' a * alternant X (shifted (rowDegree a))) *
          alternant Y (shifted (colDegree a)) := by
      refine OMA.W294.antisym Finset.univ _ (fun a => colDegree a)
        (fun y => alternant X stair * productCoeff d w' X y) ?_ ?_ Y
      · intro y
        rw [step2]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        ring
      · intro y σ
        simp only [OMA.W294.symy]
    have step4 : (∑ a : Atom m n d, (weight w' a * alternant X (shifted (rowDegree a))) *
          alternant Y (shifted (colDegree a))) =
        ∑ l ∈ labels m n d, φ (schurCoeff d w l) * alternant X l.1 * alternant Y l.2 := by
      have hsub : (∑ a : Atom m n d, (weight w' a * alternant X (shifted (rowDegree a))) *
          alternant Y (shifted (colDegree a))) =
          ∑ a ∈ terms m n d, (weight w' a * alternant X (shifted (rowDegree a))) *
          alternant Y (shifted (colDegree a)) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro a _ ha
        unfold terms at ha
        rw [Finset.mem_filter] at ha
        simp only [Finset.mem_univ, true_and] at ha
        unfold regular at ha
        rw [not_and_or] at ha
        rcases ha with h | h
        · rw [OMA.W294.alt_zero X _ h]; ring
        · rw [OMA.W294.alt_zero Y _ h]; ring
      rw [hsub]
      have hlab : ∀ a ∈ terms m n d, (weight w' a * alternant X (shifted (rowDegree a))) *
          alternant Y (shifted (colDegree a)) =
          φ (signedWeight w a) * alternant X (label a).1 * alternant Y (label a).2 := by
        intro a _
        rw [OMA.W294.alt_sort X, OMA.W294.alt_sort Y]
        unfold signedWeight label
        rw [map_mul, map_mul, OMA.W294.map_weight, OMA.W294.map_sortSign,
          OMA.W294.map_sortSign]
        ring
      rw [Finset.sum_congr rfl hlab]
      rw [← Finset.sum_fiberwise_of_maps_to (s := terms m n d) (t := labels m n d) (g := label)
        (fun a ha => Finset.mem_image_of_mem _ ha)]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      unfold schurCoeff
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      rw [Finset.mem_filter] at ha
      rw [ha.2]
    rw [step4] at step3
    have key : productCoeff d w' X Y =
        (∑ l ∈ labels m n d, φ (schurCoeff d w l) * alternant X l.1 * alternant Y l.2) /
          (alternant X stair * alternant Y stair) := by
      rw [← step3, eq_div_iff (mul_ne_zero hAx hAy)]
      ring
    rw [key, Finset.sum_div]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    unfold schur
    field_simp
