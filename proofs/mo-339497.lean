import OMAStatements.S_mo_339497
import Mathlib
-- Credit: @pankajarm

open MeasureTheory
open scoped Matrix.Norms.Elementwise Kronecker

namespace OMA.X174w6C

open OMA.S_mo_339497

section Alg

variable {G : Type*} [Group G] {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  [DecidableEq J]

theorem orbit_orbit (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ) (g h : G)
    (X : Matrix I J ℂ) : orbit P Q h (orbit P Q g X) = orbit P Q (h * g) X := by
  simp only [orbit, map_mul, mul_inv_rev, Matrix.mul_assoc]

theorem orbit_one (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ) (X : Matrix I J ℂ) :
    orbit P Q 1 X = X := by
  simp [orbit]

theorem finiteTests (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ) : FiniteTests P Q := by
  set S : Set (Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ) :=
    Set.range (fun g => orbitLinear P Q g - LinearMap.id) with hS
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℂ S
  have hfin : b.Finite := LinearIndependent.setFinite hli
  refine ⟨hfin.toFinset, by simpa using hbS, ?_⟩
  have memspan : ∀ g, orbitLinear P Q g - LinearMap.id ∈ Submodule.span ℂ (hfin.toFinset :
      Set (Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ)) := by
    intro g
    rw [Set.Finite.coe_toFinset, hspan]
    exact Submodule.subset_span ⟨g, rfl⟩
  -- submodule of operators killing Y
  let p1 (Y : Matrix I J ℂ) : Submodule ℂ (Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ) :=
    { carrier := {D | D Y = 0}
      add_mem' := by intro a b ha hb; simp_all
      zero_mem' := by simp
      smul_mem' := by intro c a ha; simp_all }
  let p2 (L : Matrix I J ℂ →ₗ[ℂ] ℂ) : Submodule ℂ (Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ) :=
    { carrier := {D | ∀ Z, L (D Z) = 0}
      add_mem' := by intro a b ha hb Z; simp_all
      zero_mem' := by simp
      smul_mem' := by intro c a ha Z; simp_all }
  have ext1 : ∀ Y, (∀ D ∈ hfin.toFinset, D Y = 0) → ∀ g, orbit P Q g Y = Y := by
    intro Y hY g
    have hle : Submodule.span ℂ (hfin.toFinset : Set _) ≤ p1 Y := by
      rw [Submodule.span_le]; intro D hD; exact hY D hD
    have := hle (memspan g)
    have h3 : (orbitLinear P Q g - LinearMap.id : Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ) Y = 0 := this
    rw [LinearMap.sub_apply, sub_eq_zero] at h3
    exact h3
  have ext2 : ∀ L : Matrix I J ℂ →ₗ[ℂ] ℂ, (∀ D ∈ hfin.toFinset, ∀ Z, L (D Z) = 0) →
      ∀ g Z, L (orbit P Q g Z) = L Z := by
    intro L hL g Z
    have hle : Submodule.span ℂ (hfin.toFinset : Set _) ≤ p2 L := by
      rw [Submodule.span_le]; intro D hD; exact hL D hD
    have := hle (memspan g) Z
    have h3 : L ((orbitLinear P Q g - LinearMap.id : Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ) Z) = 0 :=
      this
    rw [LinearMap.sub_apply, map_sub, sub_eq_zero] at h3
    exact h3
  have back : ∀ D ∈ hfin.toFinset, ∃ g, D = orbitLinear P Q g - LinearMap.id := by
    intro D hD
    have : D ∈ S := hbS (by simpa using hD)
    obtain ⟨g, rfl⟩ := this
    exact ⟨g, rfl⟩
  intro X Y
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun D hD => ?_, fun L hL => h2 L (ext2 L hL)⟩
    obtain ⟨g, rfl⟩ := back D hD
    show orbit P Q g Y - Y = 0
    rw [h1 g, sub_self]
  · rintro ⟨h1, h2⟩
    refine ⟨ext1 Y h1, fun L hL => h2 L ?_⟩
    intro D hD Z
    obtain ⟨g, rfl⟩ := back D hD
    show L (orbit P Q g Z - Z) = 0
    rw [map_sub, hL g Z, sub_self]

end Alg


section Anal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem orbit_cont (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)
    (hP : ∀ i j, Continuous fun g => P g i j) (hQ : ∀ i j, Continuous fun g => Q g i j)
    (X : Matrix I J ℂ) (i : I) (l : J) : Continuous fun g => orbit P Q g X i l := by
  simp only [orbit, Matrix.mul_apply]
  apply continuous_finsetSum; intro b _
  apply Continuous.mul
  · apply continuous_finsetSum; intro a _
    exact (hP i a).mul continuous_const
  · exact (hQ b l).comp continuous_inv

theorem orbit_int (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)
    (hP : ∀ i j, Continuous fun g => P g i j) (hQ : ∀ i j, Continuous fun g => Q g i j)
    (X : Matrix I J ℂ) (i : I) (l : J) : Integrable (fun g => orbit P Q g X i l) μ :=
  (orbit_cont P Q hP hQ X i l).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

noncomputable def avg (μ : Measure G) (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)
    (X : Matrix I J ℂ) : Matrix I J ℂ :=
  Matrix.of fun i l => ∫ g, orbit P Q g X i l ∂μ

theorem lin_dec (L : Matrix I J ℂ →ₗ[ℂ] ℂ) (Z : Matrix I J ℂ) :
    L Z = ∑ a, ∑ b, Z a b * L (Matrix.single a b 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [show Matrix.single a b (Z a b) = Z a b • Matrix.single a b (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

theorem L_avg (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)
    (hP : ∀ i j, Continuous fun g => P g i j) (hQ : ∀ i j, Continuous fun g => Q g i j)
    (L : Matrix I J ℂ →ₗ[ℂ] ℂ) (X : Matrix I J ℂ) :
    L (avg μ P Q X) = ∫ g, L (orbit P Q g X) ∂μ := by
  rw [lin_dec L (avg μ P Q X)]
  simp_rw [lin_dec L (orbit P Q _ X)]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _
    (fun b _ => (orbit_int μ P Q hP hQ X a b).mul_const _))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [integral_finsetSum _ (fun b _ => (orbit_int μ P Q hP hQ X a b).mul_const _)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [integral_mul_const]
  rfl

theorem avg_fixed (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)
    (hP : ∀ i j, Continuous fun g => P g i j) (hQ : ∀ i j, Continuous fun g => Q g i j)
    (X : Matrix I J ℂ) (h : G) : orbit P Q h (avg μ P Q X) = avg μ P Q X := by
  ext i l
  have := L_avg μ P Q hP hQ ((Matrix.entryLinearMap ℂ ℂ i l).comp (orbitLinear P Q h)) X
  simp only [LinearMap.comp_apply, Matrix.entryLinearMap_apply] at this
  change orbit P Q h (avg μ P Q X) i l = _ at this
  rw [this]
  change ∫ g, orbit P Q h (orbit P Q g X) i l ∂μ = _
  simp_rw [orbit_orbit]
  exact integral_mul_left_eq_self (fun g => orbit P Q g X i l) h

theorem avg_L (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)
    (hP : ∀ i j, Continuous fun g => P g i j) (hQ : ∀ i j, Continuous fun g => Q g i j)
    (X : Matrix I J ℂ) (L : Matrix I J ℂ →ₗ[ℂ] ℂ) (hL : ∀ g Z, L (orbit P Q g Z) = L Z) :
    L (avg μ P Q X) = L X := by
  rw [L_avg μ P Q hP hQ, funext (fun g => hL g X)]
  simp

theorem solves_avg (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)
    (hP : ∀ i j, Continuous fun g => P g i j) (hQ : ∀ i j, Continuous fun g => Q g i j)
    (X : Matrix I J ℂ) : Solves P Q X (avg μ P Q X) :=
  ⟨avg_fixed μ P Q hP hQ X, fun L hL => avg_L μ P Q hP hQ X L hL⟩

theorem int_mul_right (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (f : G → ℂ) (h : G) : ∫ g, f (g * h) ∂μ = ∫ g, f g ∂μ := by
  let c : G →* G := (MulAut.conj h⁻¹).toMonoidHom
  have hc : Continuous c := by
    show Continuous fun g => h⁻¹ * g * h⁻¹⁻¹
    fun_prop
  have hsurj : Function.Surjective c := (MulAut.conj h⁻¹).surjective
  have hmp : MeasurePreserving c μ μ := c.measurePreserving hc hsurj rfl
  let e : G ≃ₜ G := (Homeomorph.mulRight h).trans (Homeomorph.mulLeft h⁻¹)
  have hce : (c : G → G) = e := by
    funext g; simp [c, e, mul_assoc]
  have hemb : MeasurableEmbedding c := by rw [hce]; exact e.measurableEmbedding
  calc ∫ g, f (g * h) ∂μ = ∫ g, (fun x => f (h * x)) (c g) ∂μ := by
        congr 1; funext g; simp [c, mul_assoc]
    _ = ∫ x, f (h * x) ∂μ := hmp.integral_comp hemb (fun x => f (h * x))
    _ = ∫ g, f g ∂μ := integral_mul_left_eq_self f h

end Anal

section Anal2

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem solves_unique (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)
    (hP : ∀ i j, Continuous fun g => P g i j) (hQ : ∀ i j, Continuous fun g => Q g i j)
    (X Y : Matrix I J ℂ) (hY : Solves P Q X Y) : Y = avg μ P Q X := by
  ext i l
  let Φ : Matrix I J ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Z => avg μ P Q Z i l
      map_add' := by
        intro Z W
        simp only [avg, Matrix.of_apply]
        rw [← integral_add (orbit_int μ P Q hP hQ Z i l) (orbit_int μ P Q hP hQ W i l)]
        congr 1; funext g
        simp only [orbit, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      map_smul' := by
        intro c Z
        simp only [avg, Matrix.of_apply, RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        congr 1; funext g
        simp only [orbit, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] }
  have hinv : ∀ h Z, Φ (orbit P Q h Z) = Φ Z := by
    intro h Z
    show ∫ g, orbit P Q g (orbit P Q h Z) i l ∂μ = ∫ g, orbit P Q g Z i l ∂μ
    simp_rw [orbit_orbit]
    exact int_mul_right μ (fun g => orbit P Q g Z i l) h
  have h1 := hY.2 Φ hinv
  have h2 : Φ Y = Y i l := by
    show ∫ g, orbit P Q g Y i l ∂μ = Y i l
    simp [hY.1]
  rw [← h2, h1]
  rfl

theorem kernelFormula (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)
    (hP : ∀ i j, Continuous fun g => P g i j) (hQ : ∀ i j, Continuous fun g => Q g i j) :
    KernelFormula μ P Q := by
  refine ⟨finiteTests P Q, fun X => ⟨avg μ P Q X, solves_avg μ P Q hP hQ X,
    fun Y hY => solves_unique μ P Q hP hQ X Y hY⟩, ?_⟩
  intro i j k l Y hY
  rw [solves_unique μ P Q hP hQ _ Y hY]
  simp only [avg, Matrix.of_apply]
  congr 1; funext g
  simp [orbit, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, ite_mul]

end Anal2

section Ans

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem tensor_cont {M : Type*} [Monoid M] (e : G →* M) {I' J' : Type*} [Fintype I'] [Fintype J']
    [DecidableEq I'] [DecidableEq J']
    (R : M →* Matrix I' I' ℂ) (S : M →* Matrix J' J' ℂ)
    (hR : Continuous (R.comp e)) (hS : Continuous (S.comp e)) :
    ∀ x y, Continuous fun g => ((tensor R S).comp e) g x y := by
  rintro ⟨a, b⟩ ⟨c, d⟩
  simp only [MonoidHom.comp_apply, tensor, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.kronecker_apply]
  exact (hR.matrix_elem a c).mul (hS.matrix_elem b d)

theorem answer {M : Type*} [Monoid M] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (e : G →* M) (R : M →* Matrix I I ℂ) (S : M →* Matrix J J ℂ)
    (hR : Continuous (R.comp e)) (hS : Continuous (S.comp e)) : Answer μ e R S := by
  have hP := tensor_cont e R R hR hR
  have hQ := tensor_cont e S S hS hS
  have hT := tensor_cont e R S hR hS
  refine ⟨kernelFormula μ _ _ hP hQ, kernelFormula μ _ _ hT hT, ?_, ?_⟩
  · intro i j k l m n r s Y hY
    have := (kernelFormula μ _ _ hP hQ).2.2 (i, m) (j, n) (k, r) (l, s) Y hY
    rw [← this]
    congr 1; funext g
    simp only [MonoidHom.comp_apply, tensor, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.kronecker_apply]
    ring
  · intro A B Y hY
    rw [solves_unique μ _ _ hT hT _ Y hY]
    let K := R A ⊗ₖ S (A ^ 2)
    let L : Matrix (I × J) (I × J) ℂ →ₗ[ℂ] ℂ :=
      (Matrix.traceLinearMap (I × J) ℂ ℂ).comp (LinearMap.mulLeft ℂ K)
    have := L_avg μ _ _ hT hT L (R B ⊗ₖ S (B ^ 2))
    change Matrix.trace (K * _) = _ at this
    rw [this]
    congr 1; funext g
    change _ = Matrix.trace (K * ((R (e g) ⊗ₖ S (e g)) * (R B ⊗ₖ S (B ^ 2)) *
      (R (e g⁻¹) ⊗ₖ S (e g⁻¹))))
    simp only [K, map_mul]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker]
    simp only [Matrix.mul_assoc]

end Ans

instance bsU (N : ℕ) : BorelSpace (U N) := ⟨rfl⟩

instance cpU (N : ℕ) : CompactSpace (U N) := by
  have hc : IsClosed (unitary (Matrix (Fin N) (Fin N) ℂ) : Set (Matrix (Fin N) (Fin N) ℂ)) :=
    isClosed_unitary
  have hsub : (unitary (Matrix (Fin N) (Fin N) ℂ) : Set (Matrix (Fin N) (Fin N) ℂ)) ⊆
      Metric.closedBall (0 : Matrix (Fin N) (Fin N) ℂ) 1 := by
    intro V hV
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entrywise_sup_norm_bound_of_unitary hV
  have hK : IsCompact (Metric.closedBall (0 : Matrix (Fin N) (Fin N) ℂ) 1) :=
    isCompact_closedBall 0 1
  exact isCompact_iff_compactSpace.mp (hK.of_isClosed_subset hc hsub)

theorem sol : type_of% @OMA.S_mo_339497.main := by
  intro N d e μ _ _
  refine ⟨fun R S hR hS => answer μ (incl N) R S hR hS,
    fun R S hR hS => answer μ _ R S hR hS, fun g => ?_⟩
  simp [incl]
  rfl
end OMA.X174w6C

theorem OMA.solution : type_of% @OMA.S_mo_339497.main := OMA.X174w6C.sol
