import OMAStatements.S_mo_369181

noncomputable section

open Set Filter MeasureTheory OMA.S_mo_369181

namespace MO369181Proof

private abbrev CInf : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

private lemma cinf_ne_zero : CInf ≠ 0 := by
  simp [CInf]

private lemma one_le_cinf : (1 : WithTop ℕ∞) ≤ CInf := by
  have h1 : ((1 : ℕ∞) : WithTop ℕ∞) = (1 : WithTop ℕ∞) := rfl
  rw [CInf, ← h1]
  exact WithTop.coe_le_coe.mpr le_top

private lemma two_le_cinf : (2 : WithTop ℕ∞) ≤ CInf := by
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) = (2 : WithTop ℕ∞) := rfl
  rw [CInf, ← h2]
  exact WithTop.coe_le_coe.mpr le_top

private lemma two_ne_zero : (2 : WithTop ℕ∞) ≠ 0 := by
  norm_cast

private lemma one_ne_zero : (1 : WithTop ℕ∞) ≠ 0 := by
  norm_cast

private lemma one_le_two : (1 : WithTop ℕ∞) ≤ 2 := by
  norm_cast

private lemma one_add_one_eq_two : (1 : WithTop ℕ∞) + 1 = 2 := by
  norm_cast

private lemma one_ne_top : (1 : WithTop ℕ∞) ≠ ⊤ := by
  have h1 : ((1 : ℕ∞) : WithTop ℕ∞) = (1 : WithTop ℕ∞) := rfl
  rw [← h1]
  exact WithTop.coe_ne_top

/-! ### Section 1: Matrix and calculus utilities -/

private lemma isSymm_of_posDef {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : A.IsSymm := by
  ext i j
  simpa [Matrix.transpose_apply] using hA.isHermitian.apply i j

private lemma isUnit_det_of_posDef {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit

private lemma isPseudoMetric_of_isMetric {ι : Type} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → Matrix ι ι ℝ} {U : Set (ι → ℝ)} (hg : IsMetric g U) :
    IsPseudoMetric g U where
  smooth := hg.smooth
  symm x hx := isSymm_of_posDef (hg.posDef x hx)
  nondeg x hx := isUnit_det_of_posDef (hg.posDef x hx)

private lemma matrix_mul_inv_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A.det) (i j : ι) :
    ∑ l, A i l * A⁻¹ l j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv A hA) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

private lemma matrix_inv_mul_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A.det) (i j : ι) :
    ∑ l, A⁻¹ i l * A l j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

private lemma fderiv_apply_eq_sum_pd {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (x v : ι → ℝ) :
    fderiv ℝ f x v = ∑ i, pd i f x * v i := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

private lemma hasDerivAt_comp_pd {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {γ : ℝ → ι → ℝ} {v : ι → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => f (γ s)) (∑ i, pd i f (γ t) * v i) t := by
  have h : HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) v) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hγ
  rwa [fderiv_apply_eq_sum_pd] at h

private lemma continuousOn_pd {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ CInf f U) (i : ι) :
    ContinuousOn (pd i f) U := by
  have h1 : ContinuousOn (fderiv ℝ f) U :=
    hf.continuousOn_fderiv_of_isOpen hU one_le_cinf
  exact h1.clm_apply continuousOn_const

private lemma differentiableAt_of_contDiffOn {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} {p : ι → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ CInf f U) (hp : p ∈ U) :
    DifferentiableAt ℝ f p :=
  (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt cinf_ne_zero

private lemma contDiffOn_deriv_of_c2 {ι : Type} [Fintype ι] [DecidableEq ι]
    {I : Set ℝ} {x : ℝ → ι → ℝ} (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) :
    ContDiffOn ℝ 1 (deriv x) I :=
  hx.deriv_of_isOpen hI (le_of_eq one_add_one_eq_two)

private lemma continuousOn_deriv_of_c2 {ι : Type} [Fintype ι] [DecidableEq ι]
    {I : Set ℝ} {x : ℝ → ι → ℝ} (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) :
    ContinuousOn (deriv x) I :=
  (contDiffOn_deriv_of_c2 hI hx).continuousOn

private lemma continuousOn_deriv2_of_c2 {ι : Type} [Fintype ι] [DecidableEq ι]
    {I : Set ℝ} {x : ℝ → ι → ℝ} (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) :
    ContinuousOn (deriv (deriv x)) I :=
  (contDiffOn_deriv_of_c2 hI hx).continuousOn_deriv_of_isOpen hI le_rfl

private lemma hasDerivAt_of_c2 {ι : Type} [Fintype ι] [DecidableEq ι]
    {I : Set ℝ} {x : ℝ → ι → ℝ} (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt x (deriv x t) t :=
  ((hx.contDiffAt (hI.mem_nhds ht)).differentiableAt two_ne_zero).hasDerivAt

private lemma hasDerivAt_deriv_of_c2 {ι : Type} [Fintype ι] [DecidableEq ι]
    {I : Set ℝ} {x : ℝ → ι → ℝ} (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (deriv x) (deriv (deriv x) t) t :=
  (((contDiffOn_deriv_of_c2 hI hx).contDiffAt (hI.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt

private lemma hasDerivAt_coord_of_c2 {ι : Type} [Fintype ι] [DecidableEq ι]
    {I : Set ℝ} {x : ℝ → ι → ℝ} (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I)
    {t : ℝ} (ht : t ∈ I) (j : ι) :
    HasDerivAt (fun s => x s j) (deriv x t j) t :=
  hasDerivAt_pi.mp (hasDerivAt_of_c2 hI hx ht) j

private lemma hasDerivAt_deriv_coord_of_c2 {ι : Type} [Fintype ι] [DecidableEq ι]
    {I : Set ℝ} {x : ℝ → ι → ℝ} (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I)
    {t : ℝ} (ht : t ∈ I) (j : ι) :
    HasDerivAt (fun s => deriv x s j) (deriv (deriv x) t j) t :=
  hasDerivAt_pi.mp (hasDerivAt_deriv_of_c2 hI hx ht) j

/-! ### Section 2: Covariant Euler-Lagrange vector and geodesic operator -/

/-- Covariant geodesic operator `g_{ij} x''^j + (∂_a g_{ib}) x'^a x'^b - (1/2)(∂_i g_{ab}) x'^a x'^b`. -/
private def covGeod {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (x : ℝ → ι → ℝ) (i : ι) (t : ℝ) : ℝ :=
  ∑ j, g (x t) i j * deriv (deriv x) t j
    + ∑ a, ∑ b, pd a (fun y => g y i b) (x t) * deriv x t a * deriv x t b
    - (1 / 2) * ∑ a, ∑ b, pd i (fun y => g y a b) (x t) * deriv x t a * deriv x t b

/-- Covariant Euler-Lagrange vector `covGeod + ∂_i V`. -/
private def covEL {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (x : ℝ → ι → ℝ) (i : ι) (t : ℝ) : ℝ :=
  covGeod g x i t + pd i V (x t)

private lemma sum_g_mul_christoffel {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (p : ι → ℝ) (hdet : IsUnit (g p).det) (i a b : ι) :
    ∑ j, g p i j * christoffel g j a b p =
      (1 / 2) * (pd a (fun y => g y i b) p + pd b (fun y => g y i a) p
        - pd i (fun y => g y a b) p) := by
  simp only [christoffel]
  calc
    ∑ j, g p i j * ((1 / 2) * ∑ l, (g p)⁻¹ j l *
        (pd a (fun y => g y l b) p + pd b (fun y => g y l a) p
          - pd l (fun y => g y a b) p))
      = (1 / 2) * ∑ j, ∑ l, (g p i j * (g p)⁻¹ j l) *
          (pd a (fun y => g y l b) p + pd b (fun y => g y l a) p
            - pd l (fun y => g y a b) p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, mul_comm (g p i j) (1 / 2), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ => by ring
    _ = (1 / 2) * ∑ l, (∑ j, g p i j * (g p)⁻¹ j l) *
          (pd a (fun y => g y l b) p + pd b (fun y => g y l a) p
            - pd l (fun y => g y a b) p) := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
    _ = (1 / 2) * (pd a (fun y => g y i b) p + pd b (fun y => g y i a) p
          - pd i (fun y => g y a b) p) := by
        congr 1
        have h : ∀ l, (∑ j, g p i j * (g p)⁻¹ j l) *
            (pd a (fun y => g y l b) p + pd b (fun y => g y l a) p
              - pd l (fun y => g y a b) p) =
            if i = l then (pd a (fun y => g y l b) p + pd b (fun y => g y l a) p
              - pd l (fun y => g y a b) p) else 0 := by
          intro l
          rw [matrix_mul_inv_sum hdet i l]
          split_ifs <;> simp
        simp_rw [h]
        simp

private lemma sum_g_mul_geod_eq_covGeod {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (x : ℝ → ι → ℝ) (t : ℝ)
    (hdet : IsUnit (g (x t)).det) (i : ι) :
    ∑ j, g (x t) i j *
        (deriv (deriv x) t j
          + ∑ a, ∑ b, christoffel g j a b (x t) * deriv x t a * deriv x t b) =
      covGeod g x i t := by
  have hchr :
      ∑ j, g (x t) i j * (∑ a, ∑ b, christoffel g j a b (x t) * deriv x t a * deriv x t b) =
        ∑ a, ∑ b, pd a (fun y => g y i b) (x t) * deriv x t a * deriv x t b
          - (1 / 2) * ∑ a, ∑ b, pd i (fun y => g y a b) (x t) * deriv x t a * deriv x t b := by
    calc
      ∑ j, g (x t) i j * (∑ a, ∑ b, christoffel g j a b (x t) * deriv x t a * deriv x t b)
        = ∑ a, ∑ b, (∑ j, g (x t) i j * christoffel g j a b (x t)) *
            deriv x t a * deriv x t b := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ a, ∑ b, ((1 / 2) * (pd a (fun y => g y i b) (x t) + pd b (fun y => g y i a) (x t)
            - pd i (fun y => g y a b) (x t))) * deriv x t a * deriv x t b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [sum_g_mul_christoffel g (x t) hdet i a b]
      _ = (1 / 2) * (∑ a, ∑ b, pd a (fun y => g y i b) (x t) * deriv x t a * deriv x t b)
          + (1 / 2) * (∑ a, ∑ b, pd b (fun y => g y i a) (x t) * deriv x t a * deriv x t b)
          - (1 / 2) * (∑ a, ∑ b, pd i (fun y => g y a b) (x t) * deriv x t a * deriv x t b) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a, ∑ b, pd a (fun y => g y i b) (x t) * deriv x t a * deriv x t b
            - (1 / 2) * ∑ a, ∑ b, pd i (fun y => g y a b) (x t) * deriv x t a * deriv x t b := by
          have hswap :
              ∑ a, ∑ b, pd b (fun y => g y i a) (x t) * deriv x t a * deriv x t b =
                ∑ a, ∑ b, pd a (fun y => g y i b) (x t) * deriv x t a * deriv x t b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          rw [hswap]
          ring
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hchr, covGeod]
  ring

private lemma equation_iff_covGeod {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (F : (ι → ℝ) → (ι → ℝ) → ι → ℝ) (x : ℝ → ι → ℝ) (t : ℝ)
    (hdet : IsUnit (g (x t)).det) :
    Equation g F x t ↔ ∀ i, covGeod g x i t + F (x t) (deriv x t) i = 0 := by
  constructor
  · intro h i
    have hsum :
        ∑ j, g (x t) i j *
          (deriv (deriv x) t j
            + ∑ a, ∑ b, christoffel g j a b (x t) * deriv x t a * deriv x t b
            + ∑ k, (g (x t))⁻¹ j k * F (x t) (deriv x t) k) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [h j, mul_zero]
    have hF :
        ∑ j, g (x t) i j * (∑ k, (g (x t))⁻¹ j k * F (x t) (deriv x t) k) =
          F (x t) (deriv x t) i := by
      calc
        ∑ j, g (x t) i j * (∑ k, (g (x t))⁻¹ j k * F (x t) (deriv x t) k)
          = ∑ k, (∑ j, g (x t) i j * (g (x t))⁻¹ j k) * F (x t) (deriv x t) k := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ k, (if i = k then F (x t) (deriv x t) k else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [matrix_mul_inv_sum hdet i k]
            split_ifs <;> simp
        _ = F (x t) (deriv x t) i := by simp
    have hsplit :
        ∑ j, g (x t) i j *
          (deriv (deriv x) t j
            + ∑ a, ∑ b, christoffel g j a b (x t) * deriv x t a * deriv x t b
            + ∑ k, (g (x t))⁻¹ j k * F (x t) (deriv x t) k) =
        covGeod g x i t + F (x t) (deriv x t) i := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [← hF]
      have h1 := sum_g_mul_geod_eq_covGeod g x t hdet i
      simp_rw [mul_add, Finset.sum_add_distrib] at h1
      linarith
    linarith
  · intro h j
    have hsum :
        ∑ i, (g (x t))⁻¹ j i * (covGeod g x i t + F (x t) (deriv x t) i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [h i, mul_zero]
    have hgeod :
        ∑ i, (g (x t))⁻¹ j i * covGeod g x i t =
          deriv (deriv x) t j
            + ∑ a, ∑ b, christoffel g j a b (x t) * deriv x t a * deriv x t b := by
      calc
        ∑ i, (g (x t))⁻¹ j i * covGeod g x i t
          = ∑ i, (g (x t))⁻¹ j i * ∑ l, g (x t) i l *
              (deriv (deriv x) t l
                + ∑ a, ∑ b, christoffel g l a b (x t) * deriv x t a * deriv x t b) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sum_g_mul_geod_eq_covGeod g x t hdet i]
        _ = ∑ l, (∑ i, (g (x t))⁻¹ j i * g (x t) i l) *
              (deriv (deriv x) t l
                + ∑ a, ∑ b, christoffel g l a b (x t) * deriv x t a * deriv x t b) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ l, (if j = l then
              (deriv (deriv x) t l
                + ∑ a, ∑ b, christoffel g l a b (x t) * deriv x t a * deriv x t b) else 0) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [matrix_inv_mul_sum hdet j l]
            split_ifs <;> simp
        _ = deriv (deriv x) t j
              + ∑ a, ∑ b, christoffel g j a b (x t) * deriv x t a * deriv x t b := by simp
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum
    rw [hgeod] at hsum
    linarith

private lemma equation3_iff_covEL {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (R : (ι → ℝ) → (ι → ℝ) → ℝ)
    (x : ℝ → ι → ℝ) (t : ℝ) (hdet : IsUnit (g (x t)).det) :
    Equation3 g V R x t ↔ ∀ i, covEL g V x i t + pd i (R (x t)) (deriv x t) = 0 := by
  rw [Equation3, equation_iff_covGeod g _ x t hdet]
  refine forall_congr' fun i => ?_
  simp only [covEL, add_assoc]

private lemma equation2_iff_covEL {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (x : ℝ → ι → ℝ) (t : ℝ) (hdet : IsUnit (g (x t)).det) :
    Equation2 g V x t ↔ ∀ i, covEL g V x i t = 0 := by
  rw [Equation2, equation_iff_covGeod g _ x t hdet]
  rfl

private lemma equation1_iff_covGeod {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (x : ℝ → ι → ℝ) (t : ℝ) (hdet : IsUnit (g (x t)).det) :
    Equation1 g x t ↔ ∀ i, covGeod g x i t = 0 := by
  rw [Equation1, equation_iff_covGeod g _ x t hdet]
  simp only [add_zero]

private lemma hasDerivAt_momentum {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hU : IsOpen U) (hg : IsMetric g U) (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I)
    (hxU : MapsTo x I U) {t : ℝ} (ht : t ∈ I) (i : ι) :
    HasDerivAt (fun s => ∑ j, g (x s) i j * deriv x s j)
      (∑ j, g (x t) i j * deriv (deriv x) t j
        + ∑ a, ∑ b, pd a (fun y => g y i b) (x t) * deriv x t a * deriv x t b) t := by
  have hterm : ∀ j : ι,
      HasDerivAt (fun s => g (x s) i j * deriv x s j)
        ((∑ a, pd a (fun y => g y i j) (x t) * deriv x t a) * deriv x t j
          + g (x t) i j * deriv (deriv x) t j) t := fun j => by
    have hgij : DifferentiableAt ℝ (fun y => g y i j) (x t) :=
      differentiableAt_of_contDiffOn hU (hg.smooth i j) (hxU ht)
    have h1 := hasDerivAt_comp_pd hgij (hasDerivAt_of_c2 hI hx ht)
    have h2 := hasDerivAt_deriv_coord_of_c2 hI hx ht j
    exact h1.mul h2
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma continuousOn_covEL {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hU : IsOpen U) (hg : IsMetric g U) (hV : ContDiffOn ℝ CInf V U)
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) (hxU : MapsTo x I U) (i : ι) :
    ContinuousOn (covEL g V x i) I := by
  have hx_cont : ContinuousOn x I := hx.continuousOn
  have hdx_cont : ContinuousOn (deriv x) I := continuousOn_deriv_of_c2 hI hx
  have hddx_cont : ContinuousOn (deriv (deriv x)) I := continuousOn_deriv2_of_c2 hI hx
  have h1 : ContinuousOn (fun t => ∑ j, g (x t) i j * deriv (deriv x) t j) I := by
    refine continuousOn_finsetSum Finset.univ fun j _ => ?_
    exact ((hg.smooth i j).continuousOn.comp hx_cont hxU).mul
      ((continuous_apply j).comp_continuousOn hddx_cont)
  have h2 : ContinuousOn
      (fun t => ∑ a, ∑ b, pd a (fun y => g y i b) (x t) * deriv x t a * deriv x t b) I := by
    refine continuousOn_finsetSum Finset.univ fun a _ =>
      continuousOn_finsetSum Finset.univ fun b _ => ?_
    exact (((continuousOn_pd hU (hg.smooth i b) a).comp hx_cont hxU).mul
      ((continuous_apply a).comp_continuousOn hdx_cont)).mul
      ((continuous_apply b).comp_continuousOn hdx_cont)
  have h3 : ContinuousOn
      (fun t => (1 / 2) * ∑ a, ∑ b, pd i (fun y => g y a b) (x t) * deriv x t a * deriv x t b) I := by
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun a _ =>
      continuousOn_finsetSum Finset.univ fun b _ => ?_)
    exact (((continuousOn_pd hU (hg.smooth a b) i).comp hx_cont hxU).mul
      ((continuous_apply a).comp_continuousOn hdx_cont)).mul
      ((continuous_apply b).comp_continuousOn hdx_cont)
  have h4 : ContinuousOn (fun t => pd i V (x t)) I :=
    (continuousOn_pd hU hV i).comp hx_cont hxU
  exact ((h1.add h2).sub h3).add h4

private lemma continuousOn_pd_R {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {R : (ι → ℝ) → (ι → ℝ) → ℝ} {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hU : IsOpen U) (hR : ContDiffOn ℝ CInf (fun p : (ι → ℝ) × (ι → ℝ) => R p.1 p.2) (U ×ˢ univ))
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) (hxU : MapsTo x I U) (i : ι) :
    ContinuousOn (fun t => pd i (R (x t)) (deriv x t)) I := by
  let R2 : (ι → ℝ) × (ι → ℝ) → ℝ := fun p => R p.1 p.2
  have hR2_fderiv : ContinuousOn (fderiv ℝ R2) (U ×ˢ univ) :=
    hR.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) one_le_cinf
  have hpair : ContinuousOn (fun t => (x t, deriv x t)) I :=
    hx.continuousOn.prodMk (continuousOn_deriv_of_c2 hI hx)
  have hmaps : MapsTo (fun t => (x t, deriv x t)) I (U ×ˢ univ) :=
    fun t ht => ⟨hxU ht, mem_univ _⟩
  have hcont : ContinuousOn (fun t => fderiv ℝ R2 (x t, deriv x t) (0, Pi.single i 1)) I :=
    (hR2_fderiv.comp hpair hmaps).clm_apply continuousOn_const
  refine hcont.congr fun t ht => ?_
  have hdiff : DifferentiableAt ℝ R2 (x t, deriv x t) :=
    (hR.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hxU ht, mem_univ _⟩)).differentiableAt cinf_ne_zero
  have hcomp : HasFDerivAt (fun v => R2 (x t, v))
      ((fderiv ℝ R2 (x t, deriv x t)).comp
        ((0 : (ι → ℝ) →L[ℝ] (ι → ℝ)).prod (ContinuousLinearMap.id ℝ (ι → ℝ)))) (deriv x t) :=
    hdiff.hasFDerivAt.comp (deriv x t)
      ((hasFDerivAt_const (x t) (deriv x t)).prodMk (hasFDerivAt_id (deriv x t)))
  have heq := congrFun (congrArg DFunLike.coe hcomp.fderiv) (Pi.single i 1)
  simpa [pd, R2] using heq

/-! ### Section 3: Energy derivative (Part 3) -/

private lemma hasDerivAt_kinetic_add_V {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hU : IsOpen U) (hg : IsMetric g U) (hV : ContDiffOn ℝ CInf V U)
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) (hxU : MapsTo x I U)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => kinetic g (x s) (deriv x s) + V (x s))
      (∑ i, covEL g V x i t * deriv x t i) t := by
  have hkin_term : ∀ a b : ι,
      HasDerivAt (fun s => g (x s) a b * deriv x s a * deriv x s b)
        (((∑ i, pd i (fun y => g y a b) (x t) * deriv x t i) * deriv x t a
            + g (x t) a b * deriv (deriv x) t a) * deriv x t b
          + (g (x t) a b * deriv x t a) * deriv (deriv x) t b) t := fun a b => by
    have hgab : DifferentiableAt ℝ (fun y => g y a b) (x t) :=
      differentiableAt_of_contDiffOn hU (hg.smooth a b) (hxU ht)
    have h1 := hasDerivAt_comp_pd hgab (hasDerivAt_of_c2 hI hx ht)
    have h2 := hasDerivAt_deriv_coord_of_c2 hI hx ht a
    have h3 := hasDerivAt_deriv_coord_of_c2 hI hx ht b
    exact (h1.mul h2).mul h3
  have hkin :
      HasDerivAt (fun s => kinetic g (x s) (deriv x s))
        ((1 / 2) * ∑ a, ∑ b,
          (((∑ i, pd i (fun y => g y a b) (x t) * deriv x t i) * deriv x t a
              + g (x t) a b * deriv (deriv x) t a) * deriv x t b
            + (g (x t) a b * deriv x t a) * deriv (deriv x) t b)) t := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun b _ => hkin_term a b
    exact hsum.const_mul (1 / 2)
  have hVt : HasDerivAt (fun s => V (x s)) (∑ i, pd i V (x t) * deriv x t i) t :=
    hasDerivAt_comp_pd (differentiableAt_of_contDiffOn hU hV (hxU ht)) (hasDerivAt_of_c2 hI hx ht)
  have htot := hkin.add hVt
  refine htot.congr_deriv ?_
  have hsymm : ∀ a b, g (x t) b a = g (x t) a b :=
    (isSymm_of_posDef (hg.posDef (x t) (hxU ht))).apply
  have hacc :
      (1 / 2) * ∑ a, ∑ b,
        (g (x t) a b * deriv (deriv x) t a * deriv x t b
          + g (x t) a b * deriv x t a * deriv (deriv x) t b) =
      ∑ i, (∑ j, g (x t) i j * deriv (deriv x) t j) * deriv x t i := by
    have hswap :
        ∑ a, ∑ b, g (x t) a b * deriv (deriv x) t a * deriv x t b =
          ∑ a, ∑ b, g (x t) a b * deriv x t a * deriv (deriv x) t b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hsymm a b]
      ring
    simp_rw [Finset.sum_add_distrib]
    rw [hswap, ← two_mul, ← mul_assoc]
    norm_num
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hpd_g :
      (1 / 2) * ∑ a, ∑ b,
        (∑ i, pd i (fun y => g y a b) (x t) * deriv x t i) * deriv x t a * deriv x t b =
      ∑ i, (∑ a, ∑ b, pd a (fun y => g y i b) (x t) * deriv x t a * deriv x t b
        - (1 / 2) * ∑ a, ∑ b, pd i (fun y => g y a b) (x t) * deriv x t a * deriv x t b) *
        deriv x t i := by
    have hreidx :
        ∑ i, (∑ a, ∑ b, pd a (fun y => g y i b) (x t) * deriv x t a * deriv x t b) * deriv x t i =
          ∑ i, (∑ a, ∑ b, pd i (fun y => g y a b) (x t) * deriv x t a * deriv x t b) * deriv x t i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun b _ => by ring
    have hrhs :
        ∑ i, (∑ a, ∑ b, pd a (fun y => g y i b) (x t) * deriv x t a * deriv x t b
          - (1 / 2) * ∑ a, ∑ b, pd i (fun y => g y a b) (x t) * deriv x t a * deriv x t b) *
          deriv x t i =
        (1 / 2) * ∑ i, ∑ a, ∑ b,
          pd i (fun y => g y a b) (x t) * deriv x t i * deriv x t a * deriv x t b := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [hreidx]
      simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring
    rw [hrhs]
    congr 1
    simp_rw [Finset.sum_mul]
    calc
      ∑ a, ∑ b, ∑ i, pd i (fun y => g y a b) (x t) * deriv x t i * deriv x t a * deriv x t b
        = ∑ a, ∑ i, ∑ b, pd i (fun y => g y a b) (x t) * deriv x t i * deriv x t a * deriv x t b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, pd i (fun y => g y a b) (x t) * deriv x t i * deriv x t a * deriv x t b :=
          Finset.sum_comm
  have hsplit :
      (1 / 2) * ∑ a, ∑ b,
        (((∑ i, pd i (fun y => g y a b) (x t) * deriv x t i) * deriv x t a
            + g (x t) a b * deriv (deriv x) t a) * deriv x t b
          + (g (x t) a b * deriv x t a) * deriv (deriv x) t b) =
      (1 / 2) * ∑ a, ∑ b,
        (∑ i, pd i (fun y => g y a b) (x t) * deriv x t i) * deriv x t a * deriv x t b
      + (1 / 2) * ∑ a, ∑ b,
        (g (x t) a b * deriv (deriv x) t a * deriv x t b
          + g (x t) a b * deriv x t a * deriv (deriv x) t b) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hsplit, hacc, hpd_g]
  simp_rw [covEL, covGeod, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    add_mul, Finset.sum_add_distrib]
  ring

private lemma part3_energy {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    {R : (ι → ℝ) → (ι → ℝ) → ℝ} {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hU : IsOpen U) (hg : IsMetric g U) (hV : ContDiffOn ℝ CInf V U)
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) (hxU : MapsTo x I U)
    {t : ℝ} (ht : t ∈ I) (heq : Equation3 g V R x t) :
    HasDerivAt (fun s => kinetic g (x s) (deriv x s) + V (x s))
      (-∑ i, pd i (R (x t)) (deriv x t) * deriv x t i) t := by
  have h := hasDerivAt_kinetic_add_V hU hg hV hI hx hxU ht
  have hcov := (equation3_iff_covEL g V R x t (isUnit_det_of_posDef (hg.posDef (x t) (hxU ht)))).mp heq
  refine h.congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : covEL g V x i t = -pd i (R (x t)) (deriv x t) := by linarith [hcov i]
  rw [hi]
  ring

/-! ### Section 4: First variation and boundary value problems (Parts 1 & 2) -/

private noncomputable def fvL {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (x η : ℝ → ι → ℝ) (ε t : ℝ) : ℝ :=
  kinetic g (x t + ε • η t) (deriv x t + ε • deriv η t) - V (x t + ε • η t)

private noncomputable def fvL' {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ)
    (x η : ℝ → ι → ℝ) (ε t : ℝ) : ℝ :=
  (1 / 2) * ∑ a, ∑ b,
    (((∑ i, pd i (fun y => g y a b) (x t + ε • η t) * η t i) *
        (deriv x t a + ε * deriv η t a)
      + g (x t + ε • η t) a b * deriv η t a) * (deriv x t b + ε * deriv η t b)
    + (g (x t + ε • η t) a b * (deriv x t a + ε * deriv η t a)) * deriv η t b)
  - ∑ i, pd i V (x t + ε • η t) * η t i

private lemma hasDerivAt_fvL {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    (hU : IsOpen U) (hg : IsMetric g U) (hV : ContDiffOn ℝ CInf V U)
    (x η : ℝ → ι → ℝ) {t ε : ℝ} (hpU : x t + ε • η t ∈ U) :
    HasDerivAt (fun s => fvL g V x η s t) (fvL' g V x η ε t) ε := by
  have hγ_d : HasDerivAt (fun s => x t + s • η t) (η t) ε :=
    (((hasDerivAt_id ε).smul_const (η t)).const_add (x t)).congr_deriv (one_smul ℝ (η t))
  have hterm : ∀ a b : ι,
      HasDerivAt (fun s => g (x t + s • η t) a b *
          (deriv x t a + s * deriv η t a) * (deriv x t b + s * deriv η t b))
        (((∑ i, pd i (fun y => g y a b) (x t + ε • η t) * η t i) *
            (deriv x t a + ε * deriv η t a)
          + g (x t + ε • η t) a b * deriv η t a) * (deriv x t b + ε * deriv η t b)
        + (g (x t + ε • η t) a b * (deriv x t a + ε * deriv η t a)) * deriv η t b) ε := fun a b => by
    have hgab := hasDerivAt_comp_pd
      (differentiableAt_of_contDiffOn hU (hg.smooth a b) hpU) hγ_d
    have hva : HasDerivAt (fun s => deriv x t a + s * deriv η t a) (deriv η t a) ε :=
      (((hasDerivAt_id ε).mul_const (deriv η t a)).const_add (deriv x t a)).congr_deriv (one_mul _)
    have hvb : HasDerivAt (fun s => deriv x t b + s * deriv η t b) (deriv η t b) ε :=
      (((hasDerivAt_id ε).mul_const (deriv η t b)).const_add (deriv x t b)).congr_deriv (one_mul _)
    exact (hgab.mul hva).mul hvb
  have hkin_d := (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ => hterm a b).const_mul (1 / 2)
  have hV_d := hasDerivAt_comp_pd (differentiableAt_of_contDiffOn hU hV hpU) hγ_d
  have hsub := hkin_d.sub hV_d
  refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp only [fvL, kinetic, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [fvL']

private lemma continuousOn_fvL' {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hU : IsOpen U) (hg : IsMetric g U) (hV : ContDiffOn ℝ CInf V U)
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I)
    {t₀ t₁ δ : ℝ} (hsub : Icc t₀ t₁ ⊆ I)
    {η : ℝ → ι → ℝ} (hη : ContDiff ℝ CInf η)
    (hmemU : ∀ ε ∈ Icc (-δ) δ, ∀ t ∈ Icc t₀ t₁, x t + ε • η t ∈ U) :
    ContinuousOn (fun p : ℝ × ℝ => fvL' g V x η p.1 p.2) (Icc (-δ) δ ×ˢ Icc t₀ t₁) := by
  let S : Set (ℝ × ℝ) := Icc (-δ) δ ×ˢ Icc t₀ t₁
  have hη_cont : Continuous η := hη.continuous
  have hdη_cont : Continuous (deriv η) := hη.continuous_deriv one_le_cinf
  have hγ_cont : ContinuousOn (fun p : ℝ × ℝ => x p.2 + p.1 • η p.2) S :=
    ((hx.continuousOn.mono hsub).comp continuousOn_snd (fun p hp => hp.2)).add
      (continuousOn_fst.smul (hη_cont.comp continuous_snd).continuousOn)
  have hγ_maps : MapsTo (fun p : ℝ × ℝ => x p.2 + p.1 • η p.2) S U :=
    fun p hp => hmemU p.1 hp.1 p.2 hp.2
  have hdx_cont : ContinuousOn (fun p : ℝ × ℝ => deriv x p.2) S :=
    ((continuousOn_deriv_of_c2 hI hx).mono hsub).comp continuousOn_snd (fun p hp => hp.2)
  have h1 : ContinuousOn (fun p : ℝ × ℝ => (1 / 2) * ∑ a, ∑ b,
      (((∑ i, pd i (fun y => g y a b) (x p.2 + p.1 • η p.2) * η p.2 i) *
          (deriv x p.2 a + p.1 * deriv η p.2 a)
        + g (x p.2 + p.1 • η p.2) a b * deriv η p.2 a) * (deriv x p.2 b + p.1 * deriv η p.2 b)
      + (g (x p.2 + p.1 • η p.2) a b * (deriv x p.2 a + p.1 * deriv η p.2 a)) *
          deriv η p.2 b)) S := by
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun a _ =>
      continuousOn_finsetSum Finset.univ fun b _ => ?_)
    have hgab : ContinuousOn (fun p : ℝ × ℝ => g (x p.2 + p.1 • η p.2) a b) S :=
      (hg.smooth a b).continuousOn.comp hγ_cont hγ_maps
    have hva : ContinuousOn (fun p : ℝ × ℝ => deriv x p.2 a + p.1 * deriv η p.2 a) S :=
      ((continuous_apply a).comp_continuousOn hdx_cont).add
        (continuousOn_fst.mul ((continuous_apply a).comp (hdη_cont.comp continuous_snd)).continuousOn)
    have hvb : ContinuousOn (fun p : ℝ × ℝ => deriv x p.2 b + p.1 * deriv η p.2 b) S :=
      ((continuous_apply b).comp_continuousOn hdx_cont).add
        (continuousOn_fst.mul ((continuous_apply b).comp (hdη_cont.comp continuous_snd)).continuousOn)
    have hdηa : ContinuousOn (fun p : ℝ × ℝ => deriv η p.2 a) S :=
      ((continuous_apply a).comp (hdη_cont.comp continuous_snd)).continuousOn
    have hdηb : ContinuousOn (fun p : ℝ × ℝ => deriv η p.2 b) S :=
      ((continuous_apply b).comp (hdη_cont.comp continuous_snd)).continuousOn
    have hdg : ContinuousOn (fun p : ℝ × ℝ =>
        ∑ i, pd i (fun y => g y a b) (x p.2 + p.1 • η p.2) * η p.2 i) S :=
      continuousOn_finsetSum Finset.univ fun i _ =>
        ((continuousOn_pd hU (hg.smooth a b) i).comp hγ_cont hγ_maps).mul
          ((continuous_apply i).comp (hη_cont.comp continuous_snd)).continuousOn
    exact (((hdg.mul hva).add (hgab.mul hdηa)).mul hvb).add ((hgab.mul hva).mul hdηb)
  have h2 : ContinuousOn (fun p : ℝ × ℝ => ∑ i, pd i V (x p.2 + p.1 • η p.2) * η p.2 i) S :=
    continuousOn_finsetSum Finset.univ fun i _ =>
      ((continuousOn_pd hU hV i).comp hγ_cont hγ_maps).mul
        ((continuous_apply i).comp (hη_cont.comp continuous_snd)).continuousOn
  exact h1.sub h2

private lemma continuousOn_fvL {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hg : IsMetric g U) (hV : ContDiffOn ℝ CInf V U)
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I)
    {t₀ t₁ : ℝ} (hsub : Icc t₀ t₁ ⊆ I)
    {η : ℝ → ι → ℝ} (hη : ContDiff ℝ CInf η) {ε : ℝ}
    (hmemU : ∀ t ∈ Icc t₀ t₁, x t + ε • η t ∈ U) :
    ContinuousOn (fvL g V x η ε) (Icc t₀ t₁) := by
  have hγt : ContinuousOn (fun t => x t + ε • η t) (Icc t₀ t₁) :=
    (hx.continuousOn.mono hsub).add ((continuous_const_smul ε).comp_continuousOn hη.continuous.continuousOn)
  have hγt_maps : MapsTo (fun t => x t + ε • η t) (Icc t₀ t₁) U := fun t ht => hmemU t ht
  have hvt : ContinuousOn (fun t => deriv x t + ε • deriv η t) (Icc t₀ t₁) :=
    ((continuousOn_deriv_of_c2 hI hx).mono hsub).add
      ((continuous_const_smul ε).comp_continuousOn (hη.continuous_deriv one_le_cinf).continuousOn)
  have hk : ContinuousOn (fun t => kinetic g (x t + ε • η t) (deriv x t + ε • deriv η t)) (Icc t₀ t₁) := by
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun a _ =>
      continuousOn_finsetSum Finset.univ fun b _ => ?_)
    exact (((hg.smooth a b).continuousOn.comp hγt hγt_maps).mul
      ((continuous_apply a).comp_continuousOn hvt)).mul
      ((continuous_apply b).comp_continuousOn hvt)
  exact hk.sub (hV.continuousOn.comp hγt hγt_maps)

private lemma action_eq_integral_fvL {ι : Type} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I)
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁) (hsub : Icc t₀ t₁ ⊆ I)
    {η : ℝ → ι → ℝ} (hη : ContDiff ℝ CInf η) :
    (fun ε : ℝ => action g V t₀ t₁ (fun t => x t + ε • η t)) =
      (fun ε : ℝ => ∫ t in t₀..t₁, fvL g V x η ε t) := by
  funext ε
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le ht₀₁.le] at ht
  have htI : t ∈ I := hsub ht
  have hx' : HasDerivAt x (deriv x t) t := hasDerivAt_of_c2 hI hx htI
  have hη' : HasDerivAt η (deriv η t) t :=
    (hη.differentiable cinf_ne_zero t).hasDerivAt
  have hγ' : HasDerivAt (fun s => x s + ε • η s) (deriv x t + ε • deriv η t) t :=
    hx'.add (hη'.const_smul ε)
  simp only [fvL, hγ'.deriv]

private lemma exists_delta_fvL {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hU : IsOpen U) (hx : ContDiffOn ℝ 2 x I) (hxU : MapsTo x I U)
    {t₀ t₁ : ℝ} (hsub : Icc t₀ t₁ ⊆ I)
    {η : ℝ → ι → ℝ} (hη : ContDiff ℝ CInf η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (-δ) δ, ∀ t ∈ Icc t₀ t₁, x t + ε • η t ∈ U := by
  have hK_compact : IsCompact (x '' Icc t₀ t₁) :=
    isCompact_Icc.image_of_continuousOn (hx.continuousOn.mono hsub)
  have hK_sub : x '' Icc t₀ t₁ ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hxU (hsub ht)
  obtain ⟨r, hr_pos, hr_sub⟩ := hK_compact.exists_thickening_subset_open hU hK_sub
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hη.continuous.continuousOn (s := Icc t₀ t₁))
  let δ : ℝ := r / (2 * (|M| + 1))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun ε hε t ht => ?_⟩
  apply hr_sub
  rw [Metric.mem_thickening_iff]
  refine ⟨x t, mem_image_of_mem x ht, ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have habs : |ε| ≤ δ := abs_le.mpr hε
  have hη_le : ‖η t‖ ≤ |M| := (hM t ht).trans (le_abs_self M)
  have h1 : |ε| * ‖η t‖ ≤ δ * |M| :=
    mul_le_mul habs hη_le (norm_nonneg _) hδ_pos.le
  have h2 : δ * |M| < r := by
    have hden : 0 < 2 * (|M| + 1) := by positivity
    calc
      δ * |M| = r * (|M| / (2 * (|M| + 1))) := by simp only [δ]; ring
      _ < r * 1 := by
        apply mul_lt_mul_of_pos_left _ hr_pos
        rw [div_lt_one hden]
        linarith [abs_nonneg M]
      _ = r := mul_one r
  exact h1.trans_lt h2

private lemma first_variation_leibniz {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hU : IsOpen U) (hg : IsMetric g U) (hV : ContDiffOn ℝ CInf V U)
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) (hxU : MapsTo x I U)
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁) (hsub : Icc t₀ t₁ ⊆ I)
    {η : ℝ → ι → ℝ} (hη : ContDiff ℝ CInf η) :
    HasDerivAt (fun ε : ℝ => action g V t₀ t₁ (fun t => x t + ε • η t))
      (∫ t in t₀..t₁, fvL' g V x η 0 t) 0 := by
  rw [action_eq_integral_fvL hI hx ht₀₁ hsub hη]
  obtain ⟨δ, hδ_pos, hmemU⟩ := exists_delta_fvL hU hx hxU hsub hη
  have hS_compact : IsCompact (Icc (-δ) δ ×ˢ Icc t₀ t₁) := isCompact_Icc.prod isCompact_Icc
  have hL'_cont : ContinuousOn (fun p : ℝ × ℝ => fvL' g V x η p.1 p.2) (Icc (-δ) δ ×ˢ Icc t₀ t₁) :=
    continuousOn_fvL' hU hg hV hI hx hsub hη hmemU
  have hL_cont : ∀ ε ∈ Icc (-δ) δ, ContinuousOn (fvL g V x η ε) (Icc t₀ t₁) :=
    fun ε hε => continuousOn_fvL hg hV hI hx hsub hη (hmemU ε hε)
  have hL'0_cont : ContinuousOn (fvL' g V x η 0) (Icc t₀ t₁) := by
    have h0 : ContinuousOn (fun t : ℝ => ((0 : ℝ), t)) (Icc t₀ t₁) :=
      continuousOn_const.prodMk continuousOn_id
    exact (hL'_cont.comp h0 (fun t ht => ⟨⟨by linarith, by linarith⟩, ht⟩)).congr fun _ _ => rfl
  have hL'_uc := hS_compact.uniformContinuousOn_of_continuous hL'_cont
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro tol htol
  have hlen : 0 < t₁ - t₀ := sub_pos.mpr ht₀₁
  have htol' : 0 < tol / (2 * (t₁ - t₀)) := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hL'_uc (tol / (2 * (t₁ - t₀))) htol'
  refine ⟨min δ δ₀, lt_min hδ_pos hδ₀_pos, fun ε hε_ne hε_dist => ?_⟩
  have hε_abs : |ε| < min δ δ₀ := by simpa [Real.dist_eq, sub_zero] using hε_dist
  have hε_lt_δ : |ε| < δ := lt_of_lt_of_le hε_abs (min_le_left _ _)
  have hε_lt_δ₀ : |ε| < δ₀ := lt_of_lt_of_le hε_abs (min_le_right _ _)
  have hε_ne0 : ε ≠ 0 := by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hε_ne
  have hε_mem : ε ∈ Icc (-δ) δ := abs_le.mp hε_lt_δ.le
  have h0_mem : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hpt : ∀ t ∈ Icc t₀ t₁,
      ‖(fvL g V x η ε t - fvL g V x η 0 t) / ε - fvL' g V x η 0 t‖ ≤ tol / (2 * (t₁ - t₀)) := by
    intro t ht
    have hdiff_s : ∀ s ∈ Icc (-δ) δ, HasDerivAt (fun r => fvL g V x η r t) (fvL' g V x η s t) s :=
      fun s hs => hasDerivAt_fvL hU hg hV x η (hmemU s hs t ht)
    have hex_c : ∃ c ∈ Icc (-δ) δ, |c| < δ₀ ∧
        fvL' g V x η c t = (fvL g V x η ε t - fvL g V x η 0 t) / ε := by
      rcases lt_or_gt_of_ne hε_ne0 with hlt | hgt
      · have hsub_I : Icc ε 0 ⊆ Icc (-δ) δ := fun s hs => ⟨by linarith [hε_mem.1, hs.1], by linarith [hs.2]⟩
        have hcont_I : ContinuousOn (fun r => fvL g V x η r t) (Icc ε 0) :=
          fun s hs => (hdiff_s s (hsub_I hs)).continuousAt.continuousWithinAt
        have hderiv_I : ∀ s ∈ Ioo ε 0, HasDerivAt (fun r => fvL g V x η r t) (fvL' g V x η s t) s :=
          fun s hs => hdiff_s s (hsub_I (Ioo_subset_Icc_self hs))
        obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont_I hderiv_I
        refine ⟨c, hsub_I (Ioo_subset_Icc_self hc), ?_, ?_⟩
        · rw [abs_of_neg hc.2]
          have : -ε = |ε| := (abs_of_neg hlt).symm
          linarith [hc.1]
        · rw [hceq]; field_simp [hε_ne0]; ring
      · have hsub_I : Icc 0 ε ⊆ Icc (-δ) δ := fun s hs => ⟨by linarith [hs.1], by linarith [hε_mem.2, hs.2]⟩
        have hcont_I : ContinuousOn (fun r => fvL g V x η r t) (Icc 0 ε) :=
          fun s hs => (hdiff_s s (hsub_I hs)).continuousAt.continuousWithinAt
        have hderiv_I : ∀ s ∈ Ioo 0 ε, HasDerivAt (fun r => fvL g V x η r t) (fvL' g V x η s t) s :=
          fun s hs => hdiff_s s (hsub_I (Ioo_subset_Icc_self hs))
        obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope _ _ hgt hcont_I hderiv_I
        refine ⟨c, hsub_I (Ioo_subset_Icc_self hc), ?_, ?_⟩
        · rw [abs_of_pos hc.1]
          have : ε = |ε| := (abs_of_pos hgt).symm
          linarith [hc.2]
        · rw [hceq, sub_zero]
    obtain ⟨c, hc_mem, hc_abs, hceq⟩ := hex_c
    rw [← hceq, ← dist_eq_norm]
    have hdist_ct : dist (c, t) (0, t) < δ₀ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
      exact max_lt hc_abs hδ₀_pos
    exact (hδ₀ (c, t) ⟨hc_mem, ht⟩ (0, t) ⟨h0_mem, ht⟩ hdist_ct).le
  have hint_ε : IntervalIntegrable (fvL g V x η ε) volume t₀ t₁ :=
    (hL_cont ε hε_mem).intervalIntegrable_of_Icc ht₀₁.le
  have hint_0 : IntervalIntegrable (fvL g V x η 0) volume t₀ t₁ :=
    (hL_cont 0 h0_mem).intervalIntegrable_of_Icc ht₀₁.le
  have hint_d : IntervalIntegrable (fvL' g V x η 0) volume t₀ t₁ :=
    hL'0_cont.intervalIntegrable_of_Icc ht₀₁.le
  have hrewrite :
      ε⁻¹ • ((∫ t in t₀..t₁, fvL g V x η ε t) - (∫ t in t₀..t₁, fvL g V x η 0 t)) -
        (∫ t in t₀..t₁, fvL' g V x η 0 t) =
      ∫ t in t₀..t₁, ((fvL g V x η ε t - fvL g V x η 0 t) / ε - fvL' g V x η 0 t) := by
    have hint_smul : IntervalIntegrable
        (fun t => ε⁻¹ • (fvL g V x η ε t - fvL g V x η 0 t)) volume t₀ t₁ :=
      (hint_ε.sub hint_0).smul ε⁻¹
    rw [← intervalIntegral.integral_sub hint_ε hint_0, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_sub hint_smul hint_d]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [smul_eq_mul]
    ring
  rw [dist_eq_norm, zero_add, hrewrite]
  have hle : ‖∫ t in t₀..t₁, ((fvL g V x η ε t - fvL g V x η 0 t) / ε - fvL' g V x η 0 t)‖ ≤
      (tol / (2 * (t₁ - t₀))) * |t₁ - t₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le ht₀₁.le] at ht
    exact hpt t (Ioc_subset_Icc_self ht)
  have heq_tol : (tol / (2 * (t₁ - t₀))) * |t₁ - t₀| = tol / 2 := by
    rw [abs_of_pos hlen]
    field_simp [hlen.ne']
  linarith

private lemma first_variation_ibp {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hU : IsOpen U) (hg : IsMetric g U) (hV : ContDiffOn ℝ CInf V U)
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) (hxU : MapsTo x I U)
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁) (hsub : Icc t₀ t₁ ⊆ I)
    {η : ℝ → ι → ℝ} (hη : ContDiff ℝ CInf η) (hη₀ : η t₀ = 0) (hη₁ : η t₁ = 0) :
    -∫ t in t₀..t₁, ∑ i, covEL g V x i t * η t i = ∫ t in t₀..t₁, fvL' g V x η 0 t := by
  have hη_cont : Continuous η := hη.continuous
  have hdη_cont : Continuous (deriv η) := hη.continuous_deriv one_le_cinf
  let p : ι → ℝ → ℝ := fun i t => ∑ j, g (x t) i j * deriv x t j
  let p' : ι → ℝ → ℝ := fun i t =>
    ∑ j, g (x t) i j * deriv (deriv x) t j
      + ∑ a, ∑ b, pd a (fun y => g y i b) (x t) * deriv x t a * deriv x t b
  let w : ι → ℝ → ℝ := fun i t =>
    (1 / 2) * ∑ a, ∑ b, pd i (fun y => g y a b) (x t) * deriv x t a * deriv x t b - pd i V (x t)
  have hL'0_eq : ∀ t ∈ uIcc t₀ t₁,
      fvL' g V x η 0 t = (∑ i, p i t * deriv η t i) + (∑ i, w i t * η t i) := by
    intro t ht
    rw [uIcc_of_le ht₀₁.le] at ht
    have hsymm : ∀ a b, g (x t) b a = g (x t) a b :=
      (isSymm_of_posDef (hg.posDef (x t) (hxU (hsub ht)))).apply
    have hvel :
        (1 / 2) * ∑ a, ∑ b,
          (g (x t) a b * deriv η t a * deriv x t b + g (x t) a b * deriv x t a * deriv η t b) =
        ∑ i, p i t * deriv η t i := by
      have hswap :
          ∑ a, ∑ b, g (x t) a b * deriv x t a * deriv η t b =
            ∑ a, ∑ b, g (x t) a b * deriv η t a * deriv x t b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hsymm a b]
        ring
      simp_rw [Finset.sum_add_distrib]
      rw [hswap, ← two_mul, ← mul_assoc]
      norm_num
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [p, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hpos :
        (1 / 2) * ∑ a, ∑ b,
          (∑ i, pd i (fun y => g y a b) (x t) * η t i) * deriv x t a * deriv x t b
        - ∑ i, pd i V (x t) * η t i =
        ∑ i, w i t * η t i := by
      have hre :
          (1 / 2) * ∑ a, ∑ b,
            (∑ i, pd i (fun y => g y a b) (x t) * η t i) * deriv x t a * deriv x t b =
          ∑ i, ((1 / 2) * ∑ a, ∑ b, pd i (fun y => g y a b) (x t) * deriv x t a * deriv x t b) *
            η t i := by
        calc
          (1 / 2) * ∑ a, ∑ b, (∑ i, pd i (fun y => g y a b) (x t) * η t i) * deriv x t a * deriv x t b
            = ∑ a, ∑ b, ∑ i, (1 / 2) * (pd i (fun y => g y a b) (x t) * η t i * deriv x t a * deriv x t b) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ a, ∑ i, ∑ b, (1 / 2) * (pd i (fun y => g y a b) (x t) * η t i * deriv x t a * deriv x t b) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ i, ∑ a, ∑ b, (1 / 2) * (pd i (fun y => g y a b) (x t) * η t i * deriv x t a * deriv x t b) :=
              Finset.sum_comm
          _ = ∑ i, ((1 / 2) * ∑ a, ∑ b, pd i (fun y => g y a b) (x t) * deriv x t a * deriv x t b) * η t i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hre, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp only [w]; ring
    have hL0 :
        fvL' g V x η 0 t =
          (1 / 2) * ∑ a, ∑ b,
            (∑ i, pd i (fun y => g y a b) (x t) * η t i) * deriv x t a * deriv x t b
          + (1 / 2) * ∑ a, ∑ b,
            (g (x t) a b * deriv η t a * deriv x t b + g (x t) a b * deriv x t a * deriv η t b)
          - ∑ i, pd i V (x t) * η t i := by
      simp only [fvL', zero_smul, add_zero, zero_mul]
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    linarith
  have hp_cont : ∀ i, ContinuousOn (p i) (Icc t₀ t₁) := fun i =>
    continuousOn_finsetSum Finset.univ fun j _ =>
      ((hg.smooth i j).continuousOn.comp (hx.continuousOn.mono hsub) (fun t ht => hxU (hsub ht))).mul
        ((continuous_apply j).comp_continuousOn ((continuousOn_deriv_of_c2 hI hx).mono hsub))
  have hp'_cont : ∀ i, ContinuousOn (p' i) (Icc t₀ t₁) := fun i => by
    have h1 : ContinuousOn (fun t => ∑ j, g (x t) i j * deriv (deriv x) t j) (Icc t₀ t₁) :=
      continuousOn_finsetSum Finset.univ fun j _ =>
        ((hg.smooth i j).continuousOn.comp (hx.continuousOn.mono hsub) (fun t ht => hxU (hsub ht))).mul
          ((continuous_apply j).comp_continuousOn ((continuousOn_deriv2_of_c2 hI hx).mono hsub))
    have h2 : ContinuousOn
        (fun t => ∑ a, ∑ b, pd a (fun y => g y i b) (x t) * deriv x t a * deriv x t b) (Icc t₀ t₁) :=
      continuousOn_finsetSum Finset.univ fun a _ =>
        continuousOn_finsetSum Finset.univ fun b _ =>
          (((continuousOn_pd hU (hg.smooth i b) a).comp (hx.continuousOn.mono hsub)
              (fun t ht => hxU (hsub ht))).mul
            ((continuous_apply a).comp_continuousOn ((continuousOn_deriv_of_c2 hI hx).mono hsub))).mul
            ((continuous_apply b).comp_continuousOn ((continuousOn_deriv_of_c2 hI hx).mono hsub))
    exact h1.add h2
  have hw_cont : ∀ i, ContinuousOn (w i) (Icc t₀ t₁) := fun i => by
    have h1 : ContinuousOn
        (fun t => (1 / 2) * ∑ a, ∑ b, pd i (fun y => g y a b) (x t) * deriv x t a * deriv x t b)
        (Icc t₀ t₁) :=
      continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun a _ =>
        continuousOn_finsetSum Finset.univ fun b _ =>
          (((continuousOn_pd hU (hg.smooth a b) i).comp (hx.continuousOn.mono hsub)
              (fun t ht => hxU (hsub ht))).mul
            ((continuous_apply a).comp_continuousOn ((continuousOn_deriv_of_c2 hI hx).mono hsub))).mul
            ((continuous_apply b).comp_continuousOn ((continuousOn_deriv_of_c2 hI hx).mono hsub)))
    have h2 : ContinuousOn (fun t => pd i V (x t)) (Icc t₀ t₁) :=
      (continuousOn_pd hU hV i).comp (hx.continuousOn.mono hsub) (fun t ht => hxU (hsub ht))
    exact h1.sub h2
  have hibp : ∀ i, ∫ t in t₀..t₁, p i t * deriv η t i = -∫ t in t₀..t₁, p' i t * η t i := by
    intro i
    have hu : ∀ t ∈ uIcc t₀ t₁, HasDerivAt (p i) (p' i t) t := by
      intro t ht
      rw [uIcc_of_le ht₀₁.le] at ht
      exact hasDerivAt_momentum hU hg hI hx hxU (hsub ht) i
    have hv : ∀ t ∈ uIcc t₀ t₁, HasDerivAt (fun s => η s i) (deriv η t i) t := fun t _ =>
      hasDerivAt_pi.mp ((hη.differentiable cinf_ne_zero t).hasDerivAt) i
    have hu' : IntervalIntegrable (p' i) volume t₀ t₁ :=
      (hp'_cont i).intervalIntegrable_of_Icc ht₀₁.le
    have hv' : IntervalIntegrable (fun t => deriv η t i) volume t₀ t₁ :=
      ((continuous_apply i).comp hdη_cont).continuousOn.intervalIntegrable_of_Icc ht₀₁.le
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    simp only [hη₀, hη₁, Pi.zero_apply, mul_zero, sub_self, zero_sub] at h
    exact h
  have h1_int : ∀ i ∈ (Finset.univ : Finset ι),
      IntervalIntegrable (fun t => p i t * deriv η t i) volume t₀ t₁ := fun i _ =>
    ((hp_cont i).mul ((continuous_apply i).comp hdη_cont).continuousOn).intervalIntegrable_of_Icc ht₀₁.le
  have h2_int : ∀ i ∈ (Finset.univ : Finset ι),
      IntervalIntegrable (fun t => w i t * η t i) volume t₀ t₁ := fun i _ =>
    ((hw_cont i).mul ((continuous_apply i).comp hη_cont).continuousOn).intervalIntegrable_of_Icc ht₀₁.le
  have h3_int : ∀ i ∈ (Finset.univ : Finset ι),
      IntervalIntegrable (fun t => p' i t * η t i) volume t₀ t₁ := fun i _ =>
    ((hp'_cont i).mul ((continuous_apply i).comp hη_cont).continuousOn).intervalIntegrable_of_Icc ht₀₁.le
  have h4_int : ∀ i ∈ (Finset.univ : Finset ι),
      IntervalIntegrable (fun t => covEL g V x i t * η t i) volume t₀ t₁ := fun i _ =>
    (((continuousOn_covEL hU hg hV hI hx hxU i).mono hsub).mul
      ((continuous_apply i).comp hη_cont).continuousOn).intervalIntegrable_of_Icc ht₀₁.le
  calc
    -∫ t in t₀..t₁, ∑ i, covEL g V x i t * η t i
      = -∑ i, ∫ t in t₀..t₁, covEL g V x i t * η t i := by
        rw [intervalIntegral.integral_finsetSum h4_int]
    _ = ∑ i, (-(∫ t in t₀..t₁, p' i t * η t i) + ∫ t in t₀..t₁, w i t * η t i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hce : (fun t => covEL g V x i t * η t i) =
            (fun t => p' i t * η t i - w i t * η t i) := by
          funext t
          simp only [covEL, covGeod, p', w]
          ring
        rw [hce, intervalIntegral.integral_sub (h3_int i (Finset.mem_univ i))
          (h2_int i (Finset.mem_univ i))]
        ring
    _ = (∑ i, ∫ t in t₀..t₁, p i t * deriv η t i) + (∑ i, ∫ t in t₀..t₁, w i t * η t i) := by
        rw [Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => (hibp i).symm
    _ = (∫ t in t₀..t₁, ∑ i, p i t * deriv η t i) + (∫ t in t₀..t₁, ∑ i, w i t * η t i) := by
        rw [intervalIntegral.integral_finsetSum h1_int, intervalIntegral.integral_finsetSum h2_int]
    _ = ∫ t in t₀..t₁, ((∑ i, p i t * deriv η t i) + (∑ i, w i t * η t i)) := by
        have h1s : IntervalIntegrable (fun t => ∑ i, p i t * deriv η t i) volume t₀ t₁ :=
          (continuousOn_finsetSum Finset.univ fun i _ =>
            (hp_cont i).mul ((continuous_apply i).comp hdη_cont).continuousOn).intervalIntegrable_of_Icc ht₀₁.le
        have h2s : IntervalIntegrable (fun t => ∑ i, w i t * η t i) volume t₀ t₁ :=
          (continuousOn_finsetSum Finset.univ fun i _ =>
            (hw_cont i).mul ((continuous_apply i).comp hη_cont).continuousOn).intervalIntegrable_of_Icc ht₀₁.le
        exact (intervalIntegral.integral_add h1s h2s).symm
    _ = ∫ t in t₀..t₁, fvL' g V x η 0 t :=
        intervalIntegral.integral_congr fun t ht => (hL'0_eq t ht).symm

private lemma first_variation {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hU : IsOpen U) (hg : IsMetric g U) (hV : ContDiffOn ℝ CInf V U)
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) (hxU : MapsTo x I U)
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁) (hsub : Icc t₀ t₁ ⊆ I)
    {η : ℝ → ι → ℝ} (hη : ContDiff ℝ CInf η) (hη₀ : η t₀ = 0) (hη₁ : η t₁ = 0) :
    HasDerivAt (fun ε : ℝ => action g V t₀ t₁ (fun t => x t + ε • η t))
      (-∫ t in t₀..t₁, ∑ i, covEL g V x i t * η t i) 0 :=
  (first_variation_leibniz hU hg hV hI hx hxU ht₀₁ hsub hη).congr_deriv
    (first_variation_ibp hU hg hV hI hx hxU ht₀₁ hsub hη hη₀ hη₁).symm

private lemma fundamental_lemma_calc_var {ι : Type} [Fintype ι] [DecidableEq ι]
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁) {f : ι → ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (f i) (Icc t₀ t₁))
    (hint : ∀ η : ℝ → ι → ℝ, ContDiff ℝ CInf η → η t₀ = 0 → η t₁ = 0 →
      ∫ t in t₀..t₁, ∑ i, f i t * η t i = 0) :
    ∀ t ∈ Icc t₀ t₁, ∀ i, f i t = 0 := by
  have hoo : ∀ c ∈ Ioo t₀ t₁, ∀ i, f i c = 0 := by
    intro c hc i
    by_contra hne
    let s : ℝ := if 0 < f i c then 1 else -1
    have hpos : 0 < s * f i c := by
      simp only [s]
      split_ifs with h
      · linarith
      · have hlt : f i c < 0 := lt_of_le_of_ne (not_lt.mp h) hne
        linarith
    have hcont_c : ContinuousAt (fun t => s * f i t) c :=
      continuousAt_const.mul ((hf i).continuousAt (Icc_mem_nhds hc.1 hc.2))
    have hball_mem : {t | 0 < s * f i t} ∈ nhds c :=
      (isOpen_lt continuous_const continuous_id).mem_nhds hpos |> hcont_c.preimage_mem_nhds
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.mp hball_mem
    let r : ℝ := min r₁ (min (c - t₀) (t₁ - c))
    have hr_pos : 0 < r := lt_min hr₁_pos (lt_min (sub_pos.mpr hc.1) (sub_pos.mpr hc.2))
    let φ : ContDiffBump c := ⟨r / 2, r, by linarith, by linarith⟩
    let η : ℝ → ι → ℝ := fun t => (s * φ t) • Pi.single i 1
    have hη_smooth : ContDiff ℝ CInf η :=
      (contDiff_const.mul φ.contDiff).smul contDiff_const
    have hr_le_t₀ : r ≤ dist t₀ c := by
      have h1 : r ≤ c - t₀ := (min_le_right _ _).trans (min_le_left _ _)
      rw [Real.dist_eq, abs_of_neg (by linarith [hc.1])]
      linarith
    have hr_le_t₁ : r ≤ dist t₁ c := by
      have h1 : r ≤ t₁ - c := (min_le_right _ _).trans (min_le_right _ _)
      rw [Real.dist_eq, abs_of_pos (by linarith [hc.2])]
      linarith
    have hη₀ : η t₀ = 0 := by
      simp only [η, φ.zero_of_le_dist hr_le_t₀, mul_zero, zero_smul]
    have hη₁ : η t₁ = 0 := by
      simp only [η, φ.zero_of_le_dist hr_le_t₁, mul_zero, zero_smul]
    have hzero := hint η hη_smooth hη₀ hη₁
    have hsum_eq : (fun t => ∑ j, f j t * η t j) = (fun t => s * f i t * φ t) := by
      funext t
      have h1 : ∀ j, f j t * η t j = if j = i then s * f i t * φ t else 0 := by
        intro j
        simp only [η, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs with hj
        · subst hj; ring
        · ring
      simp_rw [h1]
      simp
    rw [hsum_eq] at hzero
    have hpos_int : 0 < ∫ t in t₀..t₁, s * f i t * φ t := by
      refine intervalIntegral.integral_pos ht₀₁ ?_ ?_ ?_
      · exact (continuousOn_const.mul (hf i)).mul φ.continuous.continuousOn
      · intro t _
        by_cases hball : t ∈ Metric.ball c r
        · have ht1 : t ∈ Metric.ball c r₁ :=
            Metric.ball_subset_ball (min_le_left _ _) hball
          exact mul_nonneg (le_of_lt (hr₁ ht1)) φ.nonneg
        · have hle : r ≤ dist t c := not_lt.mp hball
          rw [φ.zero_of_le_dist hle, mul_zero]
      · refine ⟨c, ⟨hc.1.le, hc.2.le⟩, mul_pos hpos ?_⟩
        exact φ.pos_of_mem_ball (Metric.mem_ball_self hr_pos)
    linarith
  intro t ht i
  have hcl : t ∈ closure (Ioo t₀ t₁) := by
    rw [closure_Ioo ht₀₁.ne]
    exact ht
  haveI : (nhdsWithin t (Ioo t₀ t₁)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend1 : Tendsto (f i) (nhdsWithin t (Ioo t₀ t₁)) (nhds (f i t)) :=
    ((hf i t ht).mono Ioo_subset_Icc_self).tendsto
  have htend2 : Tendsto (f i) (nhdsWithin t (Ioo t₀ t₁)) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    exact eventually_nhdsWithin_of_forall fun s hs => (hoo s hs i).symm
  exact tendsto_nhds_unique htend1 htend2

private lemma part1_bvp {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    {R : (ι → ℝ) → (ι → ℝ) → ℝ} {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hU : IsOpen U) (hg : IsMetric g U) (hV : ContDiffOn ℝ CInf V U)
    (hR : ContDiffOn ℝ CInf (fun p : (ι → ℝ) × (ι → ℝ) => R p.1 p.2) (U ×ˢ univ))
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) (hxU : MapsTo x I U)
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁) (hsub : Icc t₀ t₁ ⊆ I) :
    (∀ t ∈ Icc t₀ t₁, Equation3 g V R x t) ↔
      ∀ η : ℝ → ι → ℝ, ContDiff ℝ CInf η → η t₀ = 0 → η t₁ = 0 →
        HasDerivAt (fun ε : ℝ => action g V t₀ t₁ (fun t => x t + ε • η t))
          (∫ t in t₀..t₁, ∑ i, pd i (R (x t)) (deriv x t) * η t i) 0 := by
  constructor
  · intro heq η hη hη₀ hη₁
    have hfv := first_variation hU hg hV hI hx hxU ht₀₁ hsub hη hη₀ hη₁
    refine hfv.congr_deriv ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le ht₀₁.le] at ht
    have hcov := (equation3_iff_covEL g V R x t
      (isUnit_det_of_posDef (hg.posDef (x t) (hxU (hsub ht))))).mp (heq t ht)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : covEL g V x i t = -pd i (R (x t)) (deriv x t) := by linarith [hcov i]
    rw [hi]
    ring
  · intro hvar
    have hzero : ∀ t ∈ Icc t₀ t₁, ∀ i, covEL g V x i t + pd i (R (x t)) (deriv x t) = 0 := by
      refine fundamental_lemma_calc_var ht₀₁
        (f := fun i t => covEL g V x i t + pd i (R (x t)) (deriv x t)) ?_ ?_
      · intro i
        exact ((continuousOn_covEL hU hg hV hI hx hxU i).add
          (continuousOn_pd_R hU hR hI hx hxU i)).mono hsub
      · intro η hη hη₀ hη₁
        have h1 := first_variation hU hg hV hI hx hxU ht₀₁ hsub hη hη₀ hη₁
        have h2 := hvar η hη hη₀ hη₁
        have heq := h1.unique h2
        have hint1 : IntervalIntegrable (fun t => ∑ i, covEL g V x i t * η t i) volume t₀ t₁ :=
          (continuousOn_finsetSum Finset.univ fun i _ =>
            ((continuousOn_covEL hU hg hV hI hx hxU i).mono hsub).mul
              ((continuous_apply i).comp hη.continuous).continuousOn).intervalIntegrable_of_Icc ht₀₁.le
        have hint2 : IntervalIntegrable
            (fun t => ∑ i, pd i (R (x t)) (deriv x t) * η t i) volume t₀ t₁ :=
          (continuousOn_finsetSum Finset.univ fun i _ =>
            ((continuousOn_pd_R hU hR hI hx hxU i).mono hsub).mul
              ((continuous_apply i).comp hη.continuous).continuousOn).intervalIntegrable_of_Icc ht₀₁.le
        have hsum :
            ∫ t in t₀..t₁, ∑ i, (covEL g V x i t + pd i (R (x t)) (deriv x t)) * η t i =
              (∫ t in t₀..t₁, ∑ i, covEL g V x i t * η t i) +
              (∫ t in t₀..t₁, ∑ i, pd i (R (x t)) (deriv x t) * η t i) := by
          rw [← intervalIntegral.integral_add hint1 hint2]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith
    intro t ht
    rw [equation3_iff_covEL g V R x t (isUnit_det_of_posDef (hg.posDef (x t) (hxU (hsub ht))))]
    exact hzero t ht

private lemma part2_bvp {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hU : IsOpen U) (hg : IsMetric g U) (hV : ContDiffOn ℝ CInf V U)
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) (hxU : MapsTo x I U)
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁) (hsub : Icc t₀ t₁ ⊆ I) :
    (∀ t ∈ Icc t₀ t₁, Equation2 g V x t) ↔
      ∀ η : ℝ → ι → ℝ, ContDiff ℝ CInf η → η t₀ = 0 → η t₁ = 0 →
        HasDerivAt (fun ε : ℝ => action g V t₀ t₁ (fun t => x t + ε • η t)) 0 0 := by
  have h1 := part1_bvp hU hg hV (R := fun _ _ => (0 : ℝ)) contDiffOn_const hI hx hxU ht₀₁ hsub
  have hpd0 : ∀ (v : ι → ℝ) (i : ι), pd i (fun _ => (0 : ℝ)) v = 0 := fun v i => by
    simp [pd]
  have heq_iff : ∀ t, Equation2 g V x t ↔ Equation3 g V (fun _ _ => 0) x t := fun t => by
    simp only [Equation2, Equation3, Equation, hpd0, add_zero]
  have hint0 : ∀ η : ℝ → ι → ℝ,
      ∫ t in t₀..t₁, ∑ i, pd i (fun _ => (0 : ℝ)) (deriv x t) * η t i = 0 := fun η => by
    simp [hpd0]
  simp only [heq_iff, hint0] at h1 ⊢
  exact h1

/-! ### Section 5: Jacobi metric (Part 4) -/

private lemma part4_isMetric {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    (hg : IsMetric g U) (hV : ContDiffOn ℝ CInf V U) (e : ℝ) :
    IsMetric (jacobi g V e) {p ∈ U | V p < e} where
  smooth i j := by
    have hsub : {p ∈ U | V p < e} ⊆ U := fun _ hp => hp.1
    have hlam : ContDiffOn ℝ CInf (fun p => 2 * (e - V p)) {p ∈ U | V p < e} :=
      contDiffOn_const.mul (contDiffOn_const.sub (hV.mono hsub))
    simpa [jacobi, Matrix.smul_apply, smul_eq_mul] using
      hlam.mul ((hg.smooth i j).mono hsub)
  posDef p hp :=
    (hg.posDef p hp.1).smul (by linarith [hp.2])

private lemma part4_equiv {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hU : IsOpen U) (hg : IsMetric g U) (hV : ContDiffOn ℝ CInf V U)
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) (hxU : MapsTo x I U)
    (e : ℝ) (hVlt : ∀ t ∈ I, V (x t) < e)
    (hE : ∀ t ∈ I, kinetic g (x t) (deriv x t) + V (x t) = e)
    (s : ℝ → ℝ) (J : Set ℝ) (y : ℝ → ι → ℝ)
    (hs : ∀ t ∈ I, HasDerivAt s (2 * (e - V (x t))) t)
    (hJ : IsOpen J) (hsJ : MapsTo s I J) (hy : ContDiffOn ℝ 2 y J)
    (hyx : ∀ t ∈ I, y (s t) = x t) :
    ∀ t ∈ I, Equation2 g V x t ↔ Equation1 (jacobi g V e) y (s t) := by
  have hjac_m := part4_isMetric hg hV e
  -- First derivative relation on I
  have hdy_eq : ∀ τ ∈ I, deriv x τ = (2 * (e - V (x τ))) • deriv y (s τ) := by
    intro τ hτ
    have hcomp : HasDerivAt (y ∘ s) ((2 * (e - V (x τ))) • deriv y (s τ)) τ :=
      (hasDerivAt_of_c2 hJ hy (hsJ hτ)).scomp τ (hs τ hτ)
    have hev : (y ∘ s) =ᶠ[nhds τ] x :=
      Filter.eventually_of_mem (hI.mem_nhds hτ) fun u hu => hyx u hu
    exact ((hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_of_c2 hI hx hτ)).symm
  intro t ht
  set lam : ℝ := 2 * (e - V (x t)) with hlam_def
  have hlam_pos : 0 < lam := by linarith [hVlt t ht]
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  -- Second derivative relation at t
  have hddy_eq :
      deriv (deriv x) t =
        (-2 * ∑ a, pd a V (x t) * deriv x t a) • deriv y (s t)
          + lam • (lam • deriv (deriv y) (s t)) := by
    have hlam_d : HasDerivAt (fun τ => 2 * (e - V (x τ)))
        (-2 * ∑ a, pd a V (x t) * deriv x t a) t := by
      have hVt := hasDerivAt_comp_pd
        (differentiableAt_of_contDiffOn hU hV (hxU ht)) (hasDerivAt_of_c2 hI hx ht)
      have hsub := (hasDerivAt_const t e).sub hVt
      simpa [mul_neg, neg_mul] using hsub.const_mul 2
    have hdys_d : HasDerivAt (deriv y ∘ s) (lam • deriv (deriv y) (s t)) t :=
      (hasDerivAt_deriv_of_c2 hJ hy (hsJ ht)).scomp t (hs t ht)
    have hprod : HasDerivAt (fun τ => (2 * (e - V (x τ))) • deriv y (s τ))
        ((-2 * ∑ a, pd a V (x t) * deriv x t a) • deriv y (s t)
          + lam • (lam • deriv (deriv y) (s t))) t :=
      (hlam_d.smul hdys_d).congr_deriv (add_comm _ _)
    have hev : (fun τ => (2 * (e - V (x τ))) • deriv y (s τ)) =ᶠ[nhds t] deriv x :=
      Filter.eventually_of_mem (hI.mem_nhds ht) fun τ hτ => (hdy_eq τ hτ).symm
    exact ((hprod.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_deriv_of_c2 hI hx ht)).symm
  have hdy_coord : ∀ a, deriv y (s t) a = lam⁻¹ * deriv x t a := by
    intro a
    have h := congrFun (hdy_eq t ht) a
    simp only [Pi.smul_apply, smul_eq_mul, ← hlam_def] at h
    field_simp [hlam_ne]
    linarith
  have hddy_coord : ∀ j,
      lam * (lam * deriv (deriv y) (s t) j) =
        deriv (deriv x) t j + 2 * lam⁻¹ * (∑ a, pd a V (x t) * deriv x t a) * deriv x t j := by
    intro j
    have h := congrFun hddy_eq j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [hdy_coord j] at h
    linarith
  -- Partial derivatives of jacobi g V e at x t
  have hpd_jac : ∀ c a b,
      pd c (fun p => jacobi g V e p a b) (x t) =
        (-2 * pd c V (x t)) * g (x t) a b + lam * pd c (fun p => g p a b) (x t) := by
    intro c a b
    have hV_d : DifferentiableAt ℝ V (x t) := differentiableAt_of_contDiffOn hU hV (hxU ht)
    have hg_d : DifferentiableAt ℝ (fun p => g p a b) (x t) :=
      differentiableAt_of_contDiffOn hU (hg.smooth a b) (hxU ht)
    have hlam_f : HasFDerivAt (fun p => 2 * (e - V p))
        ((-2 : ℝ) • fderiv ℝ V (x t)) (x t) := by
      have h1 : HasFDerivAt (fun p => e - V p) (-(fderiv ℝ V (x t))) (x t) := by
        have h := (hasFDerivAt_const e (x t)).sub hV_d.hasFDerivAt
        rwa [zero_sub] at h
      have h2 := h1.const_mul 2
      have h3 : (2 : ℝ) • -(fderiv ℝ V (x t)) = (-2 : ℝ) • fderiv ℝ V (x t) := by
        rw [smul_neg, ← neg_smul]
      rwa [h3] at h2
    have hmul := hlam_f.mul hg_d.hasFDerivAt
    have heq := congrFun (congrArg DFunLike.coe hmul.fderiv) (Pi.single c 1)
    simp only [jacobi, Matrix.smul_apply, smul_eq_mul]
    simp only [add_apply, smul_apply, smul_eq_mul] at heq
    change (fderiv ℝ ((fun p => 2 * (e - V p)) * fun p => g p a b) (x t)) (Pi.single c 1) = _
    rw [heq]
    simp only [pd, hlam_def]
    ring
  -- Energy identity: ∑ a, ∑ b, g (x t) a b * x' a * x' b = lam
  have henergy : ∑ a, ∑ b, g (x t) a b * deriv x t a * deriv x t b = lam := by
    have h := hE t ht
    simp only [kinetic] at h
    linarith
  -- Relate covGeod (jacobi g V e) y (s t) and covEL g V x t
  have hcov_rel : ∀ i, lam * covGeod (jacobi g V e) y i (s t) = covEL g V x i t := by
    intro i
    simp only [covGeod, hyx t ht]
    have ht1 :
        lam * ∑ j, jacobi g V e (x t) i j * deriv (deriv y) (s t) j =
          ∑ j, g (x t) i j * deriv (deriv x) t j
            + 2 * lam⁻¹ * (∑ a, pd a V (x t) * deriv x t a) *
                (∑ j, g (x t) i j * deriv x t j) := by
      calc
        lam * ∑ j, jacobi g V e (x t) i j * deriv (deriv y) (s t) j
          = ∑ j, g (x t) i j * (lam * (lam * deriv (deriv y) (s t) j)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [jacobi, Matrix.smul_apply, smul_eq_mul, ← hlam_def]
            ring
        _ = ∑ j, g (x t) i j *
              (deriv (deriv x) t j
                + 2 * lam⁻¹ * (∑ a, pd a V (x t) * deriv x t a) * deriv x t j) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hddy_coord j]
        _ = ∑ j, g (x t) i j * deriv (deriv x) t j
              + 2 * lam⁻¹ * (∑ a, pd a V (x t) * deriv x t a) *
                  (∑ j, g (x t) i j * deriv x t j) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => by ring
    have ht2 :
        lam * ∑ a, ∑ b, pd a (fun p => jacobi g V e p i b) (x t) *
            deriv y (s t) a * deriv y (s t) b =
          -2 * lam⁻¹ * (∑ a, pd a V (x t) * deriv x t a) *
              (∑ b, g (x t) i b * deriv x t b)
            + ∑ a, ∑ b, pd a (fun p => g p i b) (x t) * deriv x t a * deriv x t b := by
      calc
        lam * ∑ a, ∑ b, pd a (fun p => jacobi g V e p i b) (x t) *
            deriv y (s t) a * deriv y (s t) b
          = ∑ a, ∑ b,
              ((-2 * lam⁻¹) * (pd a V (x t) * deriv x t a) * (g (x t) i b * deriv x t b)
                + pd a (fun p => g p i b) (x t) * deriv x t a * deriv x t b) := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [hpd_jac a i b, hdy_coord a, hdy_coord b]
            field_simp [hlam_ne]
        _ = -2 * lam⁻¹ * (∑ a, pd a V (x t) * deriv x t a) *
              (∑ b, g (x t) i b * deriv x t b)
            + ∑ a, ∑ b, pd a (fun p => g p i b) (x t) * deriv x t a * deriv x t b := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            rw [mul_assoc (-2 * lam⁻¹), Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
    have ht3 :
        lam * ((1 / 2) * ∑ a, ∑ b, pd i (fun p => jacobi g V e p a b) (x t) *
            deriv y (s t) a * deriv y (s t) b) =
          -pd i V (x t)
            + (1 / 2) * ∑ a, ∑ b, pd i (fun p => g p a b) (x t) * deriv x t a * deriv x t b := by
      calc
        lam * ((1 / 2) * ∑ a, ∑ b, pd i (fun p => jacobi g V e p a b) (x t) *
            deriv y (s t) a * deriv y (s t) b)
          = ∑ a, ∑ b,
              ((-lam⁻¹ * pd i V (x t)) * (g (x t) a b * deriv x t a * deriv x t b)
                + (1 / 2) * (pd i (fun p => g p a b) (x t) * deriv x t a * deriv x t b)) := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [hpd_jac i a b, hdy_coord a, hdy_coord b]
            field_simp [hlam_ne]
        _ = (-lam⁻¹ * pd i V (x t)) * (∑ a, ∑ b, g (x t) a b * deriv x t a * deriv x t b)
            + (1 / 2) * ∑ a, ∑ b, pd i (fun p => g p a b) (x t) * deriv x t a * deriv x t b := by
            simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = -pd i V (x t)
            + (1 / 2) * ∑ a, ∑ b, pd i (fun p => g p a b) (x t) * deriv x t a * deriv x t b := by
            rw [henergy]
            field_simp [hlam_ne]
    rw [mul_sub, mul_add, ht1, ht2, ht3, covEL, covGeod]
    ring
  rw [equation2_iff_covEL g V x t (isUnit_det_of_posDef (hg.posDef (x t) (hxU ht)))]
  rw [equation1_iff_covGeod (jacobi g V e) y (s t)
    (by rw [hyx t ht]; exact isUnit_det_of_posDef (hjac_m.posDef (x t) ⟨hxU ht, hVlt t ht⟩))]
  refine forall_congr' fun i => ?_
  rw [← hcov_rel i, mul_eq_zero]
  simp [hlam_ne]

private lemma part4_exists {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {V : (ι → ℝ) → ℝ} {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hV : ContDiffOn ℝ CInf V U)
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) (hxU : MapsTo x I U)
    (e : ℝ) (hVlt : ∀ t ∈ I, V (x t) < e) (hord : I.OrdConnected) :
    ∃ (s : ℝ → ℝ) (y : ℝ → ι → ℝ),
      (∀ t ∈ I, HasDerivAt s (2 * (e - V (x t))) t) ∧
      IsOpen (s '' I) ∧ ContDiffOn ℝ 2 y (s '' I) ∧ ∀ t ∈ I, y (s t) = x t := by
  by_cases hI_empty : I = ∅
  · subst hI_empty
    exact ⟨id, x, fun _ h => h.elim, by simp, by simp, fun _ h => h.elim⟩
  · obtain ⟨t₀, ht₀⟩ := Set.nonempty_iff_ne_empty.mpr hI_empty
    let f : ℝ → ℝ := fun τ => 2 * (e - V (x τ))
    have hf_c1 : ContDiffOn ℝ 1 f I :=
      contDiffOn_const.mul (contDiffOn_const.sub
        ((hV.of_le one_le_cinf).comp (hx.of_le one_le_two) hxU))
    have hf_cont : ContinuousOn f I := hf_c1.continuousOn
    let s : ℝ → ℝ := fun t => ∫ τ in t₀..t, f τ
    have hs_deriv : ∀ t ∈ I, HasDerivAt s (f t) t := by
      intro t ht
      have huicc : uIcc t₀ t ⊆ I := hord.uIcc_subset ht₀ ht
      have hint : IntervalIntegrable f volume t₀ t :=
        (hf_cont.mono huicc).intervalIntegrable
      have hmeas : StronglyMeasurableAtFilter f (nhds t) volume :=
        hf_cont.stronglyMeasurableAtFilter hI t ht
      have hct : ContinuousAt f t := hf_cont.continuousAt (hI.mem_nhds ht)
      exact intervalIntegral.integral_hasDerivAt_right hint hmeas hct
    have hs_c2 : ContDiffOn ℝ 2 s I := by
      rw [← one_add_one_eq_two, contDiffOn_succ_iff_deriv_of_isOpen hI]
      refine ⟨fun t ht => (hs_deriv t ht).differentiableAt.differentiableWithinAt,
        fun h => absurd h one_ne_top, ?_⟩
      exact hf_c1.congr fun t ht => (hs_deriv t ht).deriv
    have hs_strictMono : StrictMonoOn s I := by
      refine strictMonoOn_of_deriv_pos hord.convex hs_c2.continuousOn fun t ht => ?_
      rw [hI.interior_eq] at ht
      rw [(hs_deriv t ht).deriv]
      linarith [hVlt t ht]
    have hs_inj : InjOn s I := hs_strictMono.injOn
    let inv_s : ℝ → ℝ := Function.invFunOn s I
    let y : ℝ → ι → ℝ := x ∘ inv_s
    have hleft : ∀ t ∈ I, inv_s (s t) = t := hs_inj.leftInvOn_invFunOn
    have hyx : ∀ t ∈ I, y (s t) = x t := fun t ht => congrArg x (hleft t ht)
    have hopen : IsOpen (s '' I) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨t, ht, rfl⟩
      have hpos : f t ≠ 0 := by
        simp only [f]
        linarith [hVlt t ht]
      have hstrict : HasStrictDerivAt s (f t) t :=
        (hs_c2.contDiffAt (hI.mem_nhds ht)).hasStrictDerivAt' (hs_deriv t ht) two_ne_zero
      rw [← hstrict.map_nhds_eq hpos]
      exact Filter.image_mem_map (hI.mem_nhds ht)
    have hy_c2 : ContDiffOn ℝ 2 y (s '' I) := by
      rintro _ ⟨t, ht, rfl⟩
      have hpos : f t ≠ 0 := by
        simp only [f]
        linarith [hVlt t ht]
      have hs_at : ContDiffAt ℝ 2 s t := hs_c2.contDiffAt (hI.mem_nhds ht)
      have hfeq := (hs_deriv t ht).hasFDerivAt_equiv hpos
      have hloc_c2 : ContDiffAt ℝ 2 (hs_at.localInverse hfeq two_ne_zero) (s t) :=
        hs_at.to_localInverse hfeq two_ne_zero
      have hev_left : ∀ᶠ τ in nhds t, inv_s (s τ) = τ :=
        Filter.eventually_of_mem (hI.mem_nhds ht) hleft
      have hev_inv : inv_s =ᶠ[nhds (s t)] hs_at.localInverse hfeq two_ne_zero :=
        (hs_at.hasStrictFDerivAt' hfeq two_ne_zero).localInverse_unique hev_left
      have hinv_c2 : ContDiffAt ℝ 2 inv_s (s t) :=
        hloc_c2.congr_of_eventuallyEq hev_inv
      have hx_at : ContDiffAt ℝ 2 x (inv_s (s t)) := by
        rw [hleft t ht]
        exact hx.contDiffAt (hI.mem_nhds ht)
      exact (hx_at.comp (s t) hinv_c2).contDiffWithinAt
    exact ⟨s, y, hs_deriv, hopen, hy_c2, hyx⟩

/-! ### Section 6: Eisenhart-Duval lift (Part 5) -/

private def projInlCLM {ι : Type} [Fintype ι] [DecidableEq ι] :
    (ι ⊕ Fin 2 → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (Sum.inl i)

private def projInr0CLM {ι : Type} [Fintype ι] [DecidableEq ι] :
    (ι ⊕ Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (Sum.inr (0 : Fin 2))

private lemma projInlCLM_apply {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι ⊕ Fin 2 → ℝ) :
    projInlCLM z = z ∘ Sum.inl := by
  funext i
  rfl

private lemma projInlCLM_single_inl {ι : Type} [Fintype ι] [DecidableEq ι] (k : ι) :
    projInlCLM (Pi.single (Sum.inl k) (1 : ℝ)) = Pi.single k (1 : ℝ) := by
  funext j
  simp [projInlCLM, Pi.single_apply]

private lemma projInlCLM_single_inr {ι : Type} [Fintype ι] [DecidableEq ι] (m : Fin 2) :
    projInlCLM (Pi.single (Sum.inr m) (1 : ℝ) : ι ⊕ Fin 2 → ℝ) = 0 := by
  funext j
  simp [projInlCLM, Pi.single_apply]

private lemma projInr0CLM_single_inl {ι : Type} [Fintype ι] [DecidableEq ι] (k : ι) :
    projInr0CLM (Pi.single (Sum.inl k) (1 : ℝ)) = 0 := by
  simp [projInr0CLM, Pi.single_apply]

private lemma projInr0CLM_single_inr0 {ι : Type} [Fintype ι] [DecidableEq ι] :
    projInr0CLM (Pi.single (Sum.inr (0 : Fin 2)) (1 : ℝ) : ι ⊕ Fin 2 → ℝ) = 1 := by
  simp [projInr0CLM, Pi.single_apply]

private lemma projInr0CLM_single_inr1 {ι : Type} [Fintype ι] [DecidableEq ι] :
    projInr0CLM (Pi.single (Sum.inr (1 : Fin 2)) (1 : ℝ) : ι ⊕ Fin 2 → ℝ) = 0 := by
  simp [projInr0CLM, Pi.single_apply]

private lemma lift_inl_inl {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (c : ℝ)
    (z : ι ⊕ Fin 2 → ℝ) (i j : ι) :
    lift g V c z (.inl i) (.inl j) = Real.exp (c * z (.inr 0)) * g (z ∘ Sum.inl) i j := by
  simp [lift]

private lemma lift_inl_inr {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (c : ℝ)
    (z : ι ⊕ Fin 2 → ℝ) (i : ι) (k : Fin 2) :
    lift g V c z (.inl i) (.inr k) = 0 := by
  simp [lift]

private lemma lift_inr_inl {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (c : ℝ)
    (z : ι ⊕ Fin 2 → ℝ) (k : Fin 2) (j : ι) :
    lift g V c z (.inr k) (.inl j) = 0 := by
  simp [lift]

private lemma lift_inr0_inr0 {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (c : ℝ)
    (z : ι ⊕ Fin 2 → ℝ) :
    lift g V c z (.inr 0) (.inr 0) =
      -(2 * Real.exp (c * z (.inr 0)) * V (z ∘ Sum.inl)) := by
  simp [lift]

private lemma lift_inr0_inr1 {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (c : ℝ)
    (z : ι ⊕ Fin 2 → ℝ) :
    lift g V c z (.inr 0) (.inr 1) = 1 := by
  simp [lift]

private lemma lift_inr1_inr0 {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (c : ℝ)
    (z : ι ⊕ Fin 2 → ℝ) :
    lift g V c z (.inr 1) (.inr 0) = 1 := by
  simp [lift]

private lemma lift_inr1_inr1 {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (V : (ι → ℝ) → ℝ) (c : ℝ)
    (z : ι ⊕ Fin 2 → ℝ) :
    lift g V c z (.inr 1) (.inr 1) = 0 := by
  simp [lift]

private lemma part5_isPseudoMetric {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    (hg : IsMetric g U) (hV : ContDiffOn ℝ CInf V U) (c : ℝ) :
    IsPseudoMetric (lift g V c) {z | z ∘ Sum.inl ∈ U} where
  smooth a b := by
    have hexp : ContDiffOn ℝ CInf (fun z : ι ⊕ Fin 2 → ℝ => Real.exp (c * z (.inr 0)))
        {z | z ∘ Sum.inl ∈ U} := by
      have h0 : ContDiff ℝ CInf (fun z : ι ⊕ Fin 2 → ℝ => z (.inr 0)) :=
        (projInr0CLM (ι := ι)).contDiff
      exact (contDiff_const.mul h0).exp.contDiffOn
    have hpinl : ContDiffOn ℝ CInf (fun z : ι ⊕ Fin 2 → ℝ => z ∘ Sum.inl)
        {z | z ∘ Sum.inl ∈ U} :=
      (projInlCLM (ι := ι)).contDiff.contDiffOn
    have hmaps : MapsTo (fun z : ι ⊕ Fin 2 → ℝ => z ∘ Sum.inl) {z | z ∘ Sum.inl ∈ U} U :=
      fun _ hz => hz
    rcases a with i | m <;> rcases b with j | n
    · have hfn : (fun z : ι ⊕ Fin 2 → ℝ => lift g V c z (.inl i) (.inl j)) =
          (fun z => Real.exp (c * z (.inr 0)) * g (z ∘ Sum.inl) i j) := by
        funext z; exact lift_inl_inl g V c z i j
      rw [hfn]
      exact hexp.mul ((hg.smooth i j).comp hpinl hmaps)
    · have hfn : (fun z : ι ⊕ Fin 2 → ℝ => lift g V c z (.inl i) (.inr n)) = fun _ => (0 : ℝ) := by
        funext z; exact lift_inl_inr g V c z i n
      rw [hfn]; exact contDiffOn_const
    · have hfn : (fun z : ι ⊕ Fin 2 → ℝ => lift g V c z (.inr m) (.inl j)) = fun _ => (0 : ℝ) := by
        funext z; exact lift_inr_inl g V c z m j
      rw [hfn]; exact contDiffOn_const
    · fin_cases m <;> fin_cases n
      · have hfn : (fun z : ι ⊕ Fin 2 → ℝ => lift g V c z (.inr 0) (.inr 0)) =
            (fun z => -(2 * Real.exp (c * z (.inr 0)) * V (z ∘ Sum.inl))) := by
          funext z; exact lift_inr0_inr0 g V c z
        change ContDiffOn ℝ CInf (fun z => lift g V c z (.inr 0) (.inr 0)) _
        rw [hfn]
        exact ((contDiffOn_const.mul hexp).mul (hV.comp hpinl hmaps)).neg
      · have hfn : (fun z : ι ⊕ Fin 2 → ℝ => lift g V c z (.inr 0) (.inr 1)) = fun _ => (1 : ℝ) := by
          funext z; exact lift_inr0_inr1 g V c z
        change ContDiffOn ℝ CInf (fun z => lift g V c z (.inr 0) (.inr 1)) _
        rw [hfn]; exact contDiffOn_const
      · have hfn : (fun z : ι ⊕ Fin 2 → ℝ => lift g V c z (.inr 1) (.inr 0)) = fun _ => (1 : ℝ) := by
          funext z; exact lift_inr1_inr0 g V c z
        change ContDiffOn ℝ CInf (fun z => lift g V c z (.inr 1) (.inr 0)) _
        rw [hfn]; exact contDiffOn_const
      · have hfn : (fun z : ι ⊕ Fin 2 → ℝ => lift g V c z (.inr 1) (.inr 1)) = fun _ => (0 : ℝ) := by
          funext z; exact lift_inr1_inr1 g V c z
        change ContDiffOn ℝ CInf (fun z => lift g V c z (.inr 1) (.inr 1)) _
        rw [hfn]; exact contDiffOn_const
  symm z hz := by
    rw [Matrix.IsSymm, lift, Matrix.fromBlocks_transpose, Matrix.transpose_smul,
      (isSymm_of_posDef (hg.posDef (z ∘ Sum.inl) hz)).eq, Matrix.transpose_zero]
    congr 1
    ext m n
    fin_cases m <;> fin_cases n <;> simp
  nondeg z hz := by
    let invM : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks (Real.exp (-(c * z (.inr 0))) • (g (z ∘ Sum.inl))⁻¹) 0 0
        !![0, 1; 1, 2 * Real.exp (c * z (.inr 0)) * V (z ∘ Sum.inl)]
    have hmul : lift g V c z * invM = 1 := by
      rw [lift, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      congr 1
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, one_smul,
          Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef (hg.posDef (z ∘ Sum.inl) hz))]
        simp
      · simp
      · simp
      · rw [Matrix.mul_zero, zero_add]
        ext m n
        fin_cases m <;> fin_cases n <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> try ring
    have hdet : (lift g V c z).det * invM.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨invM.det, hdet⟩

private lemma pd_exp_mul_comp {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {f : (ι → ℝ) → ℝ} {z : ι ⊕ Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f (z ∘ Sum.inl)) :
    (∀ k : ι,
      pd (Sum.inl k) (fun w : ι ⊕ Fin 2 → ℝ => Real.exp (c * w (.inr 0)) * f (w ∘ Sum.inl)) z =
        Real.exp (c * z (.inr 0)) * pd k f (z ∘ Sum.inl)) ∧
    pd (Sum.inr 0) (fun w : ι ⊕ Fin 2 → ℝ => Real.exp (c * w (.inr 0)) * f (w ∘ Sum.inl)) z =
      c * Real.exp (c * z (.inr 0)) * f (z ∘ Sum.inl) ∧
    pd (Sum.inr 1) (fun w : ι ⊕ Fin 2 → ℝ => Real.exp (c * w (.inr 0)) * f (w ∘ Sum.inl)) z = 0 := by
  have hexp_d : HasDerivAt (fun r : ℝ => Real.exp (c * r))
      (Real.exp (c * z (.inr 0)) * c) (z (.inr 0)) := by
    simpa using ((hasDerivAt_id (z (.inr 0))).const_mul c).exp
  have h1 : HasFDerivAt (fun w : ι ⊕ Fin 2 → ℝ => Real.exp (c * w (.inr 0)))
      ((Real.exp (c * z (.inr 0)) * c) • projInr0CLM) z := by
    have h := hexp_d.comp_hasFDerivAt z (projInr0CLM (ι := ι)).hasFDerivAt
    exact h
  have h2 : HasFDerivAt (fun w : ι ⊕ Fin 2 → ℝ => f (w ∘ Sum.inl))
      ((fderiv ℝ f (z ∘ Sum.inl)).comp projInlCLM) z := by
    have h := hf.hasFDerivAt.comp z projInlCLM.hasFDerivAt
    simpa only [Function.comp_def, projInlCLM_apply] using h
  have hmul := h1.mul h2
  have hfderiv := hmul.fderiv
  refine ⟨fun k => ?_, ?_, ?_⟩
  · have h := congrFun (congrArg DFunLike.coe hfderiv) (Pi.single (Sum.inl k) 1)
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, projInlCLM_single_inl,
      projInr0CLM_single_inl, mul_zero, add_zero] at h
    exact h
  · have h := congrFun (congrArg DFunLike.coe hfderiv) (Pi.single (Sum.inr 0) 1)
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, projInlCLM_single_inr, map_zero,
      mul_zero, zero_add, projInr0CLM_single_inr0, mul_one] at h
    change (fderiv ℝ ((fun w => Real.exp (c * w (.inr 0))) * fun w => f (w ∘ Sum.inl)) z)
      (Pi.single (.inr 0) 1) = _
    rw [h]
    ring
  · have h := congrFun (congrArg DFunLike.coe hfderiv) (Pi.single (Sum.inr 1) 1)
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, projInlCLM_single_inr, map_zero,
      mul_zero, zero_add, projInr0CLM_single_inr1] at h
    exact h

private lemma pd_c_kinetic {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → Matrix ι ι ℝ) (p v : ι → ℝ) (hsymm : (g p).IsSymm) (c : ℝ) (i : ι) :
    pd i (fun w => c * kinetic g p w) v = c * ∑ j, g p i j * v j := by
  have hterm : ∀ a b : ι,
      HasFDerivAt (fun w : ι → ℝ => g p a b * w a * w b)
        ((g p a b * v a) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) b
          + v b • ((g p a b) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a)) v := fun a b => by
    have ha : HasFDerivAt (fun w : ι → ℝ => g p a b * w a)
        ((g p a b) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a) v :=
      (hasFDerivAt_apply a v).const_mul (g p a b)
    have hb : HasFDerivAt (fun w : ι → ℝ => w b)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) b) v :=
      hasFDerivAt_apply b v
    exact ha.mul hb
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun b _ => hterm a b
  have hkin : HasFDerivAt (fun w : ι → ℝ => c * kinetic g p w)
      ((c * (1 / 2)) • ∑ a, ∑ b,
        ((g p a b * v a) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) b
          + v b • ((g p a b) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a))) v := by
    have h := hsum.const_mul (c * (1 / 2))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    simp only [kinetic]
    ring
  have heq := congrFun (congrArg DFunLike.coe hkin.fderiv) (Pi.single i 1)
  rw [pd, heq]
  simp only [ContinuousLinearMap.smul_apply, sum_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply]
  have h1 :
      ∑ a, ∑ b, (g p a b * v a * (if b = i then 1 else 0)
        + v b * (g p a b * (if a = i then 1 else 0))) =
      2 * ∑ j, g p i j * v j := by
    simp_rw [Finset.sum_add_distrib]
    have hA :
        ∑ a, ∑ b, g p a b * v a * (if b = i then (1 : ℝ) else 0) =
          ∑ j, g p i j * v j := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [hsymm.apply i a]
    have hB :
        ∑ a, ∑ b, v b * (g p a b * (if a = i then (1 : ℝ) else 0)) =
          ∑ j, g p i j * v j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [mul_comm]
    rw [hA, hB]
    ring
  rw [h1]
  ring

private lemma part5_equiv {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} {V : (ι → ℝ) → ℝ}
    {I : Set ℝ} {x : ℝ → ι → ℝ}
    (hU : IsOpen U) (hg : IsMetric g U) (hV : ContDiffOn ℝ CInf V U)
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) (hxU : MapsTo x I U)
    (c : ℝ) (u : ℝ → ℝ)
    (hu : ∀ t ∈ I, HasDerivAt u (-(Real.exp (c * t) * (kinetic g (x t) (deriv x t) - V (x t)))) t) :
    ∀ t ∈ I,
      Equation3 g V (fun p v => c * kinetic g p v) x t ↔ Equation1 (lift g V c) (lifted x u) t := by
  have hpm := part5_isPseudoMetric hg hV c
  -- Compute first derivative of lifted x u on I
  let u' : ℝ → ℝ := fun s => -(Real.exp (c * s) * (kinetic g (x s) (deriv x s) - V (x s)))
  have hdZ : ∀ s ∈ I, deriv (lifted x u) s = Sum.elim (deriv x s) ![1, u' s] := by
    intro s hs
    have hZ : HasDerivAt (lifted x u) (Sum.elim (deriv x s) ![1, u' s]) s := by
      rw [hasDerivAt_pi]
      rintro (i | m)
      · simpa [lifted] using hasDerivAt_coord_of_c2 hI hx hs i
      · fin_cases m
        · exact hasDerivAt_id s
        · exact hu s hs
    exact hZ.deriv
  intro t ht
  set E : ℝ := Real.exp (c * t) with hE_def
  set K : ℝ := kinetic g (x t) (deriv x t) with hK_def
  -- Compute u''(t) via energy derivative
  have hVt : HasDerivAt (fun s => V (x s)) (∑ i, pd i V (x t) * deriv x t i) t :=
    hasDerivAt_comp_pd (differentiableAt_of_contDiffOn hU hV (hxU ht)) (hasDerivAt_of_c2 hI hx ht)
  have hKVt : HasDerivAt (fun s => kinetic g (x s) (deriv x s) + V (x s))
      (∑ i, covEL g V x i t * deriv x t i) t :=
    hasDerivAt_kinetic_add_V hU hg hV hI hx hxU ht
  have hKsubV : HasDerivAt (fun s => kinetic g (x s) (deriv x s) - V (x s))
      ((∑ i, covEL g V x i t * deriv x t i) - 2 * ∑ i, pd i V (x t) * deriv x t i) t := by
    have h := hKVt.sub (hVt.const_mul 2)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [Pi.sub_apply]
    ring
  have hexp_t : HasDerivAt (fun s => Real.exp (c * s)) (E * c) t := by
    simpa [hE_def] using ((hasDerivAt_id t).const_mul c).exp
  let u''t : ℝ :=
    -(E * c * (K - V (x t))
      + E * ((∑ i, covEL g V x i t * deriv x t i) - 2 * ∑ i, pd i V (x t) * deriv x t i))
  have hu'_d : HasDerivAt u' u''t t :=
    (hexp_t.mul hKsubV).neg
  have hddZ : deriv (deriv (lifted x u)) t = Sum.elim (deriv (deriv x) t) ![0, u''t] := by
    have hZ' : HasDerivAt (fun s => Sum.elim (deriv x s) ![1, u' s])
        (Sum.elim (deriv (deriv x) t) ![0, u''t]) t := by
      rw [hasDerivAt_pi]
      rintro (i | m)
      · simpa using hasDerivAt_deriv_coord_of_c2 hI hx ht i
      · fin_cases m
        · simpa using hasDerivAt_const t (1 : ℝ)
        · simpa using hu'_d
    have hev : deriv (lifted x u) =ᶠ[nhds t] (fun s => Sum.elim (deriv x s) ![1, u' s]) :=
      Filter.eventually_of_mem (hI.mem_nhds ht) hdZ
    exact (hZ'.congr_of_eventuallyEq hev).deriv
  -- Shortcuts for values at z = lifted x u t
  let z : ι ⊕ Fin 2 → ℝ := lifted x u t
  have hz_inl : z ∘ Sum.inl = x t := by funext i; rfl
  have hz_inr0 : z (.inr 0) = t := rfl
  have hz_mem : z ∘ Sum.inl ∈ U := by rw [hz_inl]; exact hxU ht
  have hdZ_t := hdZ t ht
  -- Partial derivatives of lift g V c at z
  have hpd_inl_inl : ∀ i j,
      (∀ k, pd (.inl k) (fun w => lift g V c w (.inl i) (.inl j)) z =
        E * pd k (fun y => g y i j) (x t)) ∧
      pd (.inr 0) (fun w => lift g V c w (.inl i) (.inl j)) z = c * E * g (x t) i j ∧
      pd (.inr 1) (fun w => lift g V c w (.inl i) (.inl j)) z = 0 := by
    intro i j
    have h := pd_exp_mul_comp c (z := z)
      (differentiableAt_of_contDiffOn hU (hg.smooth i j) hz_mem)
    simpa only [lift_inl_inl, hz_inl, hz_inr0, ← hE_def] using h
  have hpd_inr0_inr0 :
      (∀ k, pd (.inl k) (fun w => lift g V c w (.inr 0) (.inr 0)) z =
        -2 * E * pd k V (x t)) ∧
      pd (.inr 0) (fun w => lift g V c w (.inr 0) (.inr 0)) z = -2 * c * E * V (x t) ∧
      pd (.inr 1) (fun w => lift g V c w (.inr 0) (.inr 0)) z = 0 := by
    have hf : DifferentiableAt ℝ (fun y => -(2 * V y)) (z ∘ Sum.inl) :=
      ((differentiableAt_of_contDiffOn hU hV hz_mem).const_mul 2).neg
    have h := pd_exp_mul_comp c (z := z) hf
    have heq_fn : (fun w : ι ⊕ Fin 2 → ℝ => lift g V c w (.inr 0) (.inr 0)) =
        (fun w => Real.exp (c * w (.inr 0)) * (-(2 * V (w ∘ Sum.inl)))) := by
      funext w
      rw [lift_inr0_inr0]
      ring
    rw [heq_fn]
    refine ⟨fun k => ?_, ?_, ?_⟩
    · have hk := h.1 k
      rw [hz_inl, hz_inr0] at hk
      have hpd_neg : pd k (fun y => -(2 * V y)) (x t) = -2 * pd k V (x t) := by
        have hd : HasFDerivAt (fun y => -(2 * V y)) ((-2 : ℝ) • fderiv ℝ V (x t)) (x t) := by
          have h0 := ((differentiableAt_of_contDiffOn hU hV (hxU ht)).hasFDerivAt.const_mul (2 : ℝ)).neg
          have h1 : -((2 : ℝ) • fderiv ℝ V (x t)) = (-2 : ℝ) • fderiv ℝ V (x t) := by
            ext v; simp [neg_mul]
          rwa [h1] at h0
        have he := congrFun (congrArg DFunLike.coe hd.fderiv) (Pi.single k 1)
        simpa [pd] using he
      rw [hk, hpd_neg, ← hE_def]
      ring
    · have h0 := h.2.1
      rw [hz_inl, hz_inr0, ← hE_def] at h0
      linarith
    · exact h.2.2
  have hpd_const0 : ∀ (a : ι ⊕ Fin 2) (r : ℝ), pd a (fun _ : ι ⊕ Fin 2 → ℝ => r) z = 0 :=
    fun _ _ => by simp [pd, fderiv_const]
  -- Evaluate covGeod for the three coordinate types
  have hcov_inr1 : covGeod (lift g V c) (lifted x u) (.inr 1) t = 0 := by
    simp only [covGeod]
    have hs1 : ∑ b : ι ⊕ Fin 2, lift g V c z (.inr 1) b * deriv (deriv (lifted x u)) t b = 0 := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two, hddZ]
      simp [lift_inr_inl, lift_inr1_inr0, lift_inr1_inr1]
    have hs2 : ∑ p : ι ⊕ Fin 2, ∑ q : ι ⊕ Fin 2,
        pd p (fun w => lift g V c w (.inr 1) q) z *
          deriv (lifted x u) t p * deriv (lifted x u) t q = 0 := by
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      rcases q with j | m
      · simp [lift_inr_inl, hpd_const0]
      · fin_cases m
        · simp [lift_inr1_inr0, hpd_const0]
        · simp [lift_inr1_inr1, hpd_const0]
    have hs3 : ∑ p : ι ⊕ Fin 2, ∑ q : ι ⊕ Fin 2,
        pd (.inr 1) (fun w => lift g V c w p q) z *
          deriv (lifted x u) t p * deriv (lifted x u) t q = 0 := by
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      rcases p with i | m <;> rcases q with j | n
      · rw [(hpd_inl_inl i j).2.2]; ring
      · simp [lift_inl_inr, hpd_const0]
      · simp [lift_inr_inl, hpd_const0]
      · fin_cases m <;> fin_cases n
        · change pd (.inr 1) (fun w => lift g V c w (.inr 0) (.inr 0)) z * _ * _ = 0
          rw [hpd_inr0_inr0.2.2]; ring
        · simp [lift_inr0_inr1, hpd_const0]
        · simp [lift_inr1_inr0, hpd_const0]
        · simp [lift_inr1_inr1, hpd_const0]
    change (∑ b, lift g V c z (.inr 1) b * deriv (deriv (lifted x u)) t b)
      + (∑ p, ∑ q, pd p (fun w => lift g V c w (.inr 1) q) z *
          deriv (lifted x u) t p * deriv (lifted x u) t q)
      - (1 / 2) * (∑ p, ∑ q, pd (.inr 1) (fun w => lift g V c w p q) z *
          deriv (lifted x u) t p * deriv (lifted x u) t q) = 0
    rw [hs1, hs2, hs3]
    ring
  have hcov_inl : ∀ i : ι,
      covGeod (lift g V c) (lifted x u) (.inl i) t =
        E * (covEL g V x i t + c * ∑ j, g (x t) i j * deriv x t j) := by
    intro i
    change (∑ b, lift g V c z (.inl i) b * deriv (deriv (lifted x u)) t b)
      + (∑ p, ∑ q, pd p (fun w => lift g V c w (.inl i) q) z *
          deriv (lifted x u) t p * deriv (lifted x u) t q)
      - (1 / 2) * (∑ p, ∑ q, pd (.inl i) (fun w => lift g V c w p q) z *
          deriv (lifted x u) t p * deriv (lifted x u) t q) = _
    have hs1 : ∑ b : ι ⊕ Fin 2, lift g V c z (.inl i) b * deriv (deriv (lifted x u)) t b =
        E * ∑ j, g (x t) i j * deriv (deriv x) t j := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two, hddZ]
      simp only [lift_inl_inl, lift_inl_inr, hz_inl, hz_inr0, ← hE_def, Sum.elim_inl,
        zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hs2 : ∑ p : ι ⊕ Fin 2, ∑ q : ι ⊕ Fin 2,
        pd p (fun w => lift g V c w (.inl i) q) z *
          deriv (lifted x u) t p * deriv (lifted x u) t q =
        E * (∑ a, ∑ b, pd a (fun y => g y i b) (x t) * deriv x t a * deriv x t b)
          + E * (c * ∑ j, g (x t) i j * deriv x t j) := by
      have hinner : ∀ p : ι ⊕ Fin 2,
          ∑ q : ι ⊕ Fin 2, pd p (fun w => lift g V c w (.inl i) q) z *
            deriv (lifted x u) t p * deriv (lifted x u) t q =
          ∑ j : ι, pd p (fun w => lift g V c w (.inl i) (.inl j)) z *
            deriv (lifted x u) t p * deriv x t j := by
        intro p
        rw [Fintype.sum_sum_type, Fin.sum_univ_two]
        simp [lift_inl_inr, hpd_const0, hdZ_t]
      simp_rw [hinner]
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      have hp1 : ∑ k : ι, ∑ j : ι,
          pd (.inl k) (fun w => lift g V c w (.inl i) (.inl j)) z *
            deriv (lifted x u) t (.inl k) * deriv x t j =
          E * ∑ a, ∑ b, pd a (fun y => g y i b) (x t) * deriv x t a * deriv x t b := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [(hpd_inl_inl i b).1 a, hdZ_t]
        simp only [Sum.elim_inl]
        ring
      have hp2 : ∑ j : ι,
          pd (.inr 0) (fun w => lift g V c w (.inl i) (.inl j)) z *
            deriv (lifted x u) t (.inr 0) * deriv x t j =
          E * (c * ∑ j, g (x t) i j * deriv x t j) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(hpd_inl_inl i j).2.1, hdZ_t]
        simp only [Sum.elim_inr, Matrix.cons_val_zero]
        ring
      have hp3 : ∑ j : ι,
          pd (.inr 1) (fun w => lift g V c w (.inl i) (.inl j)) z *
            deriv (lifted x u) t (.inr 1) * deriv x t j = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [(hpd_inl_inl i j).2.2]
        ring
      rw [hp1, hp2, hp3, add_zero]
    have hs3 : ∑ p : ι ⊕ Fin 2, ∑ q : ι ⊕ Fin 2,
        pd (.inl i) (fun w => lift g V c w p q) z *
          deriv (lifted x u) t p * deriv (lifted x u) t q =
        E * (∑ a, ∑ b, pd i (fun y => g y a b) (x t) * deriv x t a * deriv x t b)
          - 2 * E * pd i V (x t) := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      have ha : ∑ a : ι, ∑ q : ι ⊕ Fin 2,
          pd (.inl i) (fun w => lift g V c w (.inl a) q) z *
            deriv (lifted x u) t (.inl a) * deriv (lifted x u) t q =
          E * ∑ a, ∑ b, pd i (fun y => g y a b) (x t) * deriv x t a * deriv x t b := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_sum_type, Fin.sum_univ_two]
        simp only [lift_inl_inr, hpd_const0, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [(hpd_inl_inl a b).1 i, hdZ_t]
        simp only [Sum.elim_inl]
        ring
      have hb : ∑ q : ι ⊕ Fin 2,
          pd (.inl i) (fun w => lift g V c w (.inr 0) q) z *
            deriv (lifted x u) t (.inr 0) * deriv (lifted x u) t q =
          -2 * E * pd i V (x t) := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_two]
        simp only [lift_inr_inl, lift_inr0_inr1, hpd_const0, zero_mul, Finset.sum_const_zero,
          zero_add, add_zero]
        rw [hpd_inr0_inr0.1 i, hdZ_t]
        simp only [Sum.elim_inr, Matrix.cons_val_zero]
        ring
      have hc : ∑ q : ι ⊕ Fin 2,
          pd (.inl i) (fun w => lift g V c w (.inr 1) q) z *
            deriv (lifted x u) t (.inr 1) * deriv (lifted x u) t q = 0 := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_two]
        simp [lift_inr_inl, lift_inr1_inr0, lift_inr1_inr1, hpd_const0]
      rw [ha, hb, hc]
      ring
    rw [hs1, hs2, hs3, covEL, covGeod]
    ring
  have hcov_inr0 :
      covGeod (lift g V c) (lifted x u) (.inr 0) t =
        -∑ i, covGeod (lift g V c) (lifted x u) (.inl i) t * deriv x t i := by
    change (∑ b, lift g V c z (.inr 0) b * deriv (deriv (lifted x u)) t b)
      + (∑ p, ∑ q, pd p (fun w => lift g V c w (.inr 0) q) z *
          deriv (lifted x u) t p * deriv (lifted x u) t q)
      - (1 / 2) * (∑ p, ∑ q, pd (.inr 0) (fun w => lift g V c w p q) z *
          deriv (lifted x u) t p * deriv (lifted x u) t q) = _
    have hs1 : ∑ b : ι ⊕ Fin 2, lift g V c z (.inr 0) b * deriv (deriv (lifted x u)) t b = u''t := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two, hddZ]
      simp [lift_inr_inl, lift_inr0_inr1]
    have hs2 : ∑ p : ι ⊕ Fin 2, ∑ q : ι ⊕ Fin 2,
        pd p (fun w => lift g V c w (.inr 0) q) z *
          deriv (lifted x u) t p * deriv (lifted x u) t q =
        -2 * E * (∑ k, pd k V (x t) * deriv x t k) - 2 * c * E * V (x t) := by
      have hinner : ∀ p : ι ⊕ Fin 2,
          ∑ q : ι ⊕ Fin 2, pd p (fun w => lift g V c w (.inr 0) q) z *
            deriv (lifted x u) t p * deriv (lifted x u) t q =
          pd p (fun w => lift g V c w (.inr 0) (.inr 0)) z * deriv (lifted x u) t p := by
        intro p
        rw [Fintype.sum_sum_type, Fin.sum_univ_two]
        simp only [lift_inr_inl, lift_inr0_inr1, hpd_const0, zero_mul, Finset.sum_const_zero,
          zero_add, add_zero]
        rw [hdZ_t]
        simp only [Sum.elim_inr, Matrix.cons_val_zero, mul_one]
      simp_rw [hinner]
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      have ha : ∑ k : ι,
          pd (.inl k) (fun w => lift g V c w (.inr 0) (.inr 0)) z *
            deriv (lifted x u) t (.inl k) =
          -2 * E * ∑ k, pd k V (x t) * deriv x t k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hpd_inr0_inr0.1 k, hdZ_t]
        simp only [Sum.elim_inl]
        ring
      have hb :
          pd (.inr 0) (fun w => lift g V c w (.inr 0) (.inr 0)) z *
            deriv (lifted x u) t (.inr 0) = -2 * c * E * V (x t) := by
        rw [hpd_inr0_inr0.2.1, hdZ_t]
        simp only [Sum.elim_inr, Matrix.cons_val_zero, mul_one]
      have hc :
          pd (.inr 1) (fun w => lift g V c w (.inr 0) (.inr 0)) z *
            deriv (lifted x u) t (.inr 1) = 0 := by
        rw [hpd_inr0_inr0.2.2, zero_mul]
      rw [ha, hb, hc]
      ring
    have hs3 : ∑ p : ι ⊕ Fin 2, ∑ q : ι ⊕ Fin 2,
        pd (.inr 0) (fun w => lift g V c w p q) z *
          deriv (lifted x u) t p * deriv (lifted x u) t q =
        2 * c * E * K - 2 * c * E * V (x t) := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      have ha : ∑ a : ι, ∑ q : ι ⊕ Fin 2,
          pd (.inr 0) (fun w => lift g V c w (.inl a) q) z *
            deriv (lifted x u) t (.inl a) * deriv (lifted x u) t q =
          2 * c * E * K := by
        have hq : ∀ a : ι,
            ∑ q : ι ⊕ Fin 2, pd (.inr 0) (fun w => lift g V c w (.inl a) q) z *
              deriv (lifted x u) t (.inl a) * deriv (lifted x u) t q =
            ∑ b : ι, (c * E * g (x t) a b) * deriv x t a * deriv x t b := by
          intro a
          rw [Fintype.sum_sum_type, Fin.sum_univ_two]
          simp only [lift_inl_inr, hpd_const0, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [(hpd_inl_inl a b).2.1, hdZ_t]
          simp only [Sum.elim_inl]
        simp_rw [hq, hK_def, kinetic, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hb : ∑ q : ι ⊕ Fin 2,
          pd (.inr 0) (fun w => lift g V c w (.inr 0) q) z *
            deriv (lifted x u) t (.inr 0) * deriv (lifted x u) t q =
          -2 * c * E * V (x t) := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_two]
        simp only [lift_inr_inl, lift_inr0_inr1, hpd_const0, zero_mul, Finset.sum_const_zero,
          zero_add, add_zero]
        rw [hpd_inr0_inr0.2.1, hdZ_t]
        simp only [Sum.elim_inr, Matrix.cons_val_zero, mul_one]
      have hc : ∑ q : ι ⊕ Fin 2,
          pd (.inr 0) (fun w => lift g V c w (.inr 1) q) z *
            deriv (lifted x u) t (.inr 1) * deriv (lifted x u) t q = 0 := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_two]
        simp [lift_inr_inl, lift_inr1_inr0, lift_inr1_inr1, hpd_const0]
      rw [ha, hb, hc]
      ring
    have hrhs :
        -∑ i, covGeod (lift g V c) (lifted x u) (.inl i) t * deriv x t i =
          -(E * (∑ i, covEL g V x i t * deriv x t i) + 2 * c * E * K) := by
      simp_rw [hcov_inl, mul_add, add_mul, Finset.sum_add_distrib]
      have hKsum :
          ∑ i, E * (c * ∑ j, g (x t) i j * deriv x t j) * deriv x t i = 2 * c * E * K := by
        simp_rw [hK_def, kinetic, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hELsum :
          ∑ i, E * covEL g V x i t * deriv x t i = E * ∑ i, covEL g V x i t * deriv x t i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hKsum, hELsum]
    rw [hs1, hs2, hs3, hrhs]
    simp only [u''t]
    ring
  -- Conclude equivalence
  rw [equation3_iff_covEL g V _ x t (isUnit_det_of_posDef (hg.posDef (x t) (hxU ht)))]
  rw [equation1_iff_covGeod (lift g V c) (lifted x u) t (hpm.nondeg z hz_mem)]
  have hpd_kin : ∀ i, pd i (fun v => c * kinetic g (x t) v) (deriv x t) =
      c * ∑ j, g (x t) i j * deriv x t j := fun i =>
    pd_c_kinetic g (x t) (deriv x t) (isSymm_of_posDef (hg.posDef (x t) (hxU ht))) c i
  have hE_ne : E ≠ 0 := Real.exp_ne_zero (c * t)
  constructor
  · intro h
    have hinl : ∀ i : ι, covGeod (lift g V c) (lifted x u) (.inl i) t = 0 := by
      intro i
      rw [hcov_inl i, ← hpd_kin i, h i, mul_zero]
    rintro (i | m)
    · exact hinl i
    · fin_cases m
      · change covGeod (lift g V c) (lifted x u) (.inr 0) t = 0
        rw [hcov_inr0]
        simp [hinl]
      · exact hcov_inr1
  · intro h i
    have hi := h (.inl i)
    rw [hcov_inl i, ← hpd_kin i, mul_eq_zero] at hi
    exact hi.resolve_left hE_ne

end MO369181Proof

theorem OMA.solution : type_of% @OMA.S_mo_369181.main := by
  intro ι _ _ U g V R I x hU hg hV hR hI hx hxU
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t₀ t₁ ht₀₁ hsub
    exact MO369181Proof.part1_bvp hU hg hV hR hI hx hxU ht₀₁ hsub
  · intro t₀ t₁ ht₀₁ hsub
    exact MO369181Proof.part2_bvp hU hg hV hI hx hxU ht₀₁ hsub
  · intro t ht heq
    exact MO369181Proof.part3_energy hU hg hV hI hx hxU ht heq
  · intro e hVlt hE
    refine ⟨MO369181Proof.part4_isMetric hg hV e, ?_, ?_⟩
    · intro s J y hs hJ hsJ hy hyx
      exact MO369181Proof.part4_equiv hU hg hV hI hx hxU e hVlt hE s J y hs hJ hsJ hy hyx
    · intro hord
      exact MO369181Proof.part4_exists hV hI hx hxU e hVlt hord
  · intro c
    refine ⟨MO369181Proof.part5_isPseudoMetric hg hV c, ?_⟩
    intro u hu
    exact MO369181Proof.part5_equiv hU hg hV hI hx hxU c u hu
