import OMAStatements.S_arxiv_2108_04120_c2
import Mathlib

open scoped ComplexOrder MatrixGroups UpperHalfPlane
open OMA.S_arxiv_2108_04120_c2 Matrix

namespace EisMetric

/-! ### Cosets -/

lemma row_det (g : SL(2, ℤ)) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have := g.2
  rwa [Matrix.det_fin_two] at this

lemma mem_U {g : SL(2, ℤ)} : g ∈ Subgroup.closure ({ModularGroup.T, -1} : Set SL(2, ℤ)) ↔ g.1 1 0 = 0 := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · simp [ModularGroup.T]
      · rw [Set.mem_singleton_iff.1 hx]; simp
    | one => simp
    | mul x y _ _ hx hy => simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
    | inv x _ hx => simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hx]
  · intro h
    have hT : ModularGroup.T ∈ Subgroup.closure ({ModularGroup.T, -1} : Set SL(2, ℤ)) :=
      Subgroup.subset_closure (by simp)
    have h1 : (-1 : SL(2, ℤ)) ∈ Subgroup.closure ({ModularGroup.T, -1} : Set SL(2, ℤ)) :=
      Subgroup.subset_closure (by simp)
    have hd := row_det g
    rw [h, mul_zero, sub_zero] at hd
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hd with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have : g = ModularGroup.T ^ (g.1 0 1) := by
        ext i j
        rw [ModularGroup.coe_T_zpow]
        fin_cases i <;> fin_cases j <;> simp [h, h2, h3]
      rw [this]
      exact Subgroup.zpow_mem _ hT _
    · have : g = -1 * ModularGroup.T ^ (-(g.1 0 1)) := by
        ext i j
        rw [neg_one_mul, Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_T_zpow]
        fin_cases i <;> fin_cases j <;> simp [h, h2, h3]
      rw [this]
      exact Subgroup.mul_mem _ h1 (Subgroup.zpow_mem _ hT _)

lemma rep_unique {R : Set SL(2, ℤ)} (hR : IsRepresentatives R) {r r' : SL(2, ℤ)} (h : r ∈ R) (h' : r' ∈ R)
    (hrow : r.1 1 0 * r'.1 1 1 = r.1 1 1 * r'.1 1 0) : r = r' := by
  have hu : r * r'⁻¹ ∈ Subgroup.closure ({ModularGroup.T, -1} : Set SL(2, ℤ)) := by
    rw [mem_U]
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    linarith
  obtain ⟨x, -, hx⟩ := hR.existsUnique r
  have e1 := hx (⟨1, Subgroup.one_mem _⟩, ⟨r, h⟩) (by simp)
  have e2 := hx (⟨r * r'⁻¹, hu⟩, ⟨r', h'⟩) (by simp)
  have := congrArg (fun p => (p.2 : SL(2, ℤ))) (e1.trans e2.symm)
  exact this

lemma exists_rep {R : Set SL(2, ℤ)} (hR : IsRepresentatives R) {a b : ℤ} (hab : IsCoprime a b) :
    ∃ r ∈ R, (r.1 1 0 = a ∧ r.1 1 1 = b) ∨ (r.1 1 0 = -a ∧ r.1 1 1 = -b) := by
  obtain ⟨g, h0, h1⟩ := hab.exists_SL2_row 1
  obtain ⟨⟨u, r⟩, hur, -⟩ := hR.existsUnique g
  have hu := mem_U.1 u.2
  have hd := row_det u.1
  rw [hu, mul_zero, sub_zero] at hd
  have e0 : a = u.1.1 1 1 * r.1.1 1 0 := by
    rw [← h0, ← hur]; simp [Matrix.mul_apply, Fin.sum_univ_two, hu]
  have e1 : b = u.1.1 1 1 * r.1.1 1 1 := by
    rw [← h1, ← hur]; simp [Matrix.mul_apply, Fin.sum_univ_two, hu]
  refine ⟨r.1, r.2, ?_⟩
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hd with ⟨-, h3⟩ | ⟨-, h3⟩
  · left; rw [h3] at e0 e1; constructor <;> linarith
  · right; rw [h3] at e0 e1; constructor <;> linarith

lemma im_eq (g : SL(2, ℤ)) (τ : ℍ) :
    (g • τ).im = τ.im / ‖(g.1 1 0 : ℂ) * τ + g.1 1 1‖ ^ 2 := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, Complex.normSq_eq_norm_sq]

/-! ### Determinants -/

lemma norm_det_rho {d : ℕ} (ρ : SL(2, ℤ) →* GL (Fin d) ℂ) (g : SL(2, ℤ)) : ‖(ρ g).1.det‖ = 1 := by
  have hmul : ∀ a b, ‖(ρ (a * b)).1.det‖ = ‖(ρ a).1.det‖ * ‖(ρ b).1.det‖ := by
    intro a b
    rw [map_mul, Units.val_mul, Matrix.det_mul, norm_mul]
  have h1 : ‖(ρ 1).1.det‖ = 1 := by simp
  have hpow : ∀ a n, ‖(ρ (a ^ n)).1.det‖ = ‖(ρ a).1.det‖ ^ n := by
    intro a n
    rw [map_pow, Units.val_pow_eq_pow_val, Matrix.det_pow, norm_pow]
  have hfin : ∀ a : SL(2, ℤ), ∀ n : ℕ, n ≠ 0 → a ^ n = 1 → ‖(ρ a).1.det‖ = 1 := by
    intro a n hn ha
    have := hpow a n
    rw [ha, h1] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 this.symm
  have hS : ‖(ρ ModularGroup.S).1.det‖ = 1 := hfin _ 4 (by norm_num) (by decide)
  have hST : ‖(ρ (ModularGroup.S * ModularGroup.T)).1.det‖ = 1 := hfin _ 6 (by norm_num) (by decide)
  have hT : ‖(ρ ModularGroup.T).1.det‖ = 1 := by
    rwa [hmul, hS, one_mul] at hST
  have hg : g ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact hS
    · rw [Set.mem_singleton_iff.1 hx]; exact hT
  | one => exact h1
  | mul x y _ _ hx hy => rw [hmul, hx, hy, one_mul]
  | inv x _ hx =>
    have := hmul x x⁻¹
    rw [mul_inv_cancel, h1, hx, one_mul] at this
    exact this.symm

lemma continuous_e {d : ℕ} : Continuous (e : Matrix (Fin d) (Fin d) ℂ → _) := by
  letI : NormedRing (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpNormedAlgebra
  letI : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) := .restrictScalars ℚ ℂ _
  have h : Continuous (NormedSpace.exp : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) :=
    NormedSpace.exp_continuous
  exact h.comp (continuous_const_smul _)

lemma e_add {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} (h : Commute A B) : e (A + B) = e A * e B := by
  unfold e
  rw [smul_add]
  exact Matrix.exp_add_of_commute _ _ ((h.smul_left _).smul_right _)

lemma e_zero {d : ℕ} : e (0 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  simp [e, NormedSpace.exp_zero]

/-- A positive lower bound for `|det e(-zL)|` on horizontal strips. -/
lemma det_lower {d : ℕ} (L : Matrix (Fin d) (Fin d) ℂ) (hL : ‖(e L).det‖ = 1) (Y : ℝ) :
    ∃ c > 0, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ Y → c ≤ ‖(e (-(z • L))).det‖ := by
  have hinv : ∀ A : Matrix (Fin d) (Fin d) ℂ, (e (-A)).det * (e A).det = 1 := by
    intro A
    rw [← Matrix.det_mul, ← e_add (Commute.neg_left (Commute.refl A)), neg_add_cancel, e_zero, Matrix.det_one]
  have hper : Function.Periodic (fun z : ℂ => ‖(e (-(z • L))).det‖) 1 := by
    intro z
    have h1 : -((z + 1) • L) = -(z • L) + -L := by rw [add_smul, one_smul, neg_add]
    have h2 : ‖(e (-L)).det‖ = 1 := by
      have := congrArg norm (hinv L)
      rwa [norm_mul, hL, mul_one, norm_one] at this
    dsimp only
    rw [h1, e_add (((Commute.refl L).smul_left z).neg_left.neg_right), Matrix.det_mul, norm_mul, h2, mul_one]
  have hcont : Continuous fun z : ℂ => ‖(e (-(z • L))).det‖ :=
    (continuous_e.comp (continuous_id.smul continuous_const).neg).matrix_det.norm
  rcases le_or_gt 0 Y with hY | hY
  · have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc 0 Y) := isCompact_Icc.reProdIm isCompact_Icc
    obtain ⟨z₀, -, hz₀⟩ := hK.exists_isMinOn ⟨0, by simp [Complex.mem_reProdIm, hY]⟩ hcont.continuousOn
    refine ⟨_, norm_pos_iff.2 (left_ne_zero_of_mul_eq_one (hinv (z₀ • L))), fun z h1 h2 => ?_⟩
    have h3 := hper.sub_zsmul_eq (x := z) ⌊z.re⌋
    rw [← h3]
    refine hz₀ ?_
    simp only [Complex.mem_reProdIm, Set.mem_Icc]
    simp [h1, h2, (Int.fract_lt_one z.re).le]
  · exact ⟨1, one_pos, fun z h1 h2 => by linarith⟩

/-- For a positive semidefinite matrix the determinant is at most the `d`-th power of the trace. -/
lemma det_le_trace {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosSemidef) :
    0 ≤ P.trace.re ∧ ‖P.det‖ ≤ P.trace.re ^ d := by
  have h0 := hP.eigenvalues_nonneg
  have ht : P.trace.re = ∑ i, hP.1.eigenvalues i := by
    rw [hP.1.trace_eq_sum_eigenvalues]; simp
  have hdet : ‖P.det‖ = ∏ i, hP.1.eigenvalues i := by
    rw [hP.1.det_eq_prod_eigenvalues, norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [abs_of_nonneg (h0 i)]
  rw [ht, hdet]
  refine ⟨Finset.sum_nonneg fun i _ => h0 i, ?_⟩
  calc _ ≤ ∏ _i : Fin d, ∑ j, hP.1.eigenvalues j :=
        Finset.prod_le_prod (fun i _ => h0 i) fun i _ => Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
    _ = _ := by simp

lemma term_eq {d : ℕ} (ρ : SL(2, ℤ) →* GL (Fin d) ℂ) (L h : Matrix (Fin d) (Fin d) ℂ) (τ : ℍ) (s : ℝ) (γ : SL(2, ℤ)) :
    term ρ L h τ s γ = (((γ • τ).im ^ s : ℝ) : ℂ) •
      ((e (-(((γ • τ : ℍ) : ℂ) • L)) * (ρ γ).1).transpose * h * (e (-(((γ • τ : ℍ) : ℂ) • L)) * (ρ γ).1).transpose.conjTranspose) := by
  have h1 : e (-(((γ • τ : ℍ) : ℂ) • L.transpose)) = (e (-(((γ • τ : ℍ) : ℂ) • L))).transpose := by
    unfold e
    rw [← Matrix.exp_transpose]
    simp
  have h2 : (e (-(((γ • τ : ℍ) : ℂ) • L)) * (ρ γ).1).transpose.conjTranspose
      = (e (-(((γ • τ : ℍ) : ℂ) • L))).map star * (ρ γ).1.map star := by
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [term, h1, h2, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Lower bound for the trace of a summand. -/
lemma trace_lower {d : ℕ} (hd : 0 < d) (ρ : SL(2, ℤ) →* GL (Fin d) ℂ) (L h : Matrix (Fin d) (Fin d) ℂ) (τ : ℍ)
    (hL : (ρ ModularGroup.T).1 = e L) (hh : h.PosDef) (Y : ℝ) : ∃ c > 0, ∀ (s : ℝ) (γ : SL(2, ℤ)), (γ • τ).im ≤ Y →
      c * (γ • τ).im ^ s ≤ (term ρ L h τ s γ).trace.re := by
  obtain ⟨c, hc, hdet⟩ := det_lower L (by rw [← hL]; exact norm_det_rho ρ _) Y
  have hh0 : 0 < ‖h.det‖ := norm_pos_iff.2 hh.det_pos.ne'
  have hc0 : 0 < c ^ 2 * ‖h.det‖ := by positivity
  refine ⟨min 1 (c ^ 2 * ‖h.det‖), by positivity, fun s γ hY => ?_⟩
  rw [term_eq]
  set A := e (-(((γ • τ : ℍ) : ℂ) • L)) * (ρ γ).1 with hA
  have hP : (A.transpose * h * A.transpose.conjTranspose).PosSemidef := hh.posSemidef.mul_mul_conjTranspose_same _
  obtain ⟨h1, h2⟩ := det_le_trace hP
  have h3 : c ≤ ‖A.det‖ := by
    rw [hA, Matrix.det_mul, norm_mul, norm_det_rho, mul_one]
    exact hdet _ (γ • τ).im_pos.le hY
  have h4 : c ^ 2 * ‖h.det‖ ≤ ‖(A.transpose * h * A.transpose.conjTranspose).det‖ := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_transpose, norm_mul, norm_mul, norm_star]
    calc c ^ 2 * ‖h.det‖ ≤ ‖A.det‖ ^ 2 * ‖h.det‖ := by gcongr
      _ = _ := by ring
  have h5 : min 1 (c ^ 2 * ‖h.det‖) ≤ (A.transpose * h * A.transpose.conjTranspose).trace.re := by
    rcases le_or_gt 1 (A.transpose * h * A.transpose.conjTranspose).trace.re with h6 | h6
    · exact (min_le_left _ _).trans h6
    · exact (min_le_right _ _).trans (h4.trans (h2.trans (pow_le_of_le_one h1 h6.le hd.ne')))
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg (γ • τ).im_pos.le _)

/-! ### Divergence -/

lemma diverge {d : ℕ} (hd : 0 < d) (ρ : SL(2, ℤ) →* GL (Fin d) ℂ) (L h : Matrix (Fin d) (Fin d) ℂ) (R : Set SL(2, ℤ)) (τ : ℍ)
    (hL : (ρ ModularGroup.T).1 = e L) (hh : h.PosDef) (hR : IsRepresentatives R) (s : ℝ) (hs : s ≤ 1) :
    ¬ Summable fun γ : R => term ρ L h τ s γ := by
  intro hsum
  have hy := τ.im_pos
  obtain ⟨c, hc, hlow⟩ := trace_lower hd ρ L h τ hL hh (1 / τ.im)
  have htr : Summable fun γ : R => (term ρ L h τ s γ).trace.re := by
    have h1 : Summable fun γ : R => (term ρ L h τ s γ).trace := by
      simp only [Matrix.trace, Matrix.diag]
      exact summable_sum fun i _ => Pi.summable.1 (Pi.summable.1 hsum i) i
    exact Complex.reCLM.summable h1
  have hcop : ∀ x : Σ p : Nat.Primes, Fin (p.1 - 1), IsCoprime ((x.1.1 : ℕ) : ℤ) ((x.2.val + 1 : ℕ) : ℤ) := by
    rintro ⟨p, i⟩
    have hi := i.isLt
    rw [Nat.isCoprime_iff_coprime]
    have h1 : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
    have h2 : i.val + 1 < p.1 := by omega
    exact (Nat.coprime_of_lt_prime h1 h2 p.2)
  choose r hrR hr using fun x => exists_rep hR (hcop x)
  have hinj : Function.Injective fun x => (⟨r x, hrR x⟩ : R) := by
    rintro ⟨p, i⟩ ⟨q, j⟩ hxy
    have hxy : r ⟨p, i⟩ = r ⟨q, j⟩ := congrArg Subtype.val hxy
    have h1 := hr ⟨p, i⟩
    have h2 := hr ⟨q, j⟩
    rw [hxy] at h1
    have hp := p.2.two_le
    have hq := q.2.two_le
    dsimp only at h1 h2
    have e1 : p.1 = q.1 := by omega
    have e2 : i.val = j.val := by omega
    obtain rfl : p = q := Subtype.ext e1
    obtain rfl : i = j := Fin.ext e2
    rfl
  have h1 := htr.comp_injective hinj
  have him : ∀ x, ((r x) • τ).im = τ.im / ‖((x.1.1 : ℕ) : ℂ) * τ + ((x.2.val + 1 : ℕ) : ℂ)‖ ^ 2 := by
    intro x
    rw [im_eq]
    rcases hr x with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]; push_cast; rfl
    · rw [h2, h3, ← norm_neg]; push_cast; congr 3; ring
  set K : ℝ := c * ((1 / τ.im) ^ (s - 1) * (τ.im / (‖(τ : ℂ)‖ + 1) ^ 2)) with hK
  have hK0 : 0 < K := by positivity
  have hbound : ∀ x : Σ p : Nat.Primes, Fin (p.1 - 1), K * (1 / (x.1.1 : ℝ) ^ 2)
      ≤ (term ρ L h τ s (r x)).trace.re := by
    rintro ⟨p, i⟩
    have hp : (0 : ℝ) < p.1 := by exact_mod_cast p.2.pos
    have hp1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast p.2.one_lt.le
    have hi : ((i.val + 1 : ℕ) : ℝ) ≤ p.1 := by
      have := i.isLt
      exact_mod_cast (by omega : i.val + 1 ≤ p.1)
    have h2 := him ⟨p, i⟩
    dsimp only at h2
    set w : ℂ := ((p.1 : ℕ) : ℂ) * τ + ((i.val + 1 : ℕ) : ℂ) with hw
    have hw1 : p.1 * τ.im ≤ ‖w‖ := by
      have h3 := Complex.abs_im_le_norm w
      have h4 : w.im = p.1 * τ.im := by simp [hw]
      rw [h4, abs_of_pos (by positivity)] at h3
      exact h3
    have hw2 : ‖w‖ ≤ p.1 * (‖(τ : ℂ)‖ + 1) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      linarith
    have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw1
    have h5 : (r ⟨p, i⟩ • τ).im ≤ 1 / τ.im := by
      rw [h2, div_le_div_iff₀ (by positivity) hy]
      have : (p.1 * τ.im) ^ 2 ≤ ‖w‖ ^ 2 := by gcongr
      nlinarith [mul_le_mul_of_nonneg_right hp1 hy.le, sq_nonneg (p.1 * τ.im - τ.im)]
    have h6 : τ.im / (‖(τ : ℂ)‖ + 1) ^ 2 * (1 / (p.1 : ℝ) ^ 2) ≤ (r ⟨p, i⟩ • τ).im := by
      rw [h2, div_mul_div_comm, mul_one]
      gcongr
      calc ‖w‖ ^ 2 ≤ (p.1 * (‖(τ : ℂ)‖ + 1)) ^ 2 := by gcongr
        _ = _ := by ring
    have h7 := (r ⟨p, i⟩ • τ).im_pos
    have h8 : (1 / τ.im) ^ (s - 1) ≤ (r ⟨p, i⟩ • τ).im ^ (s - 1) :=
      Real.rpow_le_rpow_of_nonpos h7 h5 (by linarith)
    have h9 : (r ⟨p, i⟩ • τ).im ^ s = (r ⟨p, i⟩ • τ).im ^ (s - 1) * (r ⟨p, i⟩ • τ).im := by
      rw [← Real.rpow_add_one h7.ne']; congr 1; ring
    refine le_trans ?_ (hlow s _ h5)
    rw [hK, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [h9]
    exact mul_le_mul h8 h6 (by positivity) (by positivity)
  have h2 : Summable fun x : Σ p : Nat.Primes, Fin (p.1 - 1) => K * (1 / (x.1.1 : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun x => by positivity) hbound h1
  have h3 := h2.sigma
  refine Nat.Primes.not_summable_one_div ?_
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) (h3.mul_left (2 / K))
  have hp := p.2.two_le
  have hp' : (2 : ℝ) ≤ p.1 := by exact_mod_cast hp
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  have : 2 / K * ((p.1 - 1 : ℝ) * (K * (1 / (p.1 : ℝ) ^ 2))) = 2 * (p.1 - 1) / (p.1 : ℝ) ^ 2 := by
    field_simp
  rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ### Convergence -/

lemma converge {d : ℕ} (ρ : SL(2, ℤ) →* GL (Fin d) ℂ) (h : Matrix (Fin d) (Fin d) ℂ) (R : Set SL(2, ℤ)) (τ : ℍ)
    (l : Fin d → ℝ) (hρ : ∀ γ, (ρ γ).1 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hR : IsRepresentatives R) (s : ℝ) (hs : 1 < s) :
    Summable fun γ : R => term ρ (Matrix.diagonal fun i => (l i : ℂ)) h τ s γ := by
  have hy := τ.im_pos
  have hr := EisensteinSeries.r_pos τ
  have hrow : ∀ γ : SL(2, ℤ), (γ • τ).im = τ.im * ‖(γ.1 1 0 : ℂ) * τ + γ.1 1 1‖ ^ (-2 : ℝ) := by
    intro γ
    rw [im_eq, Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
    norm_num
  have hne : ∀ γ : SL(2, ℤ), 1 ≤ ‖(γ.1 1 : Fin 2 → ℤ)‖ := by
    intro γ
    have : (γ.1 1 : Fin 2 → ℤ) ≠ 0 := by
      intro h0
      have := row_det γ
      rw [congrFun h0 0, congrFun h0 1] at this
      simp at this
    obtain ⟨i, hi⟩ := Function.ne_iff.1 this
    refine le_trans ?_ (norm_le_pi_norm _ i)
    rw [Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hi
  set Y : ℝ := τ.im * EisensteinSeries.r τ ^ (-2 : ℝ) with hYdef
  have hY : ∀ γ : SL(2, ℤ), (γ • τ).im ≤ Y := by
    intro γ
    rw [hrow, hYdef]
    refine mul_le_mul_of_nonneg_left ?_ hy.le
    refine (EisensteinSeries.summand_bound τ (k := 2) (by norm_num) (γ.1 1)).trans ?_
    refine mul_le_of_le_one_right (by positivity) ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (hne γ) (by norm_num)
  set M : ℝ := Real.exp (2 * Real.pi * (Y * ∑ i, |l i|)) with hM
  have hA : ∀ (γ : SL(2, ℤ)) i j,
      ‖(e (-(((γ • τ : ℍ) : ℂ) • Matrix.diagonal fun i => (l i : ℂ))) * (ρ γ).1) i j‖ ≤ M := by
    intro γ i j
    have h1 : e (-(((γ • τ : ℍ) : ℂ) • Matrix.diagonal fun i => (l i : ℂ)))
        = Matrix.diagonal fun i => Complex.exp (2 * Real.pi * Complex.I * (-(((γ • τ : ℍ) : ℂ) * l i))) := by
      unfold e
      have h0 : (2 * (Real.pi : ℂ) * Complex.I) • -(((γ • τ : ℍ) : ℂ) • Matrix.diagonal fun i => (l i : ℂ))
          = Matrix.diagonal fun i => 2 * Real.pi * Complex.I * (-(((γ • τ : ℍ) : ℂ) * l i)) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.diagonal_apply_ne _ hij]
      rw [h0, Matrix.exp_diagonal]
      congr 1
      funext i
      rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
    rw [h1, Matrix.diagonal_mul, norm_mul, Complex.norm_exp]
    have h2 : (2 * Real.pi * Complex.I * (-(((γ • τ : ℍ) : ℂ) * l i))).re = 2 * Real.pi * ((γ • τ).im * l i) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [h2]
    have h3 : (γ • τ).im * l i ≤ Y * ∑ i, |l i| := by
      refine (mul_le_mul_of_nonneg_left (le_abs_self _) (γ • τ).im_pos.le).trans ?_
      refine mul_le_mul (hY γ) (Finset.single_le_sum (f := fun i => |l i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
        (abs_nonneg _) (by positivity)
    have h4 := entry_norm_bound_of_unitary (hρ γ) i j
    calc _ ≤ Real.exp (2 * Real.pi * (Y * ∑ i, |l i|)) * 1 := by
          refine mul_le_mul (Real.exp_le_exp.2 ?_) h4 (norm_nonneg _) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [mul_one]
  have hM0 : 0 ≤ M := (Real.exp_pos _).le
  have hsum : Summable fun γ : R => ‖(γ.1.1 1 : Fin 2 → ℤ)‖ ^ (-(2 * s)) := by
    refine (EisensteinSeries.summable_one_div_norm_rpow (k := 2 * s) (by linarith)).comp_injective
      (i := fun γ : R => (γ.1.1 1 : Fin 2 → ℤ)) ?_
    intro γ γ' hγ
    have hγ : γ.1.1 1 = γ'.1.1 1 := hγ
    refine Subtype.ext (rep_unique hR γ.2 γ'.2 ?_)
    rw [hγ]; ring
  refine Pi.summable.2 fun i => Pi.summable.2 fun j => ?_
  set C : ℝ := ∑ k : Fin d, (∑ m : Fin d, M * ‖h m k‖) * M with hC
  have hC0 : 0 ≤ C := by positivity
  refine Summable.of_norm_bounded (g := fun γ : R => C * (τ.im ^ s * EisensteinSeries.r τ ^ (-(2 * s))) *
    ‖(γ.1.1 1 : Fin 2 → ℤ)‖ ^ (-(2 * s))) (hsum.mul_left _) fun γ => ?_
  rw [term_eq]
  set A := e (-(((γ.1 • τ : ℍ) : ℂ) • Matrix.diagonal fun i => (l i : ℂ))) * (ρ γ.1).1 with hAdef
  have h1 : ‖(A.transpose * h * A.transpose.conjTranspose) i j‖ ≤ C := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Matrix.conjTranspose_apply, norm_star, Matrix.transpose_apply, Matrix.mul_apply]
    refine mul_le_mul ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)) (hA _ _ _) (norm_nonneg _) (by positivity)
    rw [norm_mul, Matrix.transpose_apply]
    gcongr
    exact hA _ _ _
  have h2 : (γ.1 • τ).im ^ s ≤ τ.im ^ s * EisensteinSeries.r τ ^ (-(2 * s)) * ‖(γ.1.1 1 : Fin 2 → ℤ)‖ ^ (-(2 * s)) := by
    have h3 := EisensteinSeries.summand_bound τ (k := 2 * s) (by linarith) (γ.1.1 1)
    rw [hrow, Real.mul_rpow hy.le (by positivity), ← Real.rpow_mul (norm_nonneg _), mul_assoc]
    have h4 : (-2 : ℝ) * s = -(2 * s) := by ring
    rw [h4]
    gcongr
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (Real.rpow_nonneg (γ.1 • τ).im_pos.le _), mul_comm]
  refine (mul_le_mul h1 h2 (Real.rpow_nonneg (γ.1 • τ).im_pos.le _) hC0).trans (le_of_eq ?_)
  ring

end EisMetric

open EisMetric in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_04120_c2.main := by
  intro d hd ρ L h R τ hL hh hR
  refine ⟨fun s hs => diverge hd ρ L h R τ hL hh.1 hR s hs, fun hρ ⟨l, hl⟩ s => ⟨fun h1 => ?_, fun hs => ?_⟩⟩
  · by_contra hs
    exact diverge hd ρ L h R τ hL hh.1 hR s (not_lt.1 hs) h1
  · subst hl
    exact converge ρ h R τ l hρ hR s hs
