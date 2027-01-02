import OMAStatements.S_mo_492773_c2
import Mathlib

/-!
Counting: `GL_k(ℤ)` acts simply transitively on the bases of a sublattice. Theta series: compare with a product of geometric sums,
then sum over the fibres of `A ↦ A Aᵀ`.
-/

namespace SiegelTheta
open OMA.S_mo_492773_c2 Matrix Finset

variable {k n : ℕ}

abbrev spn (A : Matrix (Fin k) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) := Submodule.span ℤ (Set.range fun i => A i)

lemma cancel {T X Y : Matrix (Fin k) (Fin k) ℤ} (hT : T.det ≠ 0) (h : X * T = Y * T) : X = Y := by
  have h1 : X * T * T.adjugate = Y * T * T.adjugate := by rw [h]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one] at h1
  ext i j
  have := congrFun (congrFun h1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hT this

lemma vecMul_eq (A : Matrix (Fin k) (Fin n) ℤ) (c : Fin k → ℤ) : c ᵥ* A = ∑ i, c i • A i := by
  ext j; simp [vecMul, dotProduct, Finset.sum_apply]

lemma indep_of_det {A : Matrix (Fin k) (Fin n) ℤ} (h : (A * Aᵀ).det ≠ 0) : LinearIndependent ℤ (fun i => A i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hc
  push Not at hc
  obtain ⟨i, hi⟩ := hc
  refine h (exists_vecMul_eq_zero_iff.mp ⟨g, fun h0 => hi (congrFun h0 i), ?_⟩)
  rw [← vecMul_vecMul, vecMul_eq A, hg, zero_vecMul]

lemma det_of_indep {A : Matrix (Fin k) (Fin n) ℤ} (h : LinearIndependent ℤ (fun i => A i)) : (A * Aᵀ).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, h1⟩ := exists_vecMul_eq_zero_iff.mpr h0
  apply hv
  have h2 : (v ᵥ* A) ⬝ᵥ (v ᵥ* A) = 0 := by
    have : (v ᵥ* (A * Aᵀ)) ⬝ᵥ v = (v ᵥ* A) ⬝ᵥ (v ᵥ* A) := by
      rw [← vecMul_vecMul, vecMul_transpose, dotProduct_comm, dotProduct_mulVec]
    rw [← this, h1, zero_dotProduct]
  have h3 := dotProduct_self_eq_zero.mp h2
  rw [vecMul_eq] at h3
  exact funext (Fintype.linearIndependent_iff.mp h v h3)

lemma spn_le {A B : Matrix (Fin k) (Fin n) ℤ} (h : spn B ≤ spn A) : ∃ X : Matrix (Fin k) (Fin k) ℤ, B = X * A := by
  have : ∀ i, ∃ c : Fin k → ℤ, ∑ j, c j • A j = B i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp (h (Submodule.subset_span ⟨i, rfl⟩))
  choose X hX using this
  refine ⟨Matrix.of X, ?_⟩
  ext i j
  rw [← hX i]
  simp [mul_apply, Finset.sum_apply]

lemma spn_mul_le (X : Matrix (Fin k) (Fin k) ℤ) (A : Matrix (Fin k) (Fin n) ℤ) : spn (X * A) ≤ spn A := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨X i, ?_⟩
  ext j
  simp [mul_apply, Finset.sum_apply]

lemma spn_mul (U : GL (Fin k) ℤ) (A : Matrix (Fin k) (Fin n) ℤ) : spn (U.1 * A) = spn A := by
  refine le_antisymm (spn_mul_le _ _) ?_
  have := spn_mul_le (U⁻¹).1 (U.1 * A)
  rwa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at this

lemma gram_mul (X : Matrix (Fin k) (Fin k) ℤ) (A : Matrix (Fin k) (Fin n) ℤ) :
    (X * A) * (X * A)ᵀ = X * (A * Aᵀ) * Xᵀ := by
  rw [transpose_mul]; simp only [Matrix.mul_assoc]

lemma exists_unit {A B : Matrix (Fin k) (Fin n) ℤ} (hA : (A * Aᵀ).det ≠ 0) (h : spn B = spn A)
    (hB : (B * Bᵀ).det ≠ 0) : ∃ U : GL (Fin k) ℤ, B = U.1 * A := by
  obtain ⟨X, hX⟩ := spn_le h.le
  obtain ⟨Y, hY⟩ := spn_le h.ge
  have key : ∀ {C D : Matrix (Fin k) (Fin n) ℤ} {P Q : Matrix (Fin k) (Fin k) ℤ}, (C * Cᵀ).det ≠ 0 → D = P * C → C = Q * D →
      Q * P = 1 := by
    intro C D P Q hC h1 h2
    apply cancel hC
    rw [Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Q P C, ← h1, ← h2]
  exact ⟨⟨X, Y, key hB hY hX, key hA hX hY⟩, hX⟩

lemma card_eq (T : Matrix (Fin k) (Fin k) ℤ) (hT : T.det ≠ 0) (P : Submodule ℤ (Fin n → ℤ) → Prop) :
    Nat.card {A : Matrix (Fin k) (Fin n) ℤ // A * Aᵀ = T ∧ P (spn A)} =
      Nat.card {U : GL (Fin k) ℤ // U.1 * T * U.1ᵀ = T} * Nat.card {L : Submodule ℤ (Fin n → ℤ) // HasGram L T ∧ P L} := by
  rw [← Nat.card_prod]
  symm
  choose r hr using fun L : {L : Submodule ℤ (Fin n → ℤ) // HasGram L T ∧ P L} => L.2.1
  refine Nat.card_congr (Equiv.ofBijective
    (fun p => ⟨p.1.1.1 * r p.2, by rw [gram_mul, (hr p.2).2.2, p.1.2],
      by rw [spn_mul, show spn (r p.2) = p.2.1 from (hr p.2).2.1]; exact p.2.2.2⟩) ⟨?_, ?_⟩)
  · rintro ⟨⟨U, hU⟩, L⟩ ⟨⟨U', hU'⟩, L'⟩ h
    have h1 : U.1 * r L = U'.1 * r L' := congrArg Subtype.val h
    have h2 : L = L' := by
      apply Subtype.ext
      have := congrArg spn h1
      rw [spn_mul, spn_mul] at this
      exact (hr L).2.1.symm.trans (this.trans (hr L').2.1)
    subst h2
    have h3 : U.1 = U'.1 := by
      apply cancel hT
      rw [← (hr L).2.2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
    have h4 : U = U' := Units.ext h3
    subst h4
    rfl
  · rintro ⟨A, hA, hP⟩
    have hG : HasGram (spn A) T := ⟨A, indep_of_det (by rwa [hA]), rfl, hA⟩
    set L : {L : Submodule ℤ (Fin n → ℤ) // HasGram L T ∧ P L} := ⟨spn A, hG, hP⟩
    obtain ⟨U, hU⟩ := exists_unit (A := r L) (B := A) (by rwa [(hr L).2.2]) (hr L).2.1.symm (by rwa [hA])
    refine ⟨⟨⟨U, ?_⟩, L⟩, Subtype.ext hU.symm⟩
    rw [← (hr L).2.2, ← gram_mul, ← hU, hA, (hr L).2.2]

lemma finite_rep (T : Matrix (Fin k) (Fin k) ℤ) : Finite {A : Matrix (Fin k) (Fin n) ℤ // A * Aᵀ = T} := by
  have : ({A : Matrix (Fin k) (Fin n) ℤ | A * Aᵀ = T}).Finite := by
    refine (Set.Finite.pi' (ι := Fin k) fun i => Set.Finite.pi' (ι := Fin n) fun _ =>
      Set.finite_Icc (-(T i i)) (T i i)).subset ?_
    intro (A : Matrix (Fin k) (Fin n) ℤ) hA i j
    have h1 : ∑ l, A i l * A i l = T i i := congrFun (congrFun (hA : A * Aᵀ = T) i) i
    have h2 : A i j * A i j ≤ T i i := by
      rw [← h1]; exact single_le_sum (f := fun l => A i l * A i l) (fun l _ => mul_self_nonneg _) (mem_univ j)
    constructor <;> nlinarith [mul_self_nonneg (A i j), mul_self_nonneg (A i j - 1), mul_self_nonneg (A i j + 1)]
  exact this.to_subtype

lemma det_pos {A : Matrix (Fin k) (Fin n) ℤ} (h : LinearIndependent ℤ (fun i => A i)) : 0 < (A * Aᵀ).det := by
  refine lt_of_le_of_ne ?_ (det_of_indep h).symm
  have h1 : (((A * Aᵀ).det : ℤ) : ℝ) = (A.map (Int.cast : ℤ → ℝ) * (A.map (Int.cast : ℤ → ℝ))ᴴ).det := by
    have := (Int.castRingHom ℝ).map_det (A * Aᵀ)
    simp only [eq_intCast] at this
    rw [this]
    congr 1
    ext i j
    simp [mul_apply]
  have h2 := (posSemidef_self_mul_conjTranspose (A.map (Int.cast : ℤ → ℝ))).det_nonneg
  rw [← h1] at h2
  exact_mod_cast h2

lemma part1 (L : Submodule ℤ (Fin n → ℤ)) (hL : Module.finrank ℤ L = k) :
    ∃ T : Matrix (Fin k) (Fin k) ℤ, HasGram L T ∧ 0 < T.det ∧
      ∀ T', HasGram L T' ↔ ∃ U : GL (Fin k) ℤ, T' = U.1 * T * U.1ᵀ := by
  let b := Module.finBasisOfFinrankEq ℤ L hL
  let A : Matrix (Fin k) (Fin n) ℤ := Matrix.of fun i => (b i : Fin n → ℤ)
  have hli : LinearIndependent ℤ (fun i => A i) := b.linearIndependent.map' L.subtype L.ker_subtype
  have hsp : spn A = L := by
    have h1 : (Set.range fun i => A i) = L.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [spn, h1, ← Submodule.map_span, b.span_eq, Submodule.map_top, L.range_subtype]
  refine ⟨A * Aᵀ, ⟨A, hli, hsp, rfl⟩, det_pos hli, fun T' => ⟨?_, ?_⟩⟩
  · rintro ⟨B, hB, hBs, rfl⟩
    obtain ⟨U, rfl⟩ := exists_unit (det_of_indep hli) (hBs.trans hsp.symm) (det_of_indep hB)
    exact ⟨U, gram_mul _ _⟩
  · rintro ⟨U, rfl⟩
    refine ⟨U.1 * A, indep_of_det ?_, (spn_mul U A).trans hsp, gram_mul _ _⟩
    rw [gram_mul, det_mul, det_mul, det_transpose]
    have hu : U.1.det ≠ 0 := (isUnit_iff_isUnit_det _ |>.mp U.isUnit).ne_zero
    exact mul_ne_zero (mul_ne_zero hu (det_of_indep hli)) hu

/-! ### The theta series -/

lemma hs_congr {β : Type} {f g : β → ℂ} {a : ℂ} (h : ∀ b, f b = g b) (hg : HasSum g a) : HasSum f a := by
  rwa [funext h]

lemma hasSum_pi {α : Type} {f : α → ℂ} (hf : Summable fun m => ‖f m‖) : ∀ n : ℕ,
    Summable (fun a : Fin n → α => ‖∏ i, f (a i)‖) ∧ HasSum (fun a : Fin n → α => ∏ i, f (a i)) ((∑' m, f m) ^ n)
  | 0 => ⟨Summable.of_finite, by simpa only [univ_eq_empty, prod_empty, pow_zero] using hasSum_unique (fun a : Fin 0 → α => ∏ i, f (a i))⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := hasSum_pi hf n
    have hs := summable_mul_of_summable_norm hf h1
    have hs' := hf.mul_norm h1
    constructor
    · rw [← (Fin.consEquiv fun _ => α).summable_iff]
      refine hs'.congr fun p => ?_
      change _ = ‖∏ i, f ((Fin.cons p.1 p.2 : Fin (n + 1) → α) i)‖
      rw [Fin.prod_univ_succ, norm_mul, norm_mul]
      simp
    · rw [← (Fin.consEquiv fun _ => α).hasSum_iff, pow_succ']
      have h3 := hf.of_norm.hasSum.mul h2 hs
      refine hs_congr (fun p => ?_) h3
      change ∏ i, f ((Fin.cons p.1 p.2 : Fin (n + 1) → α) i) = _
      rw [Fin.prod_univ_succ]
      simp

/-- One term of the Jacobi theta series. -/
noncomputable def jt (τ : ℂ) (m : ℤ) : ℂ := Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * τ)

lemma summable_jt {τ : ℂ} (h : 0 < τ.im) : Summable fun m => ‖jt τ m‖ := by
  have := (hasSum_jacobiTheta₂_term 0 h).summable.norm
  refine this.congr fun m => ?_
  simp [jt, jacobiTheta₂_term]

lemma exists_lower {Z : Matrix (Fin k) (Fin k) ℂ} (hZ : InSiegel Z) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin k → ℝ, c * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, v i * v j * (Z i j).im := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, one_pos, fun v => by simp⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set q : (Fin k → ℝ) → ℝ := fun v => ∑ i, ∑ j, v i * v j * (Z i j).im with hq
  have hc : Continuous q := by fun_prop
  have hne : (Metric.sphere (0 : Fin k → ℝ) 1).Nonempty := ⟨fun _ => 1, by simp⟩
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Fin k → ℝ) 1).exists_isMinOn hne hc.continuousOn
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hqu : 0 < q u := hZ.2 u hu0
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨q u / k, by positivity, fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 : q u ≤ q (‖v‖⁻¹ • v) := hmin (by simp [norm_smul, hn.ne'])
  have h2 : q (‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * q v := by
    simp only [hq, Pi.smul_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    field_simp
  have h3 : ∑ i, v i ^ 2 ≤ k * ‖v‖ ^ 2 := by
    calc ∑ i, v i ^ 2 ≤ ∑ _i : Fin k, ‖v‖ ^ 2 := sum_le_sum fun i _ => by
          rw [← sq_abs]; gcongr; exact norm_le_pi_norm v i
      _ = k * ‖v‖ ^ 2 := by simp
  have h4 : q u * ‖v‖ ^ 2 ≤ q v := by
    rw [h2, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    exact h1
  calc q u / k * ∑ i, v i ^ 2 ≤ q u / k * (k * ‖v‖ ^ 2) := by gcongr
    _ = q u * ‖v‖ ^ 2 := by field_simp
    _ ≤ q v := h4

lemma trace_eq (A : Matrix (Fin k) (Fin n) ℤ) (Z : Matrix (Fin k) (Fin k) ℂ) (hZ : Zᵀ = Z) :
    ((A * Aᵀ).map (Int.cast : ℤ → ℂ) * Z).trace = ∑ l, ∑ i, ∑ j, (((A i l : ℝ) * (A j l : ℝ) : ℝ) : ℂ) * Z i j := by
  have hz : ∀ i j, Z j i = Z i j := fun i j => congrFun (congrFun hZ i) j
  simp only [trace, diag_apply, mul_apply, map_apply, transpose_apply, Int.cast_sum, Int.cast_mul, sum_mul]
  push_cast
  calc _ = ∑ i, ∑ j, ∑ l, (A i l : ℂ) * (A j l : ℂ) * Z i j :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => by rw [hz]
    _ = ∑ i, ∑ l, ∑ j, (A i l : ℂ) * (A j l : ℂ) * Z i j := sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_comm

lemma norm_e_le {Z : Matrix (Fin k) (Fin k) ℂ} (hZ : InSiegel Z) {c : ℝ}
    (hc : ∀ v : Fin k → ℝ, c * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, v i * v j * (Z i j).im) (A : Matrix (Fin k) (Fin n) ℤ) :
    ‖e (A * Aᵀ) Z‖ ≤ ‖∏ i, ∏ l, jt (c * Complex.I) (A i l)‖ := by
  have h1 : ∏ i, ∏ l, jt (c * Complex.I) (A i l) = Complex.exp ((-(Real.pi * (c * ∑ l, ∑ i, (A i l : ℝ) ^ 2)) : ℝ) : ℂ) := by
    simp only [jt, ← Complex.exp_sum]
    congr 1
    rw [sum_comm]
    push_cast
    simp only [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
    linear_combination (Real.pi * (A i l : ℂ) ^ 2 * c) * Complex.I_mul_I
  rw [h1, e, Complex.norm_exp, Complex.norm_exp, Complex.ofReal_re]
  apply Real.exp_le_exp.mpr
  have h2 : (Real.pi * Complex.I * ((A * Aᵀ).map (Int.cast : ℤ → ℂ) * Z).trace).re
      = -(Real.pi * ∑ l, ∑ i, ∑ j, (A i l : ℝ) * (A j l : ℝ) * (Z i j).im) := by
    rw [trace_eq A Z hZ.1, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.im_sum]
    simp only [Complex.im_sum, Complex.im_ofReal_mul]
    ring
  rw [h2, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  rw [mul_sum]
  exact sum_le_sum fun l _ => hc fun i => (A i l : ℝ)

lemma summable_e {Z : Matrix (Fin k) (Fin k) ℂ} (hZ : InSiegel Z) :
    Summable (fun A : Matrix (Fin k) (Fin n) ℤ => ‖e (A * Aᵀ) Z‖) := by
  obtain ⟨c, hc, h⟩ := exists_lower hZ
  have h1 : Summable fun m => ‖jt (c * Complex.I) m‖ := summable_jt (by simpa using hc)
  have h2 := (hasSum_pi (hasSum_pi h1 n).1 k).1
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_e_le hZ h) h2

lemma fourier {Z : Matrix (Fin k) (Fin k) ℂ} (hZ : InSiegel Z) :
    HasSum (fun T : Matrix (Fin k) (Fin k) ℤ => (Nat.card {A : Matrix (Fin k) (Fin n) ℤ // A * Aᵀ = T} : ℂ) * e T Z)
      (theta k n Z) := by
  have h := (summable_e (n := n) hZ).of_norm.hasSum
  have h1 := h.tsum_fiberwise (fun A : Matrix (Fin k) (Fin n) ℤ => A * Aᵀ)
  refine hs_congr (fun T => ?_) h1
  symm
  have h2 : ∀ b : (fun A : Matrix (Fin k) (Fin n) ℤ => A * Aᵀ) ⁻¹' {T}, e (b.1 * b.1ᵀ) Z = e T Z := fun b =>
    congrArg (fun M => e M Z) b.2
  rw [tsum_congr h2, tsum_const, nsmul_eq_mul]
  rfl

lemma theta_shift (S : Matrix (Fin k) (Fin k) ℤ) (Z : Matrix (Fin k) (Fin k) ℂ) :
    theta k n (Z + (2 * S).map (Int.cast : ℤ → ℂ)) = theta k n Z := by
  refine tsum_congr fun A => ?_
  have h1 : ((A * Aᵀ).map (Int.cast : ℤ → ℂ) * (2 * S).map (Int.cast : ℤ → ℂ)).trace = 2 * (((A * Aᵀ * S).trace : ℤ) : ℂ) := by
    have h2 : (A * Aᵀ).map (Int.cast : ℤ → ℂ) * (2 * S).map (Int.cast : ℤ → ℂ) =
        (Int.castRingHom ℂ).mapMatrix (A * Aᵀ * (2 * S)) := by rw [map_mul]; rfl
    have h3 : A * Aᵀ * (2 * S) = (2 : ℤ) • (A * Aᵀ * S) := by
      rw [two_mul, Matrix.mul_add, two_smul]
    rw [h2, h3]
    simp only [trace, diag_apply, RingHom.mapMatrix_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom,
      Int.cast_mul, Int.cast_ofNat, ← mul_sum, Int.cast_sum]
  rw [e, e, Matrix.mul_add, trace_add, h1, mul_add, Complex.exp_add]
  have : Real.pi * Complex.I * (2 * (((A * Aᵀ * S).trace : ℤ) : ℂ)) = (((A * Aᵀ * S).trace : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma theta_unit (U : GL (Fin k) ℤ) (Z : Matrix (Fin k) (Fin k) ℂ) :
    theta k n ((U.1.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.1.map (Int.cast : ℤ → ℂ)) = theta k n Z := by
  let φ : Matrix (Fin k) (Fin n) ℤ ≃ Matrix (Fin k) (Fin n) ℤ :=
    { toFun := fun A => U.1 * A
      invFun := fun A => (U⁻¹).1 * A
      left_inv := fun A => by
        change (U⁻¹).1 * (U.1 * A) = A
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      right_inv := fun A => by
        change U.1 * ((U⁻¹).1 * A) = A
        rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul] }
  rw [theta, theta, ← φ.tsum_eq (fun A => e (A * Aᵀ) Z)]
  refine tsum_congr fun A => ?_
  change _ = e ((U.1 * A) * (U.1 * A)ᵀ) Z
  rw [gram_mul, e, e]
  congr 2
  have h2 : (U.1 * (A * Aᵀ) * U.1ᵀ).map (Int.cast : ℤ → ℂ) =
      U.1.map (Int.cast : ℤ → ℂ) * (A * Aᵀ).map (Int.cast : ℤ → ℂ) * (U.1.map (Int.cast : ℤ → ℂ))ᵀ := by
    change (Int.castRingHom ℂ).mapMatrix (U.1 * (A * Aᵀ) * U.1ᵀ) = _
    rw [map_mul, map_mul]; rfl
  rw [h2, ← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma theta_one (n : ℕ) {τ : ℂ} (h : 0 < τ.im) : theta 1 n !![τ] = jacobiTheta τ ^ n := by
  have h1 := (hasSum_pi (summable_jt h) n).2.tsum_eq
  rw [show jacobiTheta τ = ∑' m, jt τ m from rfl, ← h1]
  change ∑' A : Matrix (Fin 1) (Fin n) ℤ, e (A * Aᵀ) !![τ] = _
  rw [← (Equiv.funUnique (Fin 1) (Fin n → ℤ)).tsum_eq]
  refine tsum_congr fun A => ?_
  simp only [jt, ← Complex.exp_sum, e]
  congr 1
  rw [trace_eq A _ (by ext i j; rw [Subsingleton.elim i j]; rfl), mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [univ_unique, sum_singleton, Fin.default_eq_zero, Equiv.funUnique_apply]
  change _ * (_ * τ) = _
  push_cast
  ring

end SiegelTheta

open OMA.S_mo_492773_c2 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_492773_c2.main := by
  intro k n
  refine ⟨SiegelTheta.part1, fun T hT => ⟨SiegelTheta.finite_rep T, ?_, SiegelTheta.card_eq T hT Primitive⟩, fun Z hZ =>
    ⟨SiegelTheta.summable_e hZ, SiegelTheta.fourier hZ, fun S => SiegelTheta.theta_shift S Z,
      fun U => SiegelTheta.theta_unit U Z⟩, fun τ hτ => ⟨SiegelTheta.theta_one n hτ, ?_⟩⟩
  · simpa using SiegelTheta.card_eq (n := n) T hT fun _ => True
  · have h := jacobiTheta_S_smul ⟨τ, hτ⟩
    have h1 : ((ModularGroup.S • (⟨τ, hτ⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) = -1 / τ := by
      rw [UpperHalfPlane.modular_S_smul]
      change (-τ)⁻¹ = _
      rw [neg_div, one_div, inv_neg]
    have h2 : 0 < (-1 / τ).im := by rw [← h1]; exact (ModularGroup.S • (⟨τ, hτ⟩ : UpperHalfPlane)).im_pos
    rw [SiegelTheta.theta_one n hτ, SiegelTheta.theta_one n h2, ← mul_pow, ← h1, h]
