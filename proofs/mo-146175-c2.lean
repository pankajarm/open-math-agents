import OMAStatements.S_mo_146175_c2
import Mathlib

namespace OMA.P_mo_146175_c2
open OMA.S_mo_146175_c2
open MeasureTheory ProbabilityTheory Filter Matrix Topology

section poly

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]

/-- A polynomial that is not zero at some real point vanishes only on a null set of real points. -/
lemma poly_null (p : MvPolynomial ι 𝕜) (x0 : ι → ℝ)
    (h : MvPolynomial.aeval (fun i => (x0 i : 𝕜)) p ≠ 0) :
    (volume : Measure (ι → ℝ)) {x | MvPolynomial.aeval (fun i => (x i : 𝕜)) p = 0} = 0 := by
  set F : (ι → ℝ) → 𝕜 := fun x => MvPolynomial.aeval (fun i => (x i : 𝕜)) p with hF
  have hc : Continuous F := by
    have : F = fun x : ι → ℝ => MvPolynomial.eval (fun i => (x i : 𝕜)) p := by
      funext x; simp [hF, MvPolynomial.aeval_eq_eval]
    rw [this]
    exact (MvPolynomial.continuous_eval p).comp
      (continuous_pi fun i => RCLike.continuous_ofReal.comp (continuous_apply i))
  have hline : ∀ y : ι → ℝ, ∀ᵐ t : ℝ, F (x0 + t • y) ≠ 0 := by
    intro y
    let q : Polynomial 𝕜 := MvPolynomial.aeval
      (fun i => Polynomial.C (x0 i : 𝕜) + Polynomial.X * Polynomial.C (y i : 𝕜)) p
    have hq : ∀ t : ℝ, q.eval (t : 𝕜) = F (x0 + t • y) := by
      intro t
      have := MvPolynomial.comp_aeval_apply (φ := Polynomial.aeval (R := 𝕜) (t : 𝕜))
        (f := fun i => Polynomial.C (x0 i : 𝕜) + Polynomial.X * Polynomial.C (y i : 𝕜)) p
      rw [Polynomial.coe_aeval_eq_eval] at this
      rw [this]
      simp only [hF]
      congr 2
      funext i
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, RCLike.ofReal_add, RCLike.ofReal_mul]
    have hq0 : q ≠ 0 := by
      intro h0
      apply h
      have := hq 0
      rw [h0] at this
      simpa [hF] using this.symm
    have hfin : ({t : ℝ | F (x0 + t • y) = 0}).Finite := by
      refine Set.Finite.subset ((q.roots.toFinset.finite_toSet).preimage
        (f := fun t : ℝ => (t : 𝕜)) (RCLike.ofReal_injective.injOn)) ?_
      intro t ht
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
      rw [Polynomial.mem_roots hq0, Polynomial.IsRoot.def, hq t]
      exact ht
    rw [ae_iff]
    simpa using hfin.measure_zero volume
  have hm : MeasurableSet {z : (ι → ℝ) × ℝ | F (x0 + z.2 • z.1) ≠ 0} := by
    have : Continuous fun z : (ι → ℝ) × ℝ => F (x0 + z.2 • z.1) := by fun_prop
    exact (isOpen_ne_fun this continuous_const).measurableSet
  have hswap := (Measure.ae_ae_comm (μ := (volume : Measure (ι → ℝ))) (ν := (volume : Measure ℝ))
    (p := fun y t => F (x0 + t • y) ≠ 0) hm).1 (Eventually.of_forall hline)
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  obtain ⟨t, ht, ht0⟩ := (hswap.and hne).exists
  rw [ae_iff] at ht
  have e1 : {y : ι → ℝ | ¬ F (x0 + t • y) ≠ 0} = (fun y => t • y) ⁻¹' ((fun y => x0 + y) ⁻¹' {x | F x = 0}) := by
    ext y; simp
  rw [e1, Measure.addHaar_preimage_smul volume ht0, measure_preimage_add] at ht
  rcases mul_eq_zero.1 ht with h1 | h1
  · exfalso
    rw [ENNReal.ofReal_eq_zero] at h1
    have : 0 < |(t ^ Module.finrank ℝ (ι → ℝ))⁻¹| := abs_pos.2 (inv_ne_zero (pow_ne_zero _ ht0))
    linarith
  · exact h1

variable (𝕜 ι) in
/-- Polynomial functions of the array. -/
def Pol : Subalgebra 𝕜 ((ι → ℝ) → 𝕜) := Algebra.adjoin 𝕜 (Set.range fun i (x : ι → ℝ) => (x i : 𝕜))

omit [Fintype ι] in
lemma pol_coord (i : ι) : (fun x : ι → ℝ => (x i : 𝕜)) ∈ Pol 𝕜 ι :=
  Algebra.subset_adjoin ⟨i, rfl⟩

omit [Fintype ι] in
lemma pol_const (c : 𝕜) : (fun _ : ι → ℝ => c) ∈ Pol 𝕜 ι := (Pol 𝕜 ι).algebraMap_mem c

lemma pol_null (f : (ι → ℝ) → 𝕜) (hf : f ∈ Pol 𝕜 ι) (x0 : ι → ℝ) (h : f x0 ≠ 0) :
    (volume : Measure (ι → ℝ)) {x | f x = 0} = 0 := by
  rw [Pol, Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨p, hp⟩ := hf
  have key : ∀ x, f x = MvPolynomial.aeval (fun i => (x i : 𝕜)) p := by
    intro x
    have := MvPolynomial.comp_aeval_apply (φ := Pi.evalAlgHom 𝕜 (fun _ : ι → ℝ => 𝕜) x)
      (f := fun i (x : ι → ℝ) => (x i : 𝕜)) p
    rw [← hp]
    exact this
  simp only [key] at h ⊢
  exact poly_null p x0 h

/-- A product of Gaussian measures has the null sets of Lebesgue measure. -/
lemma gauss_ac_fin : ∀ N : ℕ, (Measure.pi fun _ : Fin N => gaussianReal 0 1) ≪
    (volume : Measure (Fin N → ℝ)) := by
  intro N
  induction N with
  | zero =>
    have : (Measure.pi fun _ : Fin 0 => gaussianReal 0 1) = (volume : Measure (Fin 0 → ℝ)) := by
      rw [volume_pi, Measure.pi_of_empty, Measure.pi_of_empty]
    rw [this]
  | succ N ih =>
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => gaussianReal 0 1) 0).symm
    have h2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => (volume : Measure ℝ)) 0).symm
    rw [volume_pi, ← h1.map_eq, ← h2.map_eq]
    refine Measure.AbsolutelyContinuous.map ?_ h1.measurable
    exact (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih

lemma gauss_ac : (Measure.pi fun _ : ι => gaussianReal 0 1) ≪ (volume : Measure (ι → ℝ)) := by
  let e := (Fintype.equivFin ι).symm
  have h1 := measurePreserving_piCongrLeft (fun _ : ι => gaussianReal 0 1) e
  have h2 := measurePreserving_piCongrLeft (fun _ : ι => (volume : Measure ℝ)) e
  rw [volume_pi, ← h1.map_eq, ← h2.map_eq]
  exact (gauss_ac_fin _).map h1.measurable

end poly

section hankel

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The Hankel determinant of the traces of the powers, which is the discriminant. -/
noncomputable def hank (M : Matrix (Fin n) (Fin n) 𝕜) : 𝕜 :=
  (Matrix.of fun a b : Fin n => trace (M ^ ((a : ℕ) + b))).det

lemma hank_conj (X Y : Matrix (Fin n) (Fin n) 𝕜) (h : Y * X = 1) (w : Fin n → 𝕜) :
    hank (X * diagonal w * Y) = (vandermonde w).det ^ 2 := by
  have hp : ∀ k : ℕ, (X * diagonal w * Y) ^ k = X * diagonal (w ^ k) * Y := by
    intro k
    induction k with
    | zero =>
      have : X * Y = 1 := mul_eq_one_comm.1 h
      simp [this]
    | succ k ih =>
      rw [pow_succ, ih]
      calc X * diagonal (w ^ k) * Y * (X * diagonal w * Y)
          = X * diagonal (w ^ k) * (Y * X) * diagonal w * Y := by simp only [Matrix.mul_assoc]
        _ = X * (diagonal (w ^ k) * diagonal w) * Y := by rw [h, Matrix.mul_one, Matrix.mul_assoc X]
        _ = _ := by rw [diagonal_mul_diagonal]; rw [pow_succ]; rfl
  have ht : ∀ k : ℕ, trace ((X * diagonal w * Y) ^ k) = ∑ i, w i ^ k := by
    intro k
    rw [hp, trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul, trace_diagonal]
    rfl
  rw [hank, sq]
  nth_rewrite 1 [← det_transpose (vandermonde w)]
  rw [← det_mul]
  congr 1
  ext a b
  rw [Matrix.of_apply, ht, Matrix.mul_apply]
  simp [vandermonde_apply, pow_add]

lemma spectral (M : Matrix (Fin n) (Fin n) 𝕜) (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜) *
      diagonal (fun i => (hM.eigenvalues i : 𝕜)) * star (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜) := by
  exact hM.spectral_theorem.trans (by rw [Unitary.conjStarAlgAut_apply]; rfl)

/-- Two orthonormal eigenvectors for one eigenvalue make the Hankel determinant vanish. -/
lemma hank_zero (M : Matrix (Fin n) (Fin n) 𝕜) (hM : M.IsHermitian) (s : ℝ) (u v : Fin n → 𝕜)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0)
    (h1 : M *ᵥ u = (s : 𝕜) • u) (h2 : M *ᵥ v = (s : 𝕜) • v) : hank M = 0 := by
  set U : Matrix (Fin n) (Fin n) 𝕜 := hM.eigenvectorUnitary.val with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hs := spectral M hM
  rw [← hU] at hs
  rw [hs, hank_conj _ _ hUU]
  have hdet : (vandermonde fun i => (hM.eigenvalues i : 𝕜)).det = 0 := by
    rw [det_vandermonde_eq_zero_iff]
    by_contra hcon
    push Not at hcon
    -- the coordinates of an eigenvector sit at the indices with eigenvalue `s`
    have coord : ∀ w : Fin n → 𝕜, M *ᵥ w = (s : 𝕜) • w → ∀ i, (star U *ᵥ w) i ≠ 0 →
        (hM.eigenvalues i : 𝕜) = s := by
      intro w hw i hi
      have e1 : star U *ᵥ (M *ᵥ w) = diagonal (fun i => (hM.eigenvalues i : 𝕜)) *ᵥ (star U *ᵥ w) := by
        nth_rewrite 1 [hs]
        rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
      have e2 := congrFun e1 i
      rw [hw, mulVec_smul, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at e2
      exact (mul_right_cancel₀ hi e2).symm
    have inner : ∀ a b : Fin n → 𝕜, star (star U *ᵥ a) ⬝ᵥ (star U *ᵥ b) = star a ⬝ᵥ b := by
      intro a b
      rw [star_mulVec, ← star_eq_conjTranspose, star_star, ← dotProduct_mulVec, mulVec_mulVec, hUU',
        one_mulVec]
    have ex : ∀ w : Fin n → 𝕜, star w ⬝ᵥ w = 1 → ∃ i, (star U *ᵥ w) i ≠ 0 := by
      intro w hw
      by_contra hc
      push Not at hc
      have : star U *ᵥ w = 0 := funext hc
      have h3 := inner w w
      rw [this, hw] at h3
      simp at h3
    obtain ⟨i, hi⟩ := ex u hu
    obtain ⟨j, hj⟩ := ex v hv
    have hij : i = j := hcon i j ((coord u h1 i hi).trans (coord v h2 j hj).symm)
    subst hij
    have h4 := inner u v
    rw [huv, dotProduct, Finset.sum_eq_single i] at h4
    · simp only [Pi.star_apply] at h4
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact hi (star_eq_zero.1 h5)
      · exact hj h5
    · intro k _ hk
      by_cases hk0 : (star U *ᵥ v) k = 0
      · rw [hk0, mul_zero]
      · exact absurd (hcon k i ((coord v h2 k hk0).trans (coord v h2 i hj).symm)) hk
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdet]; ring

lemma hank_diag : hank (diagonal fun i : Fin n => ((i : ℕ) : 𝕜)) ≠ 0 := by
  have := hank_conj (1 : Matrix (Fin n) (Fin n) 𝕜) 1 (by simp) (fun i : Fin n => ((i : ℕ) : 𝕜))
  rw [Matrix.one_mul, Matrix.mul_one] at this
  rw [this]
  apply pow_ne_zero
  rw [det_vandermonde_ne_zero_iff]
  intro i j h
  exact Fin.ext (Nat.cast_injective (R := 𝕜) h)

end hankel

section core

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

section polmat
variable {ι : Type*}

lemma pol_mul (F K : (ι → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (hF : ∀ i j, (fun x => F x i j) ∈ Pol 𝕜 ι)
    (hK : ∀ i j, (fun x => K x i j) ∈ Pol 𝕜 ι) : ∀ i j, (fun x => (F x * K x) i j) ∈ Pol 𝕜 ι := by
  intro i j
  have : (fun x => (F x * K x) i j) = ∑ l, (fun x => F x i l) * fun x => K x l j := by
    funext x; simp [Matrix.mul_apply]
  rw [this]
  exact Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ (hF i l) (hK l j)

lemma pol_pow (F : (ι → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (hF : ∀ i j, (fun x => F x i j) ∈ Pol 𝕜 ι) (k : ℕ) :
    ∀ i j, (fun x => (F x ^ k) i j) ∈ Pol 𝕜 ι := by
  induction k with
  | zero => intro i j; simp only [pow_zero]; exact pol_const _
  | succ k ih => simp only [pow_succ]; exact pol_mul _ _ ih hF

lemma pol_hank (F : (ι → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (hF : ∀ i j, (fun x => F x i j) ∈ Pol 𝕜 ι) :
    (fun x => hank (F x)) ∈ Pol 𝕜 ι := by
  have ht : ∀ k : ℕ, (fun x => trace (F x ^ k)) ∈ Pol 𝕜 ι := by
    intro k
    have : (fun x => trace (F x ^ k)) = ∑ i, fun x => (F x ^ k) i i := by
      funext x; simp [trace]
    rw [this]
    exact Subalgebra.sum_mem _ fun i _ => pol_pow F hF k i i
  have : (fun x => hank (F x)) = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
      ∏ i : Fin n, fun x => trace (F x ^ (((σ i : Fin n) : ℕ) + (i : ℕ))) := by
    funext x
    simp only [hank, det_apply, Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, Matrix.of_apply]
    rfl
  rw [this]
  exact Subalgebra.sum_mem _ fun σ _ => Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun i _ => ht _) _

lemma pol_continuous (f : (ι → ℝ) → 𝕜) (hf : f ∈ Pol 𝕜 ι) : Continuous f := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    exact RCLike.continuous_ofReal.comp (continuous_apply i)
  | algebraMap r => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | mul f g _ _ hf hg => exact hf.mul hg

end polmat

/-- What is used about the random matrix. -/
structure Good (G : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) : Prop where
  herm : ∀ x, (G x).IsHermitian
  surj : ∀ K : Matrix (Fin n) (Fin n) 𝕜, K.IsHermitian → ∃ x, G x = K
  pol : ∀ i j, (fun x => G x i j) ∈ Pol 𝕜 (Fin n × Fin n)

/-- An orthonormal pair. -/
def Orth (u v : Fin n → 𝕜) : Prop := star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧ star u ⬝ᵥ v = 0

lemma le_one_of_unit (u : Fin n → 𝕜) (h : star u ⬝ᵥ u = 1) (i : Fin n) : ‖u i‖ ≤ 1 := by
  have h1 : ∑ i, ‖u i‖ ^ 2 = 1 := by
    have : ((∑ i, ‖u i‖ ^ 2 : ℝ) : 𝕜) = ((1 : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_one, ← h, dotProduct, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
    exact RCLike.ofReal_injective this
  have h2 : ‖u i‖ ^ 2 ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (u i)]

/-- Arrays for which the matrix, in coordinates `U` and shifted by `d`, has two nearly equal eigenvalues. -/
def Near (G : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (d : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) 𝕜) (η : ℝ) : Set (Fin n × Fin n → ℝ) :=
  {x | ∃ (s : ℝ) (u v : Fin n → 𝕜), Orth u v ∧
    ∀ i, ‖((d i - s : ℝ) : 𝕜) * u i + ((star U * G x * U) *ᵥ u) i‖ ≤ η ∧
      ‖((d i - s : ℝ) : 𝕜) * v i + ((star U * G x * U) *ᵥ v) i‖ ≤ η}

lemma near_mono (G : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (d : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) 𝕜) {η θ : ℝ} (h : η ≤ θ) : Near G d U η ⊆ Near G d U θ := by
  rintro x ⟨s, u, v, ho, hx⟩
  exact ⟨s, u, v, ho, fun i => ⟨(hx i).1.trans h, (hx i).2.trans h⟩⟩

lemma bad_near (G : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (hG : Good G)
    (A : Matrix (Fin n) (Fin n) 𝕜) (hA : A.IsHermitian) (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    {x | ¬ Separated (κ * ε) (A + ε • G x)} ⊆
      Near G (fun i => hA.eigenvalues i / ε) (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜) κ := by
  intro x hx
  set U : Matrix (Fin n) (Fin n) 𝕜 := hA.eigenvectorUnitary.val with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hsp := spectral A hA
  rw [← hU] at hsp
  have hM : (A + ε • G x).IsHermitian := by
    refine hA.add ?_
    have h1 := hG.herm x
    rw [IsHermitian, conjTranspose_smul, h1.eq]
    simp
  have hx' : ∃ i j, i ≠ j ∧ |hM.eigenvalues i - hM.eigenvalues j| < κ * ε := by
    by_contra hcon
    push Not at hcon
    exact hx ⟨hM, hcon⟩
  obtain ⟨i, j, hij, hlt⟩ := hx'
  let b : Fin n → Fin n → 𝕜 := fun l => ⇑(hM.eigenvectorBasis l)
  have hb : ∀ k l, star (b k) ⬝ᵥ b l = if k = l then 1 else 0 := by
    intro k l
    have := orthonormal_iff_ite.1 hM.eigenvectorBasis.orthonormal k l
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
    exact this
  have inner : ∀ a c : Fin n → 𝕜, star (star U *ᵥ a) ⬝ᵥ (star U *ᵥ c) = star a ⬝ᵥ c := by
    intro a c
    rw [star_mulVec, ← star_eq_conjTranspose, star_star, ← dotProduct_mulVec, mulVec_mulVec, hUU',
      one_mulVec]
  have eq : ∀ l m, ((hA.eigenvalues m : ℝ) : 𝕜) * (star U *ᵥ b l) m +
      (ε : 𝕜) * ((star U * G x * U) *ᵥ (star U *ᵥ b l)) m =
        ((hM.eigenvalues l : ℝ) : 𝕜) * (star U *ᵥ b l) m := by
    intro l m
    have h1 : (A + ε • G x) *ᵥ b l = ((hM.eigenvalues l : ℝ) : 𝕜) • b l := by
      have := hM.mulVec_eigenvectorBasis l
      exact this.trans (RCLike.real_smul_eq_coe_smul (K := 𝕜) _ _)
    have h2 : star U *ᵥ ((A + ε • G x) *ᵥ b l) =
        diagonal (fun i => ((hA.eigenvalues i : ℝ) : 𝕜)) *ᵥ (star U *ᵥ b l) +
          (ε : 𝕜) • ((star U * G x * U) *ᵥ (star U *ᵥ b l)) := by
      rw [add_mulVec, mulVec_add]
      congr 1
      · nth_rewrite 1 [hsp]
        rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
      · rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_mulVec, mulVec_smul, mulVec_mulVec, mulVec_mulVec,
          Matrix.mul_assoc (star U * G x), hUU', Matrix.mul_one]
    have h3 := congrFun h2 m
    rw [h1, mulVec_smul] at h3
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mulVec_diagonal] at h3
    exact h3.symm
  have hε' : (ε : 𝕜) ≠ 0 := by exact_mod_cast hε.ne'
  have eq2 : ∀ l m, ((hA.eigenvalues m / ε - hM.eigenvalues i / ε : ℝ) : 𝕜) * (star U *ᵥ b l) m +
      ((star U * G x * U) *ᵥ (star U *ᵥ b l)) m =
        (((hM.eigenvalues l - hM.eigenvalues i) / ε : ℝ) : 𝕜) * (star U *ᵥ b l) m := by
    intro l m
    have := eq l m
    push_cast
    field_simp
    linear_combination this
  have o1 : star (star U *ᵥ b i) ⬝ᵥ (star U *ᵥ b i) = 1 := by rw [inner, hb, if_pos rfl]
  have o2 : star (star U *ᵥ b j) ⬝ᵥ (star U *ᵥ b j) = 1 := by rw [inner, hb, if_pos rfl]
  refine ⟨hM.eigenvalues i / ε, star U *ᵥ b i, star U *ᵥ b j, ⟨o1, o2, by rw [inner, hb, if_neg hij]⟩,
    fun m => ⟨?_, ?_⟩⟩
  · rw [eq2, sub_self, zero_div, RCLike.ofReal_zero, zero_mul, norm_zero]
    exact hκ.le
  · rw [eq2, norm_mul, RCLike.norm_ofReal, abs_div, abs_of_pos hε, abs_sub_comm]
    have h4 := le_one_of_unit _ o2 m
    have h5 : |hM.eigenvalues i - hM.eigenvalues j| / ε ≤ κ := by
      rw [div_le_iff₀ hε]; exact hlt.le
    calc _ ≤ κ * 1 := mul_le_mul h5 h4 (norm_nonneg _) hκ.le
      _ = κ := mul_one _

lemma closed_proj {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] (K : Set P) (hK : IsCompact K)
    (C : Set (P × X)) (hC : IsClosed C) : IsClosed {x | ∃ p ∈ K, (p, x) ∈ C} := by
  have := isCompact_iff_compactSpace.1 hK
  have h1 : IsClosed {z : K × X | ((z.1 : P), z.2) ∈ C} := hC.preimage (by fun_prop)
  have h2 := isClosedMap_snd_of_compactSpace (X := K) (Y := X) _ h1
  convert h2 using 1
  ext x
  simp

lemma near_meas (G : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (hG : Good G) (d : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) 𝕜) (η : ℝ) : MeasurableSet (Near G d U η) := by
  have hGc : Continuous G := continuous_matrix fun i j => pol_continuous _ (hG.pol i j)
  let K : ℕ → Set (ℝ × (Fin n → 𝕜) × (Fin n → 𝕜)) := fun m =>
    Set.Icc (-(m : ℝ)) m ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)
  let C : Set ((ℝ × (Fin n → 𝕜) × (Fin n → 𝕜)) × (Fin n × Fin n → ℝ)) :=
    {z | (star z.1.2.1 ⬝ᵥ z.1.2.1 = 1 ∧ star z.1.2.2 ⬝ᵥ z.1.2.2 = 1 ∧ star z.1.2.1 ⬝ᵥ z.1.2.2 = 0) ∧
      ∀ i, ‖((d i - z.1.1 : ℝ) : 𝕜) * z.1.2.1 i + ((star U * G z.2 * U) *ᵥ z.1.2.1) i‖ ≤ η ∧
        ‖((d i - z.1.1 : ℝ) : 𝕜) * z.1.2.2 i + ((star U * G z.2 * U) *ᵥ z.1.2.2) i‖ ≤ η}
  have hcoe : Continuous fun t : ℝ => (t : 𝕜) := RCLike.continuous_ofReal
  have hC : IsClosed C := by
    refine IsClosed.and ?_ ?_
    · refine IsClosed.and ?_ (IsClosed.and ?_ ?_)
      · exact isClosed_eq (by fun_prop) continuous_const
      · exact isClosed_eq (by fun_prop) continuous_const
      · exact isClosed_eq (by fun_prop) continuous_const
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => IsClosed.and ?_ ?_
      · exact isClosed_le (by fun_prop) continuous_const
      · exact isClosed_le (by fun_prop) continuous_const
  have hK : ∀ m, IsCompact (K m) := fun m =>
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have e : Near G d U η = ⋃ m : ℕ, {x | ∃ p ∈ K m, (p, x) ∈ C} := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨s, u, v, ho, hx⟩
      obtain ⟨m, hm⟩ := exists_nat_ge |s|
      refine ⟨m, (s, u, v), ⟨abs_le.1 hm, ?_, ?_⟩, ho, hx⟩
      · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        exact le_one_of_unit u ho.1
      · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        exact le_one_of_unit v ho.2.1
    · rintro ⟨m, ⟨s, u, v⟩, _, ho, hx⟩
      exact ⟨s, u, v, ho, hx⟩
  rw [e]
  exact MeasurableSet.iUnion fun m => (closed_proj _ (hK m) _ hC).measurableSet

/-- Arrays for which a block of the matrix, shifted by `c`, has a double eigenvalue. -/
def Dbl (G : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (c : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) 𝕜) (J : Finset (Fin n)) : Set (Fin n × Fin n → ℝ) :=
  {x | ∃ (s : ℝ) (u v : Fin n → 𝕜), Orth u v ∧ (∀ i, i ∉ J → u i = 0 ∧ v i = 0) ∧
    ∀ i ∈ J, (c i : 𝕜) * u i + ((star U * G x * U) *ᵥ u) i = s * u i ∧
      (c i : 𝕜) * v i + ((star U * G x * U) *ᵥ v) i = s * v i}

lemma dbl_null (G : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (hG : Good G) (c : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) 𝕜) (hU : star U * U = 1) (J : Finset (Fin n)) :
    gauss n (Dbl G c U J) = 0 := by
  classical
  let H : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜 := fun x => star U * G x * U
  let B : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜 := fun x => Matrix.of fun i j =>
    if i ∈ J ∧ j ∈ J then (if i = j then (c i : 𝕜) else 0) + H x i j
      else if i = j then ((i : ℕ) : 𝕜) else 0
  have hHh : ∀ x, (H x).IsHermitian := by
    intro x
    simp only [H, IsHermitian, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      (hG.herm x).eq, Matrix.mul_assoc]
  have hBh : ∀ x, (B x).IsHermitian := by
    intro x
    ext i j
    have h1 : star (H x j i) = H x i j := (hHh x).apply i j
    simp only [B, conjTranspose_apply, Matrix.of_apply, and_comm (a := j ∈ J), eq_comm (a := j)]
    split_ifs with h2 h3 h3
    · subst h3; rw [star_add, h1]; simp
    · rw [star_add, h1]; simp
    · subst h3; simp
    · simp
  have hpH : ∀ i j, (fun x => H x i j) ∈ Pol 𝕜 (Fin n × Fin n) :=
    pol_mul _ _ (pol_mul _ _ (fun _ _ => pol_const _) hG.pol) (fun _ _ => pol_const _)
  have hpB : ∀ i j, (fun x => B x i j) ∈ Pol 𝕜 (Fin n × Fin n) := by
    intro i j
    simp only [B, Matrix.of_apply]
    by_cases h : i ∈ J ∧ j ∈ J
    · simp only [if_pos h]
      exact Subalgebra.add_mem _ (pol_const _) (hpH i j)
    · simp only [if_neg h]
      exact pol_const _
  -- an array for which the block matrix is diagonal with distinct entries
  obtain ⟨x0, hx0⟩ : ∃ x0, B x0 = diagonal fun i : Fin n => ((i : ℕ) : 𝕜) := by
    let D : Matrix (Fin n) (Fin n) 𝕜 := diagonal fun i => (((i : ℕ) - c i : ℝ) : 𝕜)
    have hD : D.IsHermitian := by
      rw [IsHermitian, diagonal_conjTranspose]
      congr 1; funext i; simp
    obtain ⟨x0, hx0⟩ := hG.surj (U * D * star U) (by
      simp only [IsHermitian, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
        hD.eq, Matrix.mul_assoc])
    have hH : H x0 = D := by
      simp only [H, hx0]
      calc star U * (U * D * star U) * U = (star U * U) * D * (star U * U) := by
            simp only [Matrix.mul_assoc]
        _ = D := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    refine ⟨x0, ?_⟩
    ext i j
    simp only [B, Matrix.of_apply, hH, D, diagonal_apply]
    split_ifs with h1 h2 h2
    · push_cast; ring
    · simp
    · rfl
    · rfl
  have hnull := pol_null (fun x => hank (B x)) (pol_hank B hpB) x0 (by rw [hx0]; exact hank_diag)
  refine measure_mono_null ?_ (gauss_ac hnull)
  rintro x ⟨s, u, v, ho, h0, h1⟩
  have hB : ∀ w : Fin n → 𝕜, (∀ i, i ∉ J → w i = 0) →
      (∀ i ∈ J, (c i : 𝕜) * w i + ((star U * G x * U) *ᵥ w) i = s * w i) →
        B x *ᵥ w = (s : 𝕜) • w := by
    intro w hw0 hw1
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ J
    · rw [← hw1 i hi]
      have : ∀ j, B x i j * w j = (if i = j then (c i : 𝕜) * w j else 0) + H x i j * w j := by
        intro j
        by_cases hj : j ∈ J
        · simp only [B, Matrix.of_apply, hi, hj, and_self, if_true]
          split_ifs <;> ring
        · rw [hw0 j hj]; simp
      simp only [mulVec, dotProduct, this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      rfl
    · rw [hw0 i hi, mul_zero, mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : i = j
      · subst hij; rw [hw0 i hi, mul_zero]
      · simp [B, hi, hij]
  exact hank_zero (B x) (hBh x) s u v ho.1 ho.2.1 ho.2.2
    (hB u (fun i hi => (h0 i hi).1) fun i hi => (h1 i hi).1)
    (hB v (fun i hi => (h0 i hi).2) fun i hi => (h1 i hi).2)

/-- A bounded limit relation with coefficients that escape to infinity forces the limit to vanish. -/
lemma escape {r : ℕ → ℝ} {z w : ℕ → 𝕜} {e : EReal} {z0 w0 : 𝕜} (he : e = ⊤ ∨ e = ⊥)
    (hr : Tendsto (fun k => (r k : EReal)) atTop (𝓝 e)) (hz : Tendsto z atTop (𝓝 z0))
    (hw : Tendsto w atTop (𝓝 w0)) (h : Tendsto (fun k => (r k : 𝕜) * z k + w k) atTop (𝓝 0)) :
    z0 = 0 := by
  have habs : Tendsto (fun k => |r k|) atTop atTop := by
    rcases he with rfl | rfl
    · exact tendsto_abs_atTop_atTop.comp (EReal.tendsto_coe_nhds_top_iff.1 hr)
    · exact tendsto_abs_atBot_atTop.comp (EReal.tendsto_coe_nhds_bot_iff.1 hr)
  have hinv : Tendsto (fun k => ((r k)⁻¹ : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have := habs.inv_tendsto_atTop
    refine this.congr fun k => ?_
    simp [Function.comp, abs_inv]
  have hinv' : Tendsto (fun k => (((r k)⁻¹ : ℝ) : 𝕜)) atTop (𝓝 0) := by
    have := (RCLike.continuous_ofReal (K := 𝕜)).tendsto 0 |>.comp hinv
    rw [RCLike.ofReal_zero] at this
    exact this
  have h1 : Tendsto (fun k => (r k : 𝕜) * z k) atTop (𝓝 (0 - w0)) := by
    refine (h.sub hw).congr fun k => ?_
    ring
  have h2 := hinv'.mul h1
  rw [zero_mul] at h2
  have h3 : z =ᶠ[atTop] fun k => (((r k)⁻¹ : ℝ) : 𝕜) * ((r k : 𝕜) * z k) := by
    filter_upwards [habs.eventually_gt_atTop 0] with k hk
    have : (r k : 𝕜) ≠ 0 := by
      have := abs_pos.1 hk
      exact_mod_cast this
    rw [RCLike.ofReal_inv]
    field_simp
  exact tendsto_nhds_unique (hz.congr' h3) h2

/-- Arrays that are near a double eigenvalue for infinitely many terms of a convergent sequence of
problems have a double eigenvalue in a limiting block. -/
lemma limit_dbl (G : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (d : ℕ → Fin n → ℝ)
    (U : ℕ → Matrix (Fin n) (Fin n) 𝕜) (V : Matrix (Fin n) (Fin n) 𝕜) (hUV : Tendsto U atTop (𝓝 V))
    (c : Fin n → Fin n → EReal)
    (hc : ∀ i j, Tendsto (fun k => ((d k i - d k j : ℝ) : EReal)) atTop (𝓝 (c i j)))
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) (x : Fin n × Fin n → ℝ)
    (hx : ∃ᶠ k in atTop, x ∈ Near G (d k) (U k) (η k)) :
    ∃ (J : Finset (Fin n)) (i0 : Fin n), x ∈ Dbl G (fun i => (c i i0).toReal) V J := by
  classical
  obtain ⟨ψ, hψ, hxψ⟩ := extraction_of_frequently_atTop hx
  choose s u v ho hn using hxψ
  let K : Set ((Fin n → 𝕜) × (Fin n → 𝕜) × (Fin n → EReal)) :=
    Metric.closedBall 0 1 ×ˢ (Metric.closedBall 0 1 ×ˢ Set.univ)
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod isCompact_univ)
  have hin : ∀ k, (u k, v k, fun i => ((d (ψ k) i - s k : ℝ) : EReal)) ∈ K := by
    intro k
    refine ⟨?_, ?_, Set.mem_univ _⟩
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      exact le_one_of_unit _ (ho k).1
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      exact le_one_of_unit _ (ho k).2.1
  obtain ⟨⟨u0, v0, e⟩, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hin
  have hu : Tendsto (fun k => u (φ k)) atTop (𝓝 u0) := (continuous_fst.tendsto _).comp hlim
  have hv : Tendsto (fun k => v (φ k)) atTop (𝓝 v0) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have he' : Tendsto (fun k => fun i => ((d (ψ (φ k)) i - s (φ k) : ℝ) : EReal)) atTop (𝓝 e) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have he : ∀ i, Tendsto (fun k => ((d (ψ (φ k)) i - s (φ k) : ℝ) : EReal)) atTop (𝓝 (e i)) :=
    tendsto_pi_nhds.1 he'
  have hsub : Tendsto (fun k => ψ (φ k)) atTop atTop := hψ.tendsto_atTop.comp hφ.tendsto_atTop
  have hU' : Tendsto (fun k => U (ψ (φ k))) atTop (𝓝 V) := hUV.comp hsub
  have hη' : Tendsto (fun k => η (ψ (φ k))) atTop (𝓝 0) := hη.comp hsub
  have hcts : Continuous fun p : Matrix (Fin n) (Fin n) 𝕜 × (Fin n → 𝕜) =>
      (star p.1 * G x * p.1) *ᵥ p.2 := by fun_prop
  have hH : ∀ (w : ℕ → Fin n → 𝕜) (w0 : Fin n → 𝕜), Tendsto w atTop (𝓝 w0) → ∀ i,
      Tendsto (fun k => ((star (U (ψ (φ k))) * G x * U (ψ (φ k))) *ᵥ w k) i) atTop
        (𝓝 (((star V * G x * V) *ᵥ w0) i)) := by
    intro w w0 hw i
    exact tendsto_pi_nhds.1 ((hcts.tendsto (V, w0)).comp (hU'.prodMk_nhds hw)) i
  have hzu : ∀ i, Tendsto (fun k => ((d (ψ (φ k)) i - s (φ k) : ℝ) : 𝕜) * u (φ k) i +
      ((star (U (ψ (φ k))) * G x * U (ψ (φ k))) *ᵥ u (φ k)) i) atTop (𝓝 0) := fun i =>
    squeeze_zero_norm (fun k => (hn (φ k) i).1) hη'
  have hzv : ∀ i, Tendsto (fun k => ((d (ψ (φ k)) i - s (φ k) : ℝ) : 𝕜) * v (φ k) i +
      ((star (U (ψ (φ k))) * G x * U (ψ (φ k))) *ᵥ v (φ k)) i) atTop (𝓝 0) := fun i =>
    squeeze_zero_norm (fun k => (hn (φ k) i).2) hη'
  have o1 : star u0 ⬝ᵥ u0 = 1 := by
    have hq : Continuous fun p : Fin n → 𝕜 => star p ⬝ᵥ p := by fun_prop
    refine tendsto_nhds_unique ((hq.tendsto u0).comp hu) ?_
    exact tendsto_const_nhds.congr fun k => ((ho (φ k)).1).symm
  have o2 : star v0 ⬝ᵥ v0 = 1 := by
    have hq : Continuous fun p : Fin n → 𝕜 => star p ⬝ᵥ p := by fun_prop
    refine tendsto_nhds_unique ((hq.tendsto v0).comp hv) ?_
    exact tendsto_const_nhds.congr fun k => ((ho (φ k)).2.1).symm
  have o3 : star u0 ⬝ᵥ v0 = 0 := by
    have hq : Continuous fun p : (Fin n → 𝕜) × (Fin n → 𝕜) => star p.1 ⬝ᵥ p.2 := by fun_prop
    refine tendsto_nhds_unique ((hq.tendsto (u0, v0)).comp (hu.prodMk_nhds hv)) ?_
    exact tendsto_const_nhds.congr fun k => ((ho (φ k)).2.2).symm
  let J : Finset (Fin n) := Finset.univ.filter fun i => e i ≠ ⊤ ∧ e i ≠ ⊥
  have hJ : ∀ i, i ∉ J → e i = ⊤ ∨ e i = ⊥ := by
    intro i hi
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hi
    exact hi
  have hu0 : ∀ i, i ∉ J → u0 i = 0 := fun i hi =>
    escape (hJ i hi) (he i) (tendsto_pi_nhds.1 hu i) (hH _ _ hu i) (hzu i)
  have hv0 : ∀ i, i ∉ J → v0 i = 0 := fun i hi =>
    escape (hJ i hi) (he i) (tendsto_pi_nhds.1 hv i) (hH _ _ hv i) (hzv i)
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∈ J := by
    by_contra hcon
    push Not at hcon
    have : u0 = 0 := funext fun i => hu0 i (hcon i)
    rw [this] at o1
    simp at o1
  have hreal : ∀ i ∈ J, Tendsto (fun k => (d (ψ (φ k)) i - s (φ k) : ℝ)) atTop (𝓝 (e i).toReal) := by
    intro i hi
    have hi' : e i ≠ ⊤ ∧ e i ≠ ⊥ := (Finset.mem_filter.1 hi).2
    exact (EReal.tendsto_toReal hi'.1 hi'.2).comp (he i)
  have hcJ : ∀ i ∈ J, (c i i0).toReal = (e i).toReal - (e i0).toReal := by
    intro i hi
    have h1 : Tendsto (fun k => (d (ψ (φ k)) i - d (ψ (φ k)) i0 : ℝ)) atTop
        (𝓝 ((e i).toReal - (e i0).toReal)) := by
      refine ((hreal i hi).sub (hreal i0 hi0)).congr fun k => ?_
      ring
    have h2 := (continuous_coe_real_ereal.tendsto _).comp h1
    have h3 := (hc i i0).comp hsub
    rw [tendsto_nhds_unique h3 h2, EReal.toReal_coe]
  refine ⟨J, i0, -(e i0).toReal, u0, v0, ⟨o1, o2, o3⟩, fun i hi => ⟨hu0 i hi, hv0 i hi⟩, ?_⟩
  have fin : ∀ (w : ℕ → Fin n → 𝕜) (w0 : Fin n → 𝕜), Tendsto w atTop (𝓝 w0) →
      (∀ i, Tendsto (fun k => ((d (ψ (φ k)) i - s (φ k) : ℝ) : 𝕜) * w k i +
        ((star (U (ψ (φ k))) * G x * U (ψ (φ k))) *ᵥ w k) i) atTop (𝓝 0)) → ∀ i ∈ J,
      (((c i i0).toReal : ℝ) : 𝕜) * w0 i + ((star V * G x * V) *ᵥ w0) i =
        ((-(e i0).toReal : ℝ) : 𝕜) * w0 i := by
    intro w w0 hw hz i hi
    have h1 : Tendsto (fun k => ((d (ψ (φ k)) i - s (φ k) : ℝ) : 𝕜)) atTop (𝓝 ((e i).toReal : 𝕜)) :=
      ((RCLike.continuous_ofReal (K := 𝕜)).tendsto _).comp (hreal i hi)
    have h2 := (h1.mul (tendsto_pi_nhds.1 hw i)).add (hH w w0 hw i)
    have h3 := tendsto_nhds_unique h2 (hz i)
    rw [hcJ i hi, RCLike.ofReal_sub, RCLike.ofReal_neg]
    linear_combination h3
  exact fun i hi => ⟨fin _ _ hu hzu i hi, fin _ _ hv hzv i hi⟩

instance (n : ℕ) : IsProbabilityMeasure (gauss n) := by unfold gauss; infer_instance

/-- The uniform gap. -/
theorem uniform_gap (G : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (hG : Good G) (δ : ℝ)
    (hδ : 0 < δ) : ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε → ∀ A : Matrix (Fin n) (Fin n) 𝕜, A.IsHermitian →
      gauss n {x | ¬ Separated (κ * ε) (A + ε • G x)} ≤ ENNReal.ofReal δ := by
  classical
  by_contra hcon
  push Not at hcon
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose ε hε A hA hbad using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (hpos k)
  let d : ℕ → Fin n → ℝ := fun k i => (hA k).eigenvalues i / ε k
  let U : ℕ → Matrix (Fin n) (Fin n) 𝕜 := fun k => (hA k).eigenvectorUnitary.val
  have hUU : ∀ k, star (U k) * U k = 1 := fun k => Unitary.coe_star_mul_self _
  have hnear : ∀ k, ENNReal.ofReal δ < gauss n (Near G (d k) (U k) (1 / ((k : ℝ) + 1))) := fun k =>
    (hbad k).trans_le (measure_mono (bad_near G hG (A k) (hA k) _ _ (hpos k) (hε k)))
  -- a convergent subsequence
  let K : Set ((Fin n → Fin n → 𝕜) × (Fin n → Fin n → EReal)) :=
    Metric.closedBall 0 1 ×ˢ Set.univ
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_univ
  have hin : ∀ k, ((fun i j => U k i j), fun i j => ((d k i - d k j : ℝ) : EReal)) ∈ K := by
    intro k
    refine ⟨?_, Set.mem_univ _⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    exact entry_norm_bound_of_unitary (hA k).eigenvectorUnitary.2 i j
  obtain ⟨⟨V, c⟩, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hin
  have hV : Tendsto (fun k => U (φ k)) atTop (𝓝 (Matrix.of V)) := (continuous_fst.tendsto _).comp hlim
  have hc : ∀ i j, Tendsto (fun k => ((d (φ k) i - d (φ k) j : ℝ) : EReal)) atTop (𝓝 (c i j)) := by
    intro i j
    have h1 : Tendsto (fun k => fun i j => ((d (φ k) i - d (φ k) j : ℝ) : EReal)) atTop (𝓝 c) :=
      (continuous_snd.tendsto _).comp hlim
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h1 i) j
  have hVV : star (Matrix.of V) * Matrix.of V = 1 := by
    have hq : Continuous fun M : Matrix (Fin n) (Fin n) 𝕜 => star M * M := by fun_prop
    refine tendsto_nhds_unique ((hq.tendsto _).comp hV) ?_
    exact tendsto_const_nhds.congr fun k => (hUU (φ k)).symm
  let S : ℕ → Set (Fin n × Fin n → ℝ) := fun k => Near G (d (φ k)) (U (φ k)) (1 / ((k : ℝ) + 1))
  have hS : ∀ k, ENNReal.ofReal δ < gauss n (S k) := by
    intro k
    refine (hnear (φ k)).trans_le (measure_mono (near_mono G _ _ ?_))
    have : (k : ℝ) ≤ φ k := by exact_mod_cast hφ.id_le k
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  let W : ℕ → Set (Fin n × Fin n → ℝ) := fun m => ⋃ k ≥ m, S k
  have hWm : ∀ m, MeasurableSet (W m) := fun m =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => near_meas G hG _ _ _
  have hWa : Antitone W := by
    intro m m' hmm x hx
    simp only [W, Set.mem_iUnion] at hx ⊢
    obtain ⟨k, hk, hx⟩ := hx
    exact ⟨k, le_trans hmm hk, hx⟩
  have hlimW := tendsto_measure_iInter_atTop (μ := gauss n) (fun m => (hWm m).nullMeasurableSet) hWa
    ⟨0, measure_ne_top _ _⟩
  have hge : ENNReal.ofReal δ ≤ gauss n (⋂ m, W m) := by
    refine ge_of_tendsto' hlimW fun m => (hS m).le.trans (measure_mono ?_)
    intro x hx
    simp only [W, Set.mem_iUnion]
    exact ⟨m, le_rfl, hx⟩
  have hsubs : (⋂ m, W m) ⊆ ⋃ (J : Finset (Fin n)), ⋃ (i0 : Fin n),
      Dbl G (fun i => (c i i0).toReal) (Matrix.of V) J := by
    intro x hx
    have hfreq : ∃ᶠ k in atTop, x ∈ Near G (d (φ k)) (U (φ k)) (1 / ((k : ℝ) + 1)) := by
      rw [frequently_atTop]
      intro m
      have := Set.mem_iInter.1 hx m
      simp only [W, Set.mem_iUnion] at this
      obtain ⟨k, hk, hx⟩ := this
      exact ⟨k, hk, hx⟩
    obtain ⟨J, i0, h⟩ := limit_dbl G (fun k => d (φ k)) (fun k => U (φ k)) _ hV c hc _
      tendsto_one_div_add_atTop_nhds_zero_nat x hfreq
    exact Set.mem_iUnion.2 ⟨J, Set.mem_iUnion.2 ⟨i0, h⟩⟩
  have hzero : gauss n (⋂ m, W m) = 0 := by
    refine measure_mono_null hsubs ?_
    rw [measure_iUnion_null_iff]
    intro J
    rw [measure_iUnion_null_iff]
    intro i0
    exact dbl_null G hG _ _ hVV J
  rw [hzero] at hge
  have : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ
  exact absurd hge (not_le.2 this)

end core

section zero

lemma sum_range_sq (n : ℕ) : 12 * ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 = 2 * n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma sum_range_id' (n : ℕ) : 2 * ∑ i ∈ Finset.range n, (i : ℝ) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma sum_sq_diff {n : ℕ} (a : Fin n → ℝ) :
    ∑ i, ∑ j, (a i - a j) ^ 2 = 2 * n * ∑ i, a i ^ 2 - 2 * (∑ i, a i) ^ 2 := by
  have : ∀ i j, (a i - a j) ^ 2 = a i ^ 2 + a j ^ 2 - 2 * (a i * a j) := fun i j => by ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Points that are pairwise at least `f` apart are at least as spread out as `0, f, 2f, ...`. -/
lemma spread {n : ℕ} (a : Fin n → ℝ) (f : ℝ) (hf : 0 < f) (h : ∀ i j, i ≠ j → f ≤ |a i - a j|) :
    f ^ 2 * (n * (n ^ 2 - 1)) ≤ 12 * ∑ i, a i ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let σ := Tuple.sort a
  have hmono : Monotone (a ∘ σ) := Tuple.monotone_sort a
  have step : ∀ (k : ℕ) (i j : Fin n), (j : ℕ) = i + k → (k : ℝ) * f ≤ a (σ j) - a (σ i) := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      have : j = i := Fin.ext (by omega)
      rw [this]; simp
    | succ k ih =>
      intro i j hij
      let m : Fin n := ⟨i + k, by have := j.2; omega⟩
      have h1 := ih i m rfl
      have hmj : m ≤ j := by rw [Fin.le_def]; simp only [m]; omega
      have hne : σ j ≠ σ m := by
        intro h2
        have := congrArg Fin.val (σ.injective h2)
        simp only [m] at this
        omega
      have h3 := h _ _ hne
      have h4 : a (σ m) ≤ a (σ j) := hmono hmj
      rw [abs_of_nonneg (by linarith)] at h3
      push_cast
      linarith
  have hpair : ∀ i j : Fin n, f ^ 2 * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2 ≤ (a (σ i) - a (σ j)) ^ 2 := by
    have key : ∀ i j : Fin n, i ≤ j → f ^ 2 * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2 ≤ (a (σ i) - a (σ j)) ^ 2 := by
      intro i j hij
      have hij' : (i : ℕ) ≤ j := hij
      have h1 := step ((j : ℕ) - i) i j (by omega)
      rw [Nat.cast_sub hij'] at h1
      have h2 : (0 : ℝ) ≤ (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * f := by
        have : ((i : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij'
        exact mul_nonneg (by linarith) hf.le
      have h3 := pow_le_pow_left₀ h2 h1 2
      nlinarith [h3]
    intro i j
    rcases le_total i j with hij | hij
    · exact key i j hij
    · have := key j i hij
      nlinarith [this]
  have hsum : f ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) ^ 2 ≤
      ∑ i, ∑ j, (a i - a j) ^ 2 := by
    have e : ∑ i, ∑ j, (a i - a j) ^ 2 = ∑ i, ∑ j, (a (σ i) - a (σ j)) ^ 2 := by
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp σ]
    rw [e, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hpair i j
  rw [sum_sq_diff, sum_sq_diff, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) ^ 2) n,
    Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) n] at hsum
  have h1 := sum_range_sq n
  have h2 := sum_range_id' n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : 2 * (n : ℝ) * ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 - 2 * (∑ i ∈ Finset.range n, (i : ℝ)) ^ 2 =
      n * (n * (n ^ 2 - 1)) / 6 := by
    have h4 : ∑ i ∈ Finset.range n, (i : ℝ) = n * (n - 1) / 2 := by linarith
    have h5 : ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 = 2 * n * (n - 1) * (2 * n - 1) / 12 := by linarith
    rw [h4, h5]; ring
  rw [h3] at hsum
  have h6 : (n : ℝ) * (f ^ 2 * (n * (n ^ 2 - 1))) ≤ n * (12 * ∑ i, a i ^ 2) := by
    nlinarith [sq_nonneg (∑ i, a i)]
  exact le_of_mul_le_mul_left h6 hn'

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

lemma sum_eigen_sq (M : Matrix (Fin n) (Fin n) 𝕜) (hM : M.IsHermitian) :
    ∑ i, hM.eigenvalues i ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have hUU : star hM.eigenvectorUnitary.val * hM.eigenvectorUnitary.val = 1 := Unitary.coe_star_mul_self _
  have h1 : trace (M * M) = ((∑ i, hM.eigenvalues i ^ 2 : ℝ) : 𝕜) := by
    have hs := spectral M hM
    set U : Matrix (Fin n) (Fin n) 𝕜 := hM.eigenvectorUnitary.val with hU
    set D : Matrix (Fin n) (Fin n) 𝕜 := diagonal fun i => (hM.eigenvalues i : 𝕜) with hD
    have h2 : M * M = U * (D * D) * star U := by
      calc M * M = (U * D * star U) * (U * D * star U) := by rw [← hs]
        _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUU, Matrix.mul_one, Matrix.mul_assoc U]
    rw [h2, trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, hD, diagonal_mul_diagonal, trace_diagonal]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : trace (M * M) = ((∑ i, ∑ j, ‖M i j‖ ^ 2 : ℝ) : 𝕜) := by
    push_cast
    simp only [trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hM.apply j i, RCLike.star_def, RCLike.mul_conj]
  exact RCLike.ofReal_injective (h1.symm.trans h3)

theorem zero_bound (G : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜) (hG : Good G)
    (hE : ∀ i j, ∫⁻ x, ENNReal.ofReal (‖G x i j‖ ^ 2) ∂gauss n = 1) (ε f : ℝ) (hn : 2 ≤ n) (hε : 0 < ε)
    (hf : 0 < f) : gauss n {x | Separated f (ε • G x)} ≤
      ENNReal.ofReal (12 * ε ^ 2 * n / ((n ^ 2 - 1) * f ^ 2)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  set t : ℝ := f ^ 2 * (n * (n ^ 2 - 1)) / (12 * ε ^ 2) with ht
  have htpos : 0 < t := by positivity
  let Q : (Fin n × Fin n → ℝ) → ENNReal := fun x => ∑ i, ∑ j, ENNReal.ofReal (‖G x i j‖ ^ 2)
  have hmeas : ∀ i j, Measurable fun x => ENNReal.ofReal (‖G x i j‖ ^ 2) := by
    intro i j
    have : Continuous fun x => ‖G x i j‖ ^ 2 := ((pol_continuous _ (hG.pol i j)).norm).pow 2
    exact this.measurable.ennreal_ofReal
  have hQm : Measurable Q := Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hmeas i j
  have hQ : ∫⁻ x, Q x ∂gauss n = (n : ENNReal) * n := by
    simp only [Q]
    rw [lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hmeas i j]
    have : ∀ i, ∫⁻ x, ∑ j, ENNReal.ofReal (‖G x i j‖ ^ 2) ∂gauss n = n := by
      intro i
      rw [lintegral_finsetSum _ fun j _ => hmeas i j]
      simp only [hE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsub : {x | Separated f (ε • G x)} ⊆ {x | ENNReal.ofReal t ≤ Q x} := by
    rintro x ⟨hM, hsep⟩
    have h1 := spread _ f hf hsep
    rw [sum_eigen_sq] at h1
    have h2 : ∑ i, ∑ j, ‖(ε • G x) i j‖ ^ 2 = ε ^ 2 * ∑ i, ∑ j, ‖G x i j‖ ^ 2 := by
      simp only [Matrix.smul_apply, norm_smul, mul_pow, Finset.mul_sum, Real.norm_eq_abs, sq_abs]
    rw [h2] at h1
    have h3 : Q x = ENNReal.ofReal (∑ i, ∑ j, ‖G x i j‖ ^ 2) := by
      simp only [Q]
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    show ENNReal.ofReal t ≤ Q x
    rw [h3]
    apply ENNReal.ofReal_le_ofReal
    rw [ht, div_le_iff₀ (by positivity)]
    linarith
  calc gauss n {x | Separated f (ε • G x)} ≤ gauss n {x | ENNReal.ofReal t ≤ Q x} := measure_mono hsub
    _ ≤ (∫⁻ x, Q x ∂gauss n) / ENNReal.ofReal t :=
        meas_ge_le_lintegral_div hQm.aemeasurable (ENNReal.ofReal_pos.2 htpos).ne' ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((n : ℝ) * n / t) := by
        rw [hQ, ENNReal.ofReal_div_of_pos htpos, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ = _ := by
        congr 1
        rw [ht]
        field_simp

lemma tendsto_bound (ε f : ℝ) (hf : 0 < f) (p : ℕ → ENNReal)
    (h : ∀ n : ℕ, 2 ≤ n → p n ≤ ENNReal.ofReal (12 * ε ^ 2 * n / ((n ^ 2 - 1) * f ^ 2))) :
    Tendsto p atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (24 * ε ^ 2 / f ^ 2 / n)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (24 * ε ^ 2 / f ^ 2))
    rwa [ENNReal.ofReal_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  refine (h n hn).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) ^ 2 - 1) := by nlinarith
  have h3 : 0 ≤ 12 * ε ^ 2 * f ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this h3]

end zero

section ensembles

variable {n : ℕ}

lemma second_moment (p : Fin n × Fin n) : ∫⁻ x, ENNReal.ofReal (x p ^ 2) ∂gauss n = 1 := by
  have hmp : MeasurePreserving (Function.eval p) (gauss n) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ => gaussianReal 0 1) p
  have h1 : ∫⁻ x, ENNReal.ofReal (x p ^ 2) ∂gauss n = ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂gaussianReal 0 1 :=
    hmp.lintegral_comp (f := fun y => ENNReal.ofReal (y ^ 2)) (by fun_prop)
  have hint : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at hv
  have hv' : ∫ y, y ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using hv
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => sq_nonneg y), hv',
    ENNReal.ofReal_one]

lemma good_sym : Good (symGauss (n := n)) where
  herm x := by
    ext i j
    simp [symGauss, min_comm, max_comm]
  surj K hK := by
    refine ⟨fun p => K p.1 p.2, ?_⟩
    ext i j
    simp only [symGauss, Matrix.of_apply]
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      simpa using hK.apply i j
  pol i j := pol_coord (𝕜 := ℝ) (min i j, max i j)

lemma sqrt_two_ne : ((√2 : ℝ) : ℂ) ≠ 0 := by
  have : (√2 : ℝ) ≠ 0 := by positivity
  exact_mod_cast this

lemma good_herm : Good (hermGauss (n := n)) where
  herm x := by
    ext i j
    simp only [hermGauss, conjTranspose_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with h | h | h
    · rw [if_neg h.ne', if_neg h.not_gt, if_neg h.ne, if_pos h]
      simp
    · subst h; simp
    · rw [if_neg h.ne, if_pos h, if_neg h.ne', if_neg h.not_gt]
      simp [sub_eq_add_neg]
  surj K hK := by
    refine ⟨fun p => if p.1 = p.2 then (K p.1 p.2).re else if p.1 < p.2 then √2 * (K p.1 p.2).re
      else √2 * (K p.2 p.1).im, ?_⟩
    ext i j
    simp only [hermGauss, Matrix.of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp only [if_neg h.ne, if_pos h, if_neg h.ne', if_neg h.not_gt]
      rw [div_eq_iff sqrt_two_ne]
      apply Complex.ext <;> simp <;> ring
    · subst h
      simp only [if_true]
      have := hK.apply i i
      rw [RCLike.star_def, Complex.conj_eq_iff_re] at this
      exact this
    · simp only [if_neg h.ne, if_pos h, if_neg h.ne', if_neg h.not_gt]
      rw [div_eq_iff sqrt_two_ne, ← hK.apply i j]
      apply Complex.ext <;> simp <;> ring
  pol i j := by
    simp only [hermGauss, Matrix.of_apply]
    have hc := fun p : Fin n × Fin n => pol_coord (𝕜 := ℂ) p
    split_ifs with h1 h2
    · exact hc (i, i)
    · simp only [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (Subalgebra.add_mem _ (hc (i, j))
        (Subalgebra.mul_mem _ (pol_const Complex.I) (hc (j, i)))) (pol_const _)
    · simp only [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (Subalgebra.sub_mem _ (hc (j, i))
        (Subalgebra.mul_mem _ (pol_const Complex.I) (hc (i, j)))) (pol_const _)

lemma mom_sym (i j : Fin n) : ∫⁻ x, ENNReal.ofReal (‖symGauss x i j‖ ^ 2) ∂gauss n = 1 := by
  simp only [symGauss, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
  exact second_moment _

lemma mom_half (p q : Fin n × Fin n) :
    ∫⁻ x, ENNReal.ofReal ((x p ^ 2 + x q ^ 2) / 2) ∂gauss n = 1 := by
  have : ∀ x : Fin n × Fin n → ℝ, ENNReal.ofReal ((x p ^ 2 + x q ^ 2) / 2) =
      ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (x p ^ 2) + ENNReal.ofReal (x q ^ 2)) := by
    intro x
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  simp only [this]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop), second_moment, second_moment,
    show (1 : ENNReal) + 1 = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma mom_herm (i j : Fin n) : ∫⁻ x, ENNReal.ofReal (‖hermGauss x i j‖ ^ 2) ∂gauss n = 1 := by
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha : ∀ a b : ℝ, ‖((a : ℂ) + Complex.I * b) / (√2 : ℝ)‖ ^ 2 = (a ^ 2 + b ^ 2) / 2 := by
    intro a b
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hs, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp; ring
  have hb : ∀ a b : ℝ, ‖((a : ℂ) - Complex.I * b) / (√2 : ℝ)‖ ^ 2 = (a ^ 2 + b ^ 2) / 2 := by
    intro a b
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hs, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp; ring
  simp only [hermGauss, Matrix.of_apply]
  by_cases h1 : i = j
  · simp only [if_pos h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact second_moment _
  · simp only [if_neg h1]
    by_cases h2 : i < j
    · simp only [if_pos h2, ha]; exact mom_half _ _
    · simp only [if_neg h2, hb]; exact mom_half _ _

end ensembles

end OMA.P_mo_146175_c2

open OMA.P_mo_146175_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_146175_c2.main := by
  refine ⟨fun n δ hδ => uniform_gap _ good_sym δ hδ, fun n δ hδ => uniform_gap _ good_herm δ hδ,
    fun n ε f hn hε hf => ⟨zero_bound _ good_sym mom_sym ε f hn hε hf,
      zero_bound _ good_herm mom_herm ε f hn hε hf⟩,
    fun ε f hε hf => ⟨tendsto_bound ε f hf _ fun n hn => zero_bound _ good_sym mom_sym ε f hn hε hf,
      tendsto_bound ε f hf _ fun n hn => zero_bound _ good_herm mom_herm ε f hn hε hf⟩⟩
