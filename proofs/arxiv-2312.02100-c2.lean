import OMAStatements.S_arxiv_2312_02100_c2
import Mathlib

namespace PCurvProof

open Polynomial Matrix OMA.S_arxiv_2312_02100_c2

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

lemma coeff_coefD (D : Derivation k K K) (f : K[X]) (i : ℕ) : (coefD D f).coeff i = D (f.coeff i) := by
  simp only [coefD, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

/-- The extended derivation as a linear map. -/
noncomputable def extL (D : Derivation k K K) : K[X] →ₗ[k] K[X] where
  toFun := coefD D
  map_add' f g := by ext i; simp [coeff_coefD]
  map_smul' c f := by ext i; simp [coeff_coefD]

lemma coefD_add (D : Derivation k K K) (f g : K[X]) : coefD D (f + g) = coefD D f + coefD D g := map_add (extL D) f g

lemma coefD_mul (D : Derivation k K K) (f g : K[X]) : coefD D (f * g) = f * coefD D g + coefD D f * g := by
  ext i
  simp only [coeff_coefD, coeff_mul, coeff_add, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

lemma coefD_C (D : Derivation k K K) (a : K) : coefD D (C a) = C (D a) := by
  ext i; rw [coeff_coefD, coeff_C, coeff_C]; split_ifs <;> simp

lemma coefD_X (D : Derivation k K K) : coefD D (X : K[X]) = 0 := by
  ext i; rw [coeff_coefD, coeff_X]; split_ifs <;> simp

lemma coefD_shift (D : Derivation k K K) {t : K} (ht : D t = 0) (f : K[X]) :
    coefD D (f.comp (X - C t)) = (coefD D f).comp (X - C t) := by
  have h0 : coefD D (X - C t : K[X]) = 0 := by
    have : coefD D (X - C t : K[X]) = coefD D X - coefD D (C t) := map_sub (extL D) _ _
    rw [this, coefD_X, coefD_C, ht]; simp
  have hp : ∀ m : ℕ, coefD D ((X - C t : K[X]) ^ m) = 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, ← C_1, coefD_C]; simp
    | succ m ih => rw [pow_succ, coefD_mul, h0, ih]; simp
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp, coefD_add, hf, hg, coefD_add, add_comp]
  | monomial m a =>
    have h1 : coefD D (monomial m a) = monomial m (D a) := by
      ext i; rw [coeff_coefD, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    rw [h1, monomial_comp, monomial_comp, coefD_mul, hp, coefD_C]; simp

/-- The connection as a linear map over the constants. -/
noncomputable def nab (D : Derivation k K K) (t : K) (B : Matrix (Fin n) (Fin n) K[X]) :
    Module.End k (Fin n → K[X]) where
  toFun := nabla D t B
  map_add' u v := by
    ext1 i; simp only [nabla, Pi.add_apply, coefD_add, mulVec_add]; ring
  map_smul' c v := by
    have h : ∀ f : K[X], coefD D (c • f) = c • coefD D f := fun f => map_smul (extL D) c f
    ext1 i
    simp only [nabla, Pi.smul_apply, h, mulVec_smul, RingHom.id_apply, smul_add, mul_smul_comm]

lemma nab_apply (D : Derivation k K K) (t : K) (B : Matrix (Fin n) (Fin n) K[X]) (v) :
    nab D t B v = nabla D t B v := rfl

/-- Multiplication by a polynomial. -/
noncomputable def L (n : ℕ) (f : K[X]) : Module.End k (Fin n → K[X]) := Algebra.lsmul k k (Fin n → K[X]) f

lemma L_apply (f : K[X]) (v : Fin n → K[X]) : L (k := k) n f v = f • v := rfl

lemma nab_L (D : Derivation k K K) (t : K) (B : Matrix (Fin n) (Fin n) K[X]) (f : K[X]) :
    nab D t B * L n f - L n f * nab D t B = L n (C t * coefD D f) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, L_apply, nab_apply, nabla, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, coefD_mul, mulVec_smul]
  ring

lemma pcurv_linear (p : ℕ) [Fact p.Prime] [CharP k p] [NeZero n] (D : Derivation k K K) {t : K} (ht : D t = 0)
    (hD : ∀ a, D^[p] a = D a) (B : Matrix (Fin n) (Fin n) K[X]) (f : K[X]) (v : Fin n → K[X]) :
    pCurv p D t B (f • v) = f • pCurv p D t B v := by
  let E := Module.End k (Fin n → K[X])
  let a : E := nab D t B
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hCt : coefD D (C t) = 0 := by rw [coefD_C, ht, C_0]
  have hit : ∀ m : ℕ, ((LinearMap.mulLeft k a - LinearMap.mulRight k a) ^ m) (L n f) =
      L n (C t ^ m * (coefD D)^[m] f) := by
    intro m
    have hc : ∀ m : ℕ, coefD D (C t ^ m) = 0 := fun m => by rw [← C_pow, coefD_C, Derivation.leibniz_pow, ht]; simp
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, nab_L, coefD_mul, hc, Function.iterate_succ_apply']
      congr 1; ring
  have hitD : (coefD D)^[p] f = coefD D f := by
    ext i
    have : ∀ m : ℕ, ((coefD D)^[m] f).coeff i = D^[m] (f.coeff i) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', coeff_coefD, ih, Function.iterate_succ_apply']
    rw [this, hD, coeff_coefD]
  have : CharP (Module.End k E) p := charP_of_injective_algebraMap (algebraMap k (Module.End k E)).injective p
  have hcm : Commute (LinearMap.mulLeft k a : Module.End k E) (LinearMap.mulRight k a : Module.End k E) :=
    LinearMap.commute_mulLeft_right (R := k) a a
  have hF := sub_pow_char_of_commute (R := Module.End k E) (p := p) hcm
  have h1 := hit p
  rw [hF, LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, hitD] at h1
  have h2 := congrArg (fun T : E => T v) h1
  have h3 := congrArg (fun T : E => T v) (nab_L D t B f)
  have hpw : ∀ w, (a ^ p) w = (nabla D t B)^[p] w := fun w => Module.End.pow_apply _ _ _
  have h2' : (a ^ p) (f • v) - f • (a ^ p) v = (C t ^ p * coefD D f) • v := h2
  rw [hpw, hpw] at h2'
  have e1 : (nabla D t B)^[p] (f • v) = (C t ^ p * coefD D f) • v + f • (nabla D t B)^[p] v := sub_eq_iff_eq_add.mp h2'
  have e2 : nabla D t B (f • v) = (C t * coefD D f) • v + f • nabla D t B v := sub_eq_iff_eq_add.mp h3
  have e3 : (C t : K[X]) ^ p = C t ^ (p - 1) * C t := by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)]
  rw [pCurv, pCurv, e1, e2, e3]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma pcurv_add (p : ℕ) (D : Derivation k K K) (t : K) (B : Matrix (Fin n) (Fin n) K[X]) (u v : Fin n → K[X]) :
    pCurv p D t B (u + v) = pCurv p D t B u + pCurv p D t B v := by
  have h1 := map_add ((nab D t B) ^ p) u v
  have h2 := map_add (nab D t B) u v
  simp only [Module.End.pow_apply] at h1
  have h1' : (nabla D t B)^[p] (u + v) = (nabla D t B)^[p] u + (nabla D t B)^[p] v := h1
  have h2' : nabla D t B (u + v) = nabla D t B u + nabla D t B v := h2
  rw [pCurv, h1', h2', pCurv, pCurv, smul_add]; abel

/-- The matrix of the `p`-curvature. -/
noncomputable def PM (p : ℕ) (D : Derivation k K K) (t : K) (B : Matrix (Fin n) (Fin n) K[X]) :
    Matrix (Fin n) (Fin n) K[X] := Matrix.of fun i j => pCurv p D t B (Pi.single j 1) i

lemma PM_spec (p : ℕ) [Fact p.Prime] [CharP k p] [NeZero n] (D : Derivation k K K) {t : K} (ht : D t = 0)
    (hD : ∀ a, D^[p] a = D a) (B : Matrix (Fin n) (Fin n) K[X]) (v : Fin n → K[X]) :
    pCurv p D t B v = PM p D t B *ᵥ v := by
  let T : (Fin n → K[X]) →ₗ[K[X]] (Fin n → K[X]) :=
    { toFun := pCurv p D t B, map_add' := pcurv_add p D t B, map_smul' := pcurv_linear p D ht hD B }
  have : LinearMap.toMatrix' T = PM p D t B := by
    ext1 i j; rw [LinearMap.toMatrix'_apply]; rfl
  rw [← this, LinearMap.toMatrix'_mulVec]; rfl

lemma nabla_shift (D : Derivation k K K) {t : K} (ht : D t = 0) (B : Matrix (Fin n) (Fin n) K[X]) (v : Fin n → K[X]) :
    nabla D t (shift t B) (fun i => (v i).comp (X - C t)) = fun i => (nabla D t B v i).comp (X - C t) := by
  funext i
  simp only [nabla, coefD_shift D ht, add_comp, mul_comp, C_comp, mulVec, dotProduct, shift, Matrix.map_apply]
  congr 1
  rw [← coe_compRingHom_apply, map_sum]
  simp

lemma PM_shift (p : ℕ) (D : Derivation k K K) {t : K} (ht : D t = 0) (B : Matrix (Fin n) (Fin n) K[X]) :
    PM p D t (shift t B) = shift t (PM p D t B) := by
  ext1 i j
  have hit : ∀ (m : ℕ) (v : Fin n → K[X]), (nabla D t (shift t B))^[m] (fun i => (v i).comp (X - C t)) =
      fun i => ((nabla D t B)^[m] v i).comp (X - C t) := by
    intro m v
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, nabla_shift D ht, Function.iterate_succ_apply']
  have hs : (Pi.single j 1 : Fin n → K[X]) = fun i => ((Pi.single j 1 : Fin n → K[X]) i).comp (X - C t) := by
    funext i; rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h]
  show pCurv p D t (shift t B) (Pi.single j 1) i = (pCurv p D t B (Pi.single j 1) i).comp (X - C t)
  rw [pCurv, hs, hit, nabla_shift D ht, pCurv]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_comp, mul_comp, pow_comp, C_comp, ← hs]

lemma PM_comm (p : ℕ) [Fact p.Prime] [CharP k p] [NeZero n] (D : Derivation k K K) {t : K} (ht : D t = 0)
    (hD : ∀ a, D^[p] a = D a) (B S : Matrix (Fin n) (Fin n) K[X])
    (hS : ∀ v, nabla D t (shift t B) (S *ᵥ v) = S *ᵥ nabla D t B v) :
    shift t (PM p D t B) * S = S * PM p D t B := by
  have hit : ∀ (m : ℕ) v, (nabla D t (shift t B))^[m] (S *ᵥ v) = S *ᵥ (nabla D t B)^[m] v := by
    intro m v
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hS, Function.iterate_succ_apply']
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← PM_shift p D ht, ← Matrix.mulVec_mulVec, ← PM_spec p D ht hD,
    ← Matrix.mulVec_mulVec, ← PM_spec p D ht hD, pCurv, hit, hS, pCurv, mulVec_sub, mulVec_smul]

lemma conn_coeff_zero (B₀ B₁ : Matrix (Fin n) (Fin n) K) (v : Fin n → K[X]) (i : Fin n) :
    ((conn B₀ B₁ *ᵥ v) i).coeff 0 = (B₁ *ᵥ fun j => (v j).coeff 0) i := by
  simp [conn, mulVec, dotProduct, finsetSum_coeff, add_mul, mul_assoc]

lemma conn_coeff_succ (B₀ B₁ : Matrix (Fin n) (Fin n) K) (v : Fin n → K[X]) (i : Fin n) (m : ℕ) :
    ((conn B₀ B₁ *ᵥ v) i).coeff (m + 1) =
      (B₀ *ᵥ fun j => (v j).coeff m) i + (B₁ *ᵥ fun j => (v j).coeff (m + 1)) i := by
  simp [conn, mulVec, dotProduct, finsetSum_coeff, add_mul, mul_assoc, Finset.sum_add_distrib, coeff_X_mul]

/-- Degrees and leading coefficients of the iterates. -/
lemma iter_top (D : Derivation k K K) (t : K) (B₀ B₁ : Matrix (Fin n) (Fin n) K) (w : Fin n → K) (m : ℕ) :
    (∀ r, m < r → ∀ i, ((nabla D t (conn B₀ B₁))^[m] (fun i => C (w i)) i).coeff r = 0) ∧
      (fun i => ((nabla D t (conn B₀ B₁))^[m] (fun i => C (w i)) i).coeff m) = (B₀ ^ m) *ᵥ w := by
  induction m with
  | zero =>
    refine ⟨fun r hr i => ?_, ?_⟩
    · simp [coeff_C, hr.ne']
    · simp
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · intro r hr i
      obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      rw [Function.iterate_succ_apply', nabla, coeff_add, coeff_C_mul, coeff_coefD, h1 _ (by omega), conn_coeff_succ]
      have e1 : (fun j => ((nabla D t (conn B₀ B₁))^[m] (fun i => C (w i)) j).coeff r) = 0 :=
        funext fun j => h1 _ (by omega) j
      have e2 : (fun j => ((nabla D t (conn B₀ B₁))^[m] (fun i => C (w i)) j).coeff (r + 1)) = 0 :=
        funext fun j => h1 _ (by omega) j
      rw [e1, e2]; simp
    · funext i
      rw [Function.iterate_succ_apply', nabla, coeff_add, coeff_C_mul, coeff_coefD, h1 _ (by omega), conn_coeff_succ]
      have e2 : (fun j => ((nabla D t (conn B₀ B₁))^[m] (fun i => C (w i)) j).coeff (m + 1)) = 0 :=
        funext fun j => h1 _ (by omega) j
      rw [h2, e2, pow_succ', ← Matrix.mulVec_mulVec]; simp

/-- The constant terms of the iterates. -/
lemma iter_bot (D : Derivation k K K) (t : K) (B₀ B₁ : Matrix (Fin n) (Fin n) K) (hB : ∀ i j, D (B₁ i j) = 0)
    (w : Fin n → K) (hw : ∀ i, D (w i) = 0) (m : ℕ) :
    (fun i => ((nabla D t (conn B₀ B₁))^[m] (fun i => C (w i)) i).coeff 0) = (B₁ ^ m) *ᵥ w := by
  have hd : ∀ (m : ℕ) i, D ((B₁ ^ m *ᵥ w) i) = 0 := by
    intro m
    induction m with
    | zero => simpa using hw
    | succ m ih =>
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      simp only [mulVec, dotProduct, map_sum, Derivation.leibniz] at ih ⊢
      exact Finset.sum_eq_zero fun j _ => by rw [ih j, hB]; simp
  induction m with
  | zero => simp
  | succ m ih =>
    funext i
    rw [Function.iterate_succ_apply', nabla, coeff_add, coeff_C_mul, coeff_coefD, conn_coeff_zero, ih,
      congrFun ih i, hd, pow_succ', ← Matrix.mulVec_mulVec]
    simp

lemma single_C (j : Fin n) : (Pi.single j 1 : Fin n → K[X]) = fun i => C ((Pi.single j 1 : Fin n → K) i) := by
  funext i; rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h]

lemma PM_like (p : ℕ) [Fact p.Prime] [CharP k p] [NeZero n] (D : Derivation k K K) {t : K} (ht : D t = 0)
    (hD : ∀ a, D^[p] a = D a) (B₀ B₁ : Matrix (Fin n) (Fin n) K) (hB : ∀ i j, D (B₁ i j) = 0)
    (S : Matrix (Fin n) (Fin n) K[X])
    (hS : ∀ v, nabla D t (shift t (conn B₀ B₁)) (S *ᵥ v) = S *ᵥ nabla D t (conn B₀ B₁) v) :
    SteenrodLike p t B₀ B₁ S (PM p D t (conn B₀ B₁)) := by
  have hp := (Fact.out : p.Prime).two_le
  have e : ∀ i j r, (PM p D t (conn B₀ B₁) i j).coeff r =
      ((nabla D t (conn B₀ B₁))^[p] (fun i => C ((Pi.single j 1 : Fin n → K) i)) i).coeff r
        - t ^ (p - 1) * ((nabla D t (conn B₀ B₁))^[1] (fun i => C ((Pi.single j 1 : Fin n → K) i)) i).coeff r := by
    intro i j r
    show (pCurv p D t (conn B₀ B₁) (Pi.single j 1) i).coeff r = _
    rw [pCurv, single_C, Pi.sub_apply, coeff_sub, Pi.smul_apply, smul_eq_mul, ← C_pow, coeff_C_mul]
    rfl
  refine ⟨fun i j => ?_, ?_, ?_, PM_comm p D ht hD _ S hS⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro r hr
    rw [e, (iter_top D t B₀ B₁ _ p).1 r hr, (iter_top D t B₀ B₁ _ 1).1 r (by omega)]; simp
  · ext1 i j
    rw [Matrix.map_apply, e, (iter_top D t B₀ B₁ _ 1).1 p (by omega)]
    have := congrFun (iter_top D t B₀ B₁ (Pi.single j 1) p).2 i
    rw [this]; simp
  · ext1 i j
    have hw : ∀ i, D ((Pi.single j 1 : Fin n → K) i) = 0 := by
      intro i; rcases eq_or_ne i j with rfl | h
      · simp
      · simp [h]
    rw [Matrix.map_apply, e, congrFun (iter_bot D t B₀ B₁ hB _ hw p) i, congrFun (iter_bot D t B₀ B₁ hB _ hw 1) i]
    simp

end

section
variable {K : Type} [Field K] {n : ℕ}

/-- A polynomial in `h` of degree at most `(p - 1) i`, divisible by `hⁱ` and invariant under `h ↦ h - t`, is zero. -/
lemma shift_zero (p : ℕ) [hp : Fact p.Prime] [CharP K p] {t : K} (ht : t ≠ 0) {c : K[X]} {i : ℕ} (hi : 0 < i)
    (hdiv : X ^ i ∣ c) (hdeg : c.natDegree ≤ (p - 1) * i) (hs : c.comp (X - C t) = c) : c = 0 := by
  have h1 : ∀ m : ℕ, (X - C ((m : K) * t)) ^ i ∣ c := by
    intro m
    induction m with
    | zero => simpa using hdiv
    | succ m ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨d.comp (X - C t), ?_⟩
      conv_lhs => rw [← hs, hd]
      rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp]
      congr 2
      rw [Nat.cast_succ, add_mul, one_mul, C_add]; ring
  have h2 : (∏ m : Fin p, (X - C (((m : ℕ) : K) * t)) ^ i) ∣ c := by
    refine Finset.prod_dvd_of_coprime ?_ fun m _ => h1 m
    intro a _ b _ hab
    refine IsCoprime.pow (pairwise_coprime_X_sub_C (s := fun m : Fin p => ((m : ℕ) : K) * t) ?_ hab)
    intro x y hxy
    have := mul_right_cancel₀ ht hxy
    exact Fin.ext (CharP.natCast_injOn_Iio K p x.2 y.2 this)
  by_contra hc
  have h3 := natDegree_le_of_dvd h2 hc
  rw [natDegree_prod_of_monic _ _ fun m _ => (monic_X_sub_C _).pow i] at h3
  simp only [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at h3
  have h4 := h3.trans hdeg
  have := hp.out.pos
  have h5 : (p - 1) * i < p * i := Nat.mul_lt_mul_of_pos_right (by omega) hi
  omega

lemma det_deg {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K[X]) (h : ∀ i j, (M i j).natDegree ≤ m) :
    M.det.natDegree ≤ m * Fintype.card ι := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ _i : ι, m := Finset.sum_le_sum fun i _ => h _ _
    _ = _ := by simp [mul_comm]

lemma charpoly_shift {t : K} {N S : Matrix (Fin n) (Fin n) K[X]} (hS : S.det ≠ 0) (h : shift t N * S = S * N) :
    (shift t N).charpoly = N.charpoly := by
  have h1 : (shift t N).charmatrix * S.map C = S.map C * N.charmatrix := by
    have h2 : (shift t N).map C * S.map (C : K[X] → K[X][X]) = S.map C * N.map C := by
      have := congrArg (fun M => M.map (C : K[X] →+* K[X][X])) h
      simpa only [Matrix.map_mul] using this
    simp only [Matrix.charmatrix, sub_mul, mul_sub, RingHom.mapMatrix_apply]
    rw [h2, (Matrix.scalar_commute (X : K[X][X]) (fun r => Commute.all _ _) (S.map C)).eq]
  have h3 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at h3
  have h4 : (S.map (C : K[X] → K[X][X])).det ≠ 0 := by
    have : (S.map (C : K[X] → K[X][X])).det = C S.det := ((C : K[X] →+* K[X][X]).map_det S).symm
    rw [this]; simpa using hS
  exact mul_left_cancel₀ h4 h3

lemma nilp (p : ℕ) [hp : Fact p.Prime] [CharP K p] {t : K} (ht : t ≠ 0) {N S : Matrix (Fin n) (Fin n) K[X]}
    (hS : S.det ≠ 0) (hdeg : ∀ i j, (N i j).natDegree ≤ p - 1) (h0 : ∀ i j, (N i j).coeff 0 = 0)
    (h : shift t N * S = S * N) : IsNilpotent N := by
  have key : N.charpoly = X ^ n := by
    ext1 j
    rcases lt_trichotomy j n with hj | hj | hj
    · rw [coeff_X_pow, if_neg hj.ne]
      refine shift_zero p ht (i := n - j) (by omega) ?_ ?_ ?_
      · have := Matrix.coeff_charpoly_mem_ideal_pow (M := N) (I := Ideal.span {X})
          (fun i j => Ideal.mem_span_singleton.mpr (X_dvd_iff.mpr (h0 i j))) j
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Fintype.card_fin] at this
        exact this
      · have h1 := Matrix.charpoly_coeff_eq_sum_minors N (n - j) (by rw [Fintype.card_fin]; omega)
        rw [Fintype.card_fin, show n - (n - j) = j by omega] at h1
        rw [h1]
        have h2 : ((-1 : K[X]) ^ (n - j)).natDegree = 0 := by
          rw [show (-1 : K[X]) ^ (n - j) = C ((-1) ^ (n - j)) by simp]; exact natDegree_C _
        refine natDegree_mul_le.trans ?_
        rw [h2, zero_add]
        refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
        have := det_deg (N.submatrix (Subtype.val : s → Fin n) Subtype.val) (m := p - 1) fun a b => hdeg _ _
        rwa [Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2] at this
      · have h1 : (shift t N).charpoly = N.charpoly.map (compRingHom (X - C t)) := by
          rw [← Matrix.charpoly_map]; rfl
        rw [charpoly_shift hS h] at h1
        conv_rhs => rw [h1]
        rw [coeff_map]; rfl
    · subst hj
      have := N.charpoly_monic.coeff_natDegree
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
      rw [this]; simp
    · rw [coeff_X_pow, if_neg hj.ne']
      exact coeff_eq_zero_of_natDegree_lt (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hj)
  refine ⟨n, ?_⟩
  have := Matrix.aeval_self_charpoly N
  rwa [key, map_pow, aeval_X] at this

/-- A nilpotent matrix which commutes with a matrix with separable characteristic polynomial is zero. -/
lemma nilp_zero {E : Type} [Field E] [IsAlgClosed E] {A N : Matrix (Fin n) (Fin n) E} (hA : A.charpoly.Separable)
    (hN : IsNilpotent N) (hc : Commute A N) : N = 0 := by
  classical
  have hnd : A.charpoly.roots.Nodup := nodup_roots hA
  have hcard : Fintype.card A.charpoly.roots.toFinset = n := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnd,
      (splits_iff_card_roots.mp (IsAlgClosed.splits A.charpoly)), Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] 
  have hev : ∀ μ : A.charpoly.roots.toFinset, ∃ v, Module.End.HasEigenvector (Matrix.toLin' A) (μ : E) v := by
    intro μ
    have hr : A.charpoly.IsRoot μ := isRoot_of_mem_roots (Multiset.mem_toFinset.mp μ.2)
    have : Module.End.HasEigenvalue (Matrix.toLin' A) (μ : E) := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']; exact hr
    exact this.exists_hasEigenvector
  choose v hv using hev
  have hli := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A)
    (fun μ : A.charpoly.roots.toFinset => (μ : E)) Subtype.val_injective v hv
  have : Nonempty A.charpoly.roots.toFinset ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · exact Or.inl (Fintype.card_pos_iff.mp (by omega))
  rcases this with hne | hn
  · let b := basisOfLinearIndependentOfCardEqFinrank hli (by rw [hcard]; simp)
    have hb : ∀ μ, b μ = v μ := fun μ => by simp [b]
    have hAb : ∀ μ, A *ᵥ b μ = (μ : E) • b μ := fun μ => by rw [hb]; exact (hv μ).apply_eq_smul
    obtain ⟨m, hm⟩ := hN
    apply Matrix.toLin'.injective
    apply b.ext
    intro μ
    have hw : A *ᵥ (N *ᵥ b μ) = (μ : E) • (N *ᵥ b μ) := by
      rw [Matrix.mulVec_mulVec, hc.eq, ← Matrix.mulVec_mulVec, hAb, mulVec_smul]
    have hco : ∀ ν, ν ≠ μ → b.repr (N *ᵥ b μ) ν = 0 := by
      intro ν hν
      have h1 := congrArg (fun x => b.repr x ν) hw
      have h2 : A *ᵥ (N *ᵥ b μ) = ∑ x, (b.repr (N *ᵥ b μ) x * (x : E)) • b x := by
        conv_lhs => rw [← b.sum_repr (N *ᵥ b μ)]
        rw [Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [mulVec_smul, hAb, smul_smul]
      rw [h2] at h1
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
      rw [b.repr_sum_self] at h1
      have h3 : b.repr (N *ᵥ b μ) ν * ((ν : E) - μ) = 0 := by rw [mul_sub, h1]; ring
      exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr fun h => hν (Subtype.ext h))
    have hsc : N *ᵥ b μ = (b.repr (N *ᵥ b μ) μ) • b μ := by
      conv_lhs => rw [← b.sum_repr (N *ᵥ b μ)]
      exact Finset.sum_eq_single μ (fun ν _ hν => by rw [hco ν hν, zero_smul]) (by simp)
    set c := b.repr (N *ᵥ b μ) μ
    have hpow : ∀ r : ℕ, (N ^ r) *ᵥ b μ = c ^ r • b μ := by
      intro r
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, mulVec_smul, hsc, smul_smul, pow_succ]
    have h4 := hpow m
    rw [hm, Matrix.zero_mulVec] at h4
    have h5 : c = 0 := by
      have := (smul_eq_zero.mp h4.symm).resolve_right (b.ne_zero μ)
      exact eq_zero_of_pow_eq_zero this
    rw [Matrix.toLin'_apply, hsc, h5]; simp
  · subst hn; ext i; exact i.elim0

end

end PCurvProof

open Polynomial Matrix OMA.S_arxiv_2312_02100_c2 PCurvProof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_02100_c2.main := by
  refine ⟨?_, ?_⟩
  · intro k K _ _ _ p _ _ n D t B₀ B₁ S ht hDt hD hB hS hgauge
    have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      refine ⟨0, fun v => Subsingleton.elim _ _, ⟨fun i => i.elim0, Subsingleton.elim _ _, Subsingleton.elim _ _,
        Subsingleton.elim _ _⟩, fun Q _ => ⟨?_, fun A _ _ _ => Subsingleton.elim _ _⟩⟩
      rw [Subsingleton.elim (0 - Q) 0]; exact IsNilpotent.zero
    have : NeZero n := ⟨hn.ne'⟩
    have hF := PM_like p D hDt hD B₀ B₁ hB S hgauge
    refine ⟨PM p D t (conn B₀ B₁), PM_spec p D hDt hD _, hF, fun Q hQ => ?_⟩
    have hnil : IsNilpotent (PM p D t (conn B₀ B₁) - Q) := by
      refine nilp p ht hS (fun i j => ?_) (fun i j => ?_) ?_
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro r hr
        rw [Matrix.sub_apply, coeff_sub]
        rcases (show p ≤ r by omega).eq_or_lt with h | h
        · subst h
          have h1 := congrFun (congrFun (hF.top.trans hQ.top.symm) i) j
          exact sub_eq_zero.mpr h1
        · rw [coeff_eq_zero_of_natDegree_lt ((hF.deg i j).trans_lt h),
            coeff_eq_zero_of_natDegree_lt ((hQ.deg i j).trans_lt h), sub_zero]
      · have h1 := congrFun (congrFun (hF.bot.trans hQ.bot.symm) i) j
        rw [Matrix.sub_apply, coeff_sub]
        exact sub_eq_zero.mpr h1
      · have : shift t (PM p D t (conn B₀ B₁) - Q) = shift t (PM p D t (conn B₀ B₁)) - shift t Q := by
          ext1 i j; simp [shift]
        rw [this, sub_mul, hF.comm, hQ.comm, mul_sub]
    refine ⟨hnil, fun A hA h1 h2 => ?_⟩
    let L := FractionRing K[X]
    let E := AlgebraicClosure L
    let φ : K[X] →+* E := (algebraMap L E).comp (algebraMap K[X] L)
    have hφ : Function.Injective φ := (algebraMap L E).injective.comp (IsFractionRing.injective K[X] L)
    have h3 : (φ.mapMatrix A).charpoly.Separable := by
      rw [RingHom.mapMatrix_apply, Matrix.charpoly_map, ← Polynomial.map_map]
      exact hA.map
    have h4 := nilp_zero h3 (hnil.map φ.mapMatrix) ((h1.sub_right h2).map φ.mapMatrix)
    have h5 : PM p D t (conn B₀ B₁) - Q = 0 := by
      ext1 i j
      have := congrFun (congrFun h4 i) j
      exact hφ (by simpa using this)
    exact sub_eq_zero.mp h5
  · intro k K _ _ _ D t q hq hDq
    refine ⟨by simpa using hq, fun v => ?_⟩
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [nabla, shift, conn, mulVec, dotProduct, coefD_mul, coefD_C, hDq]
    ring
