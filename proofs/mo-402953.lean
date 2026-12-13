import OMAStatements.S_mo_402953
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_402953

namespace OMA.X224w6A

variable {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)

theorem dual_eq_iff (i j : I) : i = F.dual j ↔ j = F.dual i := by
  constructor
  · rintro rfl; rw [F.dual_dual]
  · rintro rfl; rw [F.dual_dual]

theorem cyc (a i j : I) : F.coeff a i (F.dual j) = F.coeff i j (F.dual a) := by
  have h := F.assoc a i j F.unit
  simp only [F.frobenius_unit, mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_ite_eq' Finset.univ (F.dual j)] at h
  have h2 : (∑ r : I, if a = F.dual r then F.coeff i j r else 0) = F.coeff i j (F.dual a) := by
    rw [Finset.sum_eq_single (F.dual a)]
    · simp [F.dual_dual]
    · intro b _ hb
      rw [if_neg]
      intro hab; apply hb; rw [hab, F.dual_dual]
    · simp
  simpa [h2] using h

theorem cyc' (x y z : I) : F.coeff x y z = F.coeff y (F.dual z) (F.dual x) := by
  have := cyc F x y (F.dual z)
  rwa [F.dual_dual] at this

theorem sum_dual {M : Type*} [AddCommMonoid M] (f : I → M) :
    ∑ i : I, f (F.dual i) = ∑ i : I, f i := by
  have hb : Function.Bijective F.dual :=
    Function.Involutive.bijective (fun i => F.dual_dual i)
  exact Fintype.sum_bijective F.dual hb _ _ (fun _ => rfl)

variable {K : Type*} [Field K]

theorem casimir_apply (k : I) :
    fCasimir F k = ∑ i : I, ((F.coeff i (F.dual i) k : ℕ) : K) := by
  unfold fCasimir fMul fBasis
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq]

theorem nat_comm (a k : I) :
    ∑ j : I, (∑ i : I, F.coeff i (F.dual i) j) * F.coeff a j k =
      ∑ i : I, (∑ m : I, F.coeff m (F.dual m) i) * F.coeff i a k := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hL : ∀ i : I, ∑ j : I, F.coeff i (F.dual i) j * F.coeff a j k =
      ∑ r : I, F.coeff a i r * F.coeff r (F.dual i) k := by
    intro i
    rw [F.assoc a i (F.dual i) k]
  rw [Finset.sum_congr rfl (fun i _ => hL i)]
  rw [Finset.sum_comm (f := fun i m => F.coeff m (F.dual m) i * F.coeff i a k)]
  have hR : ∀ m : I, ∑ i : I, F.coeff m (F.dual m) i * F.coeff i a k =
      ∑ r : I, F.coeff (F.dual m) a r * F.coeff m r k := by
    intro m
    rw [F.assoc m (F.dual m) a k]
  rw [Finset.sum_congr rfl (fun m _ => hR m)]
  -- RHS: reindex m -> t, r -> dual s
  have hR2 : ∀ m : I, ∑ r : I, F.coeff (F.dual m) a r * F.coeff m r k =
      ∑ s : I, F.coeff a s m * F.coeff m (F.dual s) k := by
    intro m
    rw [← sum_dual F (fun r => F.coeff (F.dual m) a r * F.coeff m r k)]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [cyc' F (F.dual m) a (F.dual s), F.dual_dual, F.dual_dual]
  rw [Finset.sum_congr rfl (fun m _ => hR2 m), Finset.sum_comm]

theorem part1 (x : I → K) : fMul F x (fCasimir F) = fMul F (fCasimir F) x := by
  funext k
  simp only [fMul, casimir_apply]
  have h := fun a => congrArg (fun n : ℕ => (n : K)) (nat_comm F a k)
  simp only [Nat.cast_sum, Nat.cast_mul] at h
  have e1 : ∀ a, ∑ j : I, x a * (∑ i : I, ((F.coeff i (F.dual i) j : ℕ) : K)) *
      (F.coeff a j k : K) = x a * ∑ j : I, (∑ i : I, ((F.coeff i (F.dual i) j : ℕ) : K)) *
      (F.coeff a j k : K) := by
    intro a; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
  rw [Finset.sum_congr rfl (fun a _ => e1 a)]
  rw [Finset.sum_comm]
  have e2 : ∀ a, ∑ i : I, (∑ m : I, ((F.coeff m (F.dual m) i : ℕ) : K)) * x a *
      (F.coeff i a k : K) = x a * ∑ i : I, (∑ m : I, ((F.coeff m (F.dual m) i : ℕ) : K)) *
      (F.coeff i a k : K) := by
    intro a; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
  rw [Finset.sum_congr rfl (fun a _ => e2 a)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [h a]

theorem mul_basis_unit (i : I) (y : I → K) :
    fMul F (fBasis i) y F.unit = y (F.dual i) := by
  unfold fMul fBasis
  rw [Finset.sum_eq_single i (by intro b _ hb; simp [hb]) (by simp)]
  simp only [if_true, one_mul, F.frobenius_unit]
  rw [Finset.sum_eq_single (F.dual i)]
  · simp [F.dual_dual]
  · intro b _ hb
    rw [if_neg]
    · simp
    · intro h; apply hb; rw [h, F.dual_dual]
  · simp

theorem charEval_basis (χ : FusionChar F (K := K)) (i : I) :
    charEval F χ (fBasis i) = χ.val i := by
  unfold charEval fBasis
  simp

theorem idem_dual {χ : FusionChar F (K := K)} (E : Summand1D F χ) (i : I) :
    E.idem (F.dual i) = χ.val i * fTrace F E.idem := by
  have h := congrFun (E.absorb_left (fBasis i)) F.unit
  rw [mul_basis_unit, charEval_basis] at h
  simpa [fSmul, fTrace] using h

theorem part2 (χ : FusionChar F (K := K)) (E : Summand1D F χ) :
    formalCodegree1 F E = ∑ i : I, χ.val i * χ.val (F.dual i) := by
  unfold formalCodegree1
  apply inv_eq_of_mul_eq_one_right
  have h := E.eval_eq_one
  unfold charEval at h
  rw [← sum_dual F (fun i => E.idem i * χ.val i)] at h
  simp only [idem_dual] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => by ring)

theorem part3 (χ : FusionChar F (K := ℂ)) (E : Summand1D F χ)
    (hs : ∀ i, χ.val (F.dual i) = star (χ.val i)) :
    0 < (∑ i : I, Complex.normSq (χ.val i)) ∧
      ((∑ i : I, Complex.normSq (χ.val i) : ℝ) : ℂ) = formalCodegree1 F E := by
  constructor
  · have h1 : Complex.normSq (χ.val F.unit) ≤ ∑ i : I, Complex.normSq (χ.val i) :=
      Finset.single_le_sum (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ _)
    rw [χ.unit_eq, Complex.normSq_one] at h1
    linarith
  · rw [part2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hs, Complex.star_def, Complex.mul_conj]

theorem swap4 (f : I → I → I → I → K) :
    ∑ r : I, ∑ c : I, ∑ a : I, ∑ b : I, f r c a b =
      ∑ a : I, ∑ b : I, ∑ c : I, ∑ r : I, f r c a b := by
  calc ∑ r : I, ∑ c : I, ∑ a : I, ∑ b : I, f r c a b
        = ∑ r : I, ∑ a : I, ∑ b : I, ∑ c : I, f r c a b := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a : I, ∑ r : I, ∑ b : I, ∑ c : I, f r c a b := Finset.sum_comm
    _ = ∑ a : I, ∑ b : I, ∑ r : I, ∑ c : I, f r c a b :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a : I, ∑ b : I, ∑ c : I, ∑ r : I, f r c a b :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))

theorem swap3 (g : I → I → I → I → K) :
    ∑ a : I, ∑ s : I, ∑ b : I, ∑ c : I, g a s b c =
      ∑ a : I, ∑ b : I, ∑ c : I, ∑ s : I, g a s b c := by
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => Finset.sum_comm)

theorem fMul_assoc (x y z : I → K) :
    fMul F (fMul F x y) z = fMul F x (fMul F y z) := by
  funext k
  unfold fMul
  simp only [Finset.sum_mul, Finset.mul_sum]
  have h4 := swap4 (fun r c a b => x a * y b * (F.coeff a b r : K) * z c * (F.coeff r c k : K))
  have h3 := swap3 (fun a s b c => x a * (y b * z c * (F.coeff b c s : K)) * (F.coeff a s k : K))
  beta_reduce at h4 h3
  rw [h4, h3]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun c _ => ?_)))
  have hc := congrArg (fun n : ℕ => (n : K)) (F.assoc a b c k)
  simp only [Nat.cast_sum, Nat.cast_mul] at hc
  calc ∑ r : I, x a * y b * (F.coeff a b r : K) * z c * (F.coeff r c k : K)
        = x a * y b * z c * ∑ r : I, (F.coeff a b r : K) * (F.coeff r c k : K) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = x a * y b * z c * ∑ r : I, (F.coeff b c r : K) * (F.coeff a r k : K) := by rw [hc]
    _ = ∑ s : I, x a * (y b * z c * (F.coeff b c s : K)) * (F.coeff a s k : K) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)

section Block

variable {d : ℕ} (B : MatrixBlock F d (K := K))

theorem rho_zero : B.rho 0 = 0 := by
  have h := B.rho_smul 0 0
  have e : fSmul (0 : K) (0 : I → K) = 0 := by funext k; simp [fSmul]
  rw [e, zero_smul] at h
  exact h

theorem rho_sum {ι : Type*} (s : Finset ι) (f : ι → I → K) :
    B.rho (∑ i ∈ s, f i) = ∑ i ∈ s, B.rho (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rho_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact B.rho_add _ _

theorem expand (x : I → K) : x = ∑ i : I, fSmul (x i) (fBasis i) := by
  funext k
  simp [Finset.sum_apply, fSmul, fBasis]

theorem rho_expand (x : I → K) : B.rho x = ∑ i : I, x i • B.rho (fBasis i) := by
  conv_lhs => rw [expand x]
  rw [rho_sum]
  simp [B.rho_smul]

theorem key (i : I) (p r : Fin d) :
    B.rho (fBasis i) p r = B.codegree * B.sigma (Matrix.single r p 1) (F.dual i) := by
  have h := B.trace_formula (fMul F (fBasis i) (B.sigma (Matrix.single r p 1)))
  rw [fMul_assoc, B.sigma_idem, B.rho_mul, B.rho_sigma, Matrix.trace_mul_single] at h
  unfold fTrace at h
  rw [mul_basis_unit] at h
  simpa using h.symm

theorem casimir_sum : (fCasimir F : I → K) = ∑ i : I, fMul F (fBasis i) (fBasis (F.dual i)) := by
  funext k
  simp [fCasimir, Finset.sum_apply]

theorem part4 : B.rho (fCasimir F) = ((d : K) * B.codegree) • (1 : Matrix (Fin d) (Fin d) K) := by
  ext p s
  rw [casimir_sum, rho_sum]
  simp only [B.rho_mul, Matrix.sum_apply, Matrix.mul_apply]
  simp only [key F B _ p]
  have e1 : ∀ r : Fin d, ∑ i : I, B.sigma (Matrix.single r p 1) (F.dual i) *
      B.rho (fBasis (F.dual i)) r s = (Matrix.single r p (1 : K)) r s := by
    intro r
    rw [sum_dual F (fun i => B.sigma (Matrix.single r p 1) i * B.rho (fBasis i) r s)]
    have := congrArg (fun M : Matrix (Fin d) (Fin d) K => M r s) (rho_expand F B (B.sigma (Matrix.single r p 1)))
    simp only [B.rho_sigma, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact this.symm
  calc ∑ i : I, ∑ r : Fin d, B.codegree * B.sigma (Matrix.single r p 1) (F.dual i) *
        B.rho (fBasis (F.dual i)) r s
      = B.codegree * ∑ r : Fin d, ∑ i : I, B.sigma (Matrix.single r p 1) (F.dual i) *
        B.rho (fBasis (F.dual i)) r s := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = B.codegree * ∑ r : Fin d, (Matrix.single r p (1 : K)) r s := by simp only [e1]
    _ = (((d : K) * B.codegree) • (1 : Matrix (Fin d) (Fin d) K)) p s := by
        simp only [Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hps : p = s
        · subst hps; simp; ring
        · simp [hps, Ne.symm hps]

end Block

end OMA.X224w6A

open OMA.X224w6A in
theorem OMA.solution : type_of% @OMA.S_mo_402953.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro I _ _ F K _ x
    exact part1 F x
  · intro I _ _ F K _ χ E
    exact part2 F χ E
  · intro I _ _ F χ E hs
    exact part3 F χ E hs
  · intro I _ _ F K _ d B
    exact part4 F B
  · intro G _ _ _ K _ _
    constructor
    · funext k
      rw [casimir_apply]
      simp [groupFusionDatum, fSmul, fBasis, eq_comm]
    · simp [formalCodegree1, fTrace, trivialGroupSummand]
