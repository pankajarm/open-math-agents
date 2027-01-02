import OMAStatements.S_mo_105044_c2
import Mathlib

open OMA.S_mo_105044_c2 MeasureTheory Finset
open scoped Manifold

/-!
# Proof of MathOverflow 105044 (complete edition)

Credit: @pankajarm; question asked on MathOverflow by Mark.Neuhaus (edited by Andrés E. Caicedo;
comments by Paul Siegel and Dan Lee; partial answer for part 1 by Peter Michor); parent statement
statements/mo-105044.lean by @unbowedgod (Danilo Hernandez, pull request 154189); parent proof
proofs/mo-105044.lean credited to @faddat (Jacob Gadikian, pull request 205954) and shortened on
main by @rehaank-au (pull request 363835).

We prove all five conjuncts of `OMA.S_mo_105044_c2.main`:
1. Anticommutation of `homotopy` with contraction by a time-independent horizontal vector field
   (adapting proofs/mo-105044.lean).
2. General time-dependent contraction rule `homotopy (fun t => contract (v t, f t) (ω t)) = - ∫ t in 0..1, contract (v t) (timePart (ω t))`
   using `curryLeft_same` to eliminate the vertical component `f t • (0, 1)`.
3. Graded pullback linearity `homotopy (fun t => wedge (pullback η) (β t)) = (-1)^p • wedge η (homotopy β)`.
4. General integral exterior-product formula for `homotopy (fun t => wedge (α t) (β t))`, proved
   from the antiderivation property of `contract v` on `wedge` via `MultilinearMap.domCoprod_alternization_eq`,
   `Finset.sum_fiberwise`, and `Equiv.Perm.sign_finRotate`.
5. Non-derivation counterexample `α t = (2 * t - 1) • dt`, `β t = (2 * t - 1) • dx` on `ℝ × ℝ`,
   satisfying `homotopy α = 0`, `homotopy β = 0`, and `homotopy (fun t => wedge (α t) (β t)) ≠ 0`.
-/

namespace OMA.P105044_c2

section Contraction

lemma Yanti {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (v : E)
    (η : Form (E × ℝ) (n + 2)) :
    contract v (timePart η) = -timePart (contract (v, 0) η) := by
  ext m
  simp [contract, timePart]
  have hs : ∀ w : Fin (n + 2) → E × ℝ, η (w ∘ Equiv.swap 0 1) = -η w :=
    fun w => η.toAlternatingMap.map_swap w Fin.zero_ne_one
  rw [← hs]
  congr 1
  funext k
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
  · simp
  · simp
  · simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one k)]

lemma timePart_contract_vertical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (s : ℝ) (η : Form (E × ℝ) (n + 2)) :
    timePart (contract ((0 : E), s) η) = 0 := by
  have hvec : ((0 : E), s) = s • ((0 : E), (1 : ℝ)) := by
    ext <;> simp
  have hcon : contract ((0 : E), s) η = s • contract ((0 : E), (1 : ℝ)) η := by
    change η.curryLeft ((0 : E), s) = s • η.curryLeft ((0 : E), (1 : ℝ))
    rw [hvec, map_smul]
  rw [hcon, map_smul]
  have hzero : contract ((0 : E), (1 : ℝ)) (contract ((0 : E), (1 : ℝ)) η) = 0 := by
    simp [contract]
  have htp : timePart (contract ((0 : E), (1 : ℝ)) η) = 0 := by
    change horiz (contract ((0 : E), (1 : ℝ)) (contract ((0 : E), (1 : ℝ)) η)) = 0
    rw [hzero, map_zero]
  rw [htp, smul_zero]

lemma timePart_contract_general {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (v : E) (s : ℝ) (η : Form (E × ℝ) (n + 2)) :
    timePart (contract (v, s) η) = -contract v (timePart η) := by
  have hvec : (v, s) = (v, (0 : ℝ)) + ((0 : E), s) := by
    ext <;> simp
  have hcon : contract (v, s) η = contract (v, (0 : ℝ)) η + contract ((0 : E), s) η := by
    change η.curryLeft (v, s) = η.curryLeft (v, (0 : ℝ)) + η.curryLeft ((0 : E), s)
    rw [hvec, map_add]
  rw [hcon, map_add, timePart_contract_vertical, add_zero]
  have h := congrArg Neg.neg (Yanti v η)
  simpa using h.symm

lemma part1 :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓘(ℝ, E)) ⊤ M]
      {n : ℕ} (ω : M → ℝ → Form (E × ℝ) (n + 2))
      (X : ∀ x : M, TangentSpace (𝓘(ℝ, E)) x),
      (∀ x, Continuous (ω x)) → ∀ (x : M),
      contract (show E from X x) (homotopy (ω x)) =
        -homotopy (fun t => contract ((show E from X x), 0) (ω x t)) := by
  intro E _ _ _ M _ _ _ n ω X hω x
  unfold homotopy
  have hi : IntervalIntegrable (fun t => timePart (ω x t)) volume 0 1 :=
    (timePart.continuous.comp (hω x)).intervalIntegrable 0 1
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi, ← intervalIntegral.integral_neg]
  congr 1
  funext t
  exact Yanti _ _

lemma part2 :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {n : ℕ} (ω : ℝ → Form (E × ℝ) (n + 2)) (v : ℝ → E) (f : ℝ → ℝ),
      Continuous ω → Continuous v → Continuous f →
      homotopy (fun t => contract (v t, f t) (ω t)) =
        - ∫ t in (0 : ℝ)..1, contract (v t) (timePart (ω t)) := by
  intro E _ _ _ n ω v f _ _ _
  unfold homotopy
  rw [← intervalIntegral.integral_neg]
  congr 1
  funext t
  exact timePart_contract_general (v t) (f t) (ω t)

end Contraction

section WedgeAlgebra

lemma castForm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (h : m = n) (α : Form E m) (v : Fin n → E) :
    castForm h α v = α (v ∘ finCongr h) := by
  subst h
  rfl

lemma wedge_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (α : Form E p) (β : Form E q) (v : Fin (p + q) → E) :
    wedge α β v =
      (TensorProduct.lid ℝ ℝ)
        ((α.toAlternatingMap.domCoprod β.toAlternatingMap) (v ∘ finSumFinEquiv)) :=
  rfl

lemma wedge_add_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (α₁ α₂ : Form E p) (β : Form E q) :
    wedge (α₁ + α₂) β = wedge α₁ β + wedge α₂ β := by
  ext v
  simp only [wedge_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.toAlternatingMap_add, ← AlternatingMap.domCoprod'_apply,
    TensorProduct.add_tmul, map_add, AlternatingMap.add_apply]

lemma wedge_smul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (c : ℝ) (α : Form E p) (β : Form E q) :
    wedge (c • α) β = c • wedge α β := by
  ext v
  simp only [wedge_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.toAlternatingMap_smul, ← AlternatingMap.domCoprod'_apply,
    ← TensorProduct.smul_tmul', map_smul, AlternatingMap.smul_apply]

lemma wedge_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (α : Form E p) (β₁ β₂ : Form E q) :
    wedge α (β₁ + β₂) = wedge α β₁ + wedge α β₂ := by
  ext v
  simp only [wedge_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.toAlternatingMap_add, ← AlternatingMap.domCoprod'_apply,
    TensorProduct.tmul_add, map_add, AlternatingMap.add_apply]

lemma wedge_smul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (c : ℝ) (α : Form E p) (β : Form E q) :
    wedge α (c • β) = c • wedge α β := by
  ext v
  simp only [wedge_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.toAlternatingMap_smul, ← AlternatingMap.domCoprod'_apply,
    TensorProduct.tmul_smul, map_smul, AlternatingMap.smul_apply]

lemma norm_wedge_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (α : Form E p) (β : Form E q) :
    ‖wedge α β‖ ≤
      (Fintype.card (Equiv.Perm.ModSumCongr (Fin p) (Fin q)) : ℝ) * ‖α‖ * ‖β‖ := by
  unfold wedge
  refine AlternatingMap.mkContinuous_norm_le _ ?_ _
  positivity

noncomputable def wedgeCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : ℕ) : Form E p →L[ℝ] Form E q →L[ℝ] Form E (p + q) :=
  LinearMap.mkContinuous₂
    { toFun := fun α =>
        { toFun := fun β => wedge α β
          map_add' := fun β₁ β₂ => wedge_add_right α β₁ β₂
          map_smul' := fun c β => wedge_smul_right c α β }
      map_add' := fun α₁ α₂ => by ext β v; exact congrArg (fun f => f v) (wedge_add_left α₁ α₂ β)
      map_smul' := fun c α => by ext β v; exact congrArg (fun f => f v) (wedge_smul_left c α β) }
    (Fintype.card (Equiv.Perm.ModSumCongr (Fin p) (Fin q)) : ℝ)
    (fun α β => norm_wedge_le α β)

lemma wedgeCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (α : Form E p) (β : Form E q) :
    wedgeCLM p q α β = wedge α β :=
  rfl

lemma wedge_compCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p q : ℕ} (L : E →L[ℝ] F) (α : Form F p) (β : Form F q) :
    (wedge α β).compContinuousLinearMap L =
      wedge (α.compContinuousLinearMap L) (β.compContinuousLinearMap L) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, wedge_apply,
    AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  induction σ using Quotient.inductionOn' with
  | h τ =>
    rw [AlternatingMap.domCoprod.summand_mk'', AlternatingMap.domCoprod.summand_mk'']
    rfl

lemma horiz_wedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (α : Form (E × ℝ) p) (β : Form (E × ℝ) q) :
    horiz (wedge α β) = wedge (horiz α) (horiz β) :=
  wedge_compCLM (ContinuousLinearMap.inl ℝ E ℝ) α β

lemma horiz_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (η : Form E p) :
    horiz (pullback η) = η := by
  ext v
  rfl

lemma contract_vertical_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (η : Form E (p + 1)) :
    contract ((0 : E), (1 : ℝ)) (pullback η) = 0 := by
  ext v
  change η (ContinuousLinearMap.fst ℝ E ℝ ∘ Matrix.vecCons ((0 : E), (1 : ℝ)) v) = 0
  have h0 : (ContinuousLinearMap.fst ℝ E ℝ ∘ Matrix.vecCons ((0 : E), (1 : ℝ)) v) 0 = 0 := by
    simp
  exact η.toAlternatingMap.map_coord_zero 0 h0

lemma fact_mul_wedge_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (α : Form E p) (β : Form E q) (v : Fin (p + q) → E) :
    ((p.factorial * q.factorial : ℕ) : ℝ) * wedge α β v =
      ∑ σ : Equiv.Perm (Fin p ⊕ Fin q),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          α (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
          β (fun j => v (finSumFinEquiv (σ (Sum.inr j)))) := by
  have heq := MultilinearMap.domCoprod_alternization_eq α.toAlternatingMap β.toAlternatingMap
  have hval := congrArg (fun f => (TensorProduct.lid ℝ ℝ) (f (v ∘ finSumFinEquiv))) heq
  simp only [Fintype.card_fin] at hval
  have hlhs :
      (TensorProduct.lid ℝ ℝ)
        ((MultilinearMap.alternatization
          (MultilinearMap.domCoprod (α.toAlternatingMap : MultilinearMap ℝ _ _)
            (β.toAlternatingMap : MultilinearMap ℝ _ _))) (v ∘ finSumFinEquiv)) =
        ∑ σ : Equiv.Perm (Fin p ⊕ Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            α (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
            β (fun j => v (finSumFinEquiv (σ (Sum.inr j)))) := by
    rw [MultilinearMap.alternatization_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change (TensorProduct.lid ℝ ℝ)
      ((Equiv.Perm.sign σ : ℤ) •
        (α (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) ⊗ₜ[ℝ]
          β (fun j => v (finSumFinEquiv (σ (Sum.inr j)))))) = _
    rw [map_zsmul, TensorProduct.lid_tmul, smul_eq_mul, zsmul_eq_mul, mul_assoc]
  have hrhs :
      (TensorProduct.lid ℝ ℝ)
        (((p.factorial * q.factorial) • (α.toAlternatingMap.domCoprod β.toAlternatingMap))
          (v ∘ finSumFinEquiv)) =
        ((p.factorial * q.factorial : ℕ) : ℝ) * wedge α β v := by
    rw [AlternatingMap.smul_apply, map_nsmul, nsmul_eq_mul]
    rfl
  rw [← hlhs, hval, hrhs]

end WedgeAlgebra

section Antiderivation

private def insR0 (a b : ℕ) : Unit ⊕ (Fin a ⊕ Fin b) ≃ Fin a ⊕ Fin (b + 1) where
  toFun
    | Sum.inl () => Sum.inr 0
    | Sum.inr (Sum.inl i) => Sum.inl i
    | Sum.inr (Sum.inr j) => Sum.inr j.succ
  invFun
    | Sum.inl i => Sum.inr (Sum.inl i)
    | Sum.inr j => Fin.cases (Sum.inl ()) (fun j' => Sum.inr (Sum.inr j')) j
  left_inv x := by
    rcases x with ⟨⟩ | (i | j) <;> simp
  right_inv x := by
    rcases x with i | j
    · simp
    · refine Fin.cases ?_ ?_ j <;> simp

private def insZ0 (a b : ℕ) : Unit ⊕ (Fin a ⊕ Fin b) ≃ Fin a ⊕ Fin (b + 1) where
  toFun
    | Sum.inl () => (finSumFinEquiv (m := a) (n := b + 1)).symm 0
    | Sum.inr x => (finSumFinEquiv (m := a) (n := b + 1)).symm (finSumFinEquiv x).succ
  invFun y :=
    Fin.cases (Sum.inl ()) (fun k => Sum.inr ((finSumFinEquiv (m := a) (n := b)).symm k))
      ((finSumFinEquiv (m := a) (n := b + 1)) y)
  left_inv x := by
    rcases x with ⟨⟩ | x <;> simp
  right_inv y := by
    generalize hk : (finSumFinEquiv (m := a) (n := b + 1)) y = k
    have hy : y = (finSumFinEquiv (m := a) (n := b + 1)).symm k := by
      rw [← hk, Equiv.symm_apply_apply]
    rw [hy]
    refine Fin.cases ?_ ?_ k <;> simp

private def gammaR (a b : ℕ) : Equiv.Perm (Fin a ⊕ Fin (b + 1)) :=
  (insR0 a b).symm.trans (insZ0 a b)

private def splitR (a b : ℕ) : Fin (a + 1) ⊕ Fin b ≃ Fin a ⊕ Fin (b + 1) :=
  ((finSumFinEquiv (m := a + 1) (n := b)).trans (finCongr (Nat.succ_add a b))).trans
    (finSumFinEquiv (m := a) (n := b + 1)).symm

private lemma sign_gammaR (a b : ℕ) :
    Equiv.Perm.sign (gammaR a b) = (-1 : ℤˣ) ^ a := by
  have hconj :
      gammaR a b = (splitR a b).permCongr (Equiv.Perm.sumCongr (finRotate (a + 1)) 1) := by
    apply Equiv.ext
    intro x
    apply (finSumFinEquiv (m := a) (n := b + 1)).injective
    rcases x with i | j
    · have hi : (i : ℕ) < a := i.isLt
      have hlhs : finSumFinEquiv (gammaR a b (Sum.inl i)) =
          (finSumFinEquiv (Sum.inl i : Fin a ⊕ Fin b)).succ := by
        simp [gammaR, insR0, insZ0]
      have hval_l : (finSumFinEquiv (gammaR a b (Sum.inl i)) : ℕ) = (i : ℕ) + 1 := by
        rw [hlhs]; simp
      have hpre : (splitR a b).symm (Sum.inl i) = Sum.inl i.castSucc := by
        apply (splitR a b).injective
        rw [Equiv.apply_symm_apply]
        apply (finSumFinEquiv (m := a) (n := b + 1)).injective
        apply Fin.ext
        simp [splitR]
      have hrot : finRotate (a + 1) i.castSucc = i.succ := by
        apply Fin.ext
        rw [coe_finRotate]
        have hne : i.castSucc ≠ Fin.last a := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        simp [hne]
      have hrhs : ((finSumFinEquiv (((splitR a b).permCongr
          (Equiv.Perm.sumCongr (finRotate (a + 1)) 1)) (Sum.inl i))) : ℕ) = (i : ℕ) + 1 := by
        simp only [Equiv.permCongr_apply, hpre, Equiv.Perm.sumCongr_apply, Sum.map_inl, hrot]
        simp [splitR]
      exact Fin.ext (hval_l.trans hrhs.symm)
    · refine Fin.cases ?_ ?_ j
      · have hval_l : (finSumFinEquiv (gammaR a b (Sum.inr 0)) : ℕ) = 0 := by
          simp [gammaR, insR0, insZ0]
        have hpre : (splitR a b).symm (Sum.inr 0) = Sum.inl (Fin.last a) := by
          apply (splitR a b).injective
          rw [Equiv.apply_symm_apply]
          apply (finSumFinEquiv (m := a) (n := b + 1)).injective
          apply Fin.ext
          simp [splitR]
        have hrot : finRotate (a + 1) (Fin.last a) = 0 := finRotate_last
        have hrhs : ((finSumFinEquiv (((splitR a b).permCongr
            (Equiv.Perm.sumCongr (finRotate (a + 1)) 1)) (Sum.inr 0))) : ℕ) = 0 := by
          simp only [Equiv.permCongr_apply, hpre, Equiv.Perm.sumCongr_apply, Sum.map_inl, hrot]
          simp [splitR]
        exact Fin.ext (hval_l.trans hrhs.symm)
      · intro j'
        have hlhs : finSumFinEquiv (gammaR a b (Sum.inr j'.succ)) =
            (finSumFinEquiv (Sum.inr j' : Fin a ⊕ Fin b)).succ := by
          simp [gammaR, insR0, insZ0]
        have hval_l : (finSumFinEquiv (gammaR a b (Sum.inr j'.succ)) : ℕ) = a + (j' : ℕ) + 1 := by
          rw [hlhs]; simp
        have hpre : (splitR a b).symm (Sum.inr j'.succ) = Sum.inr j' := by
          apply (splitR a b).injective
          rw [Equiv.apply_symm_apply]
          apply (finSumFinEquiv (m := a) (n := b + 1)).injective
          apply Fin.ext
          simp [splitR]; omega
        have hrhs : ((finSumFinEquiv (((splitR a b).permCongr
            (Equiv.Perm.sumCongr (finRotate (a + 1)) 1)) (Sum.inr j'.succ))) : ℕ) =
            a + (j' : ℕ) + 1 := by
          simp only [Equiv.permCongr_apply, hpre, Equiv.Perm.sumCongr_apply, Sum.map_inr,
            Equiv.Perm.one_apply]
          simp [splitR]; omega
        exact Fin.ext (hval_l.trans hrhs.symm)
  rw [hconj, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, sign_finRotate,
    Equiv.Perm.sign_one, mul_one]
  simp

private def liftR0 (a b : ℕ) (τ : Equiv.Perm (Fin a ⊕ Fin b)) :
    Equiv.Perm (Fin a ⊕ Fin (b + 1)) :=
  ((insZ0 a b).permCongr (Equiv.Perm.sumCongr 1 τ)) * gammaR a b

private lemma liftR0_sign (a b : ℕ) (τ : Equiv.Perm (Fin a ⊕ Fin b)) :
    Equiv.Perm.sign (liftR0 a b τ) = Equiv.Perm.sign τ * (-1 : ℤˣ) ^ a := by
  simp [liftR0, Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
    sign_gammaR]

private lemma liftR0_apply_inr_zero (a b : ℕ) (τ : Equiv.Perm (Fin a ⊕ Fin b)) :
    liftR0 a b τ (Sum.inr 0) = finSumFinEquiv.symm 0 := by
  simp [liftR0, gammaR, insR0, insZ0]

private lemma liftR0_apply_inl (a b : ℕ) (τ : Equiv.Perm (Fin a ⊕ Fin b)) (i : Fin a) :
    finSumFinEquiv (liftR0 a b τ (Sum.inl i)) = (finSumFinEquiv (τ (Sum.inl i))).succ := by
  simp [liftR0, gammaR, insR0, insZ0]

private lemma liftR0_apply_inr_succ (a b : ℕ) (τ : Equiv.Perm (Fin a ⊕ Fin b)) (j : Fin b) :
    finSumFinEquiv (liftR0 a b τ (Sum.inr j.succ)) = (finSumFinEquiv (τ (Sum.inr j))).succ := by
  simp [liftR0, gammaR, insR0, insZ0]

private lemma liftR0_bij (a b : ℕ) :
    ∀ σ : Equiv.Perm (Fin a ⊕ Fin (b + 1)),
      σ⁻¹ (finSumFinEquiv.symm 0) = Sum.inr 0 ↔ ∃ τ, liftR0 a b τ = σ := by
  intro σ
  constructor
  · intro hσ
    have h0 : σ (Sum.inr 0) = finSumFinEquiv.symm 0 := by
      rw [← hσ]
      simp
    let π : Equiv.Perm (Unit ⊕ (Fin a ⊕ Fin b)) :=
      (insZ0 a b).symm.permCongr (σ * (gammaR a b)⁻¹)
    have hπ0 : π (Sum.inl ()) = Sum.inl () := by
      change (insZ0 a b).symm (σ ((gammaR a b)⁻¹ (insZ0 a b (Sum.inl ())))) = Sum.inl ()
      have hg : (gammaR a b)⁻¹ (insZ0 a b (Sum.inl ())) = Sum.inr 0 := by
        simp [gammaR, insR0]
      rw [hg, h0]
      apply (insZ0 a b).injective
      simp [insZ0]
    have hπ_inr : ∀ x : Fin a ⊕ Fin b, ∃ y : Fin a ⊕ Fin b, π (Sum.inr x) = Sum.inr y := by
      intro x
      cases h : π (Sum.inr x) with
      | inl u =>
        have : u = () := rfl
        subst this
        have hinj := π.injective (h.trans hπ0.symm)
        exact absurd hinj (by simp)
      | inr y => exact ⟨y, rfl⟩
    let τfun : (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) := fun x =>
      match π (Sum.inr x) with
      | Sum.inl () => x
      | Sum.inr y => y
    have hτspec : ∀ x, π (Sum.inr x) = Sum.inr (τfun x) := by
      intro x
      obtain ⟨y, hy⟩ := hπ_inr x
      simp [τfun, hy]
    have hτinj : Function.Injective τfun := by
      intro x₁ x₂ h
      have : π (Sum.inr x₁) = π (Sum.inr x₂) := by rw [hτspec, hτspec, h]
      exact Sum.inr.inj (π.injective this)
    let τ : Equiv.Perm (Fin a ⊕ Fin b) := Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτinj)
    have hπeq : π = Equiv.Perm.sumCongr 1 τ := by
      ext z
      rcases z with ⟨⟩ | x
      · simpa using hπ0
      · simpa [τ] using hτspec x
    refine ⟨τ, ?_⟩
    unfold liftR0
    rw [← hπeq]
    ext x
    simp [π]
  · rintro ⟨τ, rfl⟩
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (liftR0_apply_inr_zero a b τ).symm

private lemma liftR0_injective (a b : ℕ) : Function.Injective (liftR0 a b) := by
  intro τ₁ τ₂ h
  have h1 : (insZ0 a b).permCongr (Equiv.Perm.sumCongr (1 : Equiv.Perm Unit) τ₁) =
      (insZ0 a b).permCongr (Equiv.Perm.sumCongr (1 : Equiv.Perm Unit) τ₂) :=
    mul_right_cancel h
  have h2 := (insZ0 a b).permCongr.injective h1
  ext x
  have hx := congrFun (congrArg DFunLike.coe h2) (Sum.inr x)
  exact Sum.inr.inj hx

private def insL0 (p b : ℕ) : Unit ⊕ (Fin p ⊕ Fin (b + 1)) ≃ Fin (p + 1) ⊕ Fin (b + 1) where
  toFun
    | Sum.inl () => Sum.inl 0
    | Sum.inr (Sum.inl i) => Sum.inl i.succ
    | Sum.inr (Sum.inr j) => Sum.inr j
  invFun
    | Sum.inl i => Fin.cases (Sum.inl ()) (fun i' => Sum.inr (Sum.inl i')) i
    | Sum.inr j => Sum.inr (Sum.inr j)
  left_inv x := by
    rcases x with ⟨⟩ | (i | j) <;> simp
  right_inv x := by
    rcases x with i | j
    · refine Fin.cases ?_ ?_ i <;> simp
    · simp

private def liftL0 (p b : ℕ) (τ : Equiv.Perm (Fin p ⊕ Fin (b + 1))) :
    Equiv.Perm (Fin (p + 1) ⊕ Fin (b + 1)) :=
  (insL0 p b).permCongr (Equiv.Perm.sumCongr 1 τ)

private lemma liftL0_sign (p b : ℕ) (τ : Equiv.Perm (Fin p ⊕ Fin (b + 1))) :
    Equiv.Perm.sign (liftL0 p b τ) = Equiv.Perm.sign τ := by
  simp [liftL0, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private lemma finSumFinEquiv_symm_zero_succ (p b : ℕ) :
    (finSumFinEquiv : Fin (p + 1) ⊕ Fin (b + 1) ≃ Fin ((p + 1) + (b + 1))).symm 0 = Sum.inl 0 := by
  apply finSumFinEquiv.injective
  apply Fin.ext
  simp

private lemma finSumFinEquiv_insL0_some (p b : ℕ) (x : Fin p ⊕ Fin (b + 1)) :
    (finSumFinEquiv (insL0 p b (Sum.inr x)) : Fin ((p + 1) + (b + 1))) =
      (finCongr (Nat.succ_add p b).symm (finSumFinEquiv x)).succ := by
  rcases x with i | j
  · apply Fin.ext; simp [insL0]
  · apply Fin.ext; simp [insL0]; omega

private lemma liftL0_apply_inl_zero (p b : ℕ) (τ : Equiv.Perm (Fin p ⊕ Fin (b + 1))) :
    liftL0 p b τ (Sum.inl 0) = finSumFinEquiv.symm 0 := by
  rw [finSumFinEquiv_symm_zero_succ]
  simp [liftL0, insL0]

private lemma liftL0_apply_inl_succ (p b : ℕ) (τ : Equiv.Perm (Fin p ⊕ Fin (b + 1))) (i : Fin p) :
    (finSumFinEquiv (liftL0 p b τ (Sum.inl i.succ)) : Fin ((p + 1) + (b + 1))) =
      (finCongr (Nat.succ_add p b).symm (finSumFinEquiv (τ (Sum.inl i)))).succ := by
  have h : liftL0 p b τ (Sum.inl i.succ) = insL0 p b (Sum.inr (τ (Sum.inl i))) := by
    simp [liftL0, insL0]
  rw [h, finSumFinEquiv_insL0_some]

private lemma liftL0_apply_inr (p b : ℕ) (τ : Equiv.Perm (Fin p ⊕ Fin (b + 1))) (j : Fin (b + 1)) :
    (finSumFinEquiv (liftL0 p b τ (Sum.inr j)) : Fin ((p + 1) + (b + 1))) =
      (finCongr (Nat.succ_add p b).symm (finSumFinEquiv (τ (Sum.inr j)))).succ := by
  have h : liftL0 p b τ (Sum.inr j) = insL0 p b (Sum.inr (τ (Sum.inr j))) := by
    simp [liftL0, insL0]
  rw [h, finSumFinEquiv_insL0_some]

private lemma liftL0_bij (p b : ℕ) :
    ∀ σ : Equiv.Perm (Fin (p + 1) ⊕ Fin (b + 1)),
      σ⁻¹ (finSumFinEquiv.symm 0) = Sum.inl 0 ↔ ∃ τ, liftL0 p b τ = σ := by
  intro σ
  constructor
  · intro hσ
    have h0 : σ (Sum.inl 0) = Sum.inl 0 := by
      have h0' : σ (Sum.inl 0) = finSumFinEquiv.symm 0 := by
        rw [← hσ]
        simp
      rwa [finSumFinEquiv_symm_zero_succ] at h0'
    let π : Equiv.Perm (Unit ⊕ (Fin p ⊕ Fin (b + 1))) := (insL0 p b).symm.permCongr σ
    have hπ0 : π (Sum.inl ()) = Sum.inl () := by
      change (insL0 p b).symm (σ (Sum.inl 0)) = Sum.inl ()
      rw [h0]; simp [insL0]
    have hπ_inr : ∀ x : Fin p ⊕ Fin (b + 1), ∃ y : Fin p ⊕ Fin (b + 1), π (Sum.inr x) = Sum.inr y := by
      intro x
      cases h : π (Sum.inr x) with
      | inl u =>
        have : u = () := rfl
        subst this
        exact absurd (π.injective (h.trans hπ0.symm)) (by simp)
      | inr y => exact ⟨y, rfl⟩
    let τfun : (Fin p ⊕ Fin (b + 1)) → (Fin p ⊕ Fin (b + 1)) := fun x =>
      match π (Sum.inr x) with
      | Sum.inl () => x
      | Sum.inr y => y
    have hτspec : ∀ x, π (Sum.inr x) = Sum.inr (τfun x) := by
      intro x
      obtain ⟨y, hy⟩ := hπ_inr x
      simp [τfun, hy]
    have hτinj : Function.Injective τfun := by
      intro x₁ x₂ h
      exact Sum.inr.inj (π.injective (by rw [hτspec, hτspec, h]))
    let τ : Equiv.Perm (Fin p ⊕ Fin (b + 1)) :=
      Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτinj)
    have hπeq : π = Equiv.Perm.sumCongr 1 τ := by
      ext z
      rcases z with ⟨⟩ | x
      · simpa using hπ0
      · simpa [τ] using hτspec x
    refine ⟨τ, ?_⟩
    unfold liftL0
    rw [← hπeq]
    ext x
    simp [π]
  · rintro ⟨τ, rfl⟩
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (liftL0_apply_inl_zero p b τ).symm

private lemma liftL0_injective (p b : ℕ) : Function.Injective (liftL0 p b) := by
  intro τ₁ τ₂ h
  have h2 := (insL0 p b).permCongr.injective h
  ext x
  exact Sum.inr.inj (congrFun (congrArg DFunLike.coe h2) (Sum.inr x))

private lemma right_sum_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℕ} (α : Form E a) (β : Form E (b + 1)) (v : E) (u : Fin (a + b) → E) :
    (∑ j : Fin (b + 1),
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin a ⊕ Fin (b + 1)) =>
          σ⁻¹ (finSumFinEquiv.symm 0) = Sum.inr j),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          α (fun i => Matrix.vecCons v u (finSumFinEquiv (σ (Sum.inl i)))) *
          β (fun k => Matrix.vecCons v u (finSumFinEquiv (σ (Sum.inr k))))) =
      ((a.factorial * (b + 1).factorial : ℕ) : ℝ) *
        ((-1 : ℝ) ^ a * wedge α (contract v β) u) := by
  let w : Fin (a + (b + 1)) → E := Matrix.vecCons v u
  let term : Equiv.Perm (Fin a ⊕ Fin (b + 1)) → ℝ := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      α (fun i => w (finSumFinEquiv (σ (Sum.inl i)))) *
      β (fun k => w (finSumFinEquiv (σ (Sum.inr k))))
  have hconst : ∀ j : Fin (b + 1),
      (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin a ⊕ Fin (b + 1)) =>
          σ⁻¹ (finSumFinEquiv.symm 0) = Sum.inr j), term σ) =
      (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin a ⊕ Fin (b + 1)) =>
          σ⁻¹ (finSumFinEquiv.symm 0) = Sum.inr 0), term σ) := by
    intro j
    let s : Equiv.Perm (Fin a ⊕ Fin (b + 1)) := Equiv.Perm.sumCongr 1 (Equiv.swap 0 j)
    refine Finset.sum_bij (fun σ _ => σ * s) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [mul_inv_rev, Equiv.Perm.mul_apply, hσ]
      simp [s]
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      refine ⟨σ * s⁻¹, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, hσ]
      simp [s]
    · intro σ _
      dsimp only [term]
      have hsign : ((Equiv.Perm.sign (σ * s) : ℤ) : ℝ) =
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign (Equiv.swap (0 : Fin (b + 1)) j) : ℤ) : ℝ) := by
        dsimp only [s]
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, one_mul]
        push_cast
        rfl
      have hα : (fun i => w (finSumFinEquiv ((σ * s) (Sum.inl i)))) =
          (fun i => w (finSumFinEquiv (σ (Sum.inl i)))) := by
        funext i; rfl
      have hβ : β (fun k => w (finSumFinEquiv ((σ * s) (Sum.inr k)))) =
          ((Equiv.Perm.sign (Equiv.swap (0 : Fin (b + 1)) j) : ℤ) : ℝ) *
            β (fun k => w (finSumFinEquiv (σ (Sum.inr k)))) := by
        have hcomp : (fun k => w (finSumFinEquiv ((σ * s) (Sum.inr k)))) =
            (fun k => w (finSumFinEquiv (σ (Sum.inr k)))) ∘ Equiv.swap 0 j := by
          funext k; rfl
        rw [hcomp]
        have hp := β.toAlternatingMap.map_perm (fun k => w (finSumFinEquiv (σ (Sum.inr k))))
          (Equiv.swap 0 j)
        rw [ContinuousAlternatingMap.coe_toAlternatingMap] at hp
        rw [hp]
        simp only [Units.smul_def, zsmul_eq_mul]
      have hsq : (((Equiv.Perm.sign (Equiv.swap (0 : Fin (b + 1)) j) : ℤ) : ℝ)) *
          (((Equiv.Perm.sign (Equiv.swap (0 : Fin (b + 1)) j) : ℤ) : ℝ)) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap (0 : Fin (b + 1)) j)) with h | h <;>
          simp [h]
      rw [hsign, hα, hβ]
      linear_combination
        -(((Equiv.Perm.sign σ : ℤ) : ℝ) *
          α (fun i => w (finSumFinEquiv (σ (Sum.inl i)))) *
          β (fun k => w (finSumFinEquiv (σ (Sum.inr k))))) * hsq
  change (∑ j : Fin (b + 1), ∑ σ ∈ univ.filter _, term σ) = _
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum0 :
      (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin a ⊕ Fin (b + 1)) =>
          σ⁻¹ (finSumFinEquiv.symm 0) = Sum.inr 0), term σ) =
        (-1 : ℝ) ^ a * (((a.factorial * b.factorial : ℕ) : ℝ) * wedge α (contract v β) u) := by
    rw [fact_mul_wedge_apply, Finset.mul_sum]
    refine Finset.sum_bij (fun σ hσ => Classical.choose ((liftR0_bij a b σ).mp (mem_filter.mp hσ).2)) ?_ ?_ ?_ ?_
    · intro σ _; exact mem_univ _
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      have h1 := Classical.choose_spec ((liftR0_bij a b σ₁).mp (mem_filter.mp hσ₁).2)
      have h2 := Classical.choose_spec ((liftR0_bij a b σ₂).mp (mem_filter.mp hσ₂).2)
      rw [← h1, ← h2, heq]
    · intro τ _
      refine ⟨liftR0 a b τ, mem_filter.mpr ⟨mem_univ _, (liftR0_bij a b _).mpr ⟨τ, rfl⟩⟩, ?_⟩
      apply liftR0_injective a b
      exact Classical.choose_spec
        ((liftR0_bij a b (liftR0 a b τ)).mp ((liftR0_bij a b (liftR0 a b τ)).mpr ⟨τ, rfl⟩))
    · intro σ hσ
      set τ := Classical.choose ((liftR0_bij a b σ).mp (mem_filter.mp hσ).2)
      have hστ : liftR0 a b τ = σ :=
        Classical.choose_spec ((liftR0_bij a b σ).mp (mem_filter.mp hσ).2)
      rw [← hστ]
      dsimp only [term]
      have hsign : ((Equiv.Perm.sign (liftR0 a b τ) : ℤ) : ℝ) =
          (-1 : ℝ) ^ a * ((Equiv.Perm.sign τ : ℤ) : ℝ) := by
        rw [liftR0_sign]
        simp [mul_comm]
      have hα : (fun i => w (finSumFinEquiv (liftR0 a b τ (Sum.inl i)))) =
          (fun i => u (finSumFinEquiv (τ (Sum.inl i)))) := by
        funext i
        rw [liftR0_apply_inl]
        rfl
      have hβ : β (fun k => w (finSumFinEquiv (liftR0 a b τ (Sum.inr k)))) =
          contract v β (fun j => u (finSumFinEquiv (τ (Sum.inr j)))) := by
        change β _ = β (Matrix.vecCons v (fun j => u (finSumFinEquiv (τ (Sum.inr j)))))
        congr 1
        funext k
        refine Fin.cases ?_ ?_ k
        · rw [liftR0_apply_inr_zero, Equiv.apply_symm_apply]; rfl
        · intro j; rw [liftR0_apply_inr_succ]; rfl
      rw [hsign, hα, hβ]
      ring
  rw [hsum0]
  have hfac : ((a.factorial * (b + 1).factorial : ℕ) : ℝ) =
      ((b + 1 : ℕ) : ℝ) * ((a.factorial * b.factorial : ℕ) : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac]
  ring

private lemma left_sum_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p b : ℕ} (α : Form E (p + 1)) (β : Form E (b + 1)) (v : E)
    (u : Fin ((p + 1) + b) → E) :
    (∑ i : Fin (p + 1),
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (p + 1) ⊕ Fin (b + 1)) =>
          σ⁻¹ (finSumFinEquiv.symm 0) = Sum.inl i),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          α (fun k => Matrix.vecCons v u (finSumFinEquiv (σ (Sum.inl k)))) *
          β (fun j => Matrix.vecCons v u (finSumFinEquiv (σ (Sum.inr j))))) =
      (((p + 1).factorial * (b + 1).factorial : ℕ) : ℝ) *
        castForm (Nat.succ_add p b).symm (wedge (contract v α) β) u := by
  let w : Fin ((p + 1) + (b + 1)) → E := Matrix.vecCons v u
  let term : Equiv.Perm (Fin (p + 1) ⊕ Fin (b + 1)) → ℝ := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      α (fun k => w (finSumFinEquiv (σ (Sum.inl k)))) *
      β (fun j => w (finSumFinEquiv (σ (Sum.inr j))))
  have hconst : ∀ i : Fin (p + 1),
      (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (p + 1) ⊕ Fin (b + 1)) =>
          σ⁻¹ (finSumFinEquiv.symm 0) = Sum.inl i), term σ) =
      (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (p + 1) ⊕ Fin (b + 1)) =>
          σ⁻¹ (finSumFinEquiv.symm 0) = Sum.inl 0), term σ) := by
    intro i
    let s : Equiv.Perm (Fin (p + 1) ⊕ Fin (b + 1)) := Equiv.Perm.sumCongr (Equiv.swap 0 i) 1
    refine Finset.sum_bij (fun σ _ => σ * s) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [mul_inv_rev, Equiv.Perm.mul_apply, hσ]
      simp [s]
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      refine ⟨σ * s⁻¹, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, hσ]
      simp [s]
    · intro σ _
      dsimp only [term]
      have hsign : ((Equiv.Perm.sign (σ * s) : ℤ) : ℝ) =
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign (Equiv.swap (0 : Fin (p + 1)) i) : ℤ) : ℝ) := by
        dsimp only [s]
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, mul_one]
        push_cast
        rfl
      have hβ : (fun j => w (finSumFinEquiv ((σ * s) (Sum.inr j)))) =
          (fun j => w (finSumFinEquiv (σ (Sum.inr j)))) := by
        funext j; rfl
      have hα : α (fun k => w (finSumFinEquiv ((σ * s) (Sum.inl k)))) =
          ((Equiv.Perm.sign (Equiv.swap (0 : Fin (p + 1)) i) : ℤ) : ℝ) *
            α (fun k => w (finSumFinEquiv (σ (Sum.inl k)))) := by
        have hcomp : (fun k => w (finSumFinEquiv ((σ * s) (Sum.inl k)))) =
            (fun k => w (finSumFinEquiv (σ (Sum.inl k)))) ∘ Equiv.swap 0 i := by
          funext k; rfl
        rw [hcomp]
        have hp := α.toAlternatingMap.map_perm (fun k => w (finSumFinEquiv (σ (Sum.inl k))))
          (Equiv.swap 0 i)
        rw [ContinuousAlternatingMap.coe_toAlternatingMap] at hp
        rw [hp]
        simp only [Units.smul_def, zsmul_eq_mul]
      have hsq : (((Equiv.Perm.sign (Equiv.swap (0 : Fin (p + 1)) i) : ℤ) : ℝ)) *
          (((Equiv.Perm.sign (Equiv.swap (0 : Fin (p + 1)) i) : ℤ) : ℝ)) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap (0 : Fin (p + 1)) i)) with h | h <;>
          simp [h]
      rw [hsign, hα, hβ]
      linear_combination
        -(((Equiv.Perm.sign σ : ℤ) : ℝ) *
          α (fun k => w (finSumFinEquiv (σ (Sum.inl k)))) *
          β (fun j => w (finSumFinEquiv (σ (Sum.inr j))))) * hsq
  change (∑ i : Fin (p + 1), ∑ σ ∈ univ.filter _, term σ) = _
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [castForm_apply]
  have hsum0 :
      (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (p + 1) ⊕ Fin (b + 1)) =>
          σ⁻¹ (finSumFinEquiv.symm 0) = Sum.inl 0), term σ) =
        ((p.factorial * (b + 1).factorial : ℕ) : ℝ) *
          wedge (contract v α) β (u ∘ finCongr (Nat.succ_add p b).symm) := by
    rw [fact_mul_wedge_apply]
    refine Finset.sum_bij (fun σ hσ => Classical.choose ((liftL0_bij p b σ).mp (mem_filter.mp hσ).2)) ?_ ?_ ?_ ?_
    · intro σ _; exact mem_univ _
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      have h1 := Classical.choose_spec ((liftL0_bij p b σ₁).mp (mem_filter.mp hσ₁).2)
      have h2 := Classical.choose_spec ((liftL0_bij p b σ₂).mp (mem_filter.mp hσ₂).2)
      rw [← h1, ← h2, heq]
    · intro τ _
      refine ⟨liftL0 p b τ, mem_filter.mpr ⟨mem_univ _, (liftL0_bij p b _).mpr ⟨τ, rfl⟩⟩, ?_⟩
      apply liftL0_injective p b
      exact Classical.choose_spec
        ((liftL0_bij p b (liftL0 p b τ)).mp ((liftL0_bij p b (liftL0 p b τ)).mpr ⟨τ, rfl⟩))
    · intro σ hσ
      set τ := Classical.choose ((liftL0_bij p b σ).mp (mem_filter.mp hσ).2)
      have hστ : liftL0 p b τ = σ :=
        Classical.choose_spec ((liftL0_bij p b σ).mp (mem_filter.mp hσ).2)
      rw [← hστ]
      dsimp only [term]
      rw [liftL0_sign]
      have hα : α (fun k => w (finSumFinEquiv (liftL0 p b τ (Sum.inl k)))) =
          contract v α (fun i => (u ∘ finCongr (Nat.succ_add p b).symm) (finSumFinEquiv (τ (Sum.inl i)))) := by
        change α _ = α (Matrix.vecCons v _)
        congr 1
        funext k
        refine Fin.cases ?_ ?_ k
        · rw [liftL0_apply_inl_zero, Equiv.apply_symm_apply]; rfl
        · intro i; rw [liftL0_apply_inl_succ]; rfl
      have hβ : (fun j => w (finSumFinEquiv (liftL0 p b τ (Sum.inr j)))) =
          (fun j => (u ∘ finCongr (Nat.succ_add p b).symm) (finSumFinEquiv (τ (Sum.inr j)))) := by
        funext j
        rw [liftL0_apply_inr]
        rfl
      rw [hα, hβ]
  rw [hsum0]
  have hfac : (((p + 1).factorial * (b + 1).factorial : ℕ) : ℝ) =
      ((p + 1 : ℕ) : ℝ) * ((p.factorial * (b + 1).factorial : ℕ) : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac]
  ring

lemma contract_wedge_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} (v : E) (α : Form E 0) (β : Form E (q + 1)) :
    contract (n := 0 + q) v (wedge (p := 0) (q := q + 1) α β) =
      wedge α (contract v β) := by
  ext u
  have hne : (((0 : ℕ).factorial * (q + 1).factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (Nat.factorial_ne_zero 0) (Nat.factorial_ne_zero (q + 1))
  apply mul_left_cancel₀ hne
  change (((0 : ℕ).factorial * (q + 1).factorial : ℕ) : ℝ) * wedge α β (Matrix.vecCons v u) = _
  rw [fact_mul_wedge_apply]
  have hpart :
      (∑ σ : Equiv.Perm (Fin 0 ⊕ Fin (q + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          α (fun i => Matrix.vecCons v u (finSumFinEquiv (σ (Sum.inl i)))) *
          β (fun k => Matrix.vecCons v u (finSumFinEquiv (σ (Sum.inr k))))) =
      ∑ y : Fin 0 ⊕ Fin (q + 1),
        ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin 0 ⊕ Fin (q + 1)) =>
            σ⁻¹ (finSumFinEquiv.symm 0) = y),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            α (fun i => Matrix.vecCons v u (finSumFinEquiv (σ (Sum.inl i)))) *
            β (fun k => Matrix.vecCons v u (finSumFinEquiv (σ (Sum.inr k)))) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  rw [hpart, Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add, right_sum_eq]
  simp

lemma contract_wedge_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (v : E) (α : Form E (p + 1)) (β : Form E (q + 1)) :
    contract (n := (p + 1) + q) v (wedge (p := p + 1) (q := q + 1) α β) =
      castForm (Nat.succ_add p q).symm (wedge (contract v α) β) +
        (-1 : ℝ) ^ (p + 1) • wedge α (contract v β) := by
  ext u
  have hne : (((p + 1).factorial * (q + 1).factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (Nat.factorial_ne_zero (p + 1)) (Nat.factorial_ne_zero (q + 1))
  apply mul_left_cancel₀ hne
  change (((p + 1).factorial * (q + 1).factorial : ℕ) : ℝ) *
      wedge α β (Matrix.vecCons v u) = _
  rw [fact_mul_wedge_apply]
  have hpart :
      (∑ σ : Equiv.Perm (Fin (p + 1) ⊕ Fin (q + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          α (fun i => Matrix.vecCons v u (finSumFinEquiv (σ (Sum.inl i)))) *
          β (fun k => Matrix.vecCons v u (finSumFinEquiv (σ (Sum.inr k))))) =
      ∑ y : Fin (p + 1) ⊕ Fin (q + 1),
        ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin (p + 1) ⊕ Fin (q + 1)) =>
            σ⁻¹ (finSumFinEquiv.symm 0) = y),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            α (fun i => Matrix.vecCons v u (finSumFinEquiv (σ (Sum.inl i)))) *
            β (fun k => Matrix.vecCons v u (finSumFinEquiv (σ (Sum.inr k)))) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  rw [hpart, Fintype.sum_sum_type, left_sum_eq, right_sum_eq]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

lemma timePart_wedge_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (α : Form (E × ℝ) (p + 1)) (β : Form (E × ℝ) (q + 1)) :
    timePart (n := (p + 1) + q) (wedge (p := p + 1) (q := q + 1) α β) =
      castForm (Nat.succ_add p q).symm (wedge (timePart α) (horiz β)) +
        (-1 : ℝ) ^ (p + 1) • wedge (horiz α) (timePart β) := by
  have htp : ∀ {k : ℕ} (η : Form (E × ℝ) (k + 1)), timePart η = horiz (contract ((0 : E), (1 : ℝ)) η) :=
    fun _ => rfl
  rw [htp, contract_wedge_succ, map_add, map_smul]
  congr 1
  · ext v
    rw [castForm_apply]
    have hcomm : horiz (castForm (Nat.succ_add p q).symm (wedge (contract ((0 : E), (1 : ℝ)) α) β)) =
        castForm (Nat.succ_add p q).symm (horiz (wedge (contract ((0 : E), (1 : ℝ)) α) β)) := by
      ext w
      simp [horiz, castForm_apply]
      rfl
    rw [hcomm, castForm_apply]
    rw [horiz_wedge (contract ((0 : E), (1 : ℝ)) α) β]
    rfl
  · rw [horiz_wedge]
    rfl

lemma timePart_wedge_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℕ} (η : Form E p) (β : Form (E × ℝ) (q + 1)) :
    timePart (n := p + q) (wedge (p := p) (q := q + 1) (pullback η) β) =
      (-1 : ℝ) ^ p • wedge η (timePart β) := by
  cases p with
  | zero =>
    change horiz (contract (n := 0 + q) ((0 : E), (1 : ℝ))
      (wedge (p := 0) (q := q + 1) (pullback η) β)) = _
    rw [contract_wedge_zero, horiz_wedge, horiz_pullback]
    simp [timePart, horiz]
  | succ p' =>
    rw [timePart_wedge_succ]
    have h0 : timePart (pullback η) = 0 := by
      change horiz (contract ((0 : E), (1 : ℝ)) (pullback η)) = 0
      rw [contract_vertical_pullback, map_zero]
    have h0w : wedge (timePart (pullback η)) (horiz β) = 0 := by
      rw [h0]
      change wedgeCLM p' (q + 1) 0 (horiz β) = 0
      simp
    rw [h0w, map_zero, zero_add, horiz_pullback]

lemma part3 :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {p q : ℕ} (η : Form E p) (β : ℝ → Form (E × ℝ) (q + 1)),
      Continuous β →
      homotopy (n := p + q) (fun t => wedge (p := p) (q := q + 1) (pullback η) (β t)) =
        (-1 : ℝ) ^ p • wedge η (homotopy β) := by
  intro E _ _ _ p q η β hβ
  unfold homotopy
  have hfn : (fun t => timePart (n := p + q) (wedge (p := p) (q := q + 1) (pullback η) (β t))) =
      fun t => (-1 : ℝ) ^ p • wedgeCLM p q η (timePart (β t)) := by
    funext t
    exact timePart_wedge_pullback η (β t)
  rw [hfn, intervalIntegral.integral_smul]
  have hi : IntervalIntegrable (fun t => timePart (β t)) volume 0 1 :=
    (timePart.continuous.comp hβ).intervalIntegrable 0 1
  rw [ContinuousLinearMap.intervalIntegral_comp_comm (wedgeCLM p q η) hi]
  rfl

lemma part4 :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {p q : ℕ} (α : ℝ → Form (E × ℝ) (p + 1)) (β : ℝ → Form (E × ℝ) (q + 1)),
      Continuous α → Continuous β →
      homotopy (n := (p + 1) + q) (fun t => wedge (p := p + 1) (q := q + 1) (α t) (β t)) =
        ∫ t in (0 : ℝ)..1,
          (castForm (Nat.succ_add p q).symm (wedge (timePart (α t)) (horiz (β t))) +
            (-1 : ℝ) ^ (p + 1) • wedge (horiz (α t)) (timePart (β t))) := by
  intro E _ _ _ p q α β _ _
  unfold homotopy
  congr 1
  funext t
  exact timePart_wedge_succ (α t) (β t)

end Antiderivation

section Counterexample

private noncomputable def mkForm1 (L : (ℝ × ℝ) →L[ℝ] ℝ) : Form (ℝ × ℝ) 1 :=
  AlternatingMap.mkContinuous
    { toFun := fun v => L (v 0)
      map_update_add' := fun _ i x y => by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simp
      map_update_smul' := fun _ i c x => by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        simp
      map_eq_zero_of_eq' := fun _ i j _ hij => absurd (Subsingleton.elim i j) hij }
    ‖L‖
    (fun v => by
      simpa using L.le_opNorm (v 0))

private lemma mkForm1_apply (L : (ℝ × ℝ) →L[ℝ] ℝ) (v : Fin 1 → ℝ × ℝ) :
    mkForm1 L v = L (v 0) :=
  rfl

lemma part5 :
    ∃ (α β : ℝ → Form (ℝ × ℝ) 1),
      Continuous α ∧ Continuous β ∧
      homotopy α = 0 ∧ homotopy β = 0 ∧
      homotopy (fun t => wedge (α t) (β t)) ≠ 0 := by
  let dt : Form (ℝ × ℝ) 1 := mkForm1 (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let dx : Form (ℝ × ℝ) 1 := mkForm1 (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let α : ℝ → Form (ℝ × ℝ) 1 := fun t => (2 * t - 1) • dt
  let β : ℝ → Form (ℝ × ℝ) 1 := fun t => (2 * t - 1) • dx
  refine ⟨α, β, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_const.mul continuous_id).sub continuous_const).smul continuous_const
  · exact ((continuous_const.mul continuous_id).sub continuous_const).smul continuous_const
  · unfold homotopy
    have hfun : (fun t : ℝ => timePart (α t)) = fun t : ℝ => (2 * t - 1) • timePart dt := by
      funext t
      simp [α]
    rw [hfun, intervalIntegral.integral_smul_const]
    have hint : (∫ t in (0 : ℝ)..1, (2 * t - 1 : ℝ)) = 0 := by
      rw [intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
      norm_num
    rw [hint, zero_smul]
  · unfold homotopy
    have hdx0 : timePart dx = 0 := by
      ext
      simp [timePart, contract, dx, mkForm1_apply]
    have hfun : (fun t : ℝ => timePart (β t)) = fun _ => 0 := by
      funext t
      simp [β, hdx0]
    rw [hfun, intervalIntegral.integral_zero]
  · intro hzero
    have hval := congrArg (fun f : Form ℝ 1 => f (fun _ => (1 : ℝ))) hzero
    simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hval
    have hwedge_eval : timePart (n := 1) (wedge (p := 1) (q := 1) dt dx) (fun _ => (1 : ℝ)) = 1 := by
      change wedge dt dx (Matrix.vecCons ((0 : ℝ), (1 : ℝ)) (fun _ => ((1 : ℝ), (0 : ℝ)))) = 1
      have hfac := fact_mul_wedge_apply dt dx
        (Matrix.vecCons ((0 : ℝ), (1 : ℝ)) (fun _ => ((1 : ℝ), (0 : ℝ))))
      simp only [Nat.factorial_one, mul_one, Nat.cast_one, one_mul] at hfac
      rw [hfac]
      have hcard : ∀ σ : Equiv.Perm (Fin 1 ⊕ Fin 1),
          σ = 1 ∨ σ = Equiv.swap (Sum.inl 0) (Sum.inr 0) := by
        intro σ
        cases h : σ (Sum.inl 0) with
        | inl i =>
          obtain rfl : i = 0 := Subsingleton.elim i 0
          left
          ext x
          rcases x with a | b
          · obtain rfl : a = 0 := Subsingleton.elim a 0
            exact h
          · obtain rfl : b = 0 := Subsingleton.elim b 0
            cases h2 : σ (Sum.inr 0) with
            | inl c =>
              obtain rfl : c = 0 := Subsingleton.elim c 0
              exact absurd (σ.injective (h2.trans h.symm)) (by simp)
            | inr d =>
              obtain rfl : d = 0 := Subsingleton.elim d 0
              rfl
        | inr j =>
          obtain rfl : j = 0 := Subsingleton.elim j 0
          right
          ext x
          rcases x with a | b
          · obtain rfl : a = 0 := Subsingleton.elim a 0
            simp [h]
          · obtain rfl : b = 0 := Subsingleton.elim b 0
            cases h2 : σ (Sum.inr 0) with
            | inl c =>
              obtain rfl : c = 0 := Subsingleton.elim c 0
              simp
            | inr d =>
              obtain rfl : d = 0 := Subsingleton.elim d 0
              exact absurd (σ.injective (h2.trans h.symm)) (by simp)
      have hpair : (univ : Finset (Equiv.Perm (Fin 1 ⊕ Fin 1))) =
          {1, Equiv.swap (Sum.inl 0) (Sum.inr 0)} := by
        ext σ
        simp [hcard σ]
      have hne : (1 : Equiv.Perm (Fin 1 ⊕ Fin 1)) ≠ Equiv.swap (Sum.inl 0) (Sum.inr 0) := by
        intro heq
        have := congrFun (congrArg DFunLike.coe heq) (Sum.inl 0)
        simp at this
      rw [hpair, Finset.sum_pair hne]
      have h0 : finSumFinEquiv (m := 1) (n := 1) (Sum.inl 0) = (0 : Fin 2) := by decide
      have h1 : finSumFinEquiv (m := 1) (n := 1) (Sum.inr 0) = (1 : Fin 2) := by decide
      simp [dt, dx, mkForm1_apply, h0, h1]
    have hfun : (fun t : ℝ => timePart (n := 1) (wedge (p := 1) (q := 1) (α t) (β t))) =
        fun t : ℝ => ((2 * t - 1) ^ 2) • timePart (n := 1) (wedge (p := 1) (q := 1) dt dx) := by
      funext t
      have hw : wedge (α t) (β t) = ((2 * t - 1) ^ 2) • wedge dt dx := by
        simp only [α, β, wedge_smul_left, wedge_smul_right, smul_smul]
        ring_nf
      rw [hw, map_smul]
    unfold homotopy at hval
    rw [hfun, intervalIntegral.integral_smul_const, ContinuousAlternatingMap.smul_apply,
      hwedge_eval, smul_eq_mul, mul_one] at hval
    have hint : (∫ t in (0 : ℝ)..1, (2 * t - 1 : ℝ) ^ 2) = 1 / 3 := by
      have hexp : (fun t : ℝ => (2 * t - 1) ^ 2) = fun t : ℝ => 4 * t ^ 2 - 4 * t + 1 := by
        funext t; ring
      rw [hexp,
        intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_id, intervalIntegral.integral_const]
      norm_num
    rw [hint] at hval
    norm_num at hval

end Counterexample

end OMA.P105044_c2

theorem OMA.solution : type_of% @OMA.S_mo_105044_c2.main :=
  ⟨OMA.P105044_c2.part1, OMA.P105044_c2.part2, OMA.P105044_c2.part3,
    OMA.P105044_c2.part4, OMA.P105044_c2.part5⟩
