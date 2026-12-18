import OMAStatements.S_mo_342331

open OMA.S_mo_342331

namespace OMA.P_mo_342331

/-! ### Section 1: The discrete Heisenberg group and short exact sequence `1 → ℤ → H₃(ℤ) → ℤ² → 1` -/

private abbrev ZGrp := Multiplicative ℤ
private abbrev Z2Grp := Multiplicative (ℤ × ℤ)

private structure Heis where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

private lemma Heis.ext' {x y : Heis} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

private instance : Group Heis where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩
  mul_assoc x y z := by
    apply Heis.ext'
    · exact add_assoc x.a y.a z.a
    · exact add_assoc x.b y.b z.b
    · change x.c + y.c + x.a * y.b + z.c + (x.a + y.a) * z.b =
        x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b)
      ring
  one_mul x := by
    apply Heis.ext'
    · exact zero_add x.a
    · exact zero_add x.b
    · change 0 + x.c + 0 * x.b = x.c; ring
  mul_one x := by
    apply Heis.ext'
    · exact add_zero x.a
    · exact add_zero x.b
    · change x.c + 0 + x.a * 0 = x.c; ring
  inv_mul_cancel x := by
    apply Heis.ext'
    · exact neg_add_cancel x.a
    · exact neg_add_cancel x.b
    · change -x.c + x.a * x.b + x.c + -x.a * x.b = 0; ring

private def heisIncl : ZGrp →* Heis where
  toFun k := ⟨0, 0, Multiplicative.toAdd k⟩
  map_one' := rfl
  map_mul' x y := by
    apply Heis.ext'
    · rfl
    · rfl
    · change Multiplicative.toAdd x + Multiplicative.toAdd y =
        Multiplicative.toAdd x + Multiplicative.toAdd y + 0 * 0
      ring

private def heisProj : Heis →* Z2Grp where
  toFun x := Multiplicative.ofAdd (x.a, x.b)
  map_one' := rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (x.a + y.a, x.b + y.b) =
      Multiplicative.ofAdd (x.a, x.b) * Multiplicative.ofAdd (y.a, y.b)
    rfl

private lemma heisIncl_injective : Function.Injective heisIncl := by
  intro x y h
  have hc : Multiplicative.toAdd x = Multiplicative.toAdd y := congrArg Heis.c h
  exact Multiplicative.toAdd.injective hc

private lemma heisProj_surjective : Function.Surjective heisProj := by
  intro y
  refine ⟨⟨(Multiplicative.toAdd y).1, (Multiplicative.toAdd y).2, 0⟩, ?_⟩
  rfl

private lemma heisIncl_range_eq_ker : heisIncl.range = heisProj.ker := by
  ext x
  simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨k, rfl⟩
    rfl
  · intro hx
    have hab : (x.a, x.b) = (0, 0) := hx
    have ha : x.a = 0 := congrArg Prod.fst hab
    have hb : x.b = 0 := congrArg Prod.snd hab
    refine ⟨Multiplicative.ofAdd x.c, ?_⟩
    apply Heis.ext' <;> simp [heisIncl, ha, hb]

private def heisX : Heis := ⟨1, 0, 0⟩
private def heisY : Heis := ⟨0, 1, 0⟩
private def heisZ : Heis := ⟨0, 0, 1⟩

private lemma heisZ_eq_comm : heisZ = heisX * heisY * heisX⁻¹ * heisY⁻¹ := by
  apply Heis.ext' <;> decide

private lemma heisZ_comm_X : heisZ * heisX = heisX * heisZ := by
  apply Heis.ext' <;> decide

private lemma heisZ_comm_Y : heisZ * heisY = heisY * heisZ := by
  apply Heis.ext' <;> decide

private lemma heisIncl_zpow (k : ℤ) :
    heisIncl (Multiplicative.ofAdd k) = heisZ ^ k := by
  have h1 : heisIncl (Multiplicative.ofAdd (1 : ℤ)) = heisZ := rfl
  have hk : Multiplicative.ofAdd k = (Multiplicative.ofAdd (1 : ℤ)) ^ k := by
    rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one]; simp
  rw [hk, map_zpow, h1]

/-! ### Section 2: Exponential-polynomial functions on `ℤ` and their linear independence -/

private noncomputable def expPolyFn (d : ℕ) (lam : ℂˣ) : ZGrp → ℂ :=
  fun k => ((Multiplicative.toAdd k : ℤ) : ℂ) ^ d * (lam : ℂ) ^ (Multiplicative.toAdd k : ℤ)

private lemma expPolyFn_mul (d₁ d₂ : ℕ) (l₁ l₂ : ℂˣ) :
    expPolyFn d₁ l₁ * expPolyFn d₂ l₂ = expPolyFn (d₁ + d₂) (l₁ * l₂) := by
  funext k
  simp only [Pi.mul_apply, expPolyFn, Units.val_mul, mul_zpow, pow_add]
  ring

private lemma expPolyFn_one : expPolyFn 0 1 = 1 := by
  funext k
  simp [expPolyFn]

private lemma poly_shift_natDegree (P : Polynomial ℂ) :
    (P.comp (Polynomial.X + 1)).natDegree = P.natDegree := by
  rw [Polynomial.natDegree_comp]
  have h1 : (Polynomial.X + (1 : Polynomial ℂ)).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_add_C (1 : ℂ)
  rw [h1, mul_one]

private lemma poly_shift_leadingCoeff (P : Polynomial ℂ) :
    (P.comp (Polynomial.X + 1)).leadingCoeff = P.leadingCoeff := by
  rw [Polynomial.leadingCoeff_comp]
  · have h1 : (Polynomial.X + (1 : Polynomial ℂ)).leadingCoeff = 1 := by
      simpa using Polynomial.leadingCoeff_X_add_C (1 : ℂ)
    rw [h1, one_pow, mul_one]
  · have h1 : (Polynomial.X + (1 : Polynomial ℂ)).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_add_C (1 : ℂ)
    omega

private lemma poly_diff_lt_natDegree (P : Polynomial ℂ) (_hP : P ≠ 0) :
    P.comp (Polynomial.X + 1) - P = 0 ∨
      (P.comp (Polynomial.X + 1) - P).natDegree < P.natDegree := by
  by_cases h0 : P.comp (Polynomial.X + 1) - P = 0
  · exact Or.inl h0
  · right
    have hdeg : (P.comp (Polynomial.X + 1)).natDegree = P.natDegree := poly_shift_natDegree P
    have hlc : (P.comp (Polynomial.X + 1)).leadingCoeff = P.leadingCoeff := poly_shift_leadingCoeff P
    have hle : (P.comp (Polynomial.X + 1) - P).natDegree ≤ P.natDegree := by
      calc (P.comp (Polynomial.X + 1) - P).natDegree
        _ ≤ max (P.comp (Polynomial.X + 1)).natDegree P.natDegree := Polynomial.natDegree_sub_le _ _
        _ = P.natDegree := by rw [hdeg, max_self]
    refine lt_of_le_of_ne hle fun heq => ?_
    have hcoeff : (P.comp (Polynomial.X + 1) - P).coeff P.natDegree = 0 := by
      rw [Polynomial.coeff_sub, ← hdeg, Polynomial.coeff_natDegree, hdeg,
        Polynomial.coeff_natDegree, hlc, sub_self]
    have hne : (P.comp (Polynomial.X + 1) - P).coeff (P.comp (Polynomial.X + 1) - P).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr h0
    rw [heq] at hne
    exact hne hcoeff

private lemma poly_twist_diff_ne_zero {P : Polynomial ℂ} (hP : P ≠ 0) {lam lam₀ : ℂ} (hne : lam ≠ lam₀) :
    Polynomial.C lam * P.comp (Polynomial.X + 1) - Polynomial.C lam₀ * P ≠ 0 := by
  intro hzero
  have hcoeff : (Polynomial.C lam * P.comp (Polynomial.X + 1) - Polynomial.C lam₀ * P).coeff P.natDegree = 0 := by
    rw [hzero, Polynomial.coeff_zero]
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    ← poly_shift_natDegree P, Polynomial.coeff_natDegree, poly_shift_leadingCoeff P,
    poly_shift_natDegree P, Polynomial.coeff_natDegree] at hcoeff
  have hfac : (lam - lam₀) * P.leadingCoeff = 0 := by linear_combination hcoeff
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hne (sub_eq_zero.mp h1)
  · exact Polynomial.leadingCoeff_ne_zero.mpr hP h2

private lemma poly_eval_int_eq_zero (P : Polynomial ℂ) (h : ∀ k : ℤ, P.eval (k : ℂ) = 0) : P = 0 := by
  by_contra hP
  have hinf : Set.Infinite {x : ℂ | P.IsRoot x} := by
    refine Set.Infinite.mono (s := Set.range (fun k : ℤ => (k : ℂ))) ?_ ?_
    · rintro _ ⟨k, rfl⟩; exact h k
    · exact Set.infinite_range_of_injective Int.cast_injective
  exact hinf (Polynomial.finite_setOfPred_isRoot hP)

private lemma expPoly_sum_zero_imp (L : Finset ℂˣ) (P : ℂˣ → Polynomial ℂ)
    (h : ∀ k : ℤ, ∑ lam ∈ L, (P lam).eval (k : ℂ) * (lam : ℂ) ^ k = 0) :
    ∀ lam ∈ L, P lam = 0 := by
  classical
  induction L using Finset.induction_on generalizing P with
  | empty => intro lam hlam; simp at hlam
  | @insert lam₀ L' hnot ih =>
    have hinner : ∀ (D : ℕ) (P : ℂˣ → Polynomial ℂ),
        (P lam₀ = 0 ∨ (P lam₀).natDegree < D) →
        (∀ k : ℤ, ∑ lam ∈ insert lam₀ L', (P lam).eval (k : ℂ) * (lam : ℂ) ^ k = 0) →
        ∀ lam ∈ insert lam₀ L', P lam = 0 := by
      intro D
      induction D with
      | zero =>
        intro P hD hsum
        have hP0 : P lam₀ = 0 := by
          rcases hD with h0 | hlt
          · exact h0
          · exact absurd hlt (Nat.not_lt_zero _)
        have hsum' : ∀ k : ℤ, ∑ lam ∈ L', (P lam).eval (k : ℂ) * (lam : ℂ) ^ k = 0 := by
          intro k
          have hk := hsum k
          rw [Finset.sum_insert hnot, hP0, Polynomial.eval_zero, zero_mul, zero_add] at hk
          exact hk
        intro lam hlam
        rcases Finset.mem_insert.mp hlam with rfl | hmem
        · exact hP0
        · exact ih P hsum' lam hmem
      | succ D ihD =>
        intro P hD hsum
        by_cases hP0 : P lam₀ = 0
        · exact ihD P (Or.inl hP0) hsum
        · let Q : ℂˣ → Polynomial ℂ := fun lam =>
            Polynomial.C (lam : ℂ) * (P lam).comp (Polynomial.X + 1) - Polynomial.C (lam₀ : ℂ) * P lam
          have hQ0 : Q lam₀ = 0 ∨ (Q lam₀).natDegree < D := by
            have hQ0_eq : Q lam₀ = Polynomial.C (lam₀ : ℂ) * ((P lam₀).comp (Polynomial.X + 1) - P lam₀) := by
              dsimp only [Q]; ring
            rcases poly_diff_lt_natDegree (P lam₀) hP0 with h0 | hlt
            · left; rw [hQ0_eq, h0, mul_zero]
            · right
              rw [hQ0_eq, Polynomial.natDegree_C_mul lam₀.ne_zero]
              rcases hD with h0' | hlt'
              · exact absurd h0' hP0
              · omega
          have hQsum : ∀ k : ℤ, ∑ lam ∈ insert lam₀ L', (Q lam).eval (k : ℂ) * (lam : ℂ) ^ k = 0 := by
            intro k
            have h1 := hsum (k + 1)
            have h2 := hsum k
            have h3 : ∑ lam ∈ insert lam₀ L', (P lam).eval ((k + 1 : ℤ) : ℂ) * (lam : ℂ) ^ (k + 1) -
                (lam₀ : ℂ) * ∑ lam ∈ insert lam₀ L', (P lam).eval (k : ℂ) * (lam : ℂ) ^ k = 0 := by
              rw [h1, h2, mul_zero, sub_zero]
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at h3
            convert h3 using 2 with lam _
            dsimp only [Q]
            simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
              zpow_add_one₀ lam.ne_zero, Int.cast_add, Int.cast_one]
            ring
          have hQzero := ihD Q hQ0 hQsum
          have hPL' : ∀ lam ∈ L', P lam = 0 := by
            intro lam hlam
            by_contra hPlam
            have hne : (lam : ℂ) ≠ (lam₀ : ℂ) := by
              intro heq
              exact hnot (Units.ext heq ▸ hlam)
            exact poly_twist_diff_ne_zero hPlam hne (hQzero lam (Finset.mem_insert_of_mem hlam))
          have hP0_zero : P lam₀ = 0 := by
            apply poly_eval_int_eq_zero
            intro k
            have hk := hsum k
            rw [Finset.sum_insert hnot] at hk
            have hrest : ∑ lam ∈ L', (P lam).eval (k : ℂ) * (lam : ℂ) ^ k = 0 := by
              refine Finset.sum_eq_zero fun lam hlam => ?_
              rw [hPL' lam hlam, Polynomial.eval_zero, zero_mul]
            rw [hrest, add_zero] at hk
            exact (mul_eq_zero.mp hk).resolve_right (zpow_ne_zero k lam₀.ne_zero)
          exact absurd hP0_zero hP0
    exact hinner ((P lam₀).natDegree + 1) P (Or.inr (Nat.lt_succ_self _)) h

private lemma expPolyFn_linearIndependent :
    LinearIndependent ℂ (fun p : ℕ × ℂˣ => expPolyFn p.1 p.2) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc
  let L : Finset ℂˣ := s.image Prod.snd
  let P : ℂˣ → Polynomial ℂ := fun lam =>
    ∑ p ∈ s.filter (fun q => q.2 = lam), Polynomial.C (c p) * Polynomial.X ^ p.1
  have hPsum : ∀ k : ℤ, ∑ lam ∈ L, (P lam).eval (k : ℂ) * (lam : ℂ) ^ k = 0 := by
    intro k
    have hk : (∑ p ∈ s, c p • expPolyFn p.1 p.2) (Multiplicative.ofAdd k) = 0 := by
      rw [hc]; rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, expPolyFn, toAdd_ofAdd] at hk
    rw [← hk]
    have hsplit : ∑ lam ∈ L, (P lam).eval (k : ℂ) * (lam : ℂ) ^ k =
        ∑ lam ∈ L, ∑ p ∈ s.filter (fun q => q.2 = lam), c p * ((k : ℂ) ^ p.1 * (p.2 : ℂ) ^ k) := by
      refine Finset.sum_congr rfl fun lam _ => ?_
      dsimp only [P]
      rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp2 : p.2 = lam := (Finset.mem_filter.mp hp).2
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hp2]
      ring
    rw [hsplit]
    exact Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (fun p hp => Finset.mem_image_of_mem Prod.snd hp) _
  have hPzero := expPoly_sum_zero_imp L P hPsum
  intro p hp
  have hPlam : P p.2 = 0 := hPzero p.2 (Finset.mem_image_of_mem Prod.snd hp)
  have hcoeff : (P p.2).coeff p.1 = 0 := by rw [hPlam, Polynomial.coeff_zero]
  dsimp only [P] at hcoeff
  rw [Polynomial.finsetSum_coeff] at hcoeff
  have hsingle : ∑ q ∈ s.filter (fun q => q.2 = p.2), (Polynomial.C (c q) * Polynomial.X ^ q.1).coeff p.1 = c p := by
    rw [Finset.sum_eq_single p]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro q hq hqp
      have hq2 : q.2 = p.2 := (Finset.mem_filter.mp hq).2
      have hq1 : q.1 ≠ p.1 := fun h1 => hqp (Prod.ext h1 hq2)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hq1.symm]
    · intro hnot
      have hmem : p ∈ s.filter (fun q => q.2 = p.2) := Finset.mem_filter.mpr ⟨hp, rfl⟩
      exact absurd hmem hnot
  rw [hsingle] at hcoeff
  exact hcoeff

/-! ### Section 3: The `ExpPoly` subalgebra and the two complex points `φ₁ ≠ φ₂` -/

private noncomputable def expPolySubmodule : Submodule ℂ (ZGrp → ℂ) :=
  Submodule.span ℂ (Set.range (fun p : ℕ × ℂˣ => expPolyFn p.1 p.2))

private noncomputable def expPolySubalgebra : Subalgebra ℂ (ZGrp → ℂ) where
  carrier := expPolySubmodule
  add_mem' := expPolySubmodule.add_mem
  zero_mem' := expPolySubmodule.zero_mem
  algebraMap_mem' := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, ← expPolyFn_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(0, 1), rfl⟩)
  one_mem' := by
    rw [← expPolyFn_one]
    exact Submodule.subset_span ⟨(0, 1), rfl⟩
  mul_mem' := by
    intro f g hf hg
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨d₁, l₁⟩, rfl⟩
      induction hg using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨⟨d₂, l₂⟩, rfl⟩
        rw [expPolyFn_mul]
        exact Submodule.subset_span ⟨(d₁ + d₂, l₁ * l₂), rfl⟩
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

private lemma mem_expPolySubalgebra_iff {f : ZGrp → ℂ} :
    f ∈ expPolySubalgebra ↔ f ∈ expPolySubmodule := Iff.rfl

private noncomputable def expPolyBasis : Module.Basis (ℕ × ℂˣ) ℂ expPolySubalgebra :=
  Module.Basis.span expPolyFn_linearIndependent

private lemma expPolyBasis_apply (d : ℕ) (lam : ℂˣ) :
    (expPolyBasis (d, lam) : ZGrp → ℂ) = expPolyFn d lam :=
  congrArg Subtype.val (Module.Basis.span_apply expPolyFn_linearIndependent (d, lam))

/-- Evaluation at `0 ∈ ℤ` on `expPolySubalgebra`. -/
private noncomputable def evalZeroAlgHom : expPolySubalgebra →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : ZGrp => ℂ) (1 : ZGrp)).comp expPolySubalgebra.val

private lemma evalZeroAlgHom_basis (d : ℕ) (lam : ℂˣ) :
    evalZeroAlgHom (expPolyBasis (d, lam)) = if d = 0 then 1 else 0 := by
  change (expPolyBasis (d, lam) : ZGrp → ℂ) 1 = _
  rw [expPolyBasis_apply]
  cases d <;> simp [expPolyFn]

/-- Twisted evaluation on `expPolySubalgebra`: sends `k^d * λ^k` to `‖λ‖` if `d = 0`, else `0`. -/
private noncomputable def normEvalLin : expPolySubalgebra →ₗ[ℂ] ℂ :=
  expPolyBasis.constr ℂ (fun p => if p.1 = 0 then (‖(p.2 : ℂ)‖ : ℂ) else 0)

private lemma normEvalLin_basis (p : ℕ × ℂˣ) :
    normEvalLin (expPolyBasis p) = if p.1 = 0 then (‖(p.2 : ℂ)‖ : ℂ) else 0 := by
  simp [normEvalLin, Module.Basis.constr_basis]

private lemma expPolyBasis_mul (p q : ℕ × ℂˣ) :
    expPolyBasis p * expPolyBasis q = expPolyBasis (p.1 + q.1, p.2 * q.2) := by
  apply Subtype.ext
  change (expPolyBasis p : ZGrp → ℂ) * (expPolyBasis q : ZGrp → ℂ) = _
  rw [expPolyBasis_apply, expPolyBasis_apply, expPolyBasis_apply, expPolyFn_mul]

private noncomputable def normEvalAlgHom : expPolySubalgebra →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap normEvalLin
    (by
      have h1 : (1 : expPolySubalgebra) = expPolyBasis (0, 1) := by
        apply Subtype.ext
        rw [expPolyBasis_apply, expPolyFn_one]; rfl
      rw [h1, normEvalLin_basis]
      simp)
    (by
      intro x y
      rw [← expPolyBasis.linearCombination_repr x, ← expPolyBasis.linearCombination_repr y]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul, expPolyBasis_mul,
        normEvalLin_basis]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      by_cases hp : p.1 = 0 <;> by_cases hq : q.1 = 0
      · simp [hp, hq, Units.val_mul]
        ring
      · simp [hp, hq]
      · simp [hp, hq]
      · simp [hp, hq])

private lemma normEvalAlgHom_basis (d : ℕ) (lam : ℂˣ) :
    normEvalAlgHom (expPolyBasis (d, lam)) = if d = 0 then (‖(lam : ℂ)‖ : ℂ) else 0 :=
  normEvalLin_basis (d, lam)

/-! ### Section 4: Discrete antiderivative of polynomials and generalized eigenspace decomposition -/

private lemma exists_poly_antideriv (Q : Polynomial ℂ) :
    ∃ R : Polynomial ℂ, R.comp (Polynomial.X + 1) - R = Q := by
  suffices h : ∀ (N : ℕ) (Q : Polynomial ℂ), Q.natDegree ≤ N →
      ∃ R : Polynomial ℂ, R.comp (Polynomial.X + 1) - R = Q from
    h Q.natDegree Q le_rfl
  intro N
  induction N with
  | zero =>
    intro Q hQ
    refine ⟨Polynomial.C (Q.coeff 0) * Polynomial.X, ?_⟩
    have hQeq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hQ
    conv_rhs => rw [hQeq]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    ring
  | succ N ih =>
    intro Q hQ
    let d := N + 1
    by_cases hcd : Q.coeff d = 0
    · have hQ' : Q.natDegree ≤ N := by
        refine Nat.le_of_lt_succ (lt_of_le_of_ne hQ ?_)
        intro heq
        have hQne : Q ≠ 0 := by
          intro h0; rw [h0, Polynomial.natDegree_zero] at heq; omega
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hQne
        rw [Polynomial.leadingCoeff, heq] at hlc
        exact hlc hcd
      exact ih Q hQ'
    · let c : ℂ := Q.coeff d / ((d + 1 : ℕ) : ℂ)
      let R₀ : Polynomial ℂ := Polynomial.C c * Polynomial.X ^ (d + 1)
      let D₀ : Polynomial ℂ := R₀.comp (Polynomial.X + 1) - R₀
      have hD0_eq : D₀ = Polynomial.C c * ((Polynomial.X + 1) ^ (d + 1) - Polynomial.X ^ (d + 1)) := by
        dsimp only [D₀, R₀]
        simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
        ring
      have hD0_deg : D₀.natDegree ≤ d := by
        have hR0_ne : R₀ ≠ 0 := by
          have hc_ne : c ≠ 0 := div_ne_zero hcd (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))
          exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) (pow_ne_zero _ Polynomial.X_ne_zero)
        rcases poly_diff_lt_natDegree R₀ hR0_ne with h0 | hlt
        · change D₀ = 0 at h0; rw [h0]; simp
        · have hR0_deg : R₀.natDegree ≤ d + 1 := by
            calc R₀.natDegree ≤ (Polynomial.C c).natDegree + (Polynomial.X ^ (d + 1)).natDegree :=
                Polynomial.natDegree_mul_le
              _ ≤ 0 + (d + 1) := by simp
              _ = d + 1 := by omega
          exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt hR0_deg)
      have hD0_coeff : D₀.coeff d = Q.coeff d := by
        rw [hD0_eq, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
        have hne : d ≠ d + 1 := by omega
        rw [if_neg hne, sub_zero]
        have hbin : ((Polynomial.X + (1 : Polynomial ℂ)) ^ (d + 1)).coeff d = ((d + 1 : ℕ) : ℂ) := by
          rw [add_pow, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single d]
          · rw [one_pow, mul_one, Nat.choose_succ_self_right, mul_comm,
              show ((d + 1 : ℕ) : Polynomial ℂ) = Polynomial.C ((d + 1 : ℕ) : ℂ) by simp,
              Polynomial.coeff_C_mul_X_pow]
            simp
          · intro j hj hjd
            simp [Polynomial.coeff_X_pow, hjd.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        rw [hbin]
        dsimp only [c]
        exact div_mul_cancel₀ (Q.coeff d) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))
      let Q' : Polynomial ℂ := Q - D₀
      have hQ'_le : Q'.natDegree ≤ d := by
        calc Q'.natDegree ≤ max Q.natDegree D₀.natDegree := Polynomial.natDegree_sub_le _ _
          _ ≤ d := max_le hQ hD0_deg
      have hQ'_coeff : Q'.coeff d = 0 := by
        dsimp only [Q']; rw [Polynomial.coeff_sub, hD0_coeff, sub_self]
      have hQ'_deg : Q'.natDegree ≤ N := by
        refine Nat.le_of_lt_succ (lt_of_le_of_ne hQ'_le ?_)
        intro heq
        have hQ'ne : Q' ≠ 0 := by
          intro h0; rw [h0, Polynomial.natDegree_zero] at heq; omega
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hQ'ne
        rw [Polynomial.leadingCoeff, heq] at hlc
        exact hlc hQ'_coeff
      rcases ih Q' hQ'_deg with ⟨R₁, hR₁⟩
      refine ⟨R₀ + R₁, ?_⟩
      simp only [Polynomial.add_comp]
      have hQeq : Q = D₀ + Q' := by dsimp only [Q']; ring
      rw [hQeq]
      dsimp only [D₀]
      linear_combination hR₁

private lemma int_diff_poly {F : ℤ → ℂ} {Q : Polynomial ℂ}
    (h : ∀ k : ℤ, F (k + 1) - F k = Q.eval (k : ℂ)) :
    ∃ P : Polynomial ℂ, ∀ k : ℤ, F k = P.eval (k : ℂ) := by
  rcases exists_poly_antideriv Q with ⟨R, hR⟩
  have hconst : ∀ k : ℤ, F k - R.eval (k : ℂ) = F 0 - R.eval 0 := by
    have hstep : ∀ k : ℤ, F (k + 1) - R.eval ((k + 1 : ℤ) : ℂ) = F k - R.eval (k : ℂ) := by
      intro k
      have hRk : R.eval ((k + 1 : ℤ) : ℂ) - R.eval (k : ℂ) = Q.eval (k : ℂ) := by
        have := congrArg (Polynomial.eval (k : ℂ)) hR
        simpa [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one, Int.cast_add, Int.cast_one] using this
      linear_combination h k - hRk
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have := hstep (n : ℤ)
      rw [← ih]; exact this
    | pred n ih =>
      have := hstep (-(n : ℤ) - 1)
      have h1 : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by ring
      rw [h1] at this
      rw [← ih, ← this]
  refine ⟨R + Polynomial.C (F 0 - R.eval 0), fun k => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_C]
  linear_combination hconst k

private lemma poly_eval_mul_zpow_mem_span (P : Polynomial ℂ) (u : ℂˣ) :
    (fun k : ZGrp => P.eval ((Multiplicative.toAdd k : ℤ) : ℂ) * (u : ℂ) ^ (Multiplicative.toAdd k : ℤ)) ∈
      Submodule.span ℂ (Set.range (fun d : ℕ => expPolyFn d u)) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    convert Submodule.add_mem _ ihp ihq using 1
    funext k; simp [Polynomial.eval_add, add_mul]
  | monomial d c =>
    have hmem : c • expPolyFn d u ∈ Submodule.span ℂ (Set.range (fun d : ℕ => expPolyFn d u)) :=
      Submodule.smul_mem _ c (Submodule.subset_span ⟨d, rfl⟩)
    convert hmem using 1
    funext k
    simp only [Polynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, expPolyFn]
    ring

private lemma genEigenspace_vec_mem_span {n : ℕ} (A : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (lam : ℂ) (u : ℂˣ) (hu : (u : ℂ) = lam) :
    ∀ (m : ℕ) (v : Fin n → ℂ),
      (((Matrix.toLin' A.val : Module.End ℂ (Fin n → ℂ)) - lam • (1 : Module.End ℂ (Fin n → ℂ))) ^ m) v = 0 →
      ∀ a : Fin n,
        (fun k : ZGrp => ((A ^ (Multiplicative.toAdd k)).val.mulVec v) a) ∈
          Submodule.span ℂ (Set.range (fun d : ℕ => expPolyFn d u)) := by
  intro m
  induction m with
  | zero =>
    intro v hv a
    simp only [pow_zero, Module.End.one_apply] at hv
    subst hv
    convert Submodule.zero_mem _ using 1
    funext k; simp
  | succ m ih =>
    intro v hv a
    let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' A.val
    let w : Fin n → ℂ := (f - lam • (1 : Module.End ℂ (Fin n → ℂ))) v
    have hw : ((f - lam • (1 : Module.End ℂ (Fin n → ℂ))) ^ m) w = 0 := by
      change ((f - lam • (1 : Module.End ℂ (Fin n → ℂ))) ^ m) ((f - lam • (1 : Module.End ℂ (Fin n → ℂ))) v) = 0
      rw [← Module.End.mul_apply, ← pow_succ]
      exact hv
    have hFw : ∀ k : ℤ,
        (u : ℂ) ^ (-(k + 1)) * ((A ^ (k + 1)).val.mulVec v) a -
        (u : ℂ) ^ (-k) * ((A ^ k).val.mulVec v) a =
        (u : ℂ)⁻¹ * ((u : ℂ) ^ (-k) * ((A ^ k).val.mulVec w) a) := by
      intro k
      have hAk : (A ^ (k + 1)).val.mulVec v = (A ^ k).val.mulVec (f v) := by
        rw [zpow_add_one, Units.val_mul, ← Matrix.mulVec_mulVec]
        rfl
      have hfv : f v = lam • v + w := by
        dsimp only [w]
        simp [LinearMap.sub_apply]
      rw [hAk, hfv, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hpow : (u : ℂ) ^ (-(k + 1)) = (u : ℂ)⁻¹ * (u : ℂ) ^ (-k) := by
        rw [neg_add, zpow_add₀ u.ne_zero, zpow_neg_one, mul_comm]
      rw [hpow, ← hu]
      have hinv : (u : ℂ)⁻¹ * (u : ℂ) = 1 := inv_mul_cancel₀ u.ne_zero
      calc (u : ℂ)⁻¹ * (u : ℂ) ^ (-k) * ((u : ℂ) * (A ^ k).val.mulVec v a + (A ^ k).val.mulVec w a) -
            (u : ℂ) ^ (-k) * (A ^ k).val.mulVec v a
        _ = ((u : ℂ)⁻¹ * (u : ℂ)) * ((u : ℂ) ^ (-k) * (A ^ k).val.mulVec v a) +
            (u : ℂ)⁻¹ * ((u : ℂ) ^ (-k) * (A ^ k).val.mulVec w a) -
            (u : ℂ) ^ (-k) * (A ^ k).val.mulVec v a := by ring
        _ = (u : ℂ)⁻¹ * ((u : ℂ) ^ (-k) * (A ^ k).val.mulVec w a) := by rw [hinv, one_mul]; ring
    have hpoly_of_mem : ∀ g ∈ Submodule.span ℂ (Set.range (fun d : ℕ => expPolyFn d u)),
        ∃ Q : Polynomial ℂ, ∀ k : ℤ,
          (u : ℂ)⁻¹ * ((u : ℂ) ^ (-k) * g (Multiplicative.ofAdd k)) = Q.eval (k : ℂ) := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        rcases hg with ⟨d, rfl⟩
        refine ⟨Polynomial.C (u : ℂ)⁻¹ * Polynomial.X ^ d, fun k => ?_⟩
        simp only [expPolyFn, toAdd_ofAdd, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have hz : (u : ℂ) ^ (-k) * (u : ℂ) ^ k = 1 := by
          rw [← zpow_add₀ u.ne_zero, neg_add_cancel, zpow_zero]
        calc (u : ℂ)⁻¹ * ((u : ℂ) ^ (-k) * ((k : ℂ) ^ d * (u : ℂ) ^ k))
          _ = (u : ℂ)⁻¹ * (k : ℂ) ^ d * ((u : ℂ) ^ (-k) * (u : ℂ) ^ k) := by ring
          _ = (u : ℂ)⁻¹ * (k : ℂ) ^ d := by rw [hz, mul_one]
      | zero =>
        refine ⟨0, fun k => by simp⟩
      | add g₁ g₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨Q₁, hQ₁⟩
        rcases ih₂ with ⟨Q₂, hQ₂⟩
        refine ⟨Q₁ + Q₂, fun k => ?_⟩
        simp only [Pi.add_apply, Polynomial.eval_add]
        rw [← hQ₁ k, ← hQ₂ k]; ring
      | smul c g _ ihg =>
        rcases ihg with ⟨Q, hQ⟩
        refine ⟨Polynomial.C c * Q, fun k => ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C]
        rw [← hQ k]; ring
    rcases hpoly_of_mem _ (ih w hw a) with ⟨Q, hQ⟩
    rcases int_diff_poly (F := fun k : ℤ => (u : ℂ) ^ (-k) * ((A ^ k).val.mulVec v) a) (Q := Q)
      (fun k => (hFw k).trans (hQ k)) with ⟨P, hP⟩
    have heq : (fun k : ZGrp => ((A ^ (Multiplicative.toAdd k)).val.mulVec v) a) =
        (fun k : ZGrp => P.eval ((Multiplicative.toAdd k : ℤ) : ℂ) * (u : ℂ) ^ (Multiplicative.toAdd k : ℤ)) := by
      funext k
      have hk := hP (Multiplicative.toAdd k)
      rw [← hk]
      have hz : (u : ℂ) ^ (-(Multiplicative.toAdd k)) * (u : ℂ) ^ (Multiplicative.toAdd k) = 1 := by
        rw [← zpow_add₀ u.ne_zero, neg_add_cancel, zpow_zero]
      calc (A ^ Multiplicative.toAdd k).val.mulVec v a
        _ = 1 * (A ^ Multiplicative.toAdd k).val.mulVec v a := (one_mul _).symm
        _ = ((u : ℂ) ^ (-Multiplicative.toAdd k) * (u : ℂ) ^ Multiplicative.toAdd k) *
              (A ^ Multiplicative.toAdd k).val.mulVec v a := by rw [hz]
        _ = (u : ℂ) ^ (-Multiplicative.toAdd k) * (A ^ Multiplicative.toAdd k).val.mulVec v a *
              (u : ℂ) ^ Multiplicative.toAdd k := by ring
    rw [heq]
    exact poly_eval_mul_zpow_mem_span P u

private lemma unit_zero_genEigenspace_eq_bot {n : ℕ} (A : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Module.End.maxGenEigenspace (Matrix.toLin' A.val) 0 = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Module.End.mem_maxGenEigenspace] at hv
  rcases hv with ⟨m, hm⟩
  simp only [zero_smul, sub_zero] at hm
  have hpow : ∀ m : ℕ, ((Matrix.toLin' A.val) ^ m) v = 0 → v = 0 := by
    intro m
    induction m with
    | zero => intro h; simpa using h
    | succ m ih =>
      intro h
      rw [pow_succ', Module.End.mul_apply] at h
      have hv0 : Matrix.toLin' A.val (((Matrix.toLin' A.val) ^ m) v) = 0 := h
      have hA : ((Matrix.toLin' A.val) ^ m) v = 0 := by
        have h1 : A.inv.mulVec (A.val.mulVec (((Matrix.toLin' A.val) ^ m) v)) = 0 := by
          change A.inv.mulVec (Matrix.toLin' A.val (((Matrix.toLin' A.val) ^ m) v)) = 0
          rw [hv0, Matrix.mulVec_zero]
        rw [Matrix.mulVec_mulVec, A.inv_val, Matrix.one_mulVec] at h1
        exact h1
      exact ih hA
  exact hpow m hm

private lemma matrixCoeff_ZGrp_mem_expPoly (n : ℕ) (ρ : ZGrp →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (a b : Fin n) :
    (fun k : ZGrp => (ρ k).val a b) ∈ expPolySubalgebra := by
  let A : (Matrix (Fin n) (Fin n) ℂ)ˣ := ρ (Multiplicative.ofAdd (1 : ℤ))
  have hρ : ∀ k : ZGrp, (ρ k).val a b = ((A ^ (Multiplicative.toAdd k)).val.mulVec (Pi.single b 1)) a := by
    intro k
    have hk : k = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd k) := by
      rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one]; rfl
    have h1 : ρ k = A ^ (Multiplicative.toAdd k) := by
      conv_lhs => rw [hk]
      rw [map_zpow]
    rw [h1, Matrix.mulVec_single]
    simp
  have hfun : (fun k : ZGrp => (ρ k).val a b) =
      (fun k : ZGrp => ((A ^ (Multiplicative.toAdd k)).val.mulVec (Pi.single b 1)) a) := funext hρ
  rw [hfun]
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' A.val
  have htop : (⨆ lam : ℂ, f.maxGenEigenspace lam) = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top f
  have hv_mem : (Pi.single b 1 : Fin n → ℂ) ∈ ⨆ lam : ℂ, f.maxGenEigenspace lam := by
    rw [htop]; trivial
  -- Induct on membership in `⨆ lam, f.maxGenEigenspace lam`
  let S : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {v | (fun k : ZGrp => ((A ^ (Multiplicative.toAdd k)).val.mulVec v) a) ∈ expPolySubmodule}
      zero_mem' := by
        change (fun k : ZGrp => ((A ^ (Multiplicative.toAdd k)).val.mulVec 0) a) ∈ expPolySubmodule
        convert expPolySubmodule.zero_mem using 1; funext k; simp
      add_mem' := fun {v₁ v₂} h₁ h₂ => by
        change (fun k : ZGrp => ((A ^ (Multiplicative.toAdd k)).val.mulVec (v₁ + v₂)) a) ∈ expPolySubmodule
        convert expPolySubmodule.add_mem h₁ h₂ using 1; funext k; simp [Matrix.mulVec_add]
      smul_mem' := fun c {v} hv => by
        change (fun k : ZGrp => ((A ^ (Multiplicative.toAdd k)).val.mulVec (c • v)) a) ∈ expPolySubmodule
        convert expPolySubmodule.smul_mem c hv using 1; funext k; simp [Matrix.mulVec_smul] }
  have hle : (⨆ lam : ℂ, f.maxGenEigenspace lam) ≤ S := by
    refine iSup_le fun lam => ?_
    intro v hv
    by_cases hlam : lam = 0
    · subst hlam
      rw [unit_zero_genEigenspace_eq_bot] at hv
      have hv0 : v = 0 := by simpa using hv
      rw [hv0]
      exact S.zero_mem
    · let u : ℂˣ := Units.mk0 lam hlam
      rw [Module.End.mem_maxGenEigenspace] at hv
      rcases hv with ⟨m, hm⟩
      have hspan := genEigenspace_vec_mem_span A lam u rfl m v hm a
      exact Submodule.span_mono (by rintro _ ⟨d, rfl⟩; exact ⟨(d, u), rfl⟩) hspan
  exact mem_expPolySubalgebra_iff.mpr (hle hv_mem)

private lemma coordinateAlgebra_ZGrp_le_expPoly :
    coordinateAlgebra ZGrp ≤ expPolySubalgebra := by
  apply Algebra.adjoin_le
  rintro f ⟨n, ρ, a, b, rfl⟩
  exact matrixCoeff_ZGrp_mem_expPoly n ρ a b

/-! ### Section 5: For `Heis`, every eigenvalue of `ρ(heisZ)` has norm `1` -/

private lemma heisZ_eigenvalue_norm_eq_one {n : ℕ} (ρ : Heis →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (lam : ℂ) (hne : Module.End.maxGenEigenspace (Matrix.toLin' (ρ heisZ).val) lam ≠ ⊥) :
    ‖lam‖ = 1 := by
  let A := ρ heisZ
  let X := ρ heisX
  let Y := ρ heisY
  let fA : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' A.val
  let fX : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' X.val
  let fY : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' Y.val
  let fXi : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' X⁻¹.val
  let fYi : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' Y⁻¹.val
  let V : Submodule ℂ (Fin n → ℂ) := fA.maxGenEigenspace lam
  have hcommX : Commute fX fA := by
    change Matrix.toLin' X.val ∘ₗ Matrix.toLin' A.val = Matrix.toLin' A.val ∘ₗ Matrix.toLin' X.val
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Units.val_mul, ← Units.val_mul,
      ← map_mul, ← map_mul, heisZ_comm_X]
  have hcommY : Commute fY fA := by
    change Matrix.toLin' Y.val ∘ₗ Matrix.toLin' A.val = Matrix.toLin' A.val ∘ₗ Matrix.toLin' Y.val
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Units.val_mul, ← Units.val_mul,
      ← map_mul, ← map_mul, heisZ_comm_Y]
  have hcommXi : Commute fXi fA := by
    change Matrix.toLin' X⁻¹.val ∘ₗ Matrix.toLin' A.val = Matrix.toLin' A.val ∘ₗ Matrix.toLin' X⁻¹.val
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Units.val_mul, ← Units.val_mul]
    have h1 : heisX⁻¹ * heisZ = heisZ * heisX⁻¹ := by
      calc heisX⁻¹ * heisZ = heisX⁻¹ * (heisZ * heisX) * heisX⁻¹ := by group
        _ = heisX⁻¹ * (heisX * heisZ) * heisX⁻¹ := by rw [heisZ_comm_X]
        _ = heisZ * heisX⁻¹ := by group
    have h2 : X⁻¹ * A = A * X⁻¹ := by
      dsimp only [X, A]; rw [← map_inv, ← map_mul, ← map_mul, h1]
    rw [h2]
  have hcommYi : Commute fYi fA := by
    change Matrix.toLin' Y⁻¹.val ∘ₗ Matrix.toLin' A.val = Matrix.toLin' A.val ∘ₗ Matrix.toLin' Y⁻¹.val
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Units.val_mul, ← Units.val_mul]
    have h1 : heisY⁻¹ * heisZ = heisZ * heisY⁻¹ := by
      calc heisY⁻¹ * heisZ = heisY⁻¹ * (heisZ * heisY) * heisY⁻¹ := by group
        _ = heisY⁻¹ * (heisY * heisZ) * heisY⁻¹ := by rw [heisZ_comm_Y]
        _ = heisZ * heisY⁻¹ := by group
    have h2 : Y⁻¹ * A = A * Y⁻¹ := by
      dsimp only [Y, A]; rw [← map_inv, ← map_mul, ← map_mul, h1]
    rw [h2]
  have hinv_of_comm : ∀ (g : Module.End ℂ (Fin n → ℂ)), Commute g fA → ∀ v ∈ V, g v ∈ V := by
    intro g hcg v hv
    rw [Module.End.mem_maxGenEigenspace] at hv
    rcases hv with ⟨m, hm⟩
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨m, ?_⟩
    have hcg' : Commute g (fA - lam • (1 : Module.End ℂ (Fin n → ℂ))) :=
      hcg.sub_right (Algebra.commute_algebraMap_right lam g)
    have hpow : (fA - lam • (1 : Module.End ℂ (Fin n → ℂ))) ^ m * g =
        g * (fA - lam • (1 : Module.End ℂ (Fin n → ℂ))) ^ m :=
      (hcg'.pow_right m).symm
    rw [← Module.End.mul_apply, hpow, Module.End.mul_apply, hm, map_zero]
  have hVA : ∀ v ∈ V, fA v ∈ V := hinv_of_comm fA rfl
  have hVX : ∀ v ∈ V, fX v ∈ V := hinv_of_comm fX hcommX
  have hVY : ∀ v ∈ V, fY v ∈ V := hinv_of_comm fY hcommY
  have hVXi : ∀ v ∈ V, fXi v ∈ V := hinv_of_comm fXi hcommXi
  have hVYi : ∀ v ∈ V, fYi v ∈ V := hinv_of_comm fYi hcommYi
  let rA : Module.End ℂ V := fA.restrict hVA
  let rX : Module.End ℂ V := fX.restrict hVX
  let rY : Module.End ℂ V := fY.restrict hVY
  let rXi : Module.End ℂ V := fXi.restrict hVXi
  let rYi : Module.End ℂ V := fYi.restrict hVYi
  have hrA_eq : rA = rX * rY * rXi * rYi := by
    refine LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext ?_
    change fA v = fX (fY (fXi (fYi v)))
    have hZ : A = X * Y * X⁻¹ * Y⁻¹ := by
      dsimp only [A, X, Y]
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← heisZ_eq_comm]
    dsimp only [fA, fX, fY, fXi, fYi]
    rw [hZ]
    simp only [Units.val_mul, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hrX_inv : rX * rXi = 1 := by
    refine LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext ?_
    change fX (fXi v) = v
    dsimp only [fX, fXi]
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hrY_inv : rY * rYi = 1 := by
    refine LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext ?_
    change fY (fYi v) = v
    dsimp only [fY, fYi]
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hdet_one : LinearMap.det rA = 1 := by
    rw [hrA_eq, map_mul, map_mul, map_mul]
    have hXdet : LinearMap.det rX * LinearMap.det rXi = 1 := by
      rw [← map_mul, hrX_inv, map_one]
    have hYdet : LinearMap.det rY * LinearMap.det rYi = 1 := by
      rw [← map_mul, hrY_inv, map_one]
    calc LinearMap.det rX * LinearMap.det rY * LinearMap.det rXi * LinearMap.det rYi
      _ = (LinearMap.det rX * LinearMap.det rXi) * (LinearMap.det rY * LinearMap.det rYi) := by ring
      _ = 1 * 1 := by rw [hXdet, hYdet]
      _ = 1 := one_mul 1
  -- On the other hand, `rA - lam • 1` is nilpotent on `V`, so `rA.charpoly = (X - C lam) ^ finrank V`
  have hnil : IsNilpotent (rA - lam • (1 : Module.End ℂ V)) := by
    have hfin : ∃ m : ℕ, ∀ v : V, ((rA - lam • 1) ^ m) v = 0 := by
      refine ⟨Module.finrank ℂ (Fin n → ℂ), fun ⟨v, hv⟩ => ?_⟩
      have hv' : v ∈ fA.maxGenEigenspace lam := hv
      rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace] at hv'
      rcases hv' with ⟨l, hl, hvl⟩
      have hl' : l ≤ Module.finrank ℂ (Fin n → ℂ) := by exact_mod_cast hl
      apply Subtype.ext
      have hpow_res : ∀ k : ℕ, (((rA - lam • 1) ^ k) ⟨v, hv⟩ : Fin n → ℂ) =
          ((fA - lam • (1 : Module.End ℂ (Fin n → ℂ))) ^ k) v := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
          change fA (((rA - lam • 1) ^ k) ⟨v, hv⟩ : Fin n → ℂ) -
              lam • (((rA - lam • 1) ^ k) ⟨v, hv⟩ : Fin n → ℂ) = _
          rw [ih]; rfl
      rw [hpow_res]
      have hsplit_pow : Module.finrank ℂ (Fin n → ℂ) = (Module.finrank ℂ (Fin n → ℂ) - l) + l := by omega
      rw [hsplit_pow, pow_add, Module.End.mul_apply]
      have hvl0 : ((fA - lam • (1 : Module.End ℂ (Fin n → ℂ))) ^ l) v = 0 := hvl
      rw [hvl0, map_zero]; rfl
    rcases hfin with ⟨m, hm⟩
    exact ⟨m, LinearMap.ext hm⟩
  -- Every root of `rA.charpoly` equals `lam`
  have hroot : ∀ μ : ℂ, rA.charpoly.IsRoot μ → μ = lam := by
    intro μ hμ
    by_contra hne_lam
    have hdet0 : LinearMap.det (μ • (1 : Module.End ℂ V) - rA) = 0 := by
      rw [← Algebra.algebraMap_eq_smul_one, ← LinearMap.eval_charpoly]
      exact hμ
    rcases hnil with ⟨m, hm⟩
    let N : Module.End ℂ V := rA - lam • 1
    let c : ℂ := (μ - lam)⁻¹
    let invM : Module.End ℂ V := ∑ k ∈ Finset.range m, (c ^ (k + 1)) • (N ^ k)
    have hmul : (μ • (1 : Module.End ℂ V) - rA) * invM = 1 := by
      have hsub : μ • (1 : Module.End ℂ V) - rA = (μ - lam) • (1 : Module.End ℂ V) - N := by
        dsimp only [N]
        rw [sub_smul μ lam (1 : Module.End ℂ V)]
        abel
      rw [hsub]
      dsimp only [invM]
      rw [sub_mul ((μ - lam) • (1 : Module.End ℂ V)) N _, Finset.mul_sum, Finset.mul_sum]
      have h1 : ∑ k ∈ Finset.range m, ((μ - lam) • (1 : Module.End ℂ V)) * (c ^ (k + 1) • N ^ k) =
          ∑ k ∈ Finset.range m, (c ^ k) • N ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_mul_smul_comm, one_mul, pow_succ', ← mul_assoc,
          mul_inv_cancel₀ (sub_ne_zero.mpr hne_lam), one_mul]
      have h2 : ∑ k ∈ Finset.range m, N * (c ^ (k + 1) • N ^ k) =
          ∑ k ∈ Finset.range m, (c ^ (k + 1)) • N ^ (k + 1) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_smul_comm, ← pow_succ']
      rw [h1, h2]
      have htel : ∀ k : ℕ, ∑ j ∈ Finset.range k, (c ^ j • N ^ j - c ^ (j + 1) • N ^ (j + 1)) =
          1 - c ^ k • N ^ k := by
        intro k
        induction k with
        | zero => simp; abel
        | succ k ih => rw [Finset.sum_range_succ, ih]; abel
      rw [← Finset.sum_sub_distrib (f := fun k => c ^ k • N ^ k) (g := fun k => c ^ (k + 1) • N ^ (k + 1)),
        htel m, hm, smul_zero]
      abel
    have h1 : LinearMap.det (μ • (1 : Module.End ℂ V) - rA) * LinearMap.det invM = 1 := by
      rw [← map_mul, hmul, map_one]
    rw [hdet0, zero_mul] at h1
    exact zero_ne_one h1
  have hchar : rA.charpoly = (Polynomial.X - Polynomial.C lam) ^ Module.finrank ℂ V := by
    have hsplit := IsAlgClosed.splits rA.charpoly
    have hmonic : rA.charpoly.Monic := rA.charpoly_monic
    have hdeg : rA.charpoly.natDegree = Module.finrank ℂ V := rA.charpoly_natDegree
    rw [hsplit.eq_prod_roots, hmonic.leadingCoeff, map_one, one_mul]
    have hroots : rA.charpoly.roots = Multiset.replicate (Module.finrank ℂ V) lam := by
      rw [Multiset.eq_replicate]
      refine ⟨?_, fun μ hμ => hroot μ ((Polynomial.mem_roots hmonic.ne_zero).mp hμ)⟩
      rw [hsplit.natDegree_eq_card_roots] at hdeg
      exact hdeg
    rw [hroots, Multiset.map_replicate, Multiset.prod_replicate]
  have hdet_lam : LinearMap.det rA = lam ^ Module.finrank ℂ V := by
    have h1 := LinearMap.det_eq_sign_charpoly_coeff rA
    rw [hchar, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_pow] at h1
    rw [h1, one_pow, mul_one, ← mul_pow]
    simp
  have hpow_one : lam ^ Module.finrank ℂ V = 1 := by rw [← hdet_lam, hdet_one]
  have hpos : 0 < Module.finrank ℂ V := by
    rw [Module.finrank_pos_iff]
    exact Submodule.nontrivial_iff_ne_bot.mpr hne
  have hnorm_pow : ‖lam‖ ^ Module.finrank ℂ V = 1 := by
    rw [← norm_pow, hpow_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg lam) hpos.ne').mp hnorm_pow

private lemma evalZero_eq_normEval_on_heisCoeff (n : ℕ) (ρ : Heis →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (a b : Fin n) :
    evalZeroAlgHom ⟨fun k => (ρ (heisIncl k)).val a b,
        matrixCoeff_ZGrp_mem_expPoly n (ρ.comp heisIncl) a b⟩ =
    normEvalAlgHom ⟨fun k => (ρ (heisIncl k)).val a b,
        matrixCoeff_ZGrp_mem_expPoly n (ρ.comp heisIncl) a b⟩ := by
  let A := ρ heisZ
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' A.val
  have hρ : ∀ k : ZGrp, (ρ (heisIncl k)).val a b =
      ((A ^ (Multiplicative.toAdd k)).val.mulVec (Pi.single b 1)) a := by
    intro k
    have hk : heisIncl k = heisZ ^ (Multiplicative.toAdd k) := by
      simpa using heisIncl_zpow (Multiplicative.toAdd k)
    rw [hk, map_zpow, Matrix.mulVec_single]
    simp [A]
  -- Define the submodule of `expPolySubalgebra` where `evalZeroAlgHom` and `normEvalAlgHom` agree
  let EqSub : Submodule ℂ expPolySubalgebra :=
    LinearMap.eqLocus evalZeroAlgHom.toLinearMap normEvalAlgHom.toLinearMap
  have hunit_mem : ∀ (d : ℕ) (u : ℂˣ), ‖(u : ℂ)‖ = 1 → expPolyBasis (d, u) ∈ EqSub := by
    intro d u hu
    change evalZeroAlgHom (expPolyBasis (d, u)) = normEvalAlgHom (expPolyBasis (d, u))
    rw [evalZeroAlgHom_basis, normEvalAlgHom_basis, hu]
    simp
  -- Show `(fun k => ((A^k).val.mulVec v) a)` lies in `EqSub` for all `v : Fin n → ℂ`
  let S : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {v | ∃ h : (fun k : ZGrp => ((A ^ (Multiplicative.toAdd k)).val.mulVec v) a) ∈ expPolySubalgebra,
          (⟨_, h⟩ : expPolySubalgebra) ∈ EqSub}
      zero_mem' := by
        refine ⟨by convert expPolySubalgebra.zero_mem using 1; funext k; simp, ?_⟩
        convert EqSub.zero_mem using 1
        apply Subtype.ext; funext k; simp
      add_mem' := fun {v₁ v₂} ⟨h₁, heq₁⟩ ⟨h₂, heq₂⟩ => by
        refine ⟨by convert expPolySubalgebra.add_mem h₁ h₂ using 1; funext k; simp [Matrix.mulVec_add], ?_⟩
        convert EqSub.add_mem heq₁ heq₂ using 1
        apply Subtype.ext; funext k; simp [Matrix.mulVec_add]
      smul_mem' := fun c {v} ⟨hv, heqv⟩ => by
        refine ⟨by convert expPolySubalgebra.smul_mem hv c using 1; funext k; simp [Matrix.mulVec_smul], ?_⟩
        convert EqSub.smul_mem c heqv using 1
        apply Subtype.ext; funext k; simp [Matrix.mulVec_smul] }
  have hle : (⨆ lam : ℂ, f.maxGenEigenspace lam) ≤ S := by
    refine iSup_le fun lam => ?_
    intro v hv
    by_cases hbot : f.maxGenEigenspace lam = ⊥
    · rw [hbot] at hv
      have hv0 : v = 0 := by simpa using hv
      rw [hv0]
      exact S.zero_mem
    · have hnorm : ‖lam‖ = 1 := heisZ_eigenvalue_norm_eq_one ρ lam hbot
      have hlam_ne : lam ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
      let u : ℂˣ := Units.mk0 lam hlam_ne
      rw [Module.End.mem_maxGenEigenspace] at hv
      rcases hv with ⟨m, hm⟩
      have hspan := genEigenspace_vec_mem_span A lam u rfl m v hm a
      have hmem_alg : (fun k : ZGrp => ((A ^ (Multiplicative.toAdd k)).val.mulVec v) a) ∈ expPolySubalgebra :=
        mem_expPolySubalgebra_iff.mpr
          (Submodule.span_mono (s := Set.range (fun d : ℕ => expPolyFn d u))
            (t := Set.range (fun p : ℕ × ℂˣ => expPolyFn p.1 p.2))
            (by rintro _ ⟨d, rfl⟩; exact ⟨(d, u), rfl⟩) hspan)
      refine ⟨hmem_alg, ?_⟩
      -- Induct on `hspan`
      have hsub : ∀ g (hg : g ∈ Submodule.span ℂ (Set.range (fun d : ℕ => expPolyFn d u))),
          (⟨g, mem_expPolySubalgebra_iff.mpr
            (Submodule.span_mono (s := Set.range (fun d : ℕ => expPolyFn d u))
              (t := Set.range (fun p : ℕ × ℂˣ => expPolyFn p.1 p.2))
              (by rintro _ ⟨d, rfl⟩; exact ⟨(d, u), rfl⟩) hg)⟩ : expPolySubalgebra) ∈ EqSub := by
        intro g hg
        induction hg using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨d, rfl⟩
          convert hunit_mem d u hnorm using 1
          apply Subtype.ext; exact (expPolyBasis_apply d u).symm
        | zero => exact EqSub.zero_mem
        | add x y hx hy ihx ihy => exact EqSub.add_mem ihx ihy
        | smul c x hx ihx => exact EqSub.smul_mem c ihx
      exact hsub _ hspan
  have htop : (⨆ lam : ℂ, f.maxGenEigenspace lam) = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top f
  have hsingle : (Pi.single b 1 : Fin n → ℂ) ∈ S := hle (by rw [htop]; trivial)
  rcases hsingle with ⟨hmem, heq⟩
  have hfun : (⟨fun k => (ρ (heisIncl k)).val a b,
      matrixCoeff_ZGrp_mem_expPoly n (ρ.comp heisIncl) a b⟩ : expPolySubalgebra) = ⟨_, hmem⟩ := by
    apply Subtype.ext; exact funext hρ
  rw [hfun]
  exact heq

/-! ### Section 6: Final disproof -/

private noncomputable def twoRep : ZGrp →* (Matrix (Fin 1) (Fin 1) ℂ)ˣ where
  toFun k :=
    { val := Matrix.of (fun _ _ => (2 : ℂ) ^ (Multiplicative.toAdd k))
      inv := Matrix.of (fun _ _ => (2 : ℂ) ^ (-(Multiplicative.toAdd k)))
      val_inv := by
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, mul_inv_cancel₀ (zpow_ne_zero _ (two_ne_zero : (2 : ℂ) ≠ 0))]
      inv_val := by
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, inv_mul_cancel₀ (zpow_ne_zero _ (two_ne_zero : (2 : ℂ) ≠ 0))] }
  map_one' := by
    ext i j; fin_cases i; fin_cases j; simp
  map_mul' x y := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, zpow_add₀ (two_ne_zero : (2 : ℂ) ≠ 0)]

end OMA.P_mo_342331

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342331.main) := by
  intro hmain
  have hinj := hmain OMA.P_mo_342331.ZGrp OMA.P_mo_342331.Heis OMA.P_mo_342331.Z2Grp
    OMA.P_mo_342331.heisIncl OMA.P_mo_342331.heisProj
    OMA.P_mo_342331.heisIncl_injective OMA.P_mo_342331.heisProj_surjective
    OMA.P_mo_342331.heisIncl_range_eq_ker
  let incl : coordinateAlgebra OMA.P_mo_342331.ZGrp →ₐ[ℂ] OMA.P_mo_342331.expPolySubalgebra :=
    Subalgebra.inclusion OMA.P_mo_342331.coordinateAlgebra_ZGrp_le_expPoly
  let φ₁ : CompletionPoints OMA.P_mo_342331.ZGrp := OMA.P_mo_342331.evalZeroAlgHom.comp incl
  let φ₂ : CompletionPoints OMA.P_mo_342331.ZGrp := OMA.P_mo_342331.normEvalAlgHom.comp incl
  have hcomp_eq : completionMap OMA.P_mo_342331.heisIncl φ₁ = completionMap OMA.P_mo_342331.heisIncl φ₂ := by
    apply AlgHom.ext
    intro g
    rcases g with ⟨g, hg⟩
    -- Induct on `hg : g ∈ Algebra.adjoin ℂ (matrixCoefficients Heis)`
    have hmem : (⟨g, hg⟩ : coordinateAlgebra OMA.P_mo_342331.Heis) ∈
        AlgHom.equalizer (completionMap OMA.P_mo_342331.heisIncl φ₁)
          (completionMap OMA.P_mo_342331.heisIncl φ₂) := by
      have hle : coordinateAlgebra OMA.P_mo_342331.Heis ≤
          (AlgHom.equalizer (completionMap OMA.P_mo_342331.heisIncl φ₁)
            (completionMap OMA.P_mo_342331.heisIncl φ₂)).map
            (coordinateAlgebra OMA.P_mo_342331.Heis).val := by
        apply Algebra.adjoin_le
        rintro f ⟨n, ρ, a, b, rfl⟩
        refine ⟨⟨_, Algebra.subset_adjoin ⟨n, ρ, a, b, rfl⟩⟩, ?_, rfl⟩
        exact OMA.P_mo_342331.evalZero_eq_normEval_on_heisCoeff n ρ a b
      rcases hle hg with ⟨x, hx, hxeq⟩
      have : x = ⟨g, hg⟩ := Subtype.ext hxeq
      rwa [← this]
    exact hmem
  have hφ_eq : φ₁ = φ₂ := hinj hcomp_eq
  -- Evaluate at `f(k) = 2^k`
  let f₂ : coordinateAlgebra OMA.P_mo_342331.ZGrp :=
    ⟨fun k => (OMA.P_mo_342331.twoRep k).val 0 0,
      Algebra.subset_adjoin ⟨1, OMA.P_mo_342331.twoRep, 0, 0, rfl⟩⟩
  have hf₂_eq : incl f₂ = OMA.P_mo_342331.expPolyBasis (0, Units.mk0 (2 : ℂ) two_ne_zero) := by
    apply Subtype.ext
    rw [OMA.P_mo_342331.expPolyBasis_apply]
    funext k
    simp [incl, f₂, OMA.P_mo_342331.twoRep, OMA.P_mo_342331.expPolyFn]
  have hval := congrArg (fun φ : CompletionPoints OMA.P_mo_342331.ZGrp => φ f₂) hφ_eq
  change OMA.P_mo_342331.evalZeroAlgHom (incl f₂) = OMA.P_mo_342331.normEvalAlgHom (incl f₂) at hval
  rw [hf₂_eq, OMA.P_mo_342331.evalZeroAlgHom_basis, OMA.P_mo_342331.normEvalAlgHom_basis] at hval
  norm_num at hval
