import OMAStatements.S_mo_196228_c2

namespace OMA.P_mo_196228_c2

open OMA.S_mo_196228_c2

/-! ## Koszul sign lemmas -/

private lemma ksign_sq (a b : ℤ) : ksign a b * ksign a b = 1 := by
  unfold ksign
  rw [← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), ← two_mul, zpow_mul]
  norm_num

private lemma ksign_comm (a b : ℤ) : ksign a b = ksign b a := by
  unfold ksign
  rw [mul_comm]

private lemma ksign_zero_left (b : ℤ) : ksign 0 b = 1 := by
  unfold ksign
  simp

private lemma ksign_zero_right (a : ℤ) : ksign a 0 = 1 := by
  unfold ksign
  simp

private lemma ksign_add_left (a b c : ℤ) : ksign (a + b) c = ksign a c * ksign b c := by
  unfold ksign
  rw [add_mul, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]

private lemma ksign_add_right (a b c : ℤ) : ksign a (b + c) = ksign a b * ksign a c := by
  unfold ksign
  rw [mul_add, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]

private lemma ksign_neg_left (a b : ℤ) : ksign (-a) b = ksign a b := by
  have h1 : ksign (-a) b * ksign a b = 1 := by
    unfold ksign
    rw [← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]
    have h0 : (-a) * b + a * b = 0 := by ring
    rw [h0]
    simp
  calc
    ksign (-a) b = ksign (-a) b * (ksign a b * ksign a b) := by rw [ksign_sq, mul_one]
    _ = (ksign (-a) b * ksign a b) * ksign a b := by ring
    _ = ksign a b := by rw [h1, one_mul]

private lemma ksign_neg_right (a b : ℤ) : ksign a (-b) = ksign a b := by
  rw [ksign_comm, ksign_neg_left, ksign_comm]

private lemma ksign_sub_left (a b c : ℤ) : ksign (a - b) c = ksign a c * ksign b c := by
  rw [sub_eq_add_neg, ksign_add_left, ksign_neg_left]

private lemma ksign_sub_right (a b c : ℤ) : ksign a (b - c) = ksign a b * ksign a c := by
  rw [sub_eq_add_neg, ksign_add_right, ksign_neg_right]

private lemma ksign_neg_one_one : ksign (-1) 1 = -1 := by
  unfold ksign
  norm_num

private lemma ksign_neg_one_add_one (a : ℤ) : ksign (-1) (a + 1) = -ksign (-1) a := by
  rw [ksign_add_right, ksign_neg_one_one]
  ring

private lemma ksign_neg_one_sub_one (a : ℤ) : ksign (-1) (a - 1) = -ksign (-1) a := by
  rw [ksign_sub_right, ksign_neg_one_one]
  ring

private lemma ksign_one_left (a : ℤ) : ksign 1 a = ksign (-1) a := by
  rw [← ksign_neg_left]

/-! ## General DGLA helpers -/

private lemma eq_of_eq_on_graded (L : DGLA)
    (f g : @LinearMap ℚ ℚ _ _ (RingHom.id ℚ) L.carrier L.carrier
      L.addCommGroup.toAddCommMonoid L.addCommGroup.toAddCommMonoid L.moduleQ L.moduleQ)
    (h : ∀ (i : ℤ) (y : L.carrier), y ∈ L.g i → f y = g y) :
    ∀ y : L.carrier, f y = g y := by
  let := L.addCommGroup
  let := L.moduleQ
  have hint := L.isInternal
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint
  have hle : (⨆ i, L.g i) ≤ LinearMap.eqLocus f g := iSup_le fun i y hy => h i y hy
  rw [hint.2] at hle
  intro y
  exact hle Submodule.mem_top

private def zeroDer (L : DGLA) (n : ℤ) : GradedDer L n :=
  letI := L.addCommGroup
  letI := L.moduleQ
  { toFun := 0
    graded := fun _ => by simp
    der_rule := fun _ _ => by simp }

private def diffDer (L : DGLA) {n : ℤ} (δ : GradedDer L n) : GradedDer L (n - 1) :=
  letI := L.addCommGroup
  letI := L.moduleQ
  { toFun := L.d.comp δ.toFun - ksign (-1) n • δ.toFun.comp L.d
    graded := fun {i x} hx => by
      have h1 : L.d (δ.toFun x) ∈ L.g (i + (n - 1)) := by
        have h := L.d_graded (δ.graded hx)
        rwa [show i + n - 1 = i + (n - 1) by ring] at h
      have h2 : δ.toFun (L.d x) ∈ L.g (i + (n - 1)) := by
        have h := δ.graded (L.d_graded hx)
        rwa [show i - 1 + n = i + (n - 1) by ring] at h
      exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2)
    der_rule := fun {i j x y} hx hy => by
      change L.d (δ.toFun (L.br x y)) - ksign (-1) n • δ.toFun (L.d (L.br x y)) =
        L.br (L.d (δ.toFun x) - ksign (-1) n • δ.toFun (L.d x)) y +
        ksign (n - 1) i • L.br x (L.d (δ.toFun y) - ksign (-1) n • δ.toFun (L.d y))
      rw [δ.der_rule hx hy, L.leibniz hx hy]
      rw [map_add, map_smul, map_add, map_smul]
      rw [L.leibniz (δ.graded hx) hy, L.leibniz hx (δ.graded hy)]
      rw [δ.der_rule (L.d_graded hx) hy, δ.der_rule hx (L.d_graded hy)]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_add, smul_sub, smul_smul]
      have h1 : ksign (-1) (i + n) = ksign (-1) n * ksign (-1) i := by
        rw [ksign_add_right, mul_comm]
      have h2 : ksign (-1) n * ksign n (i - 1) = ksign n i := by
        rw [ksign_sub_right, ksign_comm n 1, ksign_one_left]
        calc
          ksign (-1) n * (ksign n i * ksign (-1) n)
              = (ksign (-1) n * ksign (-1) n) * ksign n i := by ring
          _ = ksign n i := by rw [ksign_sq, one_mul]
      have h3 : ksign (n - 1) i = ksign n i * ksign (-1) i := by
        rw [ksign_sub_left, ksign_one_left]
      have h4 : ksign (-1) n * (ksign (-1) i * ksign n i) =
          ksign n i * ksign (-1) i * ksign (-1) n := by
        ring
      rw [h1, h2, h3, h4]
      module }

private lemma derDiff_diffDer (L : DGLA) {n : ℤ} (δ : GradedDer L n) (x : L.carrier) :
    letI := L.addCommGroup
    derDiff L (diffDer L δ) x = 0 := by
  let := L.addCommGroup
  let := L.moduleQ
  change L.d (L.d (δ.toFun x) - ksign (-1) n • δ.toFun (L.d x)) -
    ksign (-1) (n - 1) • (L.d (δ.toFun (L.d x)) - ksign (-1) n • δ.toFun (L.d (L.d x))) = 0
  rw [map_sub, map_smul, L.d_sq, L.d_sq, map_zero, smul_zero, sub_zero, zero_sub,
    ksign_neg_one_sub_one]
  module

private def commDer (L : DGLA) {n m : ℤ} (δ : GradedDer L n) (η : GradedDer L m) :
    GradedDer L (n + m) :=
  letI := L.addCommGroup
  letI := L.moduleQ
  { toFun := δ.toFun.comp η.toFun - ksign n m • η.toFun.comp δ.toFun
    graded := fun {i x} hx => by
      have h1 : δ.toFun (η.toFun x) ∈ L.g (i + (n + m)) := by
        have h := δ.graded (η.graded hx)
        rwa [show i + m + n = i + (n + m) by ring] at h
      have h2 : η.toFun (δ.toFun x) ∈ L.g (i + (n + m)) := by
        have h := η.graded (δ.graded hx)
        rwa [show i + n + m = i + (n + m) by ring] at h
      exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2)
    der_rule := fun {i j x y} hx hy => by
      change δ.toFun (η.toFun (L.br x y)) - ksign n m • η.toFun (δ.toFun (L.br x y)) =
        L.br (δ.toFun (η.toFun x) - ksign n m • η.toFun (δ.toFun x)) y +
        ksign (n + m) i • L.br x (δ.toFun (η.toFun y) - ksign n m • η.toFun (δ.toFun y))
      rw [η.der_rule hx hy, δ.der_rule hx hy]
      rw [map_add, map_smul, map_add, map_smul]
      rw [δ.der_rule (η.graded hx) hy, δ.der_rule hx (η.graded hy)]
      rw [η.der_rule (δ.graded hx) hy, η.der_rule hx (δ.graded hy)]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_add, smul_sub, smul_smul]
      have h1 : ksign n (i + m) = ksign n m * ksign n i := by
        rw [ksign_add_right, mul_comm]
      have h2 : ksign n m * ksign m (i + n) = ksign m i := by
        rw [ksign_add_right, ksign_comm m n]
        calc
          ksign n m * (ksign m i * ksign n m)
              = (ksign n m * ksign n m) * ksign m i := by ring
          _ = ksign m i := by rw [ksign_sq, one_mul]
      have h3 : ksign (n + m) i = ksign m i * ksign n i := by
        rw [ksign_add_left, mul_comm]
      have h4 : ksign n m * (ksign n i * ksign m i) = ksign m i * ksign n i * ksign n m := by
        ring
      rw [h1, h2, h3, h4]
      module }

private lemma derComm_skew (L : DGLA) {n m : ℤ} (δ : GradedDer L n) (η : GradedDer L m)
    (x : L.carrier) :
    letI := L.addCommGroup
    letI := L.moduleQ
    derComm L δ η x = -(ksign n m • derComm L η δ x) := by
  let := L.addCommGroup
  let := L.moduleQ
  unfold derComm
  rw [smul_sub, smul_smul, ksign_comm m n, ksign_sq, one_smul, neg_sub]

private lemma derDiff_commDer (L : DGLA) {n m : ℤ} (δ : GradedDer L n) (η : GradedDer L m)
    (Dδ : GradedDer L (n - 1)) (Dη : GradedDer L (m - 1))
    (hDδ : ∀ x, Dδ.toFun x = derDiff L δ x) (hDη : ∀ x, Dη.toFun x = derDiff L η x)
    (x : L.carrier) :
    letI := L.addCommGroup
    letI := L.moduleQ
    derDiff L (commDer L δ η) x =
      derComm L Dδ η x + ksign (-1) n • derComm L δ Dη x := by
  let := L.addCommGroup
  let := L.moduleQ
  unfold derDiff derComm
  change L.d (δ.toFun (η.toFun x) - ksign n m • η.toFun (δ.toFun x)) -
      ksign (-1) (n + m) • (δ.toFun (η.toFun (L.d x)) - ksign n m • η.toFun (δ.toFun (L.d x))) =
    (Dδ.toFun (η.toFun x) - ksign (n - 1) m • η.toFun (Dδ.toFun x)) +
      ksign (-1) n • (δ.toFun (Dη.toFun x) - ksign n (m - 1) • Dη.toFun (δ.toFun x))
  simp only [hDδ, hDη, derDiff]
  simp only [map_sub, map_smul, smul_sub, smul_smul]
  have h1 : ksign (-1) (n + m) = ksign (-1) n * ksign (-1) m := ksign_add_right (-1) n m
  have h2 : ksign (n - 1) m = ksign n m * ksign (-1) m := by
    rw [ksign_sub_left, ksign_one_left]
  have h3 : ksign (-1) n * ksign n (m - 1) = ksign n m := by
    rw [ksign_sub_right, ksign_comm n 1, ksign_one_left]
    calc
      ksign (-1) n * (ksign n m * ksign (-1) n)
          = (ksign (-1) n * ksign (-1) n) * ksign n m := by ring
      _ = ksign n m := by rw [ksign_sq, one_mul]
  have h4 : ksign (-1) n * (ksign n (m - 1) * ksign (-1) m) = ksign n m * ksign (-1) m := by
    rw [← mul_assoc, h3]
  have h5 : ksign (n - 1) m * ksign (-1) n = ksign (-1) n * ksign (-1) m * ksign n m := by
    rw [h2]
    ring
  have h6 : ksign (-1) (n + m) * ksign n m = ksign (-1) n * ksign (-1) m * ksign n m := by
    rw [h1]
  rw [h6, h1, h5, h4, h3, h2]
  module

private lemma derComm_jacobi (L : DGLA) {n m k : ℤ}
    (δ : GradedDer L n) (η : GradedDer L m) (ζ : GradedDer L k)
    (brηζ : GradedDer L (m + k)) (brδη : GradedDer L (n + m)) (brδζ : GradedDer L (n + k))
    (hηζ : ∀ x, brηζ.toFun x = derComm L η ζ x)
    (hδη : ∀ x, brδη.toFun x = derComm L δ η x)
    (hδζ : ∀ x, brδζ.toFun x = derComm L δ ζ x)
    (x : L.carrier) :
    letI := L.addCommGroup
    letI := L.moduleQ
    derComm L δ brηζ x =
      derComm L brδη ζ x + ksign n m • derComm L η brδζ x := by
  let := L.addCommGroup
  let := L.moduleQ
  unfold derComm
  simp only [hηζ, hδη, hδζ, derComm]
  simp only [map_sub, map_smul, smul_sub, smul_smul]
  have h1 : ksign n (m + k) = ksign n m * ksign n k := ksign_add_right n m k
  have h2 : ksign (n + m) k = ksign n k * ksign m k := ksign_add_left n m k
  have h3 : ksign n m * ksign m (n + k) = ksign m k := by
    rw [ksign_add_right, ksign_comm m n]
    calc
      ksign n m * (ksign n m * ksign m k)
          = (ksign n m * ksign n m) * ksign m k := by ring
      _ = ksign m k := by rw [ksign_sq, one_mul]
  have h4 : ksign n m * (ksign m (n + k) * ksign n k) = ksign n k * ksign m k := by
    rw [← mul_assoc, h3, mul_comm]
  have h5 : ksign n (m + k) * ksign m k = ksign n k * ksign m k * ksign n m := by
    rw [h1]
    ring
  rw [h5, h1, h4, h3, h2]
  module

private def adDer (L : DGLA) {n : ℤ} {x : L.carrier} (hx : x ∈ L.g n) : GradedDer L n :=
  letI := L.addCommGroup
  letI := L.moduleQ
  { toFun := L.br x
    graded := fun {i y} hy => by
      have h := L.br_graded hx hy
      rwa [add_comm n i] at h
    der_rule := fun {i j y z} hy hz => L.jacobi hx hy hz }

private lemma derDiff_adDer (L : DGLA) {n : ℤ} {x : L.carrier} (hx : x ∈ L.g n) :
    ∀ y : L.carrier, derDiff L (adDer L hx) y = L.br (L.d x) y := by
  let := L.addCommGroup
  let := L.moduleQ
  have h := eq_of_eq_on_graded L
    (L.d.comp (L.br x) - ksign (-1) n • (L.br x).comp L.d)
    (L.br (L.d x))
    (fun j y hy => by
      change L.d (L.br x y) - ksign (-1) n • L.br x (L.d y) = L.br (L.d x) y
      rw [L.leibniz hx hy, add_sub_cancel_right])
  intro y
  exact h y

private lemma ad_br_eq_derComm (L : DGLA) {n m : ℤ} {x y : L.carrier}
    (hx : x ∈ L.g n) (hy : y ∈ L.g m)
    (adx : GradedDer L n) (ady : GradedDer L m)
    (hadx : ∀ z, adx.toFun z = L.br x z) (hady : ∀ z, ady.toFun z = L.br y z) :
    ∀ z : L.carrier, L.br (L.br x y) z = derComm L adx ady z := by
  let := L.addCommGroup
  let := L.moduleQ
  have h := eq_of_eq_on_graded L
    (L.br (L.br x y))
    (adx.toFun.comp ady.toFun - ksign n m • ady.toFun.comp adx.toFun)
    (fun k z hz => by
      change L.br (L.br x y) z = adx.toFun (ady.toFun z) - ksign n m • ady.toFun (adx.toFun z)
      rw [hadx, hady, hady, hadx, L.jacobi hx hy hz, add_sub_cancel_right])
  intro z
  exact h z

/-! ## Part 3: Counterexamples L0, L1, L2 and morphisms -/

private def L0 : DGLA where
  carrier := Fin 0 → ℚ
  g := fun _ => ⊥
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · rw [iSupIndep_def]
      intro i
      exact disjoint_bot_left
    · rw [eq_top_iff]
      intro x _
      have hx : x = 0 := Subsingleton.elim x 0
      rw [hx]
      exact zero_mem _
  br := 0
  br_graded := fun _ _ => by simp
  skew := fun _ _ => by simp
  jacobi := fun _ _ _ => by simp
  d := 0
  d_graded := fun _ => by simp
  d_sq := fun _ => by simp
  leibniz := fun _ _ => by simp

private def g1 (i : ℤ) : Submodule ℚ ℚ :=
  if i = 0 then ⊤ else ⊥

private def L1 : DGLA where
  carrier := ℚ
  g := g1
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · rw [iSupIndep_def]
      intro i
      by_cases hi : i = 0
      · subst hi
        have hbot : (⨆ j, ⨆ (_ : j ≠ (0 : ℤ)), g1 j) = ⊥ := by
          refine le_antisymm ?_ bot_le
          refine iSup_le fun j => iSup_le fun hj => ?_
          simp [g1, hj]
        rw [hbot]
        exact disjoint_bot_right
      · simp [g1, hi]
    · rw [eq_top_iff]
      intro x _
      exact Submodule.mem_iSup_of_mem (0 : ℤ) (by simp [g1])
  br := 0
  br_graded := fun _ _ => by simp
  skew := fun _ _ => by simp
  jacobi := fun _ _ _ => by simp
  d := 0
  d_graded := fun _ => by simp
  d_sq := fun _ => by simp
  leibniz := fun _ _ => by simp

private def g2_0 : Submodule ℚ (Fin 3 → ℚ) where
  carrier := {v | v 2 = 0}
  add_mem' := fun {a b} (ha : a 2 = 0) (hb : b 2 = 0) => show (a + b) 2 = 0 by simp [ha, hb]
  zero_mem' := show (0 : Fin 3 → ℚ) 2 = 0 by simp
  smul_mem' := fun c {x} (hx : x 2 = 0) => show (c • x) 2 = 0 by simp [hx]

private def g2_1 : Submodule ℚ (Fin 3 → ℚ) where
  carrier := {v | v 0 = 0 ∧ v 1 = 0}
  add_mem' := fun {a b} (ha : a 0 = 0 ∧ a 1 = 0) (hb : b 0 = 0 ∧ b 1 = 0) =>
    show (a + b) 0 = 0 ∧ (a + b) 1 = 0 from ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := show (0 : Fin 3 → ℚ) 0 = 0 ∧ (0 : Fin 3 → ℚ) 1 = 0 from ⟨by simp, by simp⟩
  smul_mem' := fun c {x} (hx : x 0 = 0 ∧ x 1 = 0) =>
    show (c • x) 0 = 0 ∧ (c • x) 1 = 0 from ⟨by simp [hx.1], by simp [hx.2]⟩

private lemma mem_g2_0 {v : Fin 3 → ℚ} : v ∈ g2_0 ↔ v 2 = 0 := Iff.rfl

private lemma mem_g2_1 {v : Fin 3 → ℚ} : v ∈ g2_1 ↔ v 0 = 0 ∧ v 1 = 0 := Iff.rfl

private def g2 (i : ℤ) : Submodule ℚ (Fin 3 → ℚ) :=
  if i = 0 then g2_0 else if i = 1 then g2_1 else ⊥

private lemma disjoint_g2_0_g2_1 : Disjoint g2_0 g2_1 := by
  rw [Submodule.disjoint_def]
  intro v hv0 hv1
  rw [mem_g2_0] at hv0
  rw [mem_g2_1] at hv1
  ext k
  fin_cases k
  · exact hv1.1
  · exact hv1.2
  · exact hv0

private def br2 : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun u :=
    { toFun := fun v => ![0, u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0]
      map_add' := fun v w => by
        ext k
        fin_cases k <;> simp <;> ring
      map_smul' := fun c v => by
        ext k
        fin_cases k <;> simp <;> ring }
  map_add' := fun u₁ u₂ => by
    ext v k
    fin_cases k <;> simp <;> ring
  map_smul' := fun c u => by
    ext v k
    fin_cases k <;> simp <;> ring

private def d2 : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v := ![0, v 2, 0]
  map_add' := fun u v => by
    ext k
    fin_cases k <;> simp
  map_smul' := fun c v => by
    ext k
    fin_cases k <;> simp

private def L2 : DGLA where
  carrier := Fin 3 → ℚ
  g := g2
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · rw [iSupIndep_def]
      intro i
      by_cases hi0 : i = 0
      · subst hi0
        have hle : (⨆ j, ⨆ (_ : j ≠ (0 : ℤ)), g2 j) ≤ g2_1 := by
          refine iSup_le fun j => iSup_le fun hj => ?_
          unfold g2
          by_cases hj1 : j = 1
          · simp [hj1]
          · simp [hj, hj1]
        simpa [g2] using disjoint_g2_0_g2_1.mono_right hle
      · by_cases hi1 : i = 1
        · subst hi1
          have hle : (⨆ j, ⨆ (_ : j ≠ (1 : ℤ)), g2 j) ≤ g2_0 := by
            refine iSup_le fun j => iSup_le fun hj => ?_
            unfold g2
            by_cases hj0 : j = 0
            · simp [hj0]
            · simp [hj0, hj]
          simpa [g2] using disjoint_g2_0_g2_1.symm.mono_right hle
        · simp [g2, hi0, hi1]
    · rw [eq_top_iff]
      intro v _
      have hv : v = ![v 0, v 1, 0] + ![0, 0, v 2] := by
        ext k
        fin_cases k <;> simp
      rw [hv]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mem_iSup_of_mem (0 : ℤ) (by change (![v 0, v 1, 0] : Fin 3 → ℚ) 2 = 0; rfl)
      · exact Submodule.mem_iSup_of_mem (1 : ℤ)
          (by change (![0, 0, v 2] : Fin 3 → ℚ) 0 = 0 ∧ (![0, 0, v 2] : Fin 3 → ℚ) 1 = 0; exact ⟨rfl, rfl⟩)
  br := br2
  br_graded := fun {i j u v} hu hv => by
    by_cases hi0 : i = 0
    · subst hi0
      have hu2 : u 2 = 0 := mem_g2_0.mp (by simpa [g2] using hu)
      by_cases hj0 : j = 0
      · subst hj0
        have hv2 : v 2 = 0 := mem_g2_0.mp (by simpa [g2] using hv)
        change (br2 u v) 2 = 0
        simp [br2, hu2, hv2]
      · by_cases hj1 : j = 1
        · subst hj1
          have hv01 : v 0 = 0 ∧ v 1 = 0 := mem_g2_1.mp (by simpa [g2] using hv)
          change (br2 u v) 0 = 0 ∧ (br2 u v) 1 = 0
          simp [br2, hv01.1, hv01.2]
        · have hv0 : v = 0 := by simpa [g2, hj0, hj1] using hv
          rw [hv0, map_zero]
          exact zero_mem _
    · by_cases hi1 : i = 1
      · subst hi1
        have hu01 : u 0 = 0 ∧ u 1 = 0 := mem_g2_1.mp (by simpa [g2] using hu)
        by_cases hj0 : j = 0
        · subst hj0
          change (br2 u v) 0 = 0 ∧ (br2 u v) 1 = 0
          simp [br2, hu01.1, hu01.2]
        · by_cases hj1 : j = 1
          · subst hj1
            have hv01 : v 0 = 0 ∧ v 1 = 0 := mem_g2_1.mp (by simpa [g2] using hv)
            have h0 : br2 u v = 0 := by
              ext k
              fin_cases k <;> simp [br2, hu01.1, hu01.2, hv01.1]
            rw [h0]
            exact zero_mem _
          · have hv0 : v = 0 := by simpa [g2, hj0, hj1] using hv
            rw [hv0, map_zero]
            exact zero_mem _
      · have hu0 : u = 0 := by simpa [g2, hi0, hi1] using hu
        rw [hu0, map_zero, LinearMap.zero_apply]
        exact zero_mem _
  skew := fun {i j u v} hu hv => by
    by_cases hi0 : i = 0
    · subst hi0
      rw [ksign_zero_left, one_smul]
      ext k
      fin_cases k <;> simp [br2] <;> ring
    · by_cases hj0 : j = 0
      · subst hj0
        rw [ksign_zero_right, one_smul]
        ext k
        fin_cases k <;> simp [br2] <;> ring
      · by_cases hi1 : i = 1
        · subst hi1
          have hu01 : u 0 = 0 ∧ u 1 = 0 := mem_g2_1.mp (by simpa [g2] using hu)
          by_cases hj1 : j = 1
          · subst hj1
            have hv01 : v 0 = 0 ∧ v 1 = 0 := mem_g2_1.mp (by simpa [g2] using hv)
            ext k
            fin_cases k <;> simp [br2, hu01.1, hu01.2, hv01.1, hv01.2]
          · have hv0 : v = 0 := by simpa [g2, hj0, hj1] using hv
            simp [hv0]
        · have hu0 : u = 0 := by simpa [g2, hi0, hi1] using hu
          simp [hu0]
  jacobi := fun {i j k u v w} hu hv _ => by
    by_cases hi0 : i = 0
    · subst hi0
      rw [ksign_zero_left, one_smul]
      ext t
      fin_cases t <;> simp [br2] <;> ring
    · by_cases hj0 : j = 0
      · subst hj0
        rw [ksign_zero_right, one_smul]
        ext t
        fin_cases t <;> simp [br2] <;> ring
      · by_cases hi1 : i = 1
        · subst hi1
          have hu01 : u 0 = 0 ∧ u 1 = 0 := mem_g2_1.mp (by simpa [g2] using hu)
          by_cases hj1 : j = 1
          · subst hj1
            have hv01 : v 0 = 0 ∧ v 1 = 0 := mem_g2_1.mp (by simpa [g2] using hv)
            ext t
            fin_cases t <;> simp [br2, hu01.1, hu01.2, hv01.1, hv01.2]
          · have hv0 : v = 0 := by simpa [g2, hj0, hj1] using hv
            simp [hv0]
        · have hu0 : u = 0 := by simpa [g2, hi0, hi1] using hu
          simp [hu0]
  d := d2
  d_graded := fun {i v} hv => by
    by_cases hi0 : i = 0
    · subst hi0
      have hv2 : v 2 = 0 := mem_g2_0.mp (by simpa [g2] using hv)
      have h0 : d2 v = 0 := by
        ext k
        fin_cases k <;> simp [d2, hv2]
      rw [h0]
      exact zero_mem _
    · by_cases hi1 : i = 1
      · subst hi1
        change (d2 v) 2 = 0
        simp [d2]
      · have hv0 : v = 0 := by simpa [g2, hi0, hi1] using hv
        rw [hv0, map_zero]
        exact zero_mem _
  d_sq := fun v => by
    ext k
    fin_cases k <;> simp [d2]
  leibniz := fun {i j u v} hu _ => by
    by_cases hi0 : i = 0
    · subst hi0
      rw [ksign_zero_right, one_smul]
      ext k
      (fin_cases k <;> simp [d2, br2]; ring)
    · by_cases hi1 : i = 1
      · subst hi1
        have hu01 : u 0 = 0 ∧ u 1 = 0 := mem_g2_1.mp (by simpa [g2] using hu)
        ext k
        fin_cases k <;> simp [d2, br2, hu01.1, hu01.2]
      · have hu0 : u = 0 := by simpa [g2, hi0, hi1] using hu
        simp [hu0]

private def iotaMap : ℚ →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun q := ![q, 0, 0]
  map_add' a b := by
    ext k
    fin_cases k <;> simp
  map_smul' c a := by
    ext k
    fin_cases k <;> simp

private def piMap : (Fin 3 → ℚ) →ₗ[ℚ] ℚ where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def morIota : DGLAMor L1 L2 where
  toFun := iotaMap
  map_graded := fun {i} (q : ℚ) hq => by
    change q ∈ g1 i at hq
    by_cases hi0 : i = 0
    · subst hi0
      exact mem_g2_0.mpr rfl
    · have hq0 : q = 0 := by simpa [g1, hi0] using hq
      subst hq0
      change iotaMap 0 ∈ g2 i
      rw [map_zero]
      exact zero_mem _
  map_br := fun (a b : ℚ) => by
    change iotaMap 0 = br2 (iotaMap a) (iotaMap b)
    ext k
    fin_cases k <;> simp [iotaMap, br2]
  map_d := fun (a : ℚ) => by
    change iotaMap 0 = d2 (iotaMap a)
    ext k
    fin_cases k <;> simp [iotaMap, d2]

private def morPi : DGLAMor L2 L1 where
  toFun := piMap
  map_graded := fun {i} (v : Fin 3 → ℚ) hv => by
    change v ∈ g2 i at hv
    by_cases hi0 : i = 0
    · subst hi0
      change piMap v ∈ g1 0
      simp [g1]
    · by_cases hi1 : i = 1
      · subst hi1
        have hv01 : v 0 = 0 ∧ v 1 = 0 := mem_g2_1.mp (by simpa [g2] using hv)
        change piMap v ∈ g1 1
        simp [g1, piMap, hv01.1]
      · have hv0 : v = 0 := by simpa [g2, hi0, hi1] using hv
        change piMap v ∈ g1 i
        simp [g1, piMap, hi0, hv0]
  map_br := fun (u v : Fin 3 → ℚ) => by
    change piMap (br2 u v) = 0
    rfl
  map_d := fun (v : Fin 3 → ℚ) => by
    change piMap (d2 v) = 0
    rfl

private lemma isQuasiIso_morIota : IsQuasiIso morIota := by
  intro i
  constructor
  · intro (y : Fin 3 → ℚ) hy hdy
    change y ∈ g2 i at hy
    change d2 y = 0 at hdy
    by_cases hi0 : i = 0
    · subst hi0
      have hy2 : y 2 = 0 := mem_g2_0.mp (by simpa [g2] using hy)
      refine ⟨y 0, ![0, 0, y 1], ?_, rfl, ?_, ?_⟩
      · change y 0 ∈ g1 0
        simp [g1]
      · change (![0, 0, y 1] : Fin 3 → ℚ) ∈ g2 1
        exact mem_g2_1.mpr ⟨rfl, rfl⟩
      · change y - iotaMap (y 0) = d2 ![0, 0, y 1]
        ext k
        fin_cases k <;> simp [iotaMap, d2, hy2]
    · by_cases hi1 : i = 1
      · subst hi1
        have hy01 : y 0 = 0 ∧ y 1 = 0 := mem_g2_1.mp (by simpa [g2] using hy)
        have hy2 : y 2 = 0 := by
          have h1 := congr_fun hdy 1
          simpa [d2] using h1
        have hy0 : y = 0 := by
          ext k
          fin_cases k
          · exact hy01.1
          · exact hy01.2
          · exact hy2
        refine ⟨(0 : ℚ), (0 : Fin 3 → ℚ), zero_mem (L1.g 1), rfl, zero_mem (L2.g 2), ?_⟩
        change y - iotaMap 0 = d2 0
        simp [hy0]
      · have hy0 : y = 0 := by simpa [g2, hi0, hi1] using hy
        refine ⟨(0 : ℚ), (0 : Fin 3 → ℚ), zero_mem (L1.g i), rfl, zero_mem (L2.g (i + 1)), ?_⟩
        change y - iotaMap 0 = d2 0
        simp [hy0]
  · intro (x : ℚ) _ _ ⟨(z : Fin 3 → ℚ), _, hdz⟩
    change d2 z = iotaMap x at hdz
    have hx0 : x = 0 := by
      have h0 := congr_fun hdz 0
      simpa [d2, iotaMap] using h0.symm
    refine ⟨(0 : ℚ), zero_mem (L1.g (i + 1)), ?_⟩
    exact hx0.symm

private lemma vec_decomp (v : Fin 3 → ℚ) :
    v = v 0 • (![1, 0, 0] : Fin 3 → ℚ) +
        v 1 • (![0, 1, 0] : Fin 3 → ℚ) +
        v 2 • (![0, 0, 1] : Fin 3 → ℚ) := by
  ext k
  fin_cases k <;> simp

private def eta0Map (b r : ℚ) : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v := ![0, 0, v 0 * b + v 1 * r]
  map_add' u v := by
    ext k
    (fin_cases k <;> simp; ring)
  map_smul' c v := by
    ext k
    (fin_cases k <;> simp; ring)

private def etaM1Map (c : ℚ) : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v := ![0, -(v 1 * c), 0]
  map_add' u v := by
    ext k
    (fin_cases k <;> simp; ring)
  map_smul' s v := by
    ext k
    (fin_cases k <;> simp; ring)

private lemma hasZeroDerHomology_L2 (n : ℤ) : HasZeroDerHomologyAt L2 n := by
  intro δ hcyc
  let f : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) := δ.toFun
  have hf_graded : ∀ {i : ℤ} {v : Fin 3 → ℚ}, v ∈ g2 i → f v ∈ g2 (i + n) :=
    fun hv => δ.graded hv
  have hf_rule : ∀ {i j : ℤ} {u v : Fin 3 → ℚ}, u ∈ g2 i → v ∈ g2 j →
      f (br2 u v) = br2 (f u) v + ksign n i • br2 u (f v) :=
    fun hu hv => δ.der_rule hu hv
  have hf_cyc : ∀ v : Fin 3 → ℚ, d2 (f v) = ksign (-1) n • f (d2 v) := by
    intro v
    exact sub_eq_zero.mp (hcyc v)
  have hh_mem : (![1, 0, 0] : Fin 3 → ℚ) ∈ g2 0 := mem_g2_0.mpr rfl
  have he_mem : (![0, 1, 0] : Fin 3 → ℚ) ∈ g2 0 := mem_g2_0.mpr rfl
  have hep_mem : (![0, 0, 1] : Fin 3 → ℚ) ∈ g2 1 := mem_g2_1.mpr ⟨rfl, rfl⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hdh2 : f ![1, 0, 0] 2 = 0 := mem_g2_0.mp (by simpa [g2] using hf_graded hh_mem)
    have hde2 : f ![0, 1, 0] 2 = 0 := mem_g2_0.mp (by simpa [g2] using hf_graded he_mem)
    have hdep01 : f ![0, 0, 1] 0 = 0 ∧ f ![0, 0, 1] 1 = 0 :=
      mem_g2_1.mp (by simpa [g2] using hf_graded hep_mem)
    have hcyc_ep : d2 (f ![0, 0, 1]) = f ![0, 1, 0] := by
      have h := hf_cyc ![0, 0, 1]
      have hd_ep : d2 ![0, 0, 1] = ![0, 1, 0] := by
        ext k
        fin_cases k <;> rfl
      rw [hd_ep, ksign_zero_right, one_smul] at h
      exact h
    have hde0 : f ![0, 1, 0] 0 = 0 := by
      have h := congr_fun hcyc_ep 0
      simpa [d2] using h.symm
    have hde1 : f ![0, 1, 0] 1 = f ![0, 0, 1] 2 := by
      have h := congr_fun hcyc_ep 1
      simpa [d2] using h.symm
    have hdh0 : f ![1, 0, 0] 0 = 0 := by
      have hrule := hf_rule hh_mem he_mem
      have hbr_he : br2 ![1, 0, 0] ![0, 1, 0] = ![0, 1, 0] := by
        ext k
        fin_cases k <;> simp [br2]
      rw [hbr_he, ksign_zero_left, one_smul] at hrule
      have h1 := congr_fun hrule 1
      simp only [Pi.add_apply, br2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_one, mul_zero, sub_zero, one_mul] at h1
      linarith
    set b : ℚ := f ![1, 0, 0] 1
    set r : ℚ := f ![0, 0, 1] 2
    have hf_formula : ∀ v : Fin 3 → ℚ, f v = ![0, v 0 * b + v 1 * r, v 2 * r] := by
      intro v
      conv_lhs => rw [vec_decomp v]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
      ext k
      fin_cases k
      · simp [hdh0, hde0, hdep01.1]
      · simp [b, r, hde1, hdep01.2]
      · simp [r, hdh2, hde2]
    let η : GradedDer L2 (0 + 1) :=
      { toFun := eta0Map b r
        graded := fun {i} (v : Fin 3 → ℚ) hv => by
          change v ∈ g2 i at hv
          by_cases hi0 : i = 0
          · subst hi0
            change eta0Map b r v ∈ g2 1
            exact mem_g2_1.mpr ⟨rfl, rfl⟩
          · by_cases hi1 : i = 1
            · subst hi1
              have hv01 : v 0 = 0 ∧ v 1 = 0 := mem_g2_1.mp (by simpa [g2] using hv)
              have h0 : eta0Map b r v = 0 := by
                ext k
                fin_cases k <;> simp [eta0Map, hv01.1, hv01.2]
              change eta0Map b r v ∈ g2 (1 + (0 + 1))
              rw [h0]
              exact zero_mem _
            · have hv0 : v = 0 := by simpa [g2, hi0, hi1] using hv
              change eta0Map b r v ∈ g2 (i + (0 + 1))
              rw [hv0, map_zero]
              exact zero_mem _
        der_rule := fun {i j} (u v : Fin 3 → ℚ) hu _ => by
          change u ∈ g2 i at hu
          change eta0Map b r (br2 u v) =
            br2 (eta0Map b r u) v + ksign (0 + 1) i • br2 u (eta0Map b r v)
          by_cases hi0 : i = 0
          · subst hi0
            rw [ksign_zero_right, one_smul]
            ext k
            (fin_cases k <;> simp [eta0Map, br2]; ring)
          · by_cases hi1 : i = 1
            · subst hi1
              have hu01 : u 0 = 0 ∧ u 1 = 0 := mem_g2_1.mp (by simpa [g2] using hu)
              ext k
              fin_cases k <;> simp [eta0Map, br2, hu01.1, hu01.2]
            · have hu0 : u = 0 := by simpa [g2, hi0, hi1] using hu
              ext k
              fin_cases k <;> simp [eta0Map, br2, hu0] }
    refine ⟨η, fun (v : Fin 3 → ℚ) => ?_⟩
    change f v = d2 (eta0Map b r v) - ksign (-1) (0 + 1) • eta0Map b r (d2 v)
    rw [hf_formula v]
    have hks : ksign (-1) (0 + 1) = -1 := by
      rw [zero_add]
      exact ksign_neg_one_one
    rw [hks]
    ext k
    fin_cases k <;> simp [d2, eta0Map]
  · by_cases hn1 : n = 1
    · subst hn1
      have hdh01 : f ![1, 0, 0] 0 = 0 ∧ f ![1, 0, 0] 1 = 0 :=
        mem_g2_1.mp (by simpa [g2] using hf_graded hh_mem)
      have hdep0 : f ![0, 0, 1] = 0 := by
        simpa [g2] using hf_graded hep_mem
      have hdh2 : f ![1, 0, 0] 2 = 0 := by
        have h := hf_cyc ![1, 0, 0]
        have hd_h : d2 ![1, 0, 0] = 0 := by
          ext k
          fin_cases k <;> rfl
        rw [hd_h, map_zero, smul_zero] at h
        have h1 := congr_fun h 1
        simpa [d2] using h1
      have hdh_zero : f ![1, 0, 0] = 0 := by
        ext k
        fin_cases k
        · exact hdh01.1
        · exact hdh01.2
        · exact hdh2
      have hde_zero : f ![0, 1, 0] = 0 := by
        have h := hf_cyc ![0, 0, 1]
        have hd_ep : d2 ![0, 0, 1] = ![0, 1, 0] := by
          ext k
          fin_cases k <;> rfl
        rw [hdep0, map_zero, hd_ep, ksign_neg_one_one] at h
        have h' : -(f ![0, 1, 0]) = 0 := by simpa using h.symm
        exact neg_eq_zero.mp h'
      refine ⟨zeroDer L2 (1 + 1), fun (v : Fin 3 → ℚ) => ?_⟩
      have hv0 : f v = 0 := by
        conv_lhs => rw [vec_decomp v]
        rw [map_add, map_add, map_smul, map_smul, map_smul, hdh_zero, hde_zero, hdep0]
        simp
      change f v = d2 0 - ksign (-1) (1 + 1) • (0 : Fin 3 → ℚ)
      rw [hv0]
      simp
    · by_cases hnm1 : n = -1
      · subst hnm1
        have hdh_zero : f ![1, 0, 0] = 0 := by simpa [g2] using hf_graded hh_mem
        have hde_zero : f ![0, 1, 0] = 0 := by simpa [g2] using hf_graded he_mem
        have hdep2 : f ![0, 0, 1] 2 = 0 := mem_g2_0.mp (by simpa [g2] using hf_graded hep_mem)
        have hdep0 : f ![0, 0, 1] 0 = 0 := by
          have hrule := hf_rule hh_mem hep_mem
          have hbr_hep : br2 ![1, 0, 0] ![0, 0, 1] = ![0, 0, 1] := by
            ext k
            fin_cases k <;> simp [br2]
          rw [hbr_hep, hdh_zero, map_zero, LinearMap.zero_apply, zero_add,
            ksign_zero_right, one_smul] at hrule
          have h0 := congr_fun hrule 0
          simpa [br2] using h0
        set c : ℚ := f ![0, 0, 1] 1
        have hf_formula : ∀ v : Fin 3 → ℚ, f v = ![0, v 2 * c, 0] := by
          intro v
          conv_lhs => rw [vec_decomp v]
          rw [map_add, map_add, map_smul, map_smul, map_smul, hdh_zero, hde_zero]
          ext k
          fin_cases k
          · simp [hdep0]
          · simp [c]
          · simp [hdep2]
        let η : GradedDer L2 (-1 + 1) :=
          { toFun := etaM1Map c
            graded := fun {i} (v : Fin 3 → ℚ) hv => by
              change v ∈ g2 i at hv
              by_cases hi0 : i = 0
              · subst hi0
                change etaM1Map c v ∈ g2 0
                exact mem_g2_0.mpr rfl
              · by_cases hi1 : i = 1
                · subst hi1
                  have hv01 : v 0 = 0 ∧ v 1 = 0 := mem_g2_1.mp (by simpa [g2] using hv)
                  have h0 : etaM1Map c v = 0 := by
                    ext k
                    fin_cases k <;> simp [etaM1Map, hv01.2]
                  change etaM1Map c v ∈ g2 (1 + (-1 + 1))
                  rw [h0]
                  exact zero_mem _
                · have hv0 : v = 0 := by simpa [g2, hi0, hi1] using hv
                  change etaM1Map c v ∈ g2 (i + (-1 + 1))
                  rw [hv0, map_zero]
                  exact zero_mem _
            der_rule := fun {i j} (u v : Fin 3 → ℚ) _ _ => by
              change etaM1Map c (br2 u v) =
                br2 (etaM1Map c u) v + ksign (-1 + 1) i • br2 u (etaM1Map c v)
              have hks : ksign (-1 + 1) i = 1 := by
                rw [neg_add_cancel, ksign_zero_left]
              rw [hks, one_smul]
              ext k
              (fin_cases k <;> simp [etaM1Map, br2]; ring) }
        refine ⟨η, fun (v : Fin 3 → ℚ) => ?_⟩
        change f v = d2 (etaM1Map c v) - ksign (-1) (-1 + 1) • etaM1Map c (d2 v)
        rw [hf_formula v]
        have hks : ksign (-1) (-1 + 1) = 1 := by
          rw [neg_add_cancel, ksign_zero_right]
        rw [hks, one_smul]
        ext k
        fin_cases k <;> simp [d2, etaM1Map]
      · have hdh_zero : f ![1, 0, 0] = 0 := by simpa [g2, hn0, hn1] using hf_graded hh_mem
        have hde_zero : f ![0, 1, 0] = 0 := by simpa [g2, hn0, hn1] using hf_graded he_mem
        have h1n0 : (1 : ℤ) + n ≠ 0 := by omega
        have h1n1 : (1 : ℤ) + n ≠ 1 := by omega
        have hdep_zero : f ![0, 0, 1] = 0 := by simpa [g2, h1n0, h1n1] using hf_graded hep_mem
        refine ⟨zeroDer L2 (n + 1), fun (v : Fin 3 → ℚ) => ?_⟩
        have hv0 : f v = 0 := by
          conv_lhs => rw [vec_decomp v]
          rw [map_add, map_add, map_smul, map_smul, map_smul, hdh_zero, hde_zero, hdep_zero]
          simp
        change f v = d2 0 - ksign (-1) (n + 1) • (0 : Fin 3 → ℚ)
        rw [hv0]
        simp

end OMA.P_mo_196228_c2

theorem OMA.solution : type_of% @OMA.S_mo_196228_c2.main := by
  open OMA.S_mo_196228_c2 in
  open OMA.P_mo_196228_c2 in
  refine ⟨?_, ?_, ?_⟩
  · intro L
    let := L.addCommGroup
    let := L.moduleQ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n δ
      exact ⟨diffDer L δ, fun _ => rfl, fun x => derDiff_diffDer L δ x⟩
    · intro n m δ η
      exact ⟨commDer L δ η, fun _ => rfl, fun x => derComm_skew L δ η x,
        fun Dδ Dη hDδ hDη x => derDiff_commDer L δ η Dδ Dη hDδ hDη x⟩
    · intro n m k δ η ζ brηζ brδη brδζ hηζ hδη hδζ x
      exact derComm_jacobi L δ η ζ brηζ brδη brδζ hηζ hδη hδζ x
    · intro n x hx
      refine ⟨adDer L hx, fun _ => rfl, derDiff_adDer L hx, ?_, ?_⟩
      · intro hdx y
        rw [derDiff_adDer L hx y, hdx, map_zero, LinearMap.zero_apply]
      · intro u hu hdu
        refine ⟨adDer L hu, fun y => ?_⟩
        rw [derDiff_adDer L hu y, hdu]
        rfl
    · intro n m x y hx hy adx ady hadx hady z
      exact ad_br_eq_derComm L hx hy adx ady hadx hady z
    · intro i j x y hx hy hdx hdy
      refine ⟨L.br_graded hx hy, ?_, ?_, ?_⟩
      · rw [L.leibniz hx hy, hdx, hdy, map_zero, LinearMap.zero_apply, map_zero,
          smul_zero, add_zero]
      · intro u hu hdu
        refine ⟨L.br u y, ?_, ?_⟩
        · have h := L.br_graded hu hy
          rwa [show i + 1 + j = i + j + 1 by ring] at h
        · rw [L.leibniz hu hy, hdu, hdy, map_zero, smul_zero, add_zero]
      · intro v hv hdv
        refine ⟨ksign (-1) i • L.br x v, ?_, ?_⟩
        · have h := L.br_graded hx hv
          rw [show i + (j + 1) = i + j + 1 by ring] at h
          exact Submodule.smul_mem _ _ h
        · rw [map_smul, L.leibniz hx hv, hdx, hdv, map_zero, LinearMap.zero_apply,
            zero_add, smul_smul, ksign_sq, one_smul]
    · intro n δ hcyc
      have hcyc_eq : ∀ z, L.d (δ.toFun z) = ksign (-1) n • δ.toFun (L.d z) :=
        fun z => sub_eq_zero.mp (hcyc z)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i x hx hdx
        refine ⟨δ.graded hx, ?_⟩
        rw [hcyc_eq x, hdx, map_zero, smul_zero]
      · intro i y hy
        refine ⟨ksign (-1) n • δ.toFun y, ?_, ?_⟩
        · have h := δ.graded hy
          rw [show i + 1 + n = i + n + 1 by ring] at h
          exact Submodule.smul_mem _ _ h
        · rw [map_smul, hcyc_eq y, smul_smul, ksign_sq, one_smul]
      · intro i j x y hx hy _ _
        exact δ.der_rule hx hy
      · intro ⟨η, hη⟩ i x hx hdx
        refine ⟨η.toFun x, ?_, ?_⟩
        · have h := η.graded hx
          rwa [show i + (n + 1) = i + n + 1 by ring] at h
        · have h := hη x
          unfold derDiff at h
          rw [hdx, map_zero, smul_zero, sub_zero] at h
          exact h.symm
    · intro hd0 n δ
      refine ⟨?_, ?_⟩
      · intro x
        unfold derDiff
        rw [hd0, hd0, map_zero, smul_zero, sub_zero]
      · constructor
        · intro ⟨η, hη⟩ x
          rw [hη x]
          unfold derDiff
          rw [hd0, hd0, map_zero, smul_zero, sub_zero]
        · intro hδ0
          refine ⟨zeroDer L (n + 1), fun x => ?_⟩
          rw [hδ0 x]
          unfold derDiff
          simp [zeroDer]
  · intro L hbr ⟨h, hh_graded, hh_hom⟩ n δ hcyc
    let := L.addCommGroup
    let := L.moduleQ
    have hcyc_eq : ∀ x, L.d (δ.toFun x) = ksign (-1) n • δ.toFun (L.d x) :=
      fun x => sub_eq_zero.mp (hcyc x)
    let η : GradedDer L (n + 1) :=
      { toFun := h.comp δ.toFun
        graded := fun {i x} hx => by
          have hm := hh_graded (i + n) (δ.toFun x) (δ.graded hx)
          rwa [show i + n + 1 = i + (n + 1) by ring] at hm
        der_rule := fun {i j x y} _ _ => by
          change h (δ.toFun (L.br x y)) =
            L.br (h (δ.toFun x)) y + ksign (n + 1) i • L.br x (h (δ.toFun y))
          rw [hbr, hbr, hbr, map_zero, map_zero, smul_zero, add_zero] }
    refine ⟨η, fun x => ?_⟩
    unfold derDiff
    change δ.toFun x = L.d (h (δ.toFun x)) - ksign (-1) (n + 1) • h (δ.toFun (L.d x))
    rw [ksign_neg_one_add_one, neg_smul, sub_neg_eq_add, ← map_smul, ← hcyc_eq x,
      hh_hom (δ.toFun x)]
  · refine ⟨L0, L1, L2, morIota, morPi, fun _ => rfl, isQuasiIso_morIota, ?_, ?_,
      fun _ => rfl, ?_, ?_, ?_, hasZeroDerHomology_L2⟩
    · intro i (x : Fin 0 → ℚ) _ _
      refine ⟨(0 : Fin 0 → ℚ), zero_mem (L0.g (i + 1)), ?_⟩
      exact Subsingleton.elim (α := Fin 0 → ℚ) _ _
    · intro n δ _
      refine ⟨zeroDer L0 (n + 1), fun (x : Fin 0 → ℚ) => ?_⟩
      exact Subsingleton.elim (α := Fin 0 → ℚ) _ _
    · intro h
      obtain ⟨y, _, hy⟩ := h (1 : ℚ) (by change (1 : ℚ) ∈ g1 0; simp [g1]) rfl
      have h01 : (0 : ℚ) = 1 := hy
      norm_num at h01
    · intro h
      let idDer : GradedDer L1 0 :=
        { toFun := (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
          graded := fun {i} (x : ℚ) hx => by
            change x ∈ g1 i at hx
            change x ∈ g1 (i + 0)
            simpa using hx
          der_rule := fun {i j} (x y : ℚ) _ _ => by
            change (0 : ℚ) = 0 + ksign 0 i • 0
            simp }
      have hcyc : IsDerCycle L1 idDer := fun (x : ℚ) => by
        change (0 : ℚ) - ksign (-1) 0 • 0 = 0
        simp
      obtain ⟨η, hη⟩ := h idDer hcyc
      let fη : ℚ →ₗ[ℚ] ℚ := η.toFun
      have h1 : (1 : ℚ) = (0 : ℚ) - ksign (-1) (0 + 1) • fη 0 := hη (1 : ℚ)
      simp at h1
    · intro h
      have hx_mem : (![1, 0, 0] : Fin 3 → ℚ) ∈ L2.g 0 := mem_g2_0.mpr rfl
      have hdx : L2.d ![1, 0, 0] = (0 : Fin 3 → ℚ) := by
        change d2 ![1, 0, 0] = 0
        ext k
        fin_cases k <;> rfl
      obtain ⟨(y : Fin 3 → ℚ), _, hy⟩ := h ![1, 0, 0] hx_mem hdx
      change d2 y = ![1, 0, 0] at hy
      have h01 := congr_fun hy 0
      simp [d2] at h01
