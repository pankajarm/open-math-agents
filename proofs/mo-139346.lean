import OMAStatements.S_mo_139346
import Mathlib

namespace OMA.W3050
open OMA.S_mo_139346

-- Part 1: Demazure operator algebra

lemma pair_zero (R : RootPairing) (i : Fin R.r) : R.pair i 0 = 0 := by
  have := R.h_pair_smul i 0 0; simpa using this

lemma pair_neg (R : RootPairing) (i : Fin R.r) (u : Fin R.r → ℤ) :
    R.pair i (-u) = - R.pair i u := by
  have := R.h_pair_smul i (-1) u; simpa using this

lemma pair_sub (R : RootPairing) (i : Fin R.r) (u v : Fin R.r → ℤ) :
    R.pair i (u - v) = R.pair i u - R.pair i v := by
  rw [sub_eq_add_neg, R.h_pair_add, pair_neg]; ring

lemma expWt_mul {r : ℕ} (μ ν : Fin r → ℤ) : expWt μ * expWt ν = expWt (μ + ν) := by
  simp [expWt, AddMonoidAlgebra.single_mul_single]

lemma expWt_zero {r : ℕ} : expWt (0 : Fin r → ℤ) = 1 := rfl

lemma expWt_ne_zero {r : ℕ} (μ : Fin r → ℤ) : expWt μ ≠ 0 := by
  simp [expWt]

lemma expWt_inj {r : ℕ} {μ ν : Fin r → ℤ} : expWt μ = expWt ν ↔ μ = ν := by
  simp [expWt, AddMonoidAlgebra.single_left_inj]

lemma one_sub_expWt_ne_zero {r : ℕ} (μ : Fin r → ℤ) (h : μ ≠ 0) :
    (1 : WeightRing r) - expWt μ ≠ 0 := by
  intro h0
  rw [sub_eq_zero, ← expWt_zero, expWt_inj] at h0
  exact h h0.symm

lemma reflOp_single (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) (c : ℤ) :
    reflOp R i (AddMonoidAlgebra.single μ c) = AddMonoidAlgebra.single (reflWt R i μ) c := by
  simp only [reflOp, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

lemma reflOp_expWt (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) :
    reflOp R i (expWt μ) = expWt (reflWt R i μ) := reflOp_single R i μ 1

lemma demazureOp_single (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) (c : ℤ) :
    demazureOp R i (AddMonoidAlgebra.single μ c) = c • demazureBasis R i μ := by
  simp [demazureOp, AddMonoidAlgebra.coeffLinearEquiv]

lemma demazureOp_expWt (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) :
    demazureOp R i (expWt μ) = demazureBasis R i μ := by
  rw [expWt, demazureOp_single, one_smul]

lemma single_eq_smul {r : ℕ} (μ : Fin r → ℤ) (c : ℤ) :
    (AddMonoidAlgebra.single μ c : WeightRing r) = c • expWt μ := by
  simp [expWt]

lemma key_basis (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) :
    ((1 : WeightRing R.r) - expWt (-R.α i)) * demazureBasis R i μ =
      expWt μ - expWt (-R.α i) * reflOp R i (expWt μ) := by
  rw [reflOp_expWt, expWt_mul]
  unfold demazureBasis reflWt
  simp only []
  split_ifs with h1 h2
  · rw [Finset.mul_sum]
    have hk : ∀ k : ℕ, ((1 : WeightRing R.r) - expWt (-R.α i)) * expWt (μ - (k : ℤ) • R.α i) =
        expWt (μ - ((k : ℕ) : ℤ) • R.α i) - expWt (μ - ((k + 1 : ℕ) : ℤ) • R.α i) := by
      intro k
      rw [sub_mul, one_mul, expWt_mul]
      congr 2
      funext j; simp; ring
    simp_rw [hk]
    rw [Finset.sum_range_sub' (fun k : ℕ => expWt (μ - ((k : ℕ) : ℤ) • R.α i))]
    congr 1
    · simp
    · congr 1
      have h3 : ((R.pair i μ).toNat : ℤ) = R.pair i μ := Int.toNat_of_nonneg h1
      funext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; rw [h3]; ring
  · rw [mul_zero, h2]
    have : -R.α i + (μ - (-1 : ℤ) • R.α i) = μ := by
      funext j; simp
    rw [this, sub_self]
  · rw [mul_neg, Finset.mul_sum]
    have hk : ∀ k : ℕ, ((1 : WeightRing R.r) - expWt (-R.α i)) *
        expWt (μ + ((k + 1 : ℕ) : ℤ) • R.α i) =
        expWt (μ + ((k + 1 : ℕ) : ℤ) • R.α i) - expWt (μ + ((k : ℕ) : ℤ) • R.α i) := by
      intro k
      rw [sub_mul, one_mul, expWt_mul]
      congr 2
      funext j; simp; ring
    simp_rw [hk]
    rw [Finset.sum_range_sub (fun k : ℕ => expWt (μ + ((k : ℕ) : ℤ) • R.α i))]
    have h3 : ((-R.pair i μ - 1).toNat : ℤ) = -R.pair i μ - 1 := Int.toNat_of_nonneg (by omega)
    rw [neg_sub]
    congr 1
    · simp
    · congr 1
      funext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      rw [h3]; ring

/-- The defining identity of `Δ_i`. -/
lemma key (R : RootPairing) (i : Fin R.r) (f : WeightRing R.r) :
    ((1 : WeightRing R.r) - expWt (-R.α i)) * demazureOp R i f =
      f - expWt (-R.α i) * reflOp R i f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, mul_add, hx, hy, map_add, mul_add]; abel
  | single m c =>
    rw [demazureOp_single, single_eq_smul, map_zsmul, mul_smul_comm, key_basis, mul_smul_comm,
      smul_sub]

lemma eq_of_single {r : ℕ} (F G : WeightRing r →+ WeightRing r)
    (h : ∀ m c, F (AddMonoidAlgebra.single m c) = G (AddMonoidAlgebra.single m c))
    (f : WeightRing r) : F f = G f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single m c => exact h m c

lemma reflWt_reflWt (R : RootPairing) (i : Fin R.r) (μ : Fin R.r → ℤ) :
    reflWt R i (reflWt R i μ) = μ := by
  simp only [reflWt, pair_sub, R.h_pair_smul, R.h_pair_self]
  funext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma reflOp_reflOp (R : RootPairing) (i : Fin R.r) (f : WeightRing R.r) :
    reflOp R i (reflOp R i f) = f := by
  have := eq_of_single ((reflOp R i).toAddMonoidHom.comp (reflOp R i).toAddMonoidHom)
    (AddMonoidHom.id _) (by
      intro m c
      simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        reflOp_single, reflWt_reflWt, AddMonoidHom.id_apply]) f
  simpa using this

lemma reflOp_a_mul_a (R : RootPairing) (i : Fin R.r) :
    reflOp R i (expWt (-R.α i)) * expWt (-R.α i) = 1 := by
  rw [reflOp_expWt, expWt_mul, ← expWt_zero]
  congr 1
  simp only [reflWt, pair_neg, R.h_pair_self]
  funext j; simp; ring

lemma alpha_ne (R : RootPairing) (i : Fin R.r) : (1 : WeightRing R.r) - expWt (-R.α i) ≠ 0 :=
  one_sub_expWt_ne_zero _ (neg_ne_zero.mpr (R.h_α_ne i))

lemma demazure_inv (R : RootPairing) (i : Fin R.r) (f : WeightRing R.r) :
    reflOp R i (demazureOp R i f) = demazureOp R i f := by
  have h1 := key R i f
  have h2 := congrArg (reflOp R i) h1
  rw [map_mul, map_sub, map_sub, map_one, map_mul, reflOp_reflOp] at h2
  have hsa := reflOp_a_mul_a R i
  apply mul_left_cancel₀ (alpha_ne R i)
  rw [h1]
  linear_combination (-expWt (-R.α i)) * h2 +
    (f - reflOp R i (demazureOp R i f)) * hsa

lemma demazure_idem (R : RootPairing) (i : Fin R.r) (f : WeightRing R.r) :
    demazureOp R i (demazureOp R i f) = demazureOp R i f := by
  apply mul_left_cancel₀ (alpha_ne R i)
  rw [key, demazure_inv]; ring

lemma demazure_proj (R : RootPairing) (i : Fin R.r) (f g : WeightRing R.r)
    (hf : reflOp R i f = f) :
    demazureOp R i (f * g) = f * demazureOp R i g := by
  apply mul_left_cancel₀ (alpha_ne R i)
  have h1 := key R i g
  rw [key, map_mul, hf]
  linear_combination (-f) * h1

theorem part1 : ∀ (R : RootPairing) (i : Fin R.r) (f g : WeightRing R.r),
      ((1 : WeightRing R.r) - expWt (-R.α i)) * demazureOp R i f =
        f - expWt (-R.α i) * reflOp R i f ∧
      reflOp R i (demazureOp R i f) = demazureOp R i f ∧
      demazureOp R i (demazureOp R i f) = demazureOp R i f ∧
      (reflOp R i f = f → demazureOp R i (f * g) = f * demazureOp R i g) :=
  fun R i f g => ⟨key R i f, demazure_inv R i f, demazure_idem R i f, demazure_proj R i f g⟩


-- Part 1': rank-2 braid relations

lemma reflOp_comm_A1 (R : RootPairing) (i j : Fin R.r) (hij : R.pair j (R.α i) = 0)
    (hji : R.pair i (R.α j) = 0) (f : WeightRing R.r) :
    reflOp R i (reflOp R j f) = reflOp R j (reflOp R i f) := by
  have := eq_of_single ((reflOp R i).toAddMonoidHom.comp (reflOp R j).toAddMonoidHom)
    ((reflOp R j).toAddMonoidHom.comp (reflOp R i).toAddMonoidHom) (by
      intro m c
      simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        reflOp_single]
      congr 1
      simp only [reflWt, pair_sub, R.h_pair_smul, hij, hji]
      funext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring) f
  simpa using this

lemma reflOp_braid_A2 (R : RootPairing) (i j : Fin R.r) (hij : R.pair j (R.α i) = -1)
    (hji : R.pair i (R.α j) = -1) (f : WeightRing R.r) :
    reflOp R i (reflOp R j (reflOp R i f)) = reflOp R j (reflOp R i (reflOp R j f)) := by
  have := eq_of_single ((reflOp R i).toAddMonoidHom.comp
      ((reflOp R j).toAddMonoidHom.comp (reflOp R i).toAddMonoidHom))
    ((reflOp R j).toAddMonoidHom.comp
      ((reflOp R i).toAddMonoidHom.comp (reflOp R j).toAddMonoidHom)) (by
      intro m c
      simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        reflOp_single]
      congr 1
      simp only [reflWt, pair_sub, R.h_pair_smul, hij, hji, R.h_pair_self]
      funext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring) f
  simpa using this

lemma reflOp_expWt_neg_other0 (R : RootPairing) (i j : Fin R.r) (hji : R.pair i (R.α j) = 0) :
    reflOp R i (expWt (-R.α j)) = expWt (-R.α j) := by
  rw [reflOp_expWt]
  congr 1
  simp only [reflWt, pair_neg, hji]
  funext k; simp

lemma reflOp_expWt_neg_other1 (R : RootPairing) (i j : Fin R.r) (hji : R.pair i (R.α j) = -1) :
    reflOp R i (expWt (-R.α j)) = expWt (-R.α i) * expWt (-R.α j) := by
  rw [reflOp_expWt, expWt_mul]
  congr 1
  simp only [reflWt, pair_neg, hji]
  funext k; simp; ring

lemma demazure_comm_refl_A1 (R : RootPairing) (i j : Fin R.r) (hij : R.pair j (R.α i) = 0)
    (hji : R.pair i (R.α j) = 0) (f : WeightRing R.r) :
    reflOp R i (demazureOp R j f) = demazureOp R j (reflOp R i f) := by
  apply mul_left_cancel₀ (alpha_ne R j)
  have h1 := key R j f
  have h2 := congrArg (reflOp R i) h1
  rw [map_mul, map_sub, map_sub, map_one, map_mul, reflOp_expWt_neg_other0 R i j hji] at h2
  rw [h2, key, reflOp_comm_A1 R i j hij hji]

lemma braid_A1 (R : RootPairing) (i j : Fin R.r) (hij : R.pair j (R.α i) = 0)
    (hji : R.pair i (R.α j) = 0) (f : WeightRing R.r) :
    demazureOp R i (demazureOp R j f) = demazureOp R j (demazureOp R i f) := by
  apply mul_left_cancel₀ (mul_ne_zero (alpha_ne R i) (alpha_ne R j))
  have K1 := key R i (demazureOp R j f)
  have C1 := demazure_comm_refl_A1 R i j hij hji f
  have K2 := key R j f
  have K3 := key R j (reflOp R i f)
  have K4 := key R j (demazureOp R i f)
  have C2 := demazure_comm_refl_A1 R j i hji hij f
  have K5 := key R i f
  have K6 := key R i (reflOp R j f)
  have Cm := reflOp_comm_A1 R i j hij hji f
  set a := expWt (-R.α i)
  set b := expWt (-R.α j)
  linear_combination (1 - b) * K1 - a * (1 - b) * C1 + K2 - a * K3 - (1 - a) * K4
    + b * (1 - a) * C2 - K5 + b * K6 - a * b * Cm

lemma weyl_A2 (R : RootPairing) (i j : Fin R.r) (hij : R.pair j (R.α i) = -1)
    (hji : R.pair i (R.α j) = -1) (f : WeightRing R.r) :
    ((1 - expWt (-R.α i)) * (1 - expWt (-R.α j)) * (1 - expWt (-R.α i - R.α j))) *
      demazureOp R i (demazureOp R j (demazureOp R i f)) = weylSumA2 R i j f := by
  have hab : expWt (-R.α i - R.α j) = expWt (-R.α i) * expWt (-R.α j) := by
    rw [expWt_mul, sub_eq_add_neg]
  rw [hab]
  unfold weylSumA2
  simp only []
  have X1 := key R i (demazureOp R j (demazureOp R i f))
  have X2 := key R j (demazureOp R i f)
  have X4 := key R i f
  have hsih := demazure_inv R i f
  have hsia := reflOp_a_mul_a R i
  have hsib := reflOp_expWt_neg_other1 R i j hji
  have hsja := reflOp_expWt_neg_other1 R j i hij
  have X3 := congrArg (reflOp R i) X2
  rw [map_mul, map_sub, map_one, hsib, map_sub, map_mul, hsib, hsih] at X3
  have X5 := congrArg (reflOp R j) X4
  rw [map_mul, map_sub, map_one, hsja, map_sub, map_mul, hsja] at X5
  have X6 := congrArg (reflOp R i) X5
  simp only [map_mul, map_sub, map_one, hsib] at X6
  set a := expWt (-R.α i)
  set b := expWt (-R.α j)
  set sa := reflOp R i a
  have X6' : (1 - b) * reflOp R i (reflOp R j (demazureOp R i f)) =
      reflOp R i (reflOp R j f) - b * reflOp R i (reflOp R j (reflOp R i f)) := by
    linear_combination X6 + (b * reflOp R i (reflOp R j (demazureOp R i f)) -
      b * reflOp R i (reflOp R j (reflOp R i f))) * hsia
  linear_combination (1 - b) * (1 - a * b) * X1 + (1 - a * b) * X2 - a * (1 - b) * X3 + X4
    - b * X5 + a ^ 2 * b * X6'

lemma braid_A2 (R : RootPairing) (i j : Fin R.r) (hij : R.pair j (R.α i) = -1)
    (hji : R.pair i (R.α j) = -1) (f : WeightRing R.r) :
    demazureOp R i (demazureOp R j (demazureOp R i f)) =
      demazureOp R j (demazureOp R i (demazureOp R j f)) := by
  have hne : R.α i + R.α j ≠ 0 := by
    intro h
    have := congrArg (R.pair i) h
    rw [R.h_pair_add, R.h_pair_self, hji, pair_zero] at this
    omega
  have hD : ((1 : WeightRing R.r) - expWt (-R.α i)) * (1 - expWt (-R.α j)) *
      (1 - expWt (-R.α i - R.α j)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (alpha_ne R i) (alpha_ne R j)) ?_
    apply one_sub_expWt_ne_zero
    intro h; apply hne
    have : -R.α i - R.α j = -(R.α i + R.α j) := by abel
    rw [this, neg_eq_zero] at h; exact h
  apply mul_left_cancel₀ hD
  rw [weyl_A2 R i j hij hji]
  have hD' : ((1 : WeightRing R.r) - expWt (-R.α i)) * (1 - expWt (-R.α j)) *
      (1 - expWt (-R.α i - R.α j)) = ((1 : WeightRing R.r) - expWt (-R.α j)) *
      (1 - expWt (-R.α i)) * (1 - expWt (-R.α j - R.α i)) := by
    have : -R.α i - R.α j = -R.α j - R.α i := by abel
    rw [this]; ring
  rw [hD', weyl_A2 R j i hji hij]
  unfold weylSumA2
  simp only []
  rw [reflOp_braid_A2 R i j hij hji f]
  ring

theorem part1' : ∀ (R : RootPairing) (i j : Fin R.r) (f : WeightRing R.r),
      (R.pair j (R.α i) = 0 → R.pair i (R.α j) = 0 →
        demazureOp R i (demazureOp R j f) = demazureOp R j (demazureOp R i f)) ∧
      (R.pair j (R.α i) = -1 → R.pair i (R.α j) = -1 →
        ((1 - expWt (-R.α i)) * (1 - expWt (-R.α j)) * (1 - expWt (-R.α i - R.α j))) *
          demazureOp R i (demazureOp R j (demazureOp R i f)) = weylSumA2 R i j f ∧
        demazureOp R i (demazureOp R j (demazureOp R i f)) =
          demazureOp R j (demazureOp R i (demazureOp R j f))) :=
  fun R i j f => ⟨fun h1 h2 => braid_A1 R i j h1 h2 f,
    fun h1 h2 => ⟨weyl_A2 R i j h1 h2 f, braid_A2 R i j h1 h2 f⟩⟩


-- Part 2: crystals

lemma iterOpt_zero {B : Type} (g : B → Option B) (b : B) : iterOpt g 0 b = some b := rfl

lemma iterOpt_succ {B : Type} (g : B → Option B) (k : ℕ) (b : B) :
    iterOpt g (k + 1) b = (g b).bind (iterOpt g k) := rfl

lemma iterOpt_succ' {B : Type} (g : B → Option B) (k : ℕ) (b : B) :
    iterOpt g (k + 1) b = (iterOpt g k b).bind g := by
  induction k generalizing b with
  | zero =>
    show (g b).bind (iterOpt g 0) = g b
    cases g b <;> rfl
  | succ k ih =>
    show (g b).bind (iterOpt g (k + 1)) = ((g b).bind (iterOpt g k)).bind g
    cases g b with
    | none => rfl
    | some c => exact ih c

section Crystal

variable {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) (i : Fin R.r)

lemma eps_of_e {b b' : B} (h : C.e i b = some b') : C.eps i b = C.eps i b' + 1 :=
  C.h_eps_f i b' b ((C.h_ef i b b').1 h)

lemma exists_e {b : B} (h : 0 < C.eps i b) : ∃ b', C.e i b = some b' := by
  cases he : C.e i b with
  | none => exact absurd ((C.h_eps_zero i b).1 he) (by omega)
  | some b' => exact ⟨b', rfl⟩

lemma exists_f {b : B} (h : 0 < C.phi i b) : ∃ b', C.f i b = some b' := by
  cases he : C.f i b with
  | none => exact absurd ((C.h_phi_zero i b).1 he) (by omega)
  | some b' => exact ⟨b', rfl⟩

lemma iter_f_spec : ∀ (k : ℕ) (x y : B), iterOpt (C.f i) k x = some y →
    C.eps i y = C.eps i x + k ∧ C.phi i x = C.phi i y + k ∧
      C.wt y = C.wt x - (k : ℤ) • R.α i := by
  intro k
  induction k with
  | zero =>
    intro x y h
    have : x = y := Option.some.inj h
    subst this; simp
  | succ k ih =>
    intro x y h
    rw [iterOpt_succ'] at h
    cases hk : iterOpt (C.f i) k x with
    | none => rw [hk] at h; cases h
    | some y' =>
      rw [hk] at h
      have h' : C.f i y' = some y := h
      obtain ⟨h1, h2, h3⟩ := ih x y' hk
      refine ⟨?_, ?_, ?_⟩
      · rw [C.h_eps_f i y' y h', h1]; ring
      · have := C.h_phi_f i y' y h'; omega
      · rw [C.h_wt_f i y' y h', h3]; push_cast; rw [add_smul, one_smul]; abel

lemma head_spec : ∀ (k : ℕ) (b : B), C.eps i b = k →
    ∃ h, iterOpt (C.e i) k b = some h ∧ C.eps i h = 0 ∧ iterOpt (C.f i) k h = some b := by
  intro k
  induction k with
  | zero => intro b hb; exact ⟨b, rfl, hb, rfl⟩
  | succ k ih =>
    intro b hb
    obtain ⟨b', hb'⟩ := exists_e C i (b := b) (by omega)
    have h1 := eps_of_e C i hb'
    obtain ⟨h, hh1, hh2, hh3⟩ := ih b' (by omega)
    refine ⟨h, ?_, hh2, ?_⟩
    · rw [iterOpt_succ, hb']; exact hh1
    · rw [iterOpt_succ', hh3]; exact (C.h_ef i b b').1 hb'

lemma stringHead_spec (b : B) :
    iterOpt (C.e i) (C.eps i b) b = some (stringHead C i b) ∧ C.eps i (stringHead C i b) = 0 ∧
    iterOpt (C.f i) (C.eps i b) (stringHead C i b) = some b := by
  obtain ⟨h, h1, h2, h3⟩ := head_spec C i (C.eps i b) b rfl
  have : stringHead C i b = h := by unfold stringHead; rw [h1]; rfl
  rw [this]; exact ⟨h1, h2, h3⟩

lemma stringHead_of_eps_zero {b : B} (hb : C.eps i b = 0) : stringHead C i b = b := by
  unfold stringHead; rw [hb]; rfl

lemma stringHead_f {x y : B} (h : C.f i x = some y) : stringHead C i y = stringHead C i x := by
  have hey : C.e i y = some x := (C.h_ef i y x).2 h
  have heps : C.eps i y = C.eps i x + 1 := C.h_eps_f i x y h
  obtain ⟨hx1, -, -⟩ := stringHead_spec C i x
  unfold stringHead
  rw [heps, iterOpt_succ, hey]
  show (iterOpt (C.e i) (C.eps i x) x).getD y = _
  rw [hx1]; rfl

lemma stringHead_iter : ∀ (k : ℕ) (x y : B), iterOpt (C.f i) k x = some y →
    stringHead C i y = stringHead C i x := by
  intro k
  induction k with
  | zero => intro x y h; have : x = y := Option.some.inj h; rw [this]
  | succ k ih =>
    intro x y h
    rw [iterOpt_succ'] at h
    cases hk : iterOpt (C.f i) k x with
    | none => rw [hk] at h; cases h
    | some y' =>
      rw [hk] at h
      rw [stringHead_f C i (x := y') h, ih x y' hk]

lemma string_point (h : B) (k : ℕ) (hk : k ≤ C.phi i h) :
    ∃ y, iterOpt (C.f i) k h = some y := by
  induction k with
  | zero => exact ⟨h, rfl⟩
  | succ k ih =>
    obtain ⟨y', hy'⟩ := ih (by omega)
    obtain ⟨-, hphi, -⟩ := iter_f_spec C i k h y' hy'
    obtain ⟨y, hy⟩ := exists_f C i (b := y') (by omega)
    exact ⟨y, by rw [iterOpt_succ', hy']; exact hy⟩

lemma mem_demazureSub [Fintype B] {S : Finset B} {y : B} :
    y ∈ demazureSub C i S ↔ ∃ x ∈ S, ∃ k : ℕ, iterOpt (C.f i) k x = some y := by
  unfold demazureSub; simp

lemma subset_demazureSub [Fintype B] (S : Finset B) : S ⊆ demazureSub C i S := by
  intro x hx; rw [mem_demazureSub]; exact ⟨x, hx, 0, rfl⟩

lemma closed_iter {T : Finset B} (hT : ∀ x ∈ T, ∀ y, C.f i x = some y → y ∈ T) :
    ∀ (k : ℕ) (x y : B), x ∈ T → iterOpt (C.f i) k x = some y → y ∈ T := by
  intro k
  induction k with
  | zero => intro x y hx h; have : x = y := Option.some.inj h; rw [← this]; exact hx
  | succ k ih =>
    intro x y hx h
    rw [iterOpt_succ'] at h
    cases hk : iterOpt (C.f i) k x with
    | none => rw [hk] at h; cases h
    | some y' => rw [hk] at h; exact hT y' (ih x y' hx hk) y h

lemma demazureSub_closed [Fintype B] (S : Finset B) :
    ∀ x ∈ demazureSub C i S, ∀ y, C.f i x = some y → y ∈ demazureSub C i S := by
  intro x hx y hy
  rw [mem_demazureSub] at hx ⊢
  obtain ⟨z, hz, k, hk⟩ := hx
  exact ⟨z, hz, k + 1, by rw [iterOpt_succ', hk]; exact hy⟩

lemma demazureSub_eq [Fintype B] (T U : Finset B) (hTU : T ⊆ U)
    (hclosed : ∀ x ∈ U, ∀ y, C.f i x = some y → y ∈ U)
    (hpred : ∀ y ∈ U, y ∉ T → ∃ y', C.e i y = some y' ∧ y' ∈ U) :
    demazureSub C i T = U := by
  ext y
  rw [mem_demazureSub]
  constructor
  · rintro ⟨x, hx, k, hk⟩; exact closed_iter C i hclosed k x y (hTU hx) hk
  · intro hy
    suffices H : ∀ n, ∀ y, C.eps i y = n → y ∈ U →
        ∃ x ∈ T, ∃ k : ℕ, iterOpt (C.f i) k x = some y from H _ y rfl hy
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hn hy
      by_cases hyT : y ∈ T
      · exact ⟨y, hyT, 0, rfl⟩
      · obtain ⟨y', hy'e, hy'U⟩ := hpred y hy hyT
        have h1 := eps_of_e C i hy'e
        obtain ⟨x, hx, k, hk⟩ := ih (C.eps i y') (by omega) y' rfl hy'U
        exact ⟨x, hx, k + 1, by rw [iterOpt_succ', hk]; exact (C.h_ef i y y').1 hy'e⟩

lemma demazureSub_idem [Fintype B] (S : Finset B) :
    demazureSub C i (demazureSub C i S) = demazureSub C i S :=
  demazureSub_eq C i _ _ (subset_refl _) (demazureSub_closed C i S)
    (fun y hy hyT => absurd hy hyT)

lemma mem_iString [Fintype B] [DecidableEq B] {b x : B} :
    x ∈ iString C i b ↔ stringHead C i x = stringHead C i b := by
  simp [iString]

lemma sum_iString [Fintype B] [DecidableEq B] {M : Type} [AddCommMonoid M] (h : B)
    (hh : C.eps i h = 0) (g : B → M) :
    ∑ y ∈ iString C i h, g y =
      ∑ k ∈ Finset.range (C.phi i h + 1), g ((iterOpt (C.f i) k h).getD h) := by
  have hhead : stringHead C i h = h := stringHead_of_eps_zero C i hh
  apply Finset.sum_nbij' (fun y => C.eps i y) (fun k => (iterOpt (C.f i) k h).getD h)
  · intro y hy
    rw [mem_iString, hhead] at hy
    obtain ⟨-, -, h3⟩ := stringHead_spec C i y
    rw [hy] at h3
    obtain ⟨-, hphi, -⟩ := iter_f_spec C i _ h y h3
    simp only [Finset.mem_range]
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    obtain ⟨y, hy⟩ := string_point C i h k (by omega)
    simp only [hy, Option.getD_some]
    rw [mem_iString, stringHead_iter C i k h y hy]
  · intro y hy
    rw [mem_iString, hhead] at hy
    obtain ⟨-, -, h3⟩ := stringHead_spec C i y
    rw [hy] at h3
    simp only [h3, Option.getD_some]
  · intro k hk
    simp only [Finset.mem_range] at hk
    obtain ⟨y, hy⟩ := string_point C i h k (by omega)
    simp only [hy, Option.getD_some]
    obtain ⟨h1, -, -⟩ := iter_f_spec C i k h y hy
    omega
  · intro y hy
    rw [mem_iString, hhead] at hy
    obtain ⟨-, -, h3⟩ := stringHead_spec C i y
    rw [hy] at h3
    simp only [h3, Option.getD_some]

lemma char_iString_head [Fintype B] [DecidableEq B] (h : B) (hh : C.eps i h = 0) :
    crystalChar C (iString C i h) = demazureOp R i (expWt (C.wt h)) := by
  unfold crystalChar
  rw [sum_iString C i h hh, demazureOp_expWt]
  unfold demazureBasis
  have hpair : R.pair i (C.wt h) = (C.phi i h : ℤ) := by
    have := C.h_pair i h; rw [hh] at this; push_cast at this; omega
  simp only []
  rw [if_pos (by rw [hpair]; positivity)]
  have : (R.pair i (C.wt h)).toNat = C.phi i h := by rw [hpair]; simp
  rw [this]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  obtain ⟨y, hy⟩ := string_point C i h k (by omega)
  rw [hy]
  obtain ⟨-, -, hwt⟩ := iter_f_spec C i k h y hy
  simp only [Option.getD_some, hwt]

lemma mem_D_of_head [Fintype B] [DecidableEq B] {S : Finset B} (hS : HasStringProp C i S)
    {x z : B} (hx : x ∈ S) (hz : stringHead C i z = stringHead C i x) :
    z ∈ demazureSub C i S := by
  have hxx : x ∈ S ∩ iString C i x := Finset.mem_inter.2 ⟨hx, (mem_iString C i).2 rfl⟩
  rcases hS x with h | h | h
  · exfalso
    rw [h] at hxx; simp at hxx
  · rw [h, Finset.mem_singleton] at hxx
    obtain ⟨-, -, h3⟩ := stringHead_spec C i z
    rw [hz, ← hxx] at h3
    rw [mem_demazureSub]; exact ⟨x, hx, _, h3⟩
  · have : z ∈ S ∩ iString C i x := by rw [h]; exact (mem_iString C i).2 hz
    exact subset_demazureSub C i S (Finset.mem_inter.1 this).1

theorem stringProp_D [Fintype B] [DecidableEq B] {S : Finset B} (hS : HasStringProp C i S) :
    ∀ b : B, demazureSub C i S ∩ iString C i b = ∅ ∨
      demazureSub C i S ∩ iString C i b = iString C i b := by
  intro b
  by_cases hex : ∃ y, y ∈ demazureSub C i S ∩ iString C i b
  · right
    obtain ⟨y, hy⟩ := hex
    rw [Finset.mem_inter, mem_demazureSub, mem_iString] at hy
    obtain ⟨⟨x, hx, k, hk⟩, hyb⟩ := hy
    have hyx := stringHead_iter C i k x y hk
    apply Finset.inter_eq_right.2
    intro z hz
    rw [mem_iString] at hz
    exact mem_D_of_head C i hS hx (by rw [hz, ← hyb, hyx])
  · left
    push_neg at hex
    exact Finset.eq_empty_of_forall_notMem hex

theorem char_D [Fintype B] [DecidableEq B] {S : Finset B} (hS : HasStringProp C i S) :
    crystalChar C (demazureSub C i S) = demazureOp R i (crystalChar C S) := by
  have hmaps1 : ∀ y ∈ demazureSub C i S, stringHead C i y ∈ S.image (stringHead C i) := by
    intro y hy
    rw [mem_demazureSub] at hy
    obtain ⟨x, hx, k, hk⟩ := hy
    rw [stringHead_iter C i k x y hk]
    exact Finset.mem_image_of_mem _ hx
  have hmaps2 : ∀ x ∈ S, stringHead C i x ∈ S.image (stringHead C i) :=
    fun x hx => Finset.mem_image_of_mem _ hx
  unfold crystalChar
  rw [map_sum]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps1, ← Finset.sum_fiberwise_of_maps_to hmaps2]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Finset.mem_image] at hh
  obtain ⟨x0, hx0, rfl⟩ := hh
  have hhead : C.eps i (stringHead C i x0) = 0 := (stringHead_spec C i x0).2.1
  have hhh : stringHead C i (stringHead C i x0) = stringHead C i x0 :=
    stringHead_of_eps_zero C i hhead
  have hL : (demazureSub C i S).filter (fun y => stringHead C i y = stringHead C i x0) =
      iString C i (stringHead C i x0) := by
    ext y
    rw [Finset.mem_filter, mem_iString, hhh]
    constructor
    · exact fun h => h.2
    · intro hy; exact ⟨mem_D_of_head C i hS hx0 hy, hy⟩
  have hR : S.filter (fun x => stringHead C i x = stringHead C i x0) =
      S ∩ iString C i (stringHead C i x0) := by
    ext y; rw [Finset.mem_filter, Finset.mem_inter, mem_iString, hhh]
  rw [hL, hR]
  have hchar := char_iString_head C i _ hhead
  unfold crystalChar at hchar
  rw [hchar]
  rcases hS (stringHead C i x0) with h | h | h
  · exfalso
    have : x0 ∈ S ∩ iString C i (stringHead C i x0) :=
      Finset.mem_inter.2 ⟨hx0, (mem_iString C i).2 hhh.symm⟩
    rw [h] at this; simp at this
  · rw [h, hhh, Finset.sum_singleton]
  · rw [h, ← map_sum, hchar, demazure_idem]

theorem stringProp_singleton [Fintype B] [DecidableEq B] (u : B) (hu : ∀ i, C.e i u = none) :
    HasStringProp C i {u} := by
  intro b
  have hu0 : C.eps i u = 0 := (C.h_eps_zero i u).1 (hu i)
  have hhu : stringHead C i u = u := stringHead_of_eps_zero C i hu0
  by_cases hub : u ∈ iString C i b
  · right; left
    rw [Finset.singleton_inter_of_mem hub]
    rw [mem_iString, hhu] at hub
    rw [hub]
  · left
    exact Finset.singleton_inter_of_notMem hub

theorem chain [Fintype B] [DecidableEq B] (w : List (Fin R.r)) : ∀ (S : Finset B),
    StringChain C w S →
    S ⊆ iterDemazureSub C w S ∧
      crystalChar C (iterDemazureSub C w S) = iterDemazureOp R w (crystalChar C S) := by
  induction w with
  | nil => intro S _; exact ⟨subset_refl _, rfl⟩
  | cons j ws ih =>
    intro S hS
    obtain ⟨h1, h2⟩ := hS
    obtain ⟨ih1, ih2⟩ := ih _ h2
    refine ⟨(subset_demazureSub C j S).trans ih1, ?_⟩
    show crystalChar C (iterDemazureSub C ws (demazureSub C j S)) =
      iterDemazureOp R ws (demazureOp R j (crystalChar C S))
    rw [ih2, char_D C j h1]

lemma hasStringProp_of_local [Fintype B] [DecidableEq B] (S : Finset B)
    (hloc : ∀ x ∈ S, 0 < C.eps i x →
      (∀ y, C.e i x = some y → y ∈ S) ∧ (∀ y, C.f i x = some y → y ∈ S)) :
    HasStringProp C i S := by
  intro b
  have hh0eps : C.eps i (stringHead C i b) = 0 := (stringHead_spec C i b).2.1
  by_cases hex : ∃ x ∈ S ∩ iString C i b, 0 < C.eps i x
  · right; right
    apply Finset.inter_eq_right.2
    obtain ⟨x, hx, hxpos⟩ := hex
    rw [Finset.mem_inter, mem_iString] at hx
    obtain ⟨hxS, hxb⟩ := hx
    obtain ⟨-, -, hx3⟩ := stringHead_spec C i x
    rw [hxb] at hx3
    have hA : ∀ j, j ≤ C.eps i x → ∃ y, iterOpt (C.f i) (C.eps i x - j) (stringHead C i b) =
        some y ∧ y ∈ S := by
      intro j
      induction j with
      | zero => intro _; exact ⟨x, by rw [Nat.sub_zero]; exact hx3, hxS⟩
      | succ j ih =>
        intro hj
        obtain ⟨z, hz, hzS⟩ := ih (by omega)
        have hsplit : C.eps i x - j = (C.eps i x - (j + 1)) + 1 := by omega
        rw [hsplit, iterOpt_succ'] at hz
        cases hk : iterOpt (C.f i) (C.eps i x - (j + 1)) (stringHead C i b) with
        | none => rw [hk] at hz; cases hz
        | some y =>
          rw [hk] at hz
          have hfy : C.f i y = some z := hz
          refine ⟨y, rfl, ?_⟩
          have hzeps : 0 < C.eps i z := by rw [C.h_eps_f i y z hfy]; omega
          exact (hloc z hzS hzeps).1 y ((C.h_ef i z y).2 hfy)
    have hB : ∀ j, ∀ y, iterOpt (C.f i) (C.eps i x + j) (stringHead C i b) = some y →
        y ∈ S ∧ 0 < C.eps i y := by
      intro j
      induction j with
      | zero =>
        intro y hy
        rw [Nat.add_zero, hx3] at hy
        cases hy; exact ⟨hxS, hxpos⟩
      | succ j ih =>
        intro y hy
        rw [← Nat.add_assoc, iterOpt_succ'] at hy
        cases hk : iterOpt (C.f i) (C.eps i x + j) (stringHead C i b) with
        | none => rw [hk] at hy; cases hy
        | some z =>
          rw [hk] at hy
          have hfz : C.f i z = some y := hy
          obtain ⟨hzS, hzpos⟩ := ih z hk
          refine ⟨(hloc z hzS hzpos).2 y hfz, ?_⟩
          rw [C.h_eps_f i z y hfz]; omega
    intro z hz
    rw [mem_iString] at hz
    obtain ⟨-, -, hz3⟩ := stringHead_spec C i z
    rw [hz] at hz3
    by_cases hle : C.eps i z ≤ C.eps i x
    · obtain ⟨y, hy, hyS⟩ := hA (C.eps i x - C.eps i z) (by omega)
      have : C.eps i x - (C.eps i x - C.eps i z) = C.eps i z := by omega
      rw [this, hz3] at hy
      cases hy; exact hyS
    · have : C.eps i z = C.eps i x + (C.eps i z - C.eps i x) := by omega
      rw [this] at hz3
      exact (hB _ z hz3).1
  · push_neg at hex
    by_cases hne : (S ∩ iString C i b).Nonempty
    · right; left
      obtain ⟨x0, hx0⟩ := hne
      have hx0' := hex x0 hx0
      rw [Finset.mem_inter, mem_iString] at hx0
      have hx0h : x0 = stringHead C i b := by
        rw [← hx0.2, stringHead_of_eps_zero C i (by omega)]
      ext y
      rw [Finset.mem_singleton]
      constructor
      · intro hy
        have := hex y hy
        rw [Finset.mem_inter, mem_iString] at hy
        rw [← hy.2, stringHead_of_eps_zero C i (by omega)]
      · intro hy
        rw [hy, ← hx0h, Finset.mem_inter, mem_iString]
        exact hx0
    · left; exact Finset.not_nonempty_iff_eq_empty.1 hne

end Crystal

theorem part2 : ∀ (R : RootPairing) (B : Type) [Fintype B] [DecidableEq B]
      (C : KashiwaraCrystal R B),
      (∀ i S, S ⊆ demazureSub C i S ∧
        demazureSub C i (demazureSub C i S) = demazureSub C i S) ∧
      (∀ i S, HasStringProp C i S →
        (∀ b : B,
          demazureSub C i S ∩ iString C i b = ∅ ∨
          demazureSub C i S ∩ iString C i b = iString C i b) ∧
        crystalChar C (demazureSub C i S) = demazureOp R i (crystalChar C S)) ∧
      (∀ u : B, (∀ i, C.e i u = none) → ∀ i, HasStringProp C i {u}) ∧
      (∀ (w : List (Fin R.r)) (S : Finset B),
        StringChain C w S →
        S ⊆ iterDemazureSub C w S ∧
        crystalChar C (iterDemazureSub C w S) = iterDemazureOp R w (crystalChar C S)) := by
  intro R B _ _ C
  exact ⟨fun i S => ⟨subset_demazureSub C i S, demazureSub_idem C i S⟩,
    fun i S hS => ⟨stringProp_D C i hS, char_D C i hS⟩,
    fun u hu i => stringProp_singleton C i u hu,
    fun w S hS => chain C w S hS⟩


-- Part 3: the `sl_2` example

lemma sl2_not_string :
    ¬ HasStringProp sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3)) := by
  unfold HasStringProp
  decide

lemma sl2_D : demazureSub sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3)) =
    {⟨1, by decide⟩, ⟨2, by decide⟩} := by
  apply demazureSub_eq
  · decide
  · decide
  · decide

lemma sl2_char :
    crystalChar sl2Crystal2
        (demazureSub sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3))) ≠
      demazureOp sl2RootPairing ⟨0, by decide⟩
        (crystalChar sl2Crystal2 ({⟨1, by decide⟩} : Finset (Fin 3))) := by
  rw [sl2_D]
  unfold crystalChar
  rw [Finset.sum_pair (by decide), Finset.sum_singleton, demazureOp_expWt]
  have hp : sl2RootPairing.pair ⟨0, by decide⟩ (sl2Crystal2.wt ⟨1, by decide⟩) = 0 := by decide
  have : demazureBasis sl2RootPairing ⟨0, by decide⟩ (sl2Crystal2.wt ⟨1, by decide⟩) =
      expWt (sl2Crystal2.wt ⟨1, by decide⟩) := by
    unfold demazureBasis
    simp only [hp]
    simp
  rw [this]
  intro h
  have h2 : expWt (sl2Crystal2.wt ⟨2, by decide⟩) = 0 := by
    have := h.trans (add_zero _).symm
    exact add_left_cancel this
  exact expWt_ne_zero _ h2

theorem part3 : (¬ HasStringProp sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3)) ∧
      crystalChar sl2Crystal2
        (demazureSub sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3))) ≠
      demazureOp sl2RootPairing ⟨0, by decide⟩
        (crystalChar sl2Crystal2 ({⟨1, by decide⟩} : Finset (Fin 3)))) :=
  ⟨sl2_not_string, sl2_char⟩


-- Part 4: `sl_3`

section SL3

variable {a b : ℕ}

lemma fin2_cases (i : Fin a2RootPairing.r) : i.val = 0 ∨ i.val = 1 := by
  have := i.isLt
  change i.val < 2 at this
  omega

lemma sl3_eps0 {i : Fin a2RootPairing.r} (hi : i.val = 0) (t : SL3Tab a b) :
    (sl3Crystal a b).eps i t = t.1.1 := by
  simp [sl3Crystal, hi]

lemma sl3_eps1 {i : Fin a2RootPairing.r} (hi : i.val = 1) (t : SL3Tab a b) :
    (sl3Crystal a b).eps i t = t.1.2.1 + (t.1.2.2 - t.1.1) := by
  simp [sl3Crystal, hi]

lemma sl3_e0 {i : Fin a2RootPairing.r} (hi : i.val = 0) {t t' : SL3Tab a b}
    (h : (sl3Crystal a b).e i t = some t') :
    0 < t.1.1 ∧ t'.1.1 = t.1.1 - 1 ∧ t'.1.2.1 = t.1.2.1 ∧ t'.1.2.2 = t.1.2.2 := by
  have he : (sl3Crystal a b).e i t = sl3E0 a b t := by simp [sl3Crystal, hi]
  rw [he] at h
  unfold sl3E0 at h
  split_ifs at h with h1
  cases h
  exact ⟨h1, rfl, rfl, rfl⟩

lemma sl3_f0 {i : Fin a2RootPairing.r} (hi : i.val = 0) {t t' : SL3Tab a b}
    (h : (sl3Crystal a b).f i t = some t') :
    t.1.1 + t.1.2.1 < a + t.1.2.2 ∧ t'.1.1 = t.1.1 + 1 ∧ t'.1.2.1 = t.1.2.1 ∧
      t'.1.2.2 = t.1.2.2 := by
  have he : (sl3Crystal a b).f i t = sl3F0 a b t := by simp [sl3Crystal, hi]
  rw [he] at h
  unfold sl3F0 at h
  split_ifs at h with h1
  cases h
  exact ⟨h1, rfl, rfl, rfl⟩

lemma sl3_e1 {i : Fin a2RootPairing.r} (hi : i.val = 1) {t t' : SL3Tab a b}
    (h : (sl3Crystal a b).e i t = some t') :
    (t.1.1 < t.1.2.2 ∧ t'.1.1 = t.1.1 ∧ t'.1.2.1 = t.1.2.1 ∧ t'.1.2.2 = t.1.2.2 - 1) ∨
    (t.1.2.2 ≤ t.1.1 ∧ 0 < t.1.2.1 ∧ t'.1.1 = t.1.1 + 1 ∧ t'.1.2.1 = t.1.2.1 - 1 ∧
      t'.1.2.2 = t.1.2.2) := by
  have he : (sl3Crystal a b).e i t = sl3E1 a b t := by simp [sl3Crystal, hi]
  rw [he] at h
  unfold sl3E1 at h
  split_ifs at h with h1 h2
  · cases h
    exact Or.inl ⟨h1, rfl, rfl, rfl⟩
  · cases h
    exact Or.inr ⟨by omega, h2, rfl, rfl, rfl⟩

lemma sl3_f1 {i : Fin a2RootPairing.r} (hi : i.val = 1) {t t' : SL3Tab a b}
    (h : (sl3Crystal a b).f i t = some t') :
    (t.1.2.2 < t.1.1 ∧ t'.1.1 = t.1.1 - 1 ∧ t'.1.2.1 = t.1.2.1 + 1 ∧ t'.1.2.2 = t.1.2.2) ∨
    (t.1.1 ≤ t.1.2.2 ∧ t.1.2.2 < b ∧ t'.1.1 = t.1.1 ∧ t'.1.2.1 = t.1.2.1 ∧
      t'.1.2.2 = t.1.2.2 + 1) := by
  have he : (sl3Crystal a b).f i t = sl3F1 a b t := by simp [sl3Crystal, hi]
  rw [he] at h
  unfold sl3F1 at h
  split_ifs at h with h1 h2
  · cases h
    exact Or.inl ⟨h1, rfl, rfl, rfl⟩
  · cases h
    exact Or.inr ⟨by omega, h2, rfl, rfl, rfl⟩

def T0 (a b : ℕ) : Finset (SL3Tab a b) :=
  Finset.univ.filter (fun t => t.1.2.1 = 0 ∧ t.1.2.2 = 0)
def T1 (a b : ℕ) : Finset (SL3Tab a b) :=
  Finset.univ.filter (fun t => t.1.1 = 0 ∧ t.1.2.1 = 0)
def T01 (a b : ℕ) : Finset (SL3Tab a b) :=
  Finset.univ.filter (fun t => t.1.2.1 = 0)
def T10 (a b : ℕ) : Finset (SL3Tab a b) :=
  Finset.univ.filter (fun t => t.1.2.2 = 0 ∨ t.1.1 = 0)

lemma mem_Te {t : SL3Tab a b} :
    t ∈ ({sl3High a b} : Finset (SL3Tab a b)) ↔ t.1.1 = 0 ∧ t.1.2.1 = 0 ∧ t.1.2.2 = 0 := by
  rw [Finset.mem_singleton, Subtype.ext_iff]
  show t.1 = (0, 0, 0) ↔ _
  obtain ⟨⟨x, y, z⟩, ht⟩ := t
  simp

lemma mem_T0 {t : SL3Tab a b} : t ∈ T0 a b ↔ t.1.2.1 = 0 ∧ t.1.2.2 = 0 := by simp [T0]
lemma mem_T1 {t : SL3Tab a b} : t ∈ T1 a b ↔ t.1.1 = 0 ∧ t.1.2.1 = 0 := by simp [T1]
lemma mem_T01 {t : SL3Tab a b} : t ∈ T01 a b ↔ t.1.2.1 = 0 := by simp [T01]
lemma mem_T10 {t : SL3Tab a b} : t ∈ T10 a b ↔ t.1.2.2 = 0 ∨ t.1.1 = 0 := by simp [T10]

-- closure under `f_i`

lemma cl0_T0 {i : Fin a2RootPairing.r} (hi : i.val = 0) :
    ∀ x ∈ T0 a b, ∀ y, (sl3Crystal a b).f i x = some y → y ∈ T0 a b := by
  intro x hx y hy
  rw [mem_T0] at hx ⊢
  obtain ⟨h1, h2, h3, h4⟩ := sl3_f0 hi hy
  omega

lemma cl0_T01 {i : Fin a2RootPairing.r} (hi : i.val = 0) :
    ∀ x ∈ T01 a b, ∀ y, (sl3Crystal a b).f i x = some y → y ∈ T01 a b := by
  intro x hx y hy
  rw [mem_T01] at hx ⊢
  obtain ⟨h1, h2, h3, h4⟩ := sl3_f0 hi hy
  omega

lemma cl1_T1 {i : Fin a2RootPairing.r} (hi : i.val = 1) :
    ∀ x ∈ T1 a b, ∀ y, (sl3Crystal a b).f i x = some y → y ∈ T1 a b := by
  intro x hx y hy
  rw [mem_T1] at hx ⊢
  rcases sl3_f1 hi hy with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ <;> omega

lemma cl1_T10 {i : Fin a2RootPairing.r} (hi : i.val = 1) :
    ∀ x ∈ T10 a b, ∀ y, (sl3Crystal a b).f i x = some y → y ∈ T10 a b := by
  intro x hx y hy
  rw [mem_T10] at hx ⊢
  rcases sl3_f1 hi hy with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ <;> omega

lemma cl_univ (i : Fin a2RootPairing.r) :
    ∀ x ∈ (Finset.univ : Finset (SL3Tab a b)), ∀ y, (sl3Crystal a b).f i x = some y →
      y ∈ (Finset.univ : Finset (SL3Tab a b)) :=
  fun _ _ y _ => Finset.mem_univ y

-- the Demazure operators on the six subsets

lemma D_self (i : Fin a2RootPairing.r) (U : Finset (SL3Tab a b))
    (hU : ∀ x ∈ U, ∀ y, (sl3Crystal a b).f i x = some y → y ∈ U) :
    demazureSub (sl3Crystal a b) i U = U :=
  demazureSub_eq _ i U U (subset_refl _) hU (fun y hy hyT => absurd hy hyT)

lemma D0_Te {i : Fin a2RootPairing.r} (hi : i.val = 0) :
    demazureSub (sl3Crystal a b) i {sl3High a b} = T0 a b := by
  apply demazureSub_eq _ i _ _ _ (cl0_T0 hi)
  · intro y hy hyT
    rw [mem_T0] at hy
    rw [mem_Te] at hyT
    obtain ⟨y', hy'⟩ := exists_e (sl3Crystal a b) i (b := y) (by rw [sl3_eps0 hi]; omega)
    refine ⟨y', hy', ?_⟩
    rw [mem_T0]
    obtain ⟨h1, h2, h3, h4⟩ := sl3_e0 hi hy'
    omega
  · intro t ht
    rw [mem_Te] at ht
    rw [mem_T0]; omega

lemma D0_T1 {i : Fin a2RootPairing.r} (hi : i.val = 0) :
    demazureSub (sl3Crystal a b) i (T1 a b) = T01 a b := by
  apply demazureSub_eq _ i _ _ _ (cl0_T01 hi)
  · intro y hy hyT
    rw [mem_T01] at hy
    rw [mem_T1] at hyT
    obtain ⟨y', hy'⟩ := exists_e (sl3Crystal a b) i (b := y) (by rw [sl3_eps0 hi]; omega)
    refine ⟨y', hy', ?_⟩
    rw [mem_T01]
    obtain ⟨h1, h2, h3, h4⟩ := sl3_e0 hi hy'
    omega
  · intro t ht
    rw [mem_T1] at ht
    rw [mem_T01]; omega

lemma D0_T10 {i : Fin a2RootPairing.r} (hi : i.val = 0) :
    demazureSub (sl3Crystal a b) i (T10 a b) = Finset.univ := by
  apply demazureSub_eq _ i _ _ (Finset.subset_univ _) (cl_univ i)
  intro y _ hyT
  rw [mem_T10] at hyT
  obtain ⟨y', hy'⟩ := exists_e (sl3Crystal a b) i (b := y) (by rw [sl3_eps0 hi]; omega)
  exact ⟨y', hy', Finset.mem_univ _⟩

lemma D1_Te {i : Fin a2RootPairing.r} (hi : i.val = 1) :
    demazureSub (sl3Crystal a b) i {sl3High a b} = T1 a b := by
  apply demazureSub_eq _ i _ _ _ (cl1_T1 hi)
  · intro y hy hyT
    rw [mem_T1] at hy
    rw [mem_Te] at hyT
    obtain ⟨y', hy'⟩ := exists_e (sl3Crystal a b) i (b := y) (by rw [sl3_eps1 hi]; omega)
    refine ⟨y', hy', ?_⟩
    rw [mem_T1]
    rcases sl3_e1 hi hy' with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ <;> omega
  · intro t ht
    rw [mem_Te] at ht
    rw [mem_T1]; omega

lemma D1_T0 {i : Fin a2RootPairing.r} (hi : i.val = 1) :
    demazureSub (sl3Crystal a b) i (T0 a b) = T10 a b := by
  apply demazureSub_eq _ i _ _ _ (cl1_T10 hi)
  · intro y hy hyT
    rw [mem_T10] at hy
    rw [mem_T0] at hyT
    obtain ⟨y', hy'⟩ := exists_e (sl3Crystal a b) i (b := y) (by rw [sl3_eps1 hi]; omega)
    refine ⟨y', hy', ?_⟩
    rw [mem_T10]
    rcases sl3_e1 hi hy' with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ <;> omega
  · intro t ht
    rw [mem_T0] at ht
    rw [mem_T10]; omega

lemma D1_T01 {i : Fin a2RootPairing.r} (hi : i.val = 1) :
    demazureSub (sl3Crystal a b) i (T01 a b) = Finset.univ := by
  apply demazureSub_eq _ i _ _ (Finset.subset_univ _) (cl_univ i)
  intro y _ hyT
  rw [mem_T01] at hyT
  obtain ⟨y', hy'⟩ := exists_e (sl3Crystal a b) i (b := y) (by rw [sl3_eps1 hi]; omega)
  exact ⟨y', hy', Finset.mem_univ _⟩

-- the string property on the six subsets

lemma sp_Te (i : Fin a2RootPairing.r) :
    HasStringProp (sl3Crystal a b) i {sl3High a b} := by
  apply hasStringProp_of_local
  intro x hx hpos
  rw [mem_Te] at hx
  exfalso
  rcases fin2_cases i with hi | hi
  · rw [sl3_eps0 hi] at hpos; omega
  · rw [sl3_eps1 hi] at hpos; omega

lemma sp_univ (i : Fin a2RootPairing.r) :
    HasStringProp (sl3Crystal a b) i Finset.univ := by
  apply hasStringProp_of_local
  intro x _ _
  exact ⟨fun y _ => Finset.mem_univ y, fun y _ => Finset.mem_univ y⟩

lemma sp_T0 (i : Fin a2RootPairing.r) : HasStringProp (sl3Crystal a b) i (T0 a b) := by
  apply hasStringProp_of_local
  intro x hx hpos
  rw [mem_T0] at hx
  rcases fin2_cases i with hi | hi
  · refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rw [mem_T0]; obtain ⟨h1, h2, h3, h4⟩ := sl3_e0 hi hy; omega
    · rw [mem_T0]; obtain ⟨h1, h2, h3, h4⟩ := sl3_f0 hi hy; omega
  · rw [sl3_eps1 hi] at hpos; exfalso; omega

lemma sp_T1 (i : Fin a2RootPairing.r) : HasStringProp (sl3Crystal a b) i (T1 a b) := by
  apply hasStringProp_of_local
  intro x hx hpos
  rw [mem_T1] at hx
  rcases fin2_cases i with hi | hi
  · rw [sl3_eps0 hi] at hpos; exfalso; omega
  · refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rw [mem_T1]
      rcases sl3_e1 hi hy with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ <;> omega
    · rw [mem_T1]
      rcases sl3_f1 hi hy with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ <;> omega

lemma sp_T01 (i : Fin a2RootPairing.r) : HasStringProp (sl3Crystal a b) i (T01 a b) := by
  apply hasStringProp_of_local
  intro x hx hpos
  rw [mem_T01] at hx
  rcases fin2_cases i with hi | hi
  · refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rw [mem_T01]; obtain ⟨h1, h2, h3, h4⟩ := sl3_e0 hi hy; omega
    · rw [mem_T01]; obtain ⟨h1, h2, h3, h4⟩ := sl3_f0 hi hy; omega
  · rw [sl3_eps1 hi] at hpos
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rw [mem_T01]
      rcases sl3_e1 hi hy with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ <;> omega
    · rw [mem_T01]
      rcases sl3_f1 hi hy with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ <;> omega

lemma sp_T10 (i : Fin a2RootPairing.r) : HasStringProp (sl3Crystal a b) i (T10 a b) := by
  apply hasStringProp_of_local
  intro x hx hpos
  rw [mem_T10] at hx
  rcases fin2_cases i with hi | hi
  · rw [sl3_eps0 hi] at hpos
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rw [mem_T10]; obtain ⟨h1, h2, h3, h4⟩ := sl3_e0 hi hy; omega
    · rw [mem_T10]; obtain ⟨h1, h2, h3, h4⟩ := sl3_f0 hi hy; omega
  · rw [sl3_eps1 hi] at hpos
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rw [mem_T10]
      rcases sl3_e1 hi hy with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ <;> omega
    · rw [mem_T10]
      rcases sl3_f1 hi hy with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ <;> omega

-- the six Demazure subsets

def IsSix (S : Finset (SL3Tab a b)) : Prop :=
  S = {sl3High a b} ∨ S = T0 a b ∨ S = T1 a b ∨ S = T01 a b ∨ S = T10 a b ∨ S = Finset.univ

lemma six_D (i : Fin a2RootPairing.r) {S : Finset (SL3Tab a b)} (hS : IsSix S) :
    IsSix (demazureSub (sl3Crystal a b) i S) := by
  unfold IsSix
  rcases fin2_cases i with hi | hi
  · rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (D0_Te hi))
    · exact Or.inr (Or.inl (D_self i _ (cl0_T0 hi)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (D0_T1 hi))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (D_self i _ (cl0_T01 hi)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (D0_T10 hi)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (D_self i _ (cl_univ i))))))
  · rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (D1_Te hi)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D1_T0 hi)))))
    · exact Or.inr (Or.inr (Or.inl (D_self i _ (cl1_T1 hi))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (D1_T01 hi)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (D_self i _ (cl1_T10 hi))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (D_self i _ (cl_univ i))))))

lemma six_string (i : Fin a2RootPairing.r) {S : Finset (SL3Tab a b)} (hS : IsSix S) :
    HasStringProp (sl3Crystal a b) i S := by
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
  · exact sp_Te i
  · exact sp_T0 i
  · exact sp_T1 i
  · exact sp_T01 i
  · exact sp_T10 i
  · exact sp_univ i

lemma six_iter (w : List (Fin a2RootPairing.r)) :
    ∀ S : Finset (SL3Tab a b), IsSix S → IsSix (iterDemazureSub (sl3Crystal a b) w S) := by
  induction w with
  | nil => intro S hS; exact hS
  | cons j ws ih => intro S hS; exact ih _ (six_D j hS)

lemma six_chain (w : List (Fin a2RootPairing.r)) :
    ∀ S : Finset (SL3Tab a b), IsSix S → StringChain (sl3Crystal a b) w S := by
  induction w with
  | nil => intro S _; trivial
  | cons j ws ih => intro S hS; exact ⟨six_string j hS, ih _ (six_D j hS)⟩

end SL3

theorem part4 : ∀ a b : ℕ,
      (∀ (w : List (Fin a2RootPairing.r)) (i : Fin a2RootPairing.r),
        HasStringProp (sl3Crystal a b) i
          (iterDemazureSub (sl3Crystal a b) w {sl3High a b})) ∧
      (∀ w : List (Fin a2RootPairing.r),
        StringChain (sl3Crystal a b) w {sl3High a b} ∧
        crystalChar (sl3Crystal a b) (iterDemazureSub (sl3Crystal a b) w {sl3High a b}) =
          iterDemazureOp a2RootPairing w (expWt ![(a : ℤ), (b : ℤ)])) ∧
      iterDemazureSub (sl3Crystal a b) [a2i0, a2i1, a2i0] {sl3High a b} = Finset.univ ∧
      iterDemazureSub (sl3Crystal a b) [a2i1, a2i0, a2i1] {sl3High a b} = Finset.univ ∧
      ((1 - expWt (-a2RootPairing.α a2i0)) * (1 - expWt (-a2RootPairing.α a2i1)) *
          (1 - expWt (-a2RootPairing.α a2i0 - a2RootPairing.α a2i1))) *
          crystalChar (sl3Crystal a b) Finset.univ =
        weylSumA2 a2RootPairing a2i0 a2i1 (expWt ![(a : ℤ), (b : ℤ)]) := by
  intro a b
  have hsix : IsSix ({sl3High a b} : Finset (SL3Tab a b)) := Or.inl rfl
  have hwt : (sl3Crystal a b).wt (sl3High a b) = ![(a : ℤ), (b : ℤ)] := by
    funext k
    fin_cases k <;> simp [sl3Crystal, sl3High]
  have hchar : ∀ w : List (Fin a2RootPairing.r),
      crystalChar (sl3Crystal a b) (iterDemazureSub (sl3Crystal a b) w {sl3High a b}) =
        iterDemazureOp a2RootPairing w (expWt ![(a : ℤ), (b : ℤ)]) := by
    intro w
    rw [(chain (sl3Crystal a b) w _ (six_chain w _ hsix)).2]
    unfold crystalChar
    rw [Finset.sum_singleton, hwt]
  have h010 : iterDemazureSub (sl3Crystal a b) [a2i0, a2i1, a2i0] {sl3High a b} =
      Finset.univ := by
    simp only [iterDemazureSub]
    rw [D0_Te rfl, D1_T0 rfl, D0_T10 rfl]
  have h101 : iterDemazureSub (sl3Crystal a b) [a2i1, a2i0, a2i1] {sl3High a b} =
      Finset.univ := by
    simp only [iterDemazureSub]
    rw [D1_Te rfl, D0_T1 rfl, D1_T01 rfl]
  refine ⟨fun w i => six_string i (six_iter w _ hsix),
    fun w => ⟨six_chain w _ hsix, hchar w⟩, h010, h101, ?_⟩
  rw [← h010, hchar]
  simp only [iterDemazureOp]
  exact weyl_A2 a2RootPairing a2i0 a2i1 rfl rfl _

end OMA.W3050

theorem OMA.solution : type_of% @OMA.S_mo_139346.main :=
  ⟨OMA.W3050.part1, OMA.W3050.part1', OMA.W3050.part2, OMA.W3050.part3, OMA.W3050.part4⟩
