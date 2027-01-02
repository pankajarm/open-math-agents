import OMAStatements.S_mo_262824_c2
import Mathlib

namespace CasimirP
open OMA.S_mo_262824_c2 UniversalEnvelopingAlgebra

lemma central_of {K L : Type} [Field K] [LieRing L] [LieAlgebra K L] (z : UniversalEnvelopingAlgebra K L)
    (h : ∀ x : L, ι K x * z = z * ι K x) : z ∈ Subring.center (UniversalEnvelopingAlgebra K L) := by
  rw [Subring.mem_center_iff]
  intro y
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom K L t = y := RingCon.mkₐ_surjective _ y
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r z
  | ι x => exact h x
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]

lemma hbr {K L : Type} [Field K] [LieRing L] [LieAlgebra K L] (u v : L) :
    ι K ⁅u, v⁆ = ι K u * ι K v - ι K v * ι K u := by
  letI : LieRing (UniversalEnvelopingAlgebra K L) := LieRing.ofAssociativeRing
  exact (ι K).map_lie u v

lemma cas {K L I : Type} [Field K] [LieRing L] [LieAlgebra K L] [Fintype I] [DecidableEq I]
    (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (b : Module.Basis I K L)
    (hs : B.IsSymm) (hi : ∀ x y z : L, B ⁅x, y⁆ z = - B y ⁅x, z⁆) :
    casimir B hB b ∈ Subring.center (UniversalEnvelopingAlgebra K L) := by
  apply central_of
  intro x
  set b' := B.dualBasis hB b with hb'
  have e2 : ∀ y, y = ∑ j, B (b j) y • b' j := by
    intro y
    conv_lhs => rw [← b'.sum_repr y]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb', LinearMap.BilinForm.dualBasis_repr_apply, hs.eq]
  have e1 : ∀ y, y = ∑ j, B y (b' j) • b j := by
    intro y
    apply b.ext_elem
    intro k
    rw [map_sum, Finsupp.finsetSum_apply]
    have : B y (b' k) = b.repr y k := by
      conv_lhs => rw [← b.sum_repr y]
      rw [map_sum, LinearMap.sum_apply]
      simp [hb', LinearMap.BilinForm.apply_dualBasis_right hB hs, Finset.sum_ite_eq']
    simp [this, Finsupp.single_apply]
  rw [← sub_eq_zero]
  unfold casimir
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have step : ∀ i, ι K x * (ι K (b i) * ι K (b' i)) - ι K (b i) * ι K (b' i) * ι K x =
      ι K ⁅x, b i⁆ * ι K (b' i) + ι K (b i) * ι K ⁅x, b' i⁆ := by
    intro i; rw [hbr, hbr]; noncomm_ring
  have s1 : ∑ i, ι K ⁅x, b i⁆ * ι K (b' i) = ∑ i, ∑ j, B ⁅x, b i⁆ (b' j) • (ι K (b j) * ι K (b' i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [e1 ⁅x, b i⁆]
    rw [map_sum, Finset.sum_mul]
    simp
  have s2 : ∑ i, ι K (b i) * ι K ⁅x, b' i⁆ = ∑ i, ∑ j, B (b i) ⁅x, b' j⁆ • (ι K (b j) * ι K (b' i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [e2 ⁅x, b' i⁆]
    rw [map_sum, Finset.mul_sum]
    simp
  rw [Finset.sum_congr rfl fun i _ => step i, Finset.sum_add_distrib, s1, s2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hi, neg_smul, neg_add_cancel]

lemma su2 {K L : Type} [Field K] [LieRing L] [LieAlgebra K L] (e : Module.Basis (Fin 3) K L)
    (h1 : ⁅e 0, e 1⁆ = e 2) (h2 : ⁅e 1, e 2⁆ = e 0) (h3 : ⁅e 2, e 0⁆ = e 1) :
    (∀ i j, killingForm K L (e i) (e j) = if i = j then -2 else 0) ∧
      ι K (e 0) ^ 2 + ι K (e 1) ^ 2 + ι K (e 2) ^ 2 ∈ Subring.center (UniversalEnvelopingAlgebra K L) := by
  have h1' : ⁅e 1, e 0⁆ = - e 2 := by rw [← lie_skew, h1]
  have h2' : ⁅e 2, e 1⁆ = - e 0 := by rw [← lie_skew, h2]
  have h3' : ⁅e 0, e 2⁆ = - e 1 := by rw [← lie_skew, h3]
  constructor
  · intro i j
    rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace K e, Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [h1, h2, h3, h1', h2', h3', Finsupp.single_apply] <;> norm_num
  · apply central_of
    have hbr' : ∀ u v : L, ι K u * ι K v = ι K v * ι K u + ι K ⁅u, v⁆ := by
      intro u v; rw [hbr]; abel
    have a1 := hbr' (e 1) (e 0)
    have a2 := hbr' (e 2) (e 1)
    have a3 := hbr' (e 2) (e 0)
    rw [h1'] at a1; rw [h2'] at a2; rw [h3] at a3
    rw [map_neg] at a1 a2
    set X := ι K (e 0)
    set Y := ι K (e 1)
    set Z := ι K (e 2)
    have gen : ∀ i, ι K (e i) * (X ^ 2 + Y ^ 2 + Z ^ 2) = (X ^ 2 + Y ^ 2 + Z ^ 2) * ι K (e i) := by
      intro i
      have b1 : Z = X * Y - Y * X := by rw [a1]; abel
      have b2 : X = Y * Z - Z * Y := by rw [a2]; abel
      have b3 : Y = Z * X - X * Z := by rw [a3]; abel
      have c1 : X * Y ^ 2 - Y ^ 2 * X = Z * Y + Y * Z := by
        conv_rhs => rw [b1]
        noncomm_ring
      have c2 : X * Z ^ 2 - Z ^ 2 * X = - (Z * Y + Y * Z) := by
        conv_rhs => rw [b3]
        noncomm_ring
      have c3 : Y * X ^ 2 - X ^ 2 * Y = - (Z * X + X * Z) := by
        conv_rhs => rw [b1]
        noncomm_ring
      have c4 : Y * Z ^ 2 - Z ^ 2 * Y = X * Z + Z * X := by
        conv_rhs => rw [b2]
        noncomm_ring
      have c5 : Z * X ^ 2 - X ^ 2 * Z = X * Y + Y * X := by
        conv_rhs => rw [b3]
        noncomm_ring
      have c6 : Z * Y ^ 2 - Y ^ 2 * Z = - (X * Y + Y * X) := by
        conv_rhs => rw [b2]
        noncomm_ring
      rw [← sub_eq_zero]
      fin_cases i
      · change X * (X ^ 2 + Y ^ 2 + Z ^ 2) - (X ^ 2 + Y ^ 2 + Z ^ 2) * X = 0
        have : X * (X ^ 2 + Y ^ 2 + Z ^ 2) - (X ^ 2 + Y ^ 2 + Z ^ 2) * X =
          (X * Y ^ 2 - Y ^ 2 * X) + (X * Z ^ 2 - Z ^ 2 * X) := by noncomm_ring
        rw [this, c1, c2]; abel
      · change Y * (X ^ 2 + Y ^ 2 + Z ^ 2) - (X ^ 2 + Y ^ 2 + Z ^ 2) * Y = 0
        have : Y * (X ^ 2 + Y ^ 2 + Z ^ 2) - (X ^ 2 + Y ^ 2 + Z ^ 2) * Y =
          (Y * X ^ 2 - X ^ 2 * Y) + (Y * Z ^ 2 - Z ^ 2 * Y) := by noncomm_ring
        rw [this, c3, c4]; abel
      · change Z * (X ^ 2 + Y ^ 2 + Z ^ 2) - (X ^ 2 + Y ^ 2 + Z ^ 2) * Z = 0
        have : Z * (X ^ 2 + Y ^ 2 + Z ^ 2) - (X ^ 2 + Y ^ 2 + Z ^ 2) * Z =
          (Z * X ^ 2 - X ^ 2 * Z) + (Z * Y ^ 2 - Y ^ 2 * Z) := by noncomm_ring
        rw [this, c5, c6]; abel
    intro x
    rw [← e.sum_repr x, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_mul_assoc, mul_smul_comm, gen]

lemma so {n : ℕ} {A : Type} [Ring A] (g : Fin n → ℤ) (M : Fin n → Fin n → A)
    (hg : ∀ a, g a = 1 ∨ g a = -1) (ha : ∀ a b, M a b = - M b a)
    (h : ∀ a b c d, M a b * M c d - M c d * M a b =
        (if b = c then g b else 0) • M a d - (if a = c then g a else 0) • M b d
          - (if b = d then g b else 0) • M a c + (if a = d then g a else 0) • M b c) (c d) :
    Commute (∑ a, ∑ b, (g a * g b) • M a b ^ 2) (M c d) := by
  have hg2 : ∀ a, g a * g a = 1 := by intro a; rcases hg a with h | h <;> rw [h] <;> norm_num
  rw [commute_iff_eq, ← sub_eq_zero, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have step : ∀ a b, (g a * g b) • M a b ^ 2 * M c d - M c d * (g a * g b) • M a b ^ 2 =
      (if b = c then (g a * g b * g b) • (M a b * M a d + M a d * M a b) else 0)
      - (if a = c then (g a * g b * g a) • (M a b * M b d + M b d * M a b) else 0)
      - (if b = d then (g a * g b * g b) • (M a b * M a c + M a c * M a b) else 0)
      + (if a = d then (g a * g b * g a) • (M a b * M b c + M b c * M a b) else 0) := by
    intro a b
    have e : (g a * g b) • M a b ^ 2 * M c d - M c d * (g a * g b) • M a b ^ 2 =
      (g a * g b) • (M a b * (M a b * M c d - M c d * M a b) + (M a b * M c d - M c d * M a b) * M a b) := by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; congr 1; noncomm_ring
    rw [e, h]
    split_ifs <;> simp only [zero_smul, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub,
      mul_smul_comm, smul_mul_assoc, smul_smul, mul_zero, zero_mul, smul_zero] <;> abel
  have hsum : ∀ a, (∑ b, (g a * g b) • M a b ^ 2) * M c d - M c d * (∑ b, (g a * g b) • M a b ^ 2) =
      ∑ b, ((g a * g b) • M a b ^ 2 * M c d - M c d * (g a * g b) • M a b ^ 2) := by
    intro a; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have c1 : ∀ a b, g a * g b * g b = g a := fun a b => by rw [mul_assoc, hg2, mul_one]
  have c2 : ∀ a b, g a * g b * g a = g b := fun a b => by rw [mul_right_comm, hg2, one_mul]
  simp only [hsum, step, c1, c2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have swap : ∀ f : Fin n → Fin n → A, ∑ a, ∑ b, (if a = c then f a b else 0) = ∑ b, f c b := by
    intro f; rw [Finset.sum_comm]; simp
  have swap' : ∀ f : Fin n → Fin n → A, ∑ a, ∑ b, (if a = d then f a b else 0) = ∑ b, f d b := by
    intro f; rw [Finset.sum_comm]; simp
  rw [swap, swap']
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [ha c a, ha d a, ← smul_sub, ← smul_sub, ← smul_add]
  convert smul_zero (g a)
  noncomm_ring

end CasimirP

open CasimirP in
theorem OMA.solution : type_of% @OMA.S_mo_262824_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K L I _ _ _ _ _ B hB b hs hi
    exact cas B hB b hs hi
  · intro K L I _ _ _ _ _ _ _ b
    refine ⟨LieAlgebra.IsKilling.killingForm_nondegenerate K L, cas _ _ b 
      (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K L L)) ?_⟩
    intro x y z
    exact LieModule.traceForm_lieInvariant K L L x y z
  · intro K L _ _ _ e h1 h2 h3
    exact su2 e h1 h2 h3
  · intro n A _ g M hg ha h c d
    exact so g M hg ha h c d
