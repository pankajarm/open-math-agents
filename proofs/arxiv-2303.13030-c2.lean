import OMAStatements.S_arxiv_2303_13030_c2
import Mathlib

namespace QGrProof

open OMA.S_arxiv_2303_13030_c2 OMA.S_arxiv_2303_13030_c2.Gen

section
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]

/-- A point of the algebra `QGr q` with values in `A`. -/
structure Sat (q : K) (g : Gen → A) : Prop where
  rel : PluckerRel q g
  inv_right : ∀ r ∈ invs, g r.1 * g r.2 = 1
  inv_left : ∀ r ∈ invs, g r.2 * g r.1 = 1

/-- `x y = qⁿ y x`. -/
def QC (q : K) (n : ℤ) (x y : A) : Prop := x * y = q ^ n • (y * x)

lemma QC.symm {q : K} (hq : q ≠ 0) {n : ℤ} {x y : A} (h : QC q n x y) : QC q (-n) y x := by
  unfold QC at *; rw [h, smul_smul, ← zpow_add₀ hq]; simp

lemma QC.inv {q : K} (hq : q ≠ 0) {n : ℤ} {x y i : A} (h : QC q n x y) (h1 : x * i = 1) (h2 : i * x = 1) :
    QC q (-n) i y := by
  have h3 := h.symm hq
  unfold QC at *
  calc i * y = i * (y * x) * i := by rw [mul_assoc, mul_assoc, h1, mul_one]
    _ = _ := by rw [h3, mul_smul_comm, ← mul_assoc, h2, one_mul, smul_mul_assoc]

/-- Exponents of the quasi-commutations, in the order `12, 13, 14, 23, 24, 34`. -/
def L0 : Fin 6 → Fin 6 → ℤ :=
  ![![0, 1, 1, 1, 1, 2], ![-1, 0, 1, 1, 0, 1], ![-1, -1, 0, 0, 1, 1], ![-1, -1, 0, 0, 1, 1], ![-1, 0, -1, -1, 0, 1],
    ![-2, -1, -1, -1, -1, 0]]

/-- The coordinate belonging to a generator. -/
def idx : Gen → Fin 6
  | p12 => 0 | p13 => 1 | p14 => 2 | p23 => 3 | p24 => 4 | p34 => 5 | i12 => 0 | i14 => 2 | i23 => 3 | i34 => 5

/-- The sign of a generator. -/
def sg : Gen → ℤ
  | i12 => -1 | i14 => -1 | i23 => -1 | i34 => -1 | _ => 1

/-- Exponents for all generators. -/
def L (a b : Gen) : ℤ := sg a * sg b * L0 (idx a) (idx b)

/-- The order used for normal forms. -/
def ord : Gen → ℕ
  | p13 => 0 | p24 => 1 | p12 => 2 | i12 => 3 | p34 => 4 | i34 => 5 | p14 => 6 | i14 => 7 | p23 => 8 | i23 => 9

/-- The crossing pair. -/
def cross (a b : Gen) : Bool := (a == p13 && b == p24) || (a == p24 && b == p13)

lemma tab {q : K} {g : Gen → A} (h : PluckerRel q g) (a b : Gen) (n : ℕ) (hr : (a, b, n) ∈ table) :
    QC q (n : ℤ) (g a) (g b) := by
  have := h.comm _ hr
  unfold QC; rw [this]; simp

lemma qcp {q : K} (hq : q ≠ 0) {g : Gen → A} (h : PluckerRel q g) (a b : Gen) (ha : sg a = 1) (hb : sg b = 1)
    (hc : cross a b = false) : QC q (L a b) (g a) (g b) := by
  have t := tab h
  cases a <;> first
    | exact absurd ha (by decide)
    | (cases b <;> first
        | exact absurd hb (by decide)
        | exact absurd hc (by decide)
        | exact t _ _ 1 (by decide)
        | exact t _ _ 2 (by decide)
        | exact t _ _ 0 (by decide)
        | exact (t _ _ 1 (by decide)).symm hq
        | exact (t _ _ 2 (by decide)).symm hq
        | exact (t _ _ 0 (by decide)).symm hq
        | (show QC q 0 _ _; simp [QC]))

/-- The positive generator belonging to a generator. -/
def pos : Gen → Gen
  | i12 => p12 | i14 => p14 | i23 => p23 | i34 => p34 | a => a

lemma qc {q : K} (hq : q ≠ 0) {g : Gen → A} (h : Sat q g) (a b : Gen) (hc : cross a b = false) :
    QC q (L a b) (g a) (g b) := by
  have inv1 : ∀ a b, sg b = 1 → cross a b = false → QC q (L a b) (g a) (g b) := by
    intro a b hb hc
    have k := fun (u i : Gen) (hi : (u, i) ∈ invs) (hu : sg u = 1) (hub : cross u b = false) =>
      (qcp hq h.rel u b hu hb hub).inv hq (h.inv_right _ hi) (h.inv_left _ hi)
    cases a
    case i12 => have := k p12 i12 (by decide) rfl (by cases b <;> rfl); convert this using 1; simp [L, sg, idx]
    case i14 => have := k p14 i14 (by decide) rfl (by cases b <;> rfl); convert this using 1; simp [L, sg, idx]
    case i23 => have := k p23 i23 (by decide) rfl (by cases b <;> rfl); convert this using 1; simp [L, sg, idx]
    case i34 => have := k p34 i34 (by decide) rfl (by cases b <;> rfl); convert this using 1; simp [L, sg, idx]
    all_goals exact qcp hq h.rel _ b rfl hb hc
  have k := fun (u i : Gen) (hi : (u, i) ∈ invs) (hu : sg u = 1) (hua : cross a u = false) =>
      (((inv1 a u hu hua).symm hq).inv hq (h.inv_right _ hi) (h.inv_left _ hi)).symm hq
  cases b
  case i12 => have := k p12 i12 (by decide) rfl (by cases a <;> rfl); convert this using 1; simp [L, sg, idx]
  case i14 => have := k p14 i14 (by decide) rfl (by cases a <;> rfl); convert this using 1; simp [L, sg, idx]
  case i23 => have := k p23 i23 (by decide) rfl (by cases a <;> rfl); convert this using 1; simp [L, sg, idx]
  case i34 => have := k p34 i34 (by decide) rfl (by cases a <;> rfl); convert this using 1; simp [L, sg, idx]
  all_goals exact inv1 a _ rfl hc

lemma sw {q : K} (hq : q ≠ 0) {g : Gen → A} (h : Sat q g) (a b : Gen) (_ : ord b < ord a)
    (hc : cross a b = false) : g a * g b = q ^ (L a b) • (g b * g a) := qc hq h a b hc

lemma swa {q : K} (hq : q ≠ 0) {g : Gen → A} (h : Sat q g) (a b : Gen) (t : A) (_ : ord b < ord a)
    (hc : cross a b = false) : g a * (g b * t) = q ^ (L a b) • (g b * (g a * t)) := by
  rw [← mul_assoc, qc hq h a b hc, smul_mul_assoc, mul_assoc]

lemma cr {q : K} {g : Gen → A} (h : Sat q g) (a b : Gen) (hi : (a, b) ∈ invs) : g a * g b = 1 := h.inv_right _ hi
lemma cl {q : K} {g : Gen → A} (h : Sat q g) (a b : Gen) (hi : (b, a) ∈ invs) : g a * g b = 1 := h.inv_left _ hi
lemma cra {q : K} {g : Gen → A} (h : Sat q g) (a b : Gen) (t : A) (hi : (a, b) ∈ invs) : g a * (g b * t) = t := by
  rw [← mul_assoc, cr h a b hi, one_mul]
lemma cla {q : K} {g : Gen → A} (h : Sat q g) (a b : Gen) (t : A) (hi : (b, a) ∈ invs) : g a * (g b * t) = t := by
  rw [← mul_assoc, cl h a b hi, one_mul]
lemma pla {q : K} {g : Gen → A} (h : Sat q g) (t : A) :
    g p13 * (g p24 * t) = q⁻¹ • (g p12 * (g p34 * t)) + q • (g p14 * (g p23 * t)) := by
  rw [← mul_assoc, h.rel.plucker, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc]
lemma pla' {q : K} {g : Gen → A} (h : Sat q g) (t : A) :
    g p24 * (g p13 * t) = q • (g p34 * (g p12 * t)) + q⁻¹ • (g p23 * (g p14 * t)) := by
  rw [← mul_assoc, h.rel.plucker', add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc]

/-- The images under `σ₁`. -/
def sig (g : Gen → A) : Gen → A
  | p12 => g p12 | p34 => g p34 | i12 => g i12 | i34 => g i34 | p13 => g p24
  | p14 => g p12 * g i14 * g p34 | p23 => g p12 * g i23 * g p34
  | p24 => g p13 * g p12 * g p34 * g i14 * g i23
  | i14 => g i34 * g p14 * g i12 | i23 => g i34 * g p23 * g i12

/-- The images under the inverse of `σ₁`. -/
def sig' (q : K) (g : Gen → A) : Gen → A
  | p12 => g p12 | p34 => g p34 | i12 => g i12 | i34 => g i34 | p24 => g p13
  | p14 => g p12 * g i14 * g p34 | p23 => g p12 * g i23 * g p34
  | p13 => q⁻¹ ^ 2 • (g p24 * g p12 * g p34 * g i14 * g i23)
  | i14 => g i34 * g p14 * g i12 | i23 => g i34 * g p23 * g i12

lemma sig_sat {q : K} (hq : q ≠ 0) {g : Gen → A} (h : Sat q g) : Sat q (sig g) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro r hr
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [sig] <;> (simp +decide only [mul_assoc, sw hq h, swa hq h, cr h, cl h, cra h, cla h, pla h, pla' h,
      h.rel.plucker, h.rel.plucker', smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_add, add_mul, smul_add, mul_one, one_mul]) <;> (try (match_scalars <;> simp [L, sg, idx, L0, hq] <;> (try field_simp)))
  · simp only [sig]
    (simp +decide only [mul_assoc, sw hq h, swa hq h, cr h, cl h, cra h, cla h, pla h, pla' h,
      h.rel.plucker, h.rel.plucker', smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_add, add_mul, smul_add, mul_one, one_mul])
    (try (match_scalars <;> simp [L, sg, idx, L0, hq] <;> (try field_simp)))
  · simp only [sig]
    (simp +decide only [mul_assoc, sw hq h, swa hq h, cr h, cl h, cra h, cla h, pla h, pla' h,
      h.rel.plucker, h.rel.plucker', smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_add, add_mul, smul_add, mul_one, one_mul])
    (try (match_scalars <;> simp [L, sg, idx, L0, hq] <;> (try field_simp)))
  · intro r hr
    simp only [invs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> simp only [sig] <;> (simp +decide only [mul_assoc, sw hq h, swa hq h, cr h, cl h, cra h, cla h, pla h, pla' h,
      h.rel.plucker, h.rel.plucker', smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_add, add_mul, smul_add, mul_one, one_mul]) <;> (try (match_scalars <;> simp [L, sg, idx, L0, hq] <;> (try field_simp)))
  · intro r hr
    simp only [invs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> simp only [sig] <;> (simp +decide only [mul_assoc, sw hq h, swa hq h, cr h, cl h, cra h, cla h, pla h, pla' h,
      h.rel.plucker, h.rel.plucker', smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_add, add_mul, smul_add, mul_one, one_mul]) <;> (try (match_scalars <;> simp [L, sg, idx, L0, hq] <;> (try field_simp)))

lemma sig'_sat {q : K} (hq : q ≠ 0) {g : Gen → A} (h : Sat q g) : Sat q (sig' q g) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro r hr
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [sig'] <;> (simp +decide only [mul_assoc, sw hq h, swa hq h, cr h, cl h, cra h, cla h, pla h, pla' h,
      h.rel.plucker, h.rel.plucker', smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_add, add_mul, smul_add, mul_one, one_mul]) <;> (try (match_scalars <;> simp [L, sg, idx, L0, hq] <;> (try field_simp)))
  · simp only [sig']
    (simp +decide only [mul_assoc, sw hq h, swa hq h, cr h, cl h, cra h, cla h, pla h, pla' h,
      h.rel.plucker, h.rel.plucker', smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_add, add_mul, smul_add, mul_one, one_mul])
    (try (match_scalars <;> simp [L, sg, idx, L0, hq] <;> (try field_simp)))
  · simp only [sig']
    (simp +decide only [mul_assoc, sw hq h, swa hq h, cr h, cl h, cra h, cla h, pla h, pla' h,
      h.rel.plucker, h.rel.plucker', smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_add, add_mul, smul_add, mul_one, one_mul])
    (try (match_scalars <;> simp [L, sg, idx, L0, hq] <;> (try field_simp)))
  · intro r hr
    simp only [invs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> simp only [sig'] <;> (simp +decide only [mul_assoc, sw hq h, swa hq h, cr h, cl h, cra h, cla h, pla h, pla' h,
      h.rel.plucker, h.rel.plucker', smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_add, add_mul, smul_add, mul_one, one_mul]) <;> (try (match_scalars <;> simp [L, sg, idx, L0, hq] <;> (try field_simp)))
  · intro r hr
    simp only [invs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> simp only [sig'] <;> (simp +decide only [mul_assoc, sw hq h, swa hq h, cr h, cl h, cra h, cla h, pla h, pla' h,
      h.rel.plucker, h.rel.plucker', smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_add, add_mul, smul_add, mul_one, one_mul]) <;> (try (match_scalars <;> simp [L, sg, idx, L0, hq] <;> (try field_simp)))

lemma sig_sig' {q : K} (hq : q ≠ 0) {g : Gen → A} (h : Sat q g) (a : Gen) : sig (sig' q g) a = g a := by
  cases a <;> simp only [sig, sig'] <;> (simp +decide only [mul_assoc, sw hq h, swa hq h, cr h, cl h, cra h, cla h, pla h, pla' h,
      h.rel.plucker, h.rel.plucker', smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_add, add_mul, smul_add, mul_one, one_mul]) <;> (try (match_scalars <;> simp [L, sg, idx, L0, hq] <;> (try field_simp)))

lemma sig'_sig {q : K} (hq : q ≠ 0) {g : Gen → A} (h : Sat q g) (a : Gen) : sig' q (sig g) a = g a := by
  cases a <;> simp only [sig, sig'] <;> (simp +decide only [mul_assoc, sw hq h, swa hq h, cr h, cl h, cra h, cla h, pla h, pla' h,
      h.rel.plucker, h.rel.plucker', smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_add, add_mul, smul_add, mul_one, one_mul]) <;> (try (match_scalars <;> simp [L, sg, idx, L0, hq] <;> (try field_simp)))

/-! The quantum minors. -/

lemma x_row {q : K} (hq : q ≠ 0) {x : Fin 2 → Fin 4 → A} (h : QMatrix q x) (i : Fin 2) (j l : Fin 4) (hj : j < l) :
    x i l * x i j = q⁻¹ • (x i j * x i l) := by rw [h.row i j l hj, smul_smul, inv_mul_cancel₀ hq, one_smul]
lemma x_rowa {q : K} (hq : q ≠ 0) {x : Fin 2 → Fin 4 → A} (h : QMatrix q x) (i : Fin 2) (j l : Fin 4) (t : A)
    (hj : j < l) : x i l * (x i j * t) = q⁻¹ • (x i j * (x i l * t)) := by
  rw [← mul_assoc, x_row hq h i j l hj, smul_mul_assoc, mul_assoc]
lemma x_col {q : K} (hq : q ≠ 0) {x : Fin 2 → Fin 4 → A} (h : QMatrix q x) (j : Fin 4) :
    x 1 j * x 0 j = q⁻¹ • (x 0 j * x 1 j) := by rw [h.col j, smul_smul, inv_mul_cancel₀ hq, one_smul]
lemma x_cola {q : K} (hq : q ≠ 0) {x : Fin 2 → Fin 4 → A} (h : QMatrix q x) (j : Fin 4) (t : A) :
    x 1 j * (x 0 j * t) = q⁻¹ • (x 0 j * (x 1 j * t)) := by
  rw [← mul_assoc, x_col hq h j, smul_mul_assoc, mul_assoc]
lemma x_anti {q : K} {x : Fin 2 → Fin 4 → A} (h : QMatrix q x) (j l : Fin 4) (hl : l < j) :
    x 1 l * x 0 j = x 0 j * x 1 l := (h.anti j l hl).symm
lemma x_antia {q : K} {x : Fin 2 → Fin 4 → A} (h : QMatrix q x) (j l : Fin 4) (t : A) (hl : l < j) :
    x 1 l * (x 0 j * t) = x 0 j * (x 1 l * t) := by rw [← mul_assoc, x_anti h j l hl, mul_assoc]
lemma x_diag {q : K} {x : Fin 2 → Fin 4 → A} (h : QMatrix q x) (j l : Fin 4) (hj : j < l) :
    x 1 l * x 0 j = x 0 j * x 1 l + (q⁻¹ - q) • (x 0 l * x 1 j) := by rw [h.diag j l hj]; module
lemma x_diaga {q : K} {x : Fin 2 → Fin 4 → A} (h : QMatrix q x) (j l : Fin 4) (t : A) (hj : j < l) :
    x 1 l * (x 0 j * t) = x 0 j * (x 1 l * t) + (q⁻¹ - q) • (x 0 l * (x 1 j * t)) := by
  rw [← mul_assoc, x_diag h j l hj, add_mul, smul_mul_assoc, mul_assoc, mul_assoc]

lemma minors_rel {q : K} (hq : q ≠ 0) {x : Fin 2 → Fin 4 → A} (h : QMatrix q x) : PluckerRel q (minors q x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      simp +decide only [minors, minor, mul_assoc, x_row hq h, x_rowa hq h, x_col hq h, x_cola hq h,
      x_anti h, x_antia h, x_diag h, x_diaga h, smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, add_mul, mul_sub,
      sub_mul, smul_add, smul_sub]
      match_scalars <;> field_simp <;> ring
  all_goals
    simp +decide only [minors, minor, mul_assoc, x_row hq h, x_rowa hq h, x_col hq h, x_cola hq h,
      x_anti h, x_antia h, x_diag h, x_diaga h, smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, add_mul, mul_sub,
      sub_mul, smul_add, smul_sub]
    match_scalars <;> field_simp <;> ring

end

section
variable {K : Type} [Field K]

/-- The operator `f ↦ ((m, n) ↦ q^(a m + c n) f (m + b, n + d))`. -/
def M (q : K) (a b c d : ℤ) : Module.End K (ℤ → ℤ → K) where
  toFun f := fun m n => q ^ (a * m + c * n) * f (m + b) (n + d)
  map_add' f g := by funext m n; simp [mul_add]
  map_smul' r f := by funext m n; simp; ring

lemma M_mul {q : K} (hq : q ≠ 0) (a b c d a' b' c' d' : ℤ) :
    M q a b c d * M q a' b' c' d' = q ^ (a' * b + c' * d) • M q (a + a') (b + b') (c + c') (d + d') := by
  refine LinearMap.ext fun f => ?_
  funext m n
  simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, M, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ hq, ← zpow_add₀ hq, add_assoc m, add_assoc n]
  congr 2; ring

lemma M_zero (q : K) : M q 0 0 0 0 = 1 := by
  refine LinearMap.ext fun f => ?_
  funext m n; simp [M]

/-- A non-zero point of `QGr q`. -/
def pt (q : K) : Gen → Module.End K (ℤ → ℤ → K)
  | p12 => M q 0 1 0 0 | i12 => M q 0 (-1) 0 0
  | p14 => M q 1 0 0 0 | i14 => M q (-1) 0 0 0
  | p23 => M q 1 0 0 0 | i23 => M q (-1) 0 0 0
  | p34 => M q 2 (-1) (-2) 0 | i34 => q ^ (-2 : ℤ) • M q (-2) 1 2 0
  | p13 => M q 1 1 0 1
  | p24 => (q • M q (-1) (-1) 0 (-1)) * (q⁻¹ • (M q 0 1 0 0 * M q 2 (-1) (-2) 0) + q • (M q 1 0 0 0 * M q 1 0 0 0))

lemma pt_sat {q : K} (hq : q ≠ 0) : Sat q (pt q) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro r hr
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [pt, M_mul hq, smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, add_mul, smul_add] <;>
      norm_num [M_zero] <;> try (match_scalars <;> simp [hq] <;> (try field_simp))
  · simp only [pt, M_mul hq, smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, add_mul, smul_add]
    norm_num [M_zero]; try (match_scalars <;> simp [hq] <;> (try field_simp))
  · simp only [pt, M_mul hq, smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, add_mul, smul_add]
    norm_num [M_zero]; try (match_scalars <;> simp [hq] <;> (try field_simp))
  · intro r hr
    simp only [invs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;>
      simp only [pt, M_mul hq, smul_mul_assoc, mul_smul_comm, smul_smul] <;> norm_num [M_zero, hq]
  · intro r hr
    simp only [invs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;>
      simp only [pt, M_mul hq, smul_mul_assoc, mul_smul_comm, smul_smul] <;> norm_num [M_zero, hq]

/-! The universal property of `QGr q`. -/

lemma gen_sat (q : K) : Sat q (Δ q) := by
  have e : ∀ {x y}, Rel q x y → RingQuot.mkAlgHom K (Rel q) x = RingQuot.mkAlgHom K (Rel q) y :=
    fun h => RingQuot.mkAlgHom_rel K h
  refine ⟨⟨fun r hr => ?_, ?_, ?_⟩, fun r hr => ?_, fun r hr => ?_⟩
  · simpa [Δ] using e (Rel.comm r hr)
  · simpa [Δ] using e Rel.plucker
  · simpa [Δ] using e Rel.plucker'
  · simpa [Δ] using e (Rel.inv_right r hr)
  · simpa [Δ] using e (Rel.inv_left r hr)

/-- The homomorphism given by a point. -/
noncomputable def hom {A : Type} [Ring A] [Algebra K A] {q : K} {g : Gen → A} (h : Sat q g) : QGr q →ₐ[K] A :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K g, by
    intro x y r
    induction r with
    | comm r hr => simpa using h.rel.comm r hr
    | plucker => simpa using h.rel.plucker
    | plucker' => simpa using h.rel.plucker'
    | inv_right r hr => simpa using h.inv_right r hr
    | inv_left r hr => simpa using h.inv_left r hr⟩

lemma hom_gen {A : Type} [Ring A] [Algebra K A] {q : K} {g : Gen → A} (h : Sat q g) (a : Gen) :
    hom h (Δ q a) = g a := by simp [hom, Δ]

lemma hom_ext {A : Type} [Ring A] [Algebra K A] {q : K} {φ ψ : QGr q →ₐ[K] A} (h : ∀ a, φ (Δ q a) = ψ (Δ q a)) :
    φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext a; exact h a

lemma map_sig {A B : Type} [Ring A] [Algebra K A] [Ring B] [Algebra K B] (φ : A →ₐ[K] B) (g : Gen → A) (a : Gen) :
    φ (sig g a) = sig (fun b => φ (g b)) a := by cases a <;> simp [sig]

lemma map_sig' {A B : Type} [Ring A] [Algebra K A] [Ring B] [Algebra K B] (q : K) (φ : A →ₐ[K] B) (g : Gen → A)
    (a : Gen) : φ (sig' q g a) = sig' q (fun b => φ (g b)) a := by cases a <;> simp [sig']

/-- The automorphism `σ₁`. -/
noncomputable def sigma {q : K} (hq : q ≠ 0) : QGr q ≃ₐ[K] QGr q :=
  AlgEquiv.ofAlgHom (hom (sig_sat hq (gen_sat q))) (hom (sig'_sat hq (gen_sat q)))
    (hom_ext fun a => by
      rw [AlgHom.comp_apply, hom_gen, map_sig']
      simp only [hom_gen]
      exact sig'_sig hq (gen_sat q) a)
    (hom_ext fun a => by
      rw [AlgHom.comp_apply, hom_gen, map_sig]
      simp only [hom_gen]
      exact sig_sig' hq (gen_sat q) a)

end

end QGrProof

open OMA.S_arxiv_2303_13030_c2 QGrProof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13030_c2.main := by
  intro K _ q hq
  refine ⟨fun A _ _ x h => minors_rel hq h, (hom (pt_sat hq)).toRingHom.domain_nontrivial, sigma hq, ?_, ?_⟩
  · have h := hom_gen (sig_sat hq (gen_sat q))
    exact ⟨h _, h _, h _, h _, h _, h _⟩
  · have h := hom_gen (sig'_sat hq (gen_sat q))
    exact ⟨h _, h _, h _, h _⟩
