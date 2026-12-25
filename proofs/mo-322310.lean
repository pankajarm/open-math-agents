import OMAStatements.S_mo_322310
import Mathlib

namespace OMA_H_S
open OMA.S_mo_322310 Matrix

theorem cliffid {A : Type*} [Ring A] [Algebra ℝ A] (n : ℕ) (g : Fin n → A)
    (hg : ∀ a b, g a * g b + g b * g a = (if a = b then (-2:ℝ) else 0) • (1:A))
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (hR : IsCurvTensor n R) (i : Fin n) :
    ∑ j, ∑ k, ∑ l, R i j k l • (g j * g k * g l) = (2:ℝ) • ∑ k, ricciOf n R i k • g k := by
  have hs : ∀ a b, g a * g b = (if a = b then (-2:ℝ) else 0) • (1:A) - g b * g a :=
    fun a b => eq_sub_of_add_eq (hg a b)
  have T1 : ∀ j k l, g k * g l * g j = g j * g k * g l + (if j = k then (2:ℝ) else 0) • g l
      - (if j = l then (2:ℝ) else 0) • g k := by
    intro j k l
    rw [mul_assoc, hs l j, mul_sub, ← mul_assoc, hs k j, sub_mul]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, eq_comm (a := l), eq_comm (a := k) (b := j)]
    split_ifs <;> (try subst_vars) <;> (try contradiction) <;> module
  have T2 : ∀ j k l, g l * g j * g k = g j * g k * g l + (if k = l then (2:ℝ) else 0) • g j
      - (if j = l then (2:ℝ) else 0) • g k := by
    intro j k l
    rw [hs l j, sub_mul, mul_assoc (g j), hs l k, mul_sub, ← mul_assoc]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, eq_comm (a := l)]
    split_ifs <;> (try subst_vars) <;> (try contradiction) <;> module
  set S := ∑ j, ∑ k, ∑ l, R i j k l • (g j * g k * g l) with hS
  have rot : ∀ f : Fin n → Fin n → Fin n → A, ∑ j, ∑ k, ∑ l, f j k l = ∑ j, ∑ k, ∑ l, f k l j := by
    intro f
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h1 : S = ∑ j, ∑ k, ∑ l, R i k l j • (g k * g l * g j) :=
    rot (fun j k l => R i j k l • (g j * g k * g l))
  have h2 : S = ∑ j, ∑ k, ∑ l, R i l j k • (g l * g j * g k) :=
    h1.trans (rot (fun j k l => R i k l j • (g k * g l * g j)))
  have hz : ∀ j k, R i j k k = 0 := fun j k => by
    have := hR.1 i j k k; linarith
  have hsw : ∀ j k, R i j j k = - R i j k j := fun j k => hR.1 i j j k
  have key : S + S + S = (6:ℝ) • ∑ k, ricciOf n R i k • g k := by
    conv_lhs =>
      arg 1; arg 2; rw [h1]
    conv_lhs =>
      arg 2; rw [h2]
    rw [hS]
    simp only [← Finset.sum_add_distrib]
    have e : ∀ j k l, R i j k l • (g j * g k * g l) + R i k l j • (g k * g l * g j)
        + R i l j k • (g l * g j * g k) =
        (if j = k then (2 * R i k l j) • g l else 0) - (if j = l then (2 * R i k l j) • g k else 0)
        + (if k = l then (2 * R i l j k) • g j else 0) - (if j = l then (2 * R i l j k) • g k else 0) := by
      intro j k l
      have hb : R i j k l = - R i k l j - R i l j k := by
        have := hR.2 i j k l; linarith
      have this : R i j k l • (g j * g k * g l) = -(R i k l j • (g j * g k * g l)) - R i l j k • (g j * g k * g l) := by
        rw [hb]; module
      rw [this, T1 j k l, T2 j k l]
      split_ifs <;> (try subst_vars) <;> (try contradiction) <;> module
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have a1 : ∑ j, ∑ k, ∑ l, (if j = k then (2 * R i k l j) • g l else 0)
        = (2:ℝ) • ∑ k, ricciOf n R i k • g k := by
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [ricciOf, Finset.smul_sum, Finset.sum_smul, smul_smul]
    have a2 : ∑ j, ∑ k, ∑ l, (if j = l then (2 * R i k l j) • g k else 0) = 0 := by
      simp [hz]
    have a3 : ∑ j, ∑ k, ∑ l, (if k = l then (2 * R i l j k) • g j else 0)
        = (2:ℝ) • ∑ k, ricciOf n R i k • g k := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp only [ricciOf, Finset.smul_sum, Finset.sum_smul, smul_smul]
    have a4 : ∑ j, ∑ k, ∑ l, (if j = l then (2 * R i l j k) • g k else 0)
        = -((2:ℝ) • ∑ k, ricciOf n R i k • g k) := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [ricciOf, Finset.smul_sum, Finset.sum_smul, smul_smul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsw]; module
    rw [a1, a2, a3, a4]; module
  have : (3:ℝ) • S = (3:ℝ) • ((2:ℝ) • ∑ k, ricciOf n R i k • g k) := by
    rw [smul_smul, show (3:ℝ)*2 = 6 by norm_num, ← key]
    module
  exact smul_right_injective A (by norm_num : (3:ℝ) ≠ 0) this

theorem Qval (n : ℕ) (x : Fin n → ℝ) : negQuad n x = -∑ i, x i * x i := by
  simp [negQuad, QuadraticMap.sum_apply]

theorem grel (n : ℕ) (a b : Fin n) :
    CliffordAlgebra.ι (negQuad n) (Pi.single a 1) * CliffordAlgebra.ι (negQuad n) (Pi.single b 1)
    + CliffordAlgebra.ι (negQuad n) (Pi.single b 1) * CliffordAlgebra.ι (negQuad n) (Pi.single a 1)
    = (if a = b then (-2:ℝ) else 0) • (1 : CliffordAlgebra (negQuad n)) := by
  rw [CliffordAlgebra.ι_mul_ι_add_swap, Algebra.algebraMap_eq_smul_one]
  congr 1
  simp only [QuadraticMap.polar, Qval, Pi.add_apply]
  have : ∀ i, ((Pi.single a 1 : Fin n → ℝ) i + (Pi.single b 1 : Fin n → ℝ) i) * ((Pi.single a 1 : Fin n → ℝ) i + (Pi.single b 1 : Fin n → ℝ) i)
      = (Pi.single a 1 : Fin n → ℝ) i * (Pi.single a 1 : Fin n → ℝ) i + (Pi.single b 1 : Fin n → ℝ) i * (Pi.single b 1 : Fin n → ℝ) i
        + 2 * ((Pi.single a 1 : Fin n → ℝ) i * (Pi.single b 1 : Fin n → ℝ) i) := fun i => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h : ∑ i, (Pi.single a 1 : Fin n → ℝ) i * (Pi.single b 1 : Fin n → ℝ) i = if a = b then 1 else 0 := by
    simp [Pi.single_apply, eq_comm]
  rw [h]
  split_ifs <;> ring

theorem part1 (n : ℕ) (R : Fin n → Fin n → Fin n → Fin n → ℝ) (hR : IsCurvTensor n R) (i : Fin n) :
    ∑ j : Fin n, CliffordAlgebra.ι (negQuad n) (Pi.single j 1) * curvCliff n R i j = (2 : ℝ) • ∑ k : Fin n, ricciOf n R i k • CliffordAlgebra.ι (negQuad n) (Pi.single k 1) := by
  rw [← cliffid n (fun a => CliffordAlgebra.ι (negQuad n) (Pi.single a 1)) (grel n) R hR i]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [curvCliff, Finset.mul_sum, mul_smul_comm, mul_assoc]

theorem cardlt (n : ℕ) : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  let e : {p : Fin n × Fin n // p.1 < p.2} ≃ (Σ j : Fin n, Fin j.1) :=
    { toFun := fun p => ⟨p.1.2, ⟨p.1.1.1, p.2⟩⟩
      invFun := fun s => ⟨(⟨s.2.1, lt_trans s.2.2 s.1.2⟩, s.1), s.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun s => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]

theorem soDim (n : ℕ) : Module.finrank ℝ (soR n) = n * (n - 1) / 2 := by
  have h : ∀ A : soR n, ∀ i j, A.1 j i = -A.1 i j := fun A i j => by
    have := congrFun (congrFun A.2 i) j
    simpa using this
  let e : soR n ≃ₗ[ℝ] ({p : Fin n × Fin n // p.1 < p.2} → ℝ) :=
    { toFun := fun A p => A.1 p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨Matrix.of fun i j => if h : i < j then f ⟨(i,j), h⟩ else
          if h' : j < i then -f ⟨(j,i), h'⟩ else 0, by
        change _ = _
        ext i j
        rcases lt_trichotomy i j with h | h | h
        · simp [h, h.not_gt]
        · subst h; simp
        · simp [h, h.not_gt]⟩
      left_inv := fun A => by
        apply Subtype.ext
        ext i j
        rcases lt_trichotomy i j with c | c | c
        · simp [c]
        · subst c
          have := h A i i
          simp; linarith
        · simp [c, c.not_gt, h A i j]
      right_inv := fun f => by
        funext p
        simp [p.2] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, cardlt]

theorem uh (m : ℕ) (A : uLie m) (i j : Fin m) : (A.1 j i).re = -(A.1 i j).re ∧ (A.1 j i).im = (A.1 i j).im := by
  have := congrFun (congrFun A.2 i) j
  simp [Matrix.conjTranspose_apply] at this
  have a := congrArg Complex.re this
  have b := congrArg Complex.im this
  simp at a b
  exact ⟨a, by linarith⟩

noncomputable def uE (m : ℕ) : uLie m ≃ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun A := Matrix.of fun i j => if i < j then (A.1 i j).re else (A.1 j i).im
  map_add' A B := by
    ext i j; simp; split_ifs <;> simp
  map_smul' c A := by
    ext i j; simp
  invFun M := ⟨Matrix.of fun i j => if i < j then ⟨M i j, M j i⟩ else
      if j < i then ⟨-M j i, M i j⟩ else ⟨0, M i i⟩, by
    change _ = _
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · apply Complex.ext <;> simp [h, h.not_gt]
    · subst h; apply Complex.ext <;> simp
    · apply Complex.ext <;> simp [h, h.not_gt]⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    rcases lt_trichotomy i j with c | c | c
    · apply Complex.ext <;> simp [c, c.not_gt, (uh m A i j).2]
    · subst c
      have := (uh m A i i).1
      apply Complex.ext <;> simp; linarith
    · apply Complex.ext <;> simp [c, c.not_gt, (uh m A i j).1]
      exact (uh m A i j).2
  right_inv M := by
    ext i j
    rcases lt_trichotomy i j with c | c | c
    · simp [c]
    · subst c; simp
    · simp [c, c.not_gt]

theorem uDim (m : ℕ) : Module.finrank ℝ (uLie m) = m * m := by
  rw [(uE m).finrank_eq, Module.finrank_matrix]; simp

theorem suDim (m : ℕ) (hm : 1 ≤ m) : Module.finrank ℝ (suLie m) = m * m - 1 := by
  let t : uLie m →ₗ[ℝ] ℝ :=
    { toFun := fun A => A.1.trace.im
      map_add' := fun A B => by simp [Matrix.trace_add]
      map_smul' := fun c A => by simp [Matrix.trace, Finset.mul_sum] }
  have htr : ∀ A : uLie m, A.1.trace.re = 0 := fun A => by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    exact Finset.sum_eq_zero fun i _ => by have := (uh m A i i).1; linarith
  let e : suLie m ≃ₗ[ℝ] LinearMap.ker t :=
    { toFun := fun A => ⟨⟨A.1, A.2.1⟩, by
        change A.1.trace.im = 0
        rw [A.2.2]; rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun B => ⟨B.1.1, B.1.2, Complex.ext (htr B.1) B.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hs : Function.Surjective t := by
    intro r
    have i0 : Fin m := ⟨0, hm⟩
    have hI : (Matrix.single i0 i0 Complex.I) ∈ uLie m := by
      change _ = _
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.single_apply, and_comm]
      split_ifs <;> simp
    refine ⟨r • ⟨_, hI⟩, ?_⟩
    rw [map_smul]
    have : t ⟨_, hI⟩ = 1 := by
      change (Matrix.trace (Matrix.single i0 i0 Complex.I)).im = 1
      rw [Matrix.trace_single_eq_same]; rfl
    rw [this]; simp
  have := LinearMap.finrank_range_add_finrank_ker t
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self, uDim] at this
  rw [e.finrank_eq]; omega

def P : Fin 9 → Fin 16 → Fin 16 := ![![8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7], ![9, 8, 11, 10, 13, 12, 15, 14, 1, 0, 3, 2, 5, 4, 7, 6], ![10, 11, 8, 9, 14, 15, 12, 13, 2, 3, 0, 1, 6, 7, 4, 5], ![11, 10, 9, 8, 15, 14, 13, 12, 3, 2, 1, 0, 7, 6, 5, 4], ![12, 13, 14, 15, 8, 9, 10, 11, 4, 5, 6, 7, 0, 1, 2, 3], ![13, 12, 15, 14, 9, 8, 11, 10, 5, 4, 7, 6, 1, 0, 3, 2], ![14, 15, 12, 13, 10, 11, 8, 9, 6, 7, 4, 5, 2, 3, 0, 1], ![15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]]
def Sg : Fin 9 → Fin 16 → ℤ := ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![-1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1], ![-1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1], ![-1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, -1], ![-1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, 1, 1], ![-1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1], ![-1, -1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1], ![-1, 1, -1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1, 1, -1], ![1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1]]
def T (a : Fin 9) (i j : Fin 16) : ℤ := if j = P a i then Sg a i else 0

def qG {K : Type} [CommRing K] (a b : Fin 4 → K) : Fin 4 → K :=
  ![a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3,
    a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2,
    a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1,
    a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0]
def cG {K : Type} [CommRing K] (a : Fin 4 → K) : Fin 4 → K := ![a 0, -a 1, -a 2, -a 3]
def oG {K : Type} [CommRing K] (x y : Fin 8 → K) : Fin 8 → K :=
  let p : Fin 4 → K := ![x 0, x 1, x 2, x 3]
  let q : Fin 4 → K := ![x 4, x 5, x 6, x 7]
  let r : Fin 4 → K := ![y 0, y 1, y 2, y 3]
  let s : Fin 4 → K := ![y 4, y 5, y 6, y 7]
  let u := fun i => qG p r i - qG (cG s) q i
  let v := fun i => qG s p i + qG q (cG r) i
  ![u 0, u 1, u 2, u 3, v 0, v 1, v 2, v 3]

theorem ocast (x y : Fin 8 → ℤ) (k : Fin 8) :
    octMul (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) k = ((oG x y k : ℤ) : ℝ) := by
  have h : octMul (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) = oG (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) := rfl
  rw [h]
  fin_cases k <;> simp [oG, qG, cG]

theorem olm (a i j : Fin 8) : octLeftMat a i j = ((oG (Pi.single a 1) (Pi.single j 1) i : ℤ) : ℝ) := by
  rw [← ocast]
  have h : ∀ b : Fin 8, (Pi.single b (1:ℝ) : Fin 8 → ℝ) = fun k => (((Pi.single b (1:ℤ) : Fin 8 → ℤ) k : ℤ) : ℝ) := by
    intro b; funext k; simp [Pi.single_apply]
  simp only [octLeftMat, Matrix.of_apply]
  rw [h a, h j]

def gZ (a : Fin 9) : Matrix (Fin 16) (Fin 16) ℤ :=
  if ha : a.1 < 8 then
    Matrix.of fun i j =>
      if hi : i.1 < 8 then
        if hj : j.1 < 8 then 0 else oG (Pi.single ⟨a.1, ha⟩ 1) (Pi.single ⟨j.1 - 8, by omega⟩ 1) ⟨i.1, hi⟩
      else
        if hj : j.1 < 8 then oG (Pi.single ⟨a.1, ha⟩ 1) (Pi.single ⟨i.1 - 8, by omega⟩ 1) ⟨j.1, hj⟩ else 0
  else
    Matrix.of fun i j =>
      if i = j then (if i.1 < 8 then 1 else -1) else 0

theorem gZT (a : Fin 9) (i j : Fin 16) : gZ a i j = T a i j := by
  have h : ∀ (a : Fin 9) (i j : Fin 16), @Decidable.decide _ (Int.decEq (gZ a i j) (T a i j)) = true := by decide +kernel
  exact @of_decide_eq_true _ (Int.decEq _ _) (h a i j)

theorem gam (a : Fin 9) (i j : Fin 16) : cliff9Gen a i j = ((T a i j : ℤ) : ℝ) := by
  rw [← gZT]
  unfold cliff9Gen gZ
  split_ifs with ha
  · simp only [Matrix.of_apply]
    split_ifs <;> simp [olm]
  · simp only [Matrix.of_apply]
    split_ifs <;> simp

theorem mulg (a b : Fin 9) (i j : Fin 16) :
    (cliff9Gen a * cliff9Gen b) i j = if j = P b (P a i) then ((Sg a i : ℝ) * (Sg b (P a i) : ℝ)) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (P a i)]
  · simp only [gam, T, if_true]
    split_ifs <;> simp
  · intro k _ hk
    simp [gam, T, hk]
  · simp

theorem sym (a : Fin 9) : (cliff9Gen a).transpose = cliff9Gen a := by
  have h : ∀ a i j, T a i j = T a j i := by decide +kernel
  ext i j
  rw [Matrix.transpose_apply, gam, gam, h]

theorem sq1 (a : Fin 9) : cliff9Gen a * cliff9Gen a = 1 := by
  have h : ∀ a i, P a (P a i) = i ∧ Sg a i * Sg a (P a i) = 1 := by decide +kernel
  ext i j
  rw [mulg, (h a i).1, Matrix.one_apply]
  have : (Sg a i : ℝ) * (Sg a (P a i) : ℝ) = 1 := by exact_mod_cast (h a i).2
  rw [this]
  simp only [eq_comm]

theorem anti (a b : Fin 9) (hab : a ≠ b) : cliff9Gen a * cliff9Gen b = -(cliff9Gen b * cliff9Gen a) := by
  have h : ∀ a b, a ≠ b → ∀ i, P b (P a i) = P a (P b i) ∧ Sg a i * Sg b (P a i) = -(Sg b i * Sg a (P b i)) := by
    decide +kernel
  ext i j
  rw [Matrix.neg_apply, mulg, mulg, (h a b hab i).1]
  have : (Sg a i : ℝ) * (Sg b (P a i) : ℝ) = -((Sg b i : ℝ) * (Sg a (P b i) : ℝ)) := by
    exact_mod_cast (h a b hab i).2
  rw [this]
  split_ifs <;> simp

theorem tr0 (a b c d : Fin 9) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) :
    Matrix.trace (cliff9Gen a * (cliff9Gen b * cliff9Gen c * cliff9Gen d)) = 0 := by
  have hc : cliff9Gen a * (cliff9Gen b * cliff9Gen c * cliff9Gen d)
      = -((cliff9Gen b * cliff9Gen c * cliff9Gen d) * cliff9Gen a) := by
    simp only [← Matrix.mul_assoc]
    rw [anti a b h1]
    simp only [Matrix.neg_mul]
    rw [Matrix.mul_assoc (cliff9Gen b) (cliff9Gen a), anti a c h2]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (cliff9Gen b * cliff9Gen c) (cliff9Gen a), anti a d h3]
    simp only [Matrix.mul_neg, ← Matrix.mul_assoc]
  have := congrArg Matrix.trace hc
  rw [Matrix.trace_neg, Matrix.trace_mul_comm (cliff9Gen b * cliff9Gen c * cliff9Gen d)] at this
  linarith

theorem li : LinearIndependent ℝ (fun p : {p : Fin 9 × Fin 9 // p.1 < p.2} => cliff9Gen p.1.1 * cliff9Gen p.1.2) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf q
  have horth : ∀ p : {p : Fin 9 × Fin 9 // p.1 < p.2}, p ≠ q →
      Matrix.trace ((cliff9Gen p.1.1 * cliff9Gen p.1.2) * (cliff9Gen q.1.1 * cliff9Gen q.1.2)) = 0 := by
    rintro ⟨⟨a, b⟩, hab⟩ hne
    obtain ⟨⟨c, d⟩, hcd⟩ := q
    simp only at hab hcd ⊢
    have key : (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d) := by
      have : ¬ (a = c ∧ b = d) := fun h => hne (by simp [h.1, h.2])
      omega
    rcases key with ⟨x, y⟩ | ⟨x, y⟩
    · have := tr0 a b c d hab.ne x y
      simpa only [Matrix.mul_assoc] using this
    · have := tr0 b a c d hab.ne' x y
      rw [anti a b hab.ne, Matrix.neg_mul, Matrix.trace_neg, neg_eq_zero]
      simpa only [Matrix.mul_assoc] using this
  have hself : (cliff9Gen q.1.1 * cliff9Gen q.1.2) * (cliff9Gen q.1.1 * cliff9Gen q.1.2) = -1 := by
    refine (congrArg (· * (cliff9Gen q.1.1 * cliff9Gen q.1.2)) (anti q.1.1 q.1.2 q.2.ne)).trans ?_
    rw [Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cliff9Gen q.1.1), sq1, Matrix.one_mul, sq1]
  have := congrArg (fun M => Matrix.trace (M * (cliff9Gen q.1.1 * cliff9Gen q.1.2))) hf
  simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, Matrix.zero_mul, Matrix.trace_zero] at this
  rw [Finset.sum_eq_single q] at this
  · rw [hself, Matrix.trace_neg, Matrix.trace_one] at this
    simpa using this
  · intro p _ hp
    rw [horth p hp, smul_zero]
  · simp

end OMA_H_S

open OMA_H_S OMA.S_mo_322310 in
theorem OMA.solution : type_of% @OMA.S_mo_322310.main := by
  refine ⟨part1, ?_, soDim, uDim, suDim, ?_, ?_⟩
  · intro n S _ _ _ _ R ψ hR hψ h i k
    have h0 : (∑ j : Fin n, CliffordAlgebra.ι (negQuad n) (Pi.single j 1) * curvCliff n R i j) • ψ = 0 := by
      rw [Finset.sum_smul]
      exact Finset.sum_eq_zero fun j _ => by rw [mul_smul, h, smul_zero]
    rw [part1 n R hR i, smul_assoc] at h0
    have h1 := (smul_eq_zero.1 h0).resolve_left (by norm_num : (2:ℝ) ≠ 0)
    have hv : ∑ k : Fin n, ricciOf n R i k • CliffordAlgebra.ι (negQuad n) (Pi.single k 1)
        = CliffordAlgebra.ι (negQuad n) (fun k => ricciOf n R i k) := by
      conv_rhs => rw [pi_eq_sum_univ' (fun k => ricciOf n R i k)]
      simp only [map_sum, map_smul]
    rw [hv] at h1
    have h2 : (negQuad n (fun k => ricciOf n R i k)) • ψ = 0 := by
      rw [← algebraMap_smul (CliffordAlgebra (negQuad n)), ← CliffordAlgebra.ι_sq_scalar, mul_smul, h1, smul_zero]
    have h3 := (smul_eq_zero.1 h2).resolve_right hψ
    rw [Qval, neg_eq_zero] at h3
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg _).1 h3 k (Finset.mem_univ k)
    exact mul_self_eq_zero.1 this
  · intro n m k
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [soDim, soDim, ← cardlt, ← cardlt]
      have : ∀ n : ℕ, (n+1) * n / 2 = n * (n-1) / 2 + n := by
        intro n
        have a := Finset.sum_range_id (n+1)
        have b := Finset.sum_range_id n
        rw [Finset.sum_range_succ, b] at a
        simpa using a.symm
      rw [cardlt, cardlt, Nat.add_sub_cancel, this]; omega
    · rw [suDim _ (by omega), uDim]
      have : (m+1)*(m+1) = m*m + 2*m + 1 := by ring
      omega
    · have : (k+1) * (2*(k+1)+1) = k*(2*k+1) + 3 + 4*k := by ring
      omega
    · rw [soDim]
    · rw [soDim, soDim]; norm_num
  · refine ⟨fun a => ⟨sym a, sq1 a⟩, fun a b hab => ?_, fun a b hab => ?_, li, ?_⟩
    · rw [anti a b hab, neg_add_cancel]
    · change _ = _
      rw [Matrix.transpose_mul, sym, sym, anti a b hab.ne, neg_neg]
    · rw [cardlt, soDim]
