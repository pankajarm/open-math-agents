import OMAStatements.S_mo_485497
import Mathlib

namespace OMA.W3010.mo485497

open Polynomial Matrix

noncomputable section

abbrev PX := Polynomial ℂ

/-- The constant coefficients of a polynomial matrix. -/
def c0 {m n : Type} (M : Matrix m n PX) : Matrix m n ℂ := M.map (fun p => p.coeff 0)

/-- The linear coefficients of a polynomial matrix. -/
def c1 {m n : Type} (M : Matrix m n PX) : Matrix m n ℂ := M.map (fun p => p.coeff 1)

lemma coeff_one_mul (p q : PX) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [add_comm]

lemma c0_mul {l m n : Type} [Fintype m] (M : Matrix l m PX) (N : Matrix m n PX) :
    c0 (M * N) = c0 M * c0 N := by
  ext i k
  simp [c0, Matrix.mul_apply, Polynomial.finsetSum_coeff, Polynomial.mul_coeff_zero]

lemma c1_mul {l m n : Type} [Fintype m] (M : Matrix l m PX) (N : Matrix m n PX) :
    c1 (M * N) = c0 M * c1 N + c1 M * c0 N := by
  ext i k
  simp [c1, c0, Matrix.mul_apply, Polynomial.finsetSum_coeff, coeff_one_mul,
    Finset.sum_add_distrib]

lemma c0_one {n : Type} [DecidableEq n] : c0 (1 : Matrix n n PX) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [c0]
  · simp [c0, Matrix.one_apply_ne h]

lemma c1_one {n : Type} [DecidableEq n] : c1 (1 : Matrix n n PX) = 0 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [c1, Polynomial.coeff_one]
  · simp [c1, Matrix.one_apply_ne h]

lemma c0_mapC {m n : Type} (M : Matrix m n ℂ) : c0 (M.map C) = M := by
  ext i j; simp [c0]

lemma c1_mapC {m n : Type} (M : Matrix m n ℂ) : c1 (M.map C) = 0 := by
  ext i j; simp [c1, Polynomial.coeff_C]

/-- The value of a factorization `P = V W` with `W V = 1`. -/
def fval {n κ : Type} [Fintype n] [Fintype κ] (V : Matrix n κ PX) (W : Matrix κ n PX) : ℂ :=
  - trace (c0 W * c1 V)

lemma det_coeff1 {κ : Type} [Fintype κ] [DecidableEq κ] (N : Matrix κ κ PX) (h : c0 N = 1) :
    (det N).coeff 1 = trace (c1 N) := by
  set M1 : Matrix κ κ PX := 1 + (X : PX) • (c1 N).map C with hM1
  have hentry : ∀ i j, N i j - M1 i j ∈ Ideal.span {(X : PX) ^ 2} := by
    intro i j
    rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro d hd
    have h0 := congrFun (congrFun h i) j
    simp only [c0, Matrix.map_apply] at h0
    interval_cases d
    · rw [Polynomial.coeff_sub, h0]
      by_cases hij : i = j
      · subst hij; simp [hM1]
      · simp [hM1, Matrix.one_apply_ne hij]
    · rw [Polynomial.coeff_sub]
      by_cases hij : i = j
      · subst hij; simp [hM1, c1, Polynomial.coeff_C, Polynomial.coeff_one]
      · simp [hM1, c1, Matrix.one_apply_ne hij, Polynomial.coeff_C]
  have hq : (Ideal.Quotient.mk (Ideal.span {(X : PX) ^ 2})) (det N) =
      (Ideal.Quotient.mk (Ideal.span {(X : PX) ^ 2})) (det M1) := by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    exact Ideal.Quotient.eq.mpr (hentry i j)
  have hd := Ideal.Quotient.eq.mp hq
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hd
  have h1 := hd 1 (by norm_num)
  rw [Polynomial.coeff_sub, sub_eq_zero] at h1
  rw [h1, hM1, coeff_det_one_add_X_smul_one]

lemma jac_square {κ : Type} [Fintype κ] [DecidableEq κ] (G Hm : Matrix κ κ PX)
    (h1 : G * Hm = 1) (h2 : Hm * G = 1) : trace (c0 Hm * c1 G) = 0 := by
  set N : Matrix κ κ PX := (c0 Hm).map C * G with hN
  have hc0 : c0 N = 1 := by
    rw [hN, c0_mul, c0_mapC, ← c0_mul, h2, c0_one]
  have hc1 : c1 N = c0 Hm * c1 G := by
    rw [hN, c1_mul, c0_mapC, c1_mapC, zero_mul, add_zero]
  have hdet : (det N).coeff 1 = 0 := by
    have hu : IsUnit (det G) := by
      have := congrArg det h1
      rw [det_mul, det_one] at this
      exact ⟨⟨det G, det Hm, this, by rw [mul_comm]; exact this⟩, rfl⟩
    obtain ⟨u, -, hu'⟩ := Polynomial.isUnit_iff.mp hu
    have hmap : (c0 Hm).map C = (C : ℂ →+* PX).mapMatrix (c0 Hm) := rfl
    rw [hN, det_mul, hmap, ← RingHom.map_det, ← hu', ← C_mul, Polynomial.coeff_C]
    simp
  rw [← hc1, ← det_coeff1 N hc0, hdet]

lemma card_eq_of_inv {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (G : Matrix κ κ' PX) (Hm : Matrix κ' κ PX) (h1 : G * Hm = 1) (h2 : Hm * G = 1) :
    Fintype.card κ = Fintype.card κ' := by
  let e : (κ' → PX) ≃ₗ[PX] (κ → PX) :=
    { toFun := fun v => G.mulVec v
      invFun := fun v => Hm.mulVec v
      map_add' := fun v w => Matrix.mulVec_add _ _ _
      map_smul' := fun c v => Matrix.mulVec_smul _ _ _
      left_inv := fun v => by
        simp only
        rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
      right_inv := fun v => by
        simp only
        rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] }
  have := e.finrank_eq
  simpa using this.symm

lemma jac {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (G : Matrix κ κ' PX) (Hm : Matrix κ' κ PX) (h1 : G * Hm = 1) (h2 : Hm * G = 1) :
    trace (c0 Hm * c1 G) = 0 := by
  have hc := card_eq_of_inv G Hm h1 h2
  let e : κ' ≃ κ := Fintype.equivOfCardEq hc.symm
  have k1 : G.submatrix id e.symm * Hm.submatrix e.symm id = 1 := by
    rw [Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_id_id]
  have k2 : Hm.submatrix e.symm id * G.submatrix id e.symm = 1 := by
    show Hm.submatrix e.symm (Equiv.refl κ) * G.submatrix (Equiv.refl κ) e.symm = 1
    rw [Matrix.submatrix_mul_equiv, h2, Matrix.submatrix_one_equiv]
  have := jac_square _ _ k1 k2
  have e2 : c0 (Hm.submatrix e.symm id) * c1 (G.submatrix id e.symm) =
      (c0 Hm * c1 G).submatrix e.symm e.symm := by
    show (c0 Hm).submatrix e.symm (Equiv.refl κ) * (c1 G).submatrix (Equiv.refl κ) e.symm = _
    rw [Matrix.submatrix_mul_equiv]
  rw [e2] at this
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply] at this
  rw [Equiv.sum_comp e.symm (fun i => (c0 Hm * c1 G) i i)] at this
  exact this

lemma fval_unique {n κ κ' : Type} [Fintype n] [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [DecidableEq κ'] (P : Matrix n n PX) (V : Matrix n κ PX) (W : Matrix κ n PX)
    (V' : Matrix n κ' PX) (W' : Matrix κ' n PX)
    (h : V * W = P ∧ W * V = 1) (h' : V' * W' = P ∧ W' * V' = 1) :
    fval V W = fval V' W' := by
  set G := W * V' with hG
  set Hm := W' * V with hHm
  have g1 : G * Hm = 1 := by
    calc G * Hm = W * ((V' * W') * V) := by simp only [hG, hHm, Matrix.mul_assoc]
      _ = W * ((V * W) * V) := by rw [h'.1, h.1]
      _ = (W * V) * (W * V) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h.2, Matrix.one_mul]
  have g2 : Hm * G = 1 := by
    calc Hm * G = W' * ((V * W) * V') := by simp only [hG, hHm, Matrix.mul_assoc]
      _ = W' * ((V' * W') * V') := by rw [h.1, h'.1]
      _ = (W' * V') * (W' * V') := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h'.2, Matrix.one_mul]
  have hV' : V' = V * G := by
    calc V' = V' * (W' * V') := by rw [h'.2, Matrix.mul_one]
      _ = (V' * W') * V' := by rw [Matrix.mul_assoc]
      _ = (V * W) * V' := by rw [h'.1, h.1]
      _ = V * G := by rw [hG, Matrix.mul_assoc]
  have hW' : W' = Hm * W := by
    calc W' = (W' * V') * W' := by rw [h'.2, Matrix.one_mul]
      _ = W' * (V' * W') := by rw [Matrix.mul_assoc]
      _ = W' * (V * W) := by rw [h'.1, h.1]
      _ = Hm * W := by rw [hHm, Matrix.mul_assoc]
  have hj := jac G Hm g1 g2
  have hWV : c0 W * c0 V = 1 := by rw [← c0_mul, h.2, c0_one]
  have hGH : c0 G * c0 Hm = 1 := by rw [← c0_mul, g1, c0_one]
  unfold fval
  rw [hV', hW', c0_mul, c1_mul, Matrix.mul_add, trace_add]
  have t1 : trace (c0 Hm * c0 W * (c0 V * c1 G)) = trace (c0 Hm * c1 G) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (c0 W), hWV, Matrix.one_mul]
  have t2 : trace (c0 Hm * c0 W * (c1 V * c0 G)) = trace (c0 W * c1 V) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hGH, Matrix.one_mul]
  rw [t1, t2, hj, zero_add]


lemma sum_cols {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n PX) (v : n → PX) :
    ∑ j, v j • P.mulVec (Pi.single j 1) = P.mulVec v := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, mul_comm]

lemma exists_fact {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n PX) (hP : P * P = P) :
    ∃ (r : ℕ) (V : Matrix n (Fin r) PX) (W : Matrix (Fin r) n PX), V * W = P ∧ W * V = 1 := by
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun PX n) (LinearMap.range P.mulVecLin)
  have hmem : ∀ j, P.mulVec (Pi.single j 1) ∈ LinearMap.range P.mulVecLin := fun j => ⟨_, rfl⟩
  have hfix : ∀ v ∈ LinearMap.range P.mulVecLin, P.mulVec v = v := by
    rintro v ⟨y, rfl⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hP]
  refine ⟨r, Matrix.of fun i k => (b k : n → PX) i,
    Matrix.of fun k j => b.repr ⟨P.mulVec (Pi.single j 1), hmem j⟩ k, ?_, ?_⟩
  · refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have h1 := b.sum_repr ⟨P.mulVec (Pi.single j 1), hmem j⟩
    have h2 := congrArg (fun v : LinearMap.range P.mulVecLin => (v : n → PX) i) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    rw [show P i j = P.mulVec (Pi.single j 1) i by simp [Matrix.mulVec, dotProduct,
      Pi.single_apply], ← h2]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · refine Matrix.ext fun k l => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hsum : ∑ j, (b l : n → PX) j • (⟨P.mulVec (Pi.single j 1), hmem j⟩ :
        LinearMap.range P.mulVecLin) = b l := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      rw [sum_cols, hfix _ (b l).property]
    have h3 := congrArg (fun v => b.repr v k) hsum
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, Module.Basis.repr_self] at h3
    rw [Finsupp.single_apply] at h3
    have h4 : ∑ j, (b.repr ⟨P.mulVec (Pi.single j 1), hmem j⟩) k * (b l : n → PX) j =
        ∑ c, (b l : n → PX) c * (b.repr ⟨P.mulVec (Pi.single c 1), hmem c⟩) k := by
      apply Finset.sum_congr rfl; intro j _; ring
    rw [h4, h3]
    by_cases hkl : l = k
    · subst hkl; simp
    · simp [hkl, show ¬ k = l from fun h => hkl h.symm]

/-- The invariant of an idempotent polynomial matrix. -/
def Ψ {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n PX) : ℂ := by
  classical
  exact if h : ∃ (r : ℕ) (V : Matrix n (Fin r) PX) (W : Matrix (Fin r) n PX),
      V * W = P ∧ W * V = 1 then fval h.choose_spec.choose h.choose_spec.choose_spec.choose
    else 0

lemma Ψ_eq {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (P : Matrix n n PX) (V : Matrix n κ PX) (W : Matrix κ n PX)
    (hf : V * W = P ∧ W * V = 1) : Ψ P = fval V W := by
  have hex : ∃ (r : ℕ) (V : Matrix n (Fin r) PX) (W : Matrix (Fin r) n PX),
      V * W = P ∧ W * V = 1 := by
    let e := Fintype.equivFin κ
    refine ⟨Fintype.card κ, V.submatrix id e.symm, W.submatrix e.symm id, ?_, ?_⟩
    · rw [Matrix.submatrix_mul_equiv, hf.1, Matrix.submatrix_id_id]
    · show W.submatrix e.symm (Equiv.refl n) * V.submatrix (Equiv.refl n) e.symm = 1
      rw [Matrix.submatrix_mul_equiv, hf.2, Matrix.submatrix_one_equiv]
  unfold Ψ
  rw [dif_pos hex]
  exact fval_unique P _ _ V W hex.choose_spec.choose_spec.choose_spec hf

lemma cols_ext {m n R : Type} [Fintype n] [DecidableEq n] [CommRing R] (M N : Matrix m n R)
    (h : ∀ j, M.mulVec (Pi.single j 1) = N.mulVec (Pi.single j 1)) : M = N := by
  refine Matrix.ext fun i j => ?_
  have := congrFun (h j) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this


lemma trace_fromBlocks' {m₁ m₂ : Type} [Fintype m₁] [Fintype m₂] (A1 : Matrix m₁ m₁ ℂ)
    (B1 : Matrix m₁ m₂ ℂ) (C1 : Matrix m₂ m₁ ℂ) (D1 : Matrix m₂ m₂ ℂ) :
    trace (Matrix.fromBlocks A1 B1 C1 D1) = trace A1 + trace D1 := by
  simp [Matrix.trace, Fintype.sum_sum_type]

lemma c0_fromRows {m₁ m₂ n : Type} (A1 : Matrix m₁ n PX) (A2 : Matrix m₂ n PX) :
    c0 (Matrix.fromRows A1 A2) = Matrix.fromRows (c0 A1) (c0 A2) := by
  ext (i | i) j <;> rfl

lemma c1_fromCols {m n₁ n₂ : Type} (A1 : Matrix m n₁ PX) (A2 : Matrix m n₂ PX) :
    c1 (Matrix.fromCols A1 A2) = Matrix.fromCols (c1 A1) (c1 A2) := by
  ext i (j | j) <;> rfl

lemma fval_split {nE nF nG κE κG : Type} [Fintype nE] [Fintype nF] [Fintype nG]
    [DecidableEq nE] [DecidableEq nF] [DecidableEq nG]
    [Fintype κE] [Fintype κG] [DecidableEq κE] [DecidableEq κG]
    (PF : Matrix nF nF PX) (f : Matrix nF nE PX) (g : Matrix nG nF PX)
    (R : Matrix nE nF PX) (S : Matrix nF nG PX)
    (VE : Matrix nE κE PX) (WE : Matrix κE nE PX) (VG : Matrix nG κG PX) (WG : Matrix κG nG PX)
    (hWVE : WE * VE = 1) (hWVG : WG * VG = 1)
    (hfsrc : f * (VE * WE) = f) (hgtgt : (VG * WG) * g = g)
    (hRf : R * f = VE * WE) (hgS : g * S = VG * WG) (hsum : f * R + S * g = PF)
    (hRS : R * S = 0) (hgf : g * f = 0) (hc1f : c1 f = 0) (hc1S : c1 S = 0) :
    Ψ PF = Ψ (VE * WE) + Ψ (VG * WG) := by
  have hWE : WE * (VE * WE) = WE := by rw [← Matrix.mul_assoc, hWVE, Matrix.one_mul]
  have hWG : WG * (VG * WG) = WG := by rw [← Matrix.mul_assoc, hWVG, Matrix.one_mul]
  have hVW : Matrix.fromCols (f * VE) (S * VG) * Matrix.fromRows (WE * R) (WG * g) = PF := by
    rw [Matrix.fromCols_mul_fromRows]
    have h1 : f * VE * (WE * R) = f * R := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc VE, ← Matrix.mul_assoc, hfsrc]
    have h2 : S * VG * (WG * g) = S * g := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc VG, hgtgt]
    rw [h1, h2, hsum]
  have hWV : Matrix.fromRows (WE * R) (WG * g) * Matrix.fromCols (f * VE) (S * VG) = 1 := by
    rw [Matrix.fromRows_mul_fromCols]
    have b11 : WE * R * (f * VE) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, hRf, ← Matrix.mul_assoc, hWE, hWVE]
    have b12 : WE * R * (S * VG) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, hRS, Matrix.zero_mul, Matrix.mul_zero]
    have b21 : WG * g * (f * VE) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc g, hgf, Matrix.zero_mul, Matrix.mul_zero]
    have b22 : WG * g * (S * VG) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc g, hgS, ← Matrix.mul_assoc, hWG, hWVG]
    rw [b11, b12, b21, b22, Matrix.fromBlocks_one]
  rw [Ψ_eq (VE * WE) VE WE ⟨rfl, hWVE⟩, Ψ_eq (VG * WG) VG WG ⟨rfl, hWVG⟩,
    Ψ_eq PF _ _ ⟨hVW, hWV⟩]
  unfold fval
  rw [c0_fromRows, c1_fromCols, Matrix.fromRows_mul_fromCols, trace_fromBlocks']
  have e1 : c0 (WE * R) * c1 (f * VE) = c0 WE * c1 VE := by
    rw [c1_mul, hc1f, Matrix.zero_mul, add_zero, c0_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (c0 R), ← c0_mul, hRf, ← Matrix.mul_assoc, ← c0_mul, hWE]
  have e2 : c0 (WG * g) * c1 (S * VG) = c0 WG * c1 VG := by
    rw [c1_mul, hc1S, Matrix.zero_mul, add_zero, c0_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (c0 g), ← c0_mul, hgS, ← Matrix.mul_assoc, ← c0_mul, hWG]
  rw [e1, e2]
  ring


section split
open OMA.S_mo_485497 AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct CategoryTheory.MonObj

lemma split_ex {A : Test} {H : Grp Base} {a : Action A H} {E F G : Bundle a}
    (f : BundleHom E F) (g : BundleHom F G)
    (hi : Function.Injective f.sections) (he : Function.Exact f.sections g.sections)
    (hs : Function.Surjective g.sections) :
    ∃ (R : Matrix (Fin E.n) (Fin F.n) A) (S : Matrix (Fin F.n) (Fin G.n) A),
      R * f.mat = E.idem ∧ g.mat * S = G.idem ∧ f.mat * R + S * g.mat = F.idem ∧
      R * S = 0 ∧ g.mat * f.mat = 0 := by
  classical
  have hfs : ∀ u : E.sections, ((f.sections u : F.sections) : Fin F.n → A) =
      f.mat *ᵥ (u : Fin E.n → A) := fun u => rfl
  have hgs : ∀ u : F.sections, ((g.sections u : G.sections) : Fin G.n → A) =
      g.mat *ᵥ (u : Fin F.n → A) := fun u => rfl
  have memE : ∀ v, E.idem *ᵥ v ∈ E.sections := fun v => ⟨v, rfl⟩
  have memG : ∀ v, G.idem *ᵥ v ∈ G.sections := fun v => ⟨v, rfl⟩
  have fixE : ∀ v ∈ E.sections, E.idem *ᵥ v = v := by
    rintro v ⟨y, rfl⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, E.idem_sq]
  have fixF : ∀ v ∈ F.sections, F.idem *ᵥ v = v := by
    rintro v ⟨y, rfl⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, F.idem_sq]
  have hgf : g.mat * f.mat = 0 := by
    apply cols_ext; intro j
    have h1 := (he (f.sections ⟨E.idem *ᵥ Pi.single j 1, memE _⟩)).2 ⟨_, rfl⟩
    have h2 := congrArg Subtype.val h1
    rw [hgs, hfs] at h2
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, f.source] at h2
    rw [Matrix.zero_mulVec]
    exact h2
  have hu : ∀ j : Fin G.n, ∃ u : F.sections,
      g.sections u = ⟨G.idem *ᵥ Pi.single j 1, memG _⟩ := fun j => hs _
  choose u hu using hu
  obtain ⟨S0, hS0col⟩ : ∃ S0 : Matrix (Fin F.n) (Fin G.n) A,
      ∀ j, S0 *ᵥ Pi.single j 1 = (u j : Fin F.n → A) :=
    ⟨Matrix.of fun i j => (u j : Fin F.n → A) i, fun j => by
      funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  have hgS0 : g.mat * S0 = G.idem := by
    apply cols_ext; intro j
    rw [← Matrix.mulVec_mulVec, hS0col, ← hgs (u j), hu j]
  have hFS0 : F.idem * S0 = S0 := by
    apply cols_ext; intro j
    rw [← Matrix.mulVec_mulVec, hS0col, fixF _ (u j).2]
  obtain ⟨S, hgS, hFS, hSG⟩ : ∃ S : Matrix (Fin F.n) (Fin G.n) A,
      g.mat * S = G.idem ∧ F.idem * S = S ∧ S * G.idem = S :=
    ⟨S0 * G.idem, by rw [← Matrix.mul_assoc, hgS0, G.idem_sq],
      by rw [← Matrix.mul_assoc, hFS0], by rw [Matrix.mul_assoc, G.idem_sq]⟩
  have hmemv : ∀ j : Fin F.n, (F.idem - S * g.mat) *ᵥ Pi.single j 1 ∈ F.sections := by
    intro j
    refine ⟨(F.idem - S * g.mat) *ᵥ Pi.single j 1, ?_⟩
    show F.idem *ᵥ _ = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, F.idem_sq, ← Matrix.mul_assoc, hFS]
  have hker : ∀ j, g.sections ⟨_, hmemv j⟩ = 0 := by
    intro j
    apply Subtype.ext
    rw [hgs]
    show g.mat *ᵥ ((F.idem - S * g.mat) *ᵥ Pi.single j 1) = 0
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, g.source, ← Matrix.mul_assoc, hgS, g.target,
      sub_self, Matrix.zero_mulVec]
  have ht : ∀ j : Fin F.n, ∃ t : E.sections, f.sections t = ⟨_, hmemv j⟩ :=
    fun j => (he _).1 (hker j)
  choose t ht using ht
  obtain ⟨R, hRcol⟩ : ∃ R : Matrix (Fin E.n) (Fin F.n) A,
      ∀ j, R *ᵥ Pi.single j 1 = (t j : Fin E.n → A) :=
    ⟨Matrix.of fun i j => (t j : Fin E.n → A) i, fun j => by
      funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  have hfR : f.mat * R = F.idem - S * g.mat := by
    apply cols_ext; intro j
    rw [← Matrix.mulVec_mulVec, hRcol, ← hfs (t j), ht j]
  have hER : E.idem * R = R := by
    apply cols_ext; intro j
    rw [← Matrix.mulVec_mulVec, hRcol, fixE _ (t j).2]
  have injv : ∀ v w : Fin E.n → A, v ∈ E.sections → w ∈ E.sections →
      f.mat *ᵥ v = f.mat *ᵥ w → v = w := by
    intro v w hv hw h
    have := hi (a₁ := ⟨v, hv⟩) (a₂ := ⟨w, hw⟩) (Subtype.ext h)
    exact congrArg Subtype.val this
  have memR : ∀ x, R *ᵥ x ∈ E.sections := fun x => ⟨R *ᵥ x, by
    show E.idem *ᵥ (R *ᵥ x) = R *ᵥ x
    rw [Matrix.mulVec_mulVec, hER]⟩
  have hRf : R * f.mat = E.idem := by
    apply cols_ext; intro j
    rw [← Matrix.mulVec_mulVec]
    apply injv _ _ (memR _) (memE _)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, f.source, hfR,
      Matrix.sub_mul, Matrix.mul_assoc S, hgf, Matrix.mul_zero, sub_zero, f.target]
  have hRS : R * S = 0 := by
    apply cols_ext; intro j
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    apply injv _ _ (memR _) (Submodule.zero_mem _)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hfR, Matrix.sub_mul, hFS, Matrix.mul_assoc,
      hgS, hSG, sub_self, Matrix.zero_mulVec, Matrix.mulVec_zero]
  exact ⟨R, S, hRf, hgS, by rw [hfR, sub_add_cancel], hRS, hgf⟩

end split


section cusp
open OMA.S_mo_485497 AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct CategoryTheory.MonObj

/-- The cuspidal cubic: polynomials without linear term. -/
def Acusp : Subalgebra ℂ PX where
  carrier := {p | p.coeff 1 = 0}
  mul_mem' {p q} hp hq := by
    show (p * q).coeff 1 = 0
    rw [coeff_one_mul, show p.coeff 1 = 0 from hp, show q.coeff 1 = 0 from hq]
    simp
  add_mem' {p q} hp hq := by
    show (p + q).coeff 1 = 0
    rw [Polynomial.coeff_add, show p.coeff 1 = 0 from hp, show q.coeff 1 = 0 from hq, add_zero]
  algebraMap_mem' c := by
    show (algebraMap ℂ PX c).coeff 1 = 0
    simp [Polynomial.algebraMap_eq, Polynomial.coeff_C]

lemma mem_cusp (p : PX) : p ∈ Acusp ↔ p.coeff 1 = 0 := Iff.rfl

lemma X_pow_mem_adj : ∀ k, 2 ≤ k →
    (X : PX) ^ k ∈ Algebra.adjoin ℂ ({X ^ 2, X ^ 3} : Set PX) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.lt_or_ge k 4 with h | h
    · interval_cases k
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)
    · have e : (X : PX) ^ k = X ^ 2 * X ^ (k - 2) := by
        rw [← pow_add]; congr 1; omega
      rw [e]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (by simp))
        (ih (k - 2) (by omega) (by omega))

lemma cusp_eq_adjoin : Algebra.adjoin ℂ ({X ^ 2, X ^ 3} : Set PX) = Acusp := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro q hq
    rcases hq with rfl | rfl
    · show (X ^ 2 : PX).coeff 1 = 0
      simp [Polynomial.coeff_X_pow]
    · show (X ^ 3 : PX).coeff 1 = 0
      simp [Polynomial.coeff_X_pow]
  · intro p hp
    rw [p.as_sum_support]
    refine Subalgebra.sum_mem _ fun k _ => ?_
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · rw [Polynomial.monomial_zero_left, ← Polynomial.algebraMap_eq]
        exact Subalgebra.algebraMap_mem _ _
      · rw [show p.coeff 1 = 0 from hp, Polynomial.monomial_zero_right]
        exact Subalgebra.zero_mem _
    · rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.algebraMap_eq]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (X_pow_mem_adj k h)

instance : Algebra.FiniteType ℂ Acusp := by
  classical
  rw [← Subalgebra.fg_iff_finiteType]
  refine ⟨{X ^ 2, X ^ 3}, ?_⟩
  rw [Finset.coe_insert, Finset.coe_singleton]
  exact cusp_eq_adjoin

abbrev Ac : Test := CommAlgCat.of ℂ Acusp

def iota : Acusp →+* PX := Acusp.val.toRingHom

lemma iota_apply (y : Acusp) : iota y = (y : PX) := rfl

/-- The degree `k` part of an element of the cusp. -/
def hpart (k : ℕ) (p : Acusp) : Acusp :=
  ⟨Polynomial.monomial k ((p : PX).coeff k), by
    show (Polynomial.monomial k ((p : PX).coeff k)).coeff 1 = 0
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; exact p.2
    · rfl⟩

lemma hpart_coe (k : ℕ) (p : Acusp) :
    ((hpart k p : Acusp) : PX) = Polynomial.monomial k ((p : PX).coeff k) := rfl

lemma hpart_hpart (j k : ℕ) (p : Acusp) :
    hpart j (hpart k p) = if j = k then hpart k p else 0 := by
  apply Subtype.ext
  split_ifs with h
  · subst h; simp [hpart_coe, Polynomial.coeff_monomial]
  · simp [hpart_coe, Polynomial.coeff_monomial, Ne.symm h]

lemma hpart_eq_zero {k : ℕ} {p : Acusp} (hk : k ∉ (p : PX).support) : hpart k p = 0 := by
  apply Subtype.ext
  rw [Polynomial.notMem_support_iff] at hk
  simp [hpart_coe, hk]

lemma sum_hpart (p : Acusp) : ∑ k ∈ (p : PX).support, hpart k p = p := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  simp only [hpart_coe]
  exact (p : PX).as_sum_support.symm

def ρfun (p : Acusp) : Polynomial Acusp :=
  ∑ k ∈ (p : PX).support, Polynomial.monomial k (hpart k p)

lemma ρ_key (p : Acusp) :
    (ρfun p).map iota = Polynomial.aeval (Polynomial.C X * X : Polynomial PX) (p : PX) := by
  conv_rhs => rw [(p : PX).as_sum_support]
  rw [ρfun, ← Polynomial.coe_mapRingHom, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.coe_mapRingHom, Polynomial.map_monomial, iota_apply, hpart_coe,
    Polynomial.aeval_monomial]
  simp only [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, mul_pow,
    ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
  rw [Polynomial.C_mul_monomial, Polynomial.C_mul_X_pow_eq_monomial]

lemma map_iota_inj : Function.Injective (Polynomial.map iota) :=
  Polynomial.map_injective _ Subtype.val_injective

def ρ : Acusp →ₐ[ℂ] Polynomial Acusp where
  toFun := ρfun
  map_one' := map_iota_inj (by rw [ρ_key, Polynomial.map_one]; simp)
  map_mul' p q := map_iota_inj (by
    rw [Polynomial.map_mul, ρ_key, ρ_key, ρ_key, Subalgebra.coe_mul, map_mul])
  map_zero' := map_iota_inj (by rw [ρ_key, Polynomial.map_zero]; simp)
  map_add' p q := map_iota_inj (by
    rw [Polynomial.map_add, ρ_key, ρ_key, ρ_key, Subalgebra.coe_add, map_add])
  commutes' c := map_iota_inj (by
    rw [ρ_key]
    simp [Polynomial.algebraMap_apply, iota_apply])

lemma ρ_apply (p : Acusp) : ρ p = ρfun p := rfl

def scaleT {B : Test} (s : B) (x : Acusp →ₐ[ℂ] B) : Acusp →ₐ[ℂ] B :=
  (Polynomial.eval₂AlgHom x s (fun _ => Commute.all _ _)).comp ρ

lemma scaleT_apply {B : Test} (s : B) (x : Acusp →ₐ[ℂ] B) (p : Acusp) :
    scaleT s x p = ∑ k ∈ (p : PX).support, x (hpart k p) * s ^ k := by
  simp [scaleT, ρ_apply, ρfun, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]

lemma scaleT_apply' {B : Test} (s : B) (x : Acusp →ₐ[ℂ] B) (p : Acusp) (T : Finset ℕ)
    (hT : (p : PX).support ⊆ T) :
    scaleT s x p = ∑ k ∈ T, x (hpart k p) * s ^ k := by
  rw [scaleT_apply]
  apply Finset.sum_subset hT
  intro k _ hk
  rw [hpart_eq_zero hk, map_zero, zero_mul]

lemma scaleT_hpart {B : Test} (t : B) (x : Acusp →ₐ[ℂ] B) (k : ℕ) (p : Acusp) :
    scaleT t x (hpart k p) = x (hpart k p) * t ^ k := by
  by_cases hc : (p : PX).coeff k = 0
  · have h0 : hpart k p = 0 := Subtype.ext (by simp [hpart_coe, hc])
    rw [h0, map_zero, map_zero, zero_mul]
  · rw [scaleT_apply, hpart_coe, Polynomial.support_monomial k hc, Finset.sum_singleton,
      hpart_hpart, if_pos rfl]

def H0 : Grp Base := Grp.trivial Base

def actT : Action Ac H0 where
  act _ x := x
  one_act _ := rfl
  mul_act _ _ _ := rfl
  natural _ _ _ := rfl

def contr : Contraction actT where
  center := (Polynomial.aeval (0 : ℂ)).comp Acusp.val
  scale s x := scaleT s x
  one_scale x := by
    ext p
    rw [scaleT_apply]
    simp only [one_pow, mul_one]
    rw [← map_sum, sum_hpart]
  mul_scale s t x := by
    ext p
    rw [scaleT_apply, scaleT_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [scaleT_hpart, mul_pow]
    ring
  natural f t x := by
    ext p
    simp [scaleT_apply, map_sum, map_mul, map_pow]
  zero_scale x := by
    ext p
    rw [scaleT_apply' 0 x p (insert 0 (p : PX).support) (Finset.subset_insert _ _),
      Finset.sum_eq_single 0]
    · have h0 : hpart 0 p = algebraMap ℂ Acusp ((p : PX).coeff 0) := by
        apply Subtype.ext
        simp [hpart_coe, Polynomial.algebraMap_eq]
      rw [h0, AlgHom.commutes, pow_zero, mul_one]
      simp [Polynomial.coeff_zero_eq_eval_zero]
    · intro k _ hk
      rw [zero_pow hk, mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self 0 _) h
  commutes _ _ _ := rfl

end cusp


section final
open OMA.S_mo_485497 AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct CategoryTheory.MonObj

def hv : Fin 2 → PX := ![1 - 2 * X + 2 * X ^ 2, 2 - 4 * X]
def gv : Fin 2 → PX := ![1 + 2 * X, X ^ 2]

lemma gh_one : gv 0 * hv 0 + gv 1 * hv 1 = 1 := by
  simp only [gv, hv, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma Lmem (i j : Fin 2) : hv i * gv j ∈ Acusp := by
  rw [mem_cusp, coeff_one_mul]
  fin_cases i <;> fin_cases j <;>
    simp [hv, gv, Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow] <;> norm_num

def Lmat : Matrix (Fin 2) (Fin 2) PX := Matrix.of fun i j => hv i * gv j
def LV : Matrix (Fin 2) (Fin 1) PX := Matrix.of fun i _ => hv i
def LW : Matrix (Fin 1) (Fin 2) PX := Matrix.of fun _ j => gv j

lemma LVW : LV * LW = Lmat := by
  refine Matrix.ext fun i j => ?_
  simp [LV, LW, Lmat, Matrix.mul_apply]

lemma LWV : LW * LV = 1 := by
  refine Matrix.ext fun i j => ?_
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  simp only [LV, LW, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply_eq]
  rw [gh_one]

lemma Lmat_sq : Lmat * Lmat = Lmat := by
  rw [← LVW, Matrix.mul_assoc, ← Matrix.mul_assoc LW, LWV, Matrix.one_mul]

def iotaA : Ac →+* PX := Acusp.val.toRingHom

def Lidem : Matrix (Fin 2) (Fin 2) Ac :=
  Matrix.of fun i j => ((⟨hv i * gv j, Lmem i j⟩ : Acusp) : Ac)

lemma Lidem_map : Lidem.map iotaA = Lmat := Matrix.ext fun _ _ => rfl

lemma Lidem_sq : Lidem * Lidem = Lidem := by
  apply Matrix.map_injective (f := iotaA) Subtype.val_injective
  simp only
  rw [Matrix.map_mul, Lidem_map, Lmat_sq]

lemma map_mul_alg {B : Test} (x : Ac →ₐ[ℂ] B) (M N : Matrix (Fin 2) (Fin 2) Ac) :
    (M * N).map x = M.map x * N.map x := by
  refine Matrix.ext fun i j => ?_
  simp [Matrix.mul_apply, map_sum, map_mul]

def Lb : Bundle actT where
  n := 2
  idem := Lidem
  idem_sq := Lidem_sq
  lin _ x := Lidem.map x
  lin_source _ x := by rw [← map_mul_alg, Lidem_sq]
  lin_target _ x := by
    show Lidem.map x * Lidem.map x = Lidem.map x
    rw [← map_mul_alg, Lidem_sq]
  lin_one _ := rfl
  lin_mul _ _ x := by
    show Lidem.map x = Lidem.map x * Lidem.map x
    rw [← map_mul_alg, Lidem_sq]
  lin_natural _ _ _ := Matrix.ext fun _ _ => rfl

def ψB (E : Bundle actT) : ℂ := Ψ (E.idem.map iotaA)

lemma ψB_fromPoint (E : Bundle actT) (hE : FromPoint E) : ψB E = 0 := by
  unfold ψB
  rw [hE.1, Matrix.map_one iotaA (map_zero _) (map_one _),
    Ψ_eq (κ := Fin E.n) (1 : Matrix (Fin E.n) (Fin E.n) PX) 1 1
      ⟨Matrix.mul_one 1, Matrix.mul_one 1⟩]
  simp [fval, c1_one]

lemma ψB_L : ψB Lb = 2 := by
  have e : ψB Lb = Ψ Lmat := rfl
  rw [e, Ψ_eq Lmat LV LW ⟨LVW, LWV⟩]
  simp [fval, c0, c1, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, LV, LW, hv, gv,
    Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow]

lemma c1_mapA {m n : Type} (M : Matrix m n Ac) : c1 (M.map iotaA) = 0 := by
  refine Matrix.ext fun i j => ?_
  exact (M i j : Acusp).2

lemma mapA_mul {l m n : Type} [Fintype m] (M : Matrix l m Ac) (N : Matrix m n Ac) :
    (M * N).map iotaA = M.map iotaA * N.map iotaA := Matrix.map_mul

lemma mapA_add {m n : Type} (M N : Matrix m n Ac) :
    (M + N).map iotaA = M.map iotaA + N.map iotaA := by
  refine Matrix.ext fun i j => ?_
  simp

lemma mapA_zero {m n : Type} : (0 : Matrix m n Ac).map iotaA = 0 := by
  refine Matrix.ext fun i j => ?_
  simp

lemma ψB_rel (E F G : Bundle actT) (f : BundleHom E F) (g : BundleHom F G)
    (hi : Function.Injective f.sections) (he : Function.Exact f.sections g.sections)
    (hs : Function.Surjective g.sections) : ψB F = ψB E + ψB G := by
  obtain ⟨R, S, hRf, hgS, hsum, hRS, hgf⟩ := split_ex f g hi he hs
  obtain ⟨rE, VE, WE, hVWE, hWVE⟩ :=
    exists_fact (E.idem.map iotaA) (by rw [← mapA_mul, E.idem_sq])
  obtain ⟨rG, VG, WG, hVWG, hWVG⟩ :=
    exists_fact (G.idem.map iotaA) (by rw [← mapA_mul, G.idem_sq])
  unfold ψB
  rw [← hVWE, ← hVWG]
  refine fval_split (F.idem.map iotaA) (f.mat.map iotaA) (g.mat.map iotaA) (R.map iotaA)
    (S.map iotaA) VE WE VG WG hWVE hWVG ?_ ?_ ?_ ?_ ?_ ?_ ?_ (c1_mapA _) (c1_mapA _)
  · rw [hVWE, ← mapA_mul, f.source]
  · rw [hVWG, ← mapA_mul, g.target]
  · rw [hVWE, ← mapA_mul, hRf]
  · rw [hVWG, ← mapA_mul, hgS]
  · rw [← mapA_mul, ← mapA_mul, ← mapA_add, hsum]
  · rw [← mapA_mul, hRS, mapA_zero]
  · rw [← mapA_mul, hgf, mapA_zero]

def ψK : K actT →+ ℂ :=
  QuotientAddGroup.lift (relation actT) (FreeAbelianGroup.lift ψB) (by
    rw [relation, AddSubgroup.closure_le]
    rintro r ⟨E, F, G, f, g, hi, he, hs, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    simp only [map_add, map_sub, FreeAbelianGroup.lift_apply_of]
    rw [ψB_rel E F G f g hi he hs]
    ring)

lemma ψK_cls (E : Bundle actT) : ψK (cls E) = ψB E := by
  simp [ψK, cls, FreeAbelianGroup.lift_apply_of]

def Φ : ℂ ⊗[ℤ] K actT →ₗ[ℂ] ℂ :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℂ (K actT →ₗ[ℤ] ℂ) ψK.toIntLinearMap)

lemma Φ_tmul (c : ℂ) (k : K actT) : Φ (c ⊗ₜ[ℤ] k) = c * ψK k := by
  simp [Φ, TensorProduct.AlgebraTensorModule.lift_tmul]

theorem aux : ¬ (type_of% @OMA.S_mo_485497.main) := by
  intro hmain
  have : Algebra.FiniteType ℂ Ac := inferInstanceAs (Algebra.FiniteType ℂ Acusp)
  have : IsReduced Ac := inferInstanceAs (IsReduced Acusp)
  have : Nontrivial Ac := inferInstanceAs (Nontrivial Acusp)
  have h1 : LocallyOfFiniteType H0.X.hom := by
    show LocallyOfFiniteType (𝟙 _)
    infer_instance
  have h2 : QuasiCompact H0.X.hom := by
    show QuasiCompact (𝟙 _)
    infer_instance
  have h3 : IsSeparated H0.X.hom := by
    show IsSeparated (𝟙 _)
    infer_instance
  have h := hmain Ac H0 h1 h2 h3 actT contr
  have hmem : (1 : ℂ) ⊗ₜ[ℤ] cls Lb ∈ pullbackRange actT := by
    rw [h]
    trivial
  have hle : pullbackRange actT ≤ LinearMap.ker Φ := by
    apply Submodule.span_le.2
    rintro z ⟨E, hE, rfl⟩
    show Φ ((1 : ℂ) ⊗ₜ[ℤ] cls E) = 0
    rw [Φ_tmul, ψK_cls, ψB_fromPoint E hE, mul_zero]
  have h4 := hle hmem
  rw [LinearMap.mem_ker, Φ_tmul, ψK_cls, ψB_L] at h4
  norm_num at h4

end final

end

end OMA.W3010.mo485497

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485497.main) := OMA.W3010.mo485497.aux
