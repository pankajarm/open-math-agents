import OMAStatements.S_mo_216368
import Mathlib

open Matrix

def W26GPD {R : Type*} [Ring R] [StarRing R] {n : ℕ} (re : R → ℝ)
    (X : Matrix (Fin n) (Fin n) R) : Prop :=
  X.IsHermitian ∧ ∀ v : Fin n → R, v ≠ 0 → 0 < re (star v ⬝ᵥ X *ᵥ v)

lemma W26_congr {R : Type*} [Ring R] [StarRing R] {n : ℕ} (re : R → ℝ)
    (g : (Matrix (Fin n) (Fin n) R)ˣ) (X : Matrix (Fin n) (Fin n) R) (h : W26GPD re X) :
    W26GPD re (g.1 * X * g.1ᴴ) := by
  refine ⟨isHermitian_mul_mul_conjTranspose _ h.1, fun v hv => ?_⟩
  have hne : g.1ᴴ *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    have : v = (g⁻¹).1ᴴ *ᵥ (g.1ᴴ *ᵥ v) := by
      rw [mulVec_mulVec, ← conjTranspose_mul, Units.mul_inv, conjTranspose_one, one_mulVec]
    rw [this, h0, mulVec_zero]
  have key := h.2 _ hne
  convert key using 2
  simp only [star_mulVec, conjTranspose_conjTranspose, mulVec_mulVec, dotProduct_mulVec,
    vecMul_vecMul, Matrix.mul_assoc]

lemma W26_congr_iff {R : Type*} [Ring R] [StarRing R] {n : ℕ} (re : R → ℝ)
    (g : (Matrix (Fin n) (Fin n) R)ˣ) (X : Matrix (Fin n) (Fin n) R) :
    W26GPD re X ↔ W26GPD re (g.1 * X * g.1ᴴ) := by
  refine ⟨W26_congr re g X, fun h => ?_⟩
  have := W26_congr re g⁻¹ _ h
  have e : (g⁻¹).1 * (g.1 * X * g.1ᴴ) * (g⁻¹).1ᴴ = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
      ← conjTranspose_mul, Units.inv_mul, conjTranspose_one, Matrix.mul_one]
  rwa [e] at this

lemma W26_pd {R : Type*} [Ring R] [StarRing R] (re : R →+ ℝ)
    (h1 : ∀ a : R, 0 ≤ re (star a * a)) (h2 : ∀ a : R, re (star a * a) = 0 → a = 0)
    {n : ℕ} (w : Fin n → R) : W26GPD re (1 + vecMulVec w (star w)) := by
  refine ⟨?_, fun v hv => ?_⟩
  · simp [IsHermitian, conjTranspose_add]
  · rw [add_mulVec, one_mulVec, dotProduct_add, vecMulVec_mulVec, map_add]
    have e1 : star v ⬝ᵥ (MulOpposite.op (star w ⬝ᵥ v) • w) = star (star w ⬝ᵥ v) * (star w ⬝ᵥ v) := by
      simp only [dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        star_sum, star_mul, star_star, Finset.sum_mul, mul_assoc, Pi.star_apply]
    rw [e1]
    have hpos : 0 < re (star v ⬝ᵥ v) := by
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra hc; push Not at hc; exact hv (funext hc)
      simp only [dotProduct, map_sum, Pi.star_apply]
      refine Finset.sum_pos' (fun j _ => h1 _) ⟨i, Finset.mem_univ _, ?_⟩
      exact lt_of_le_of_ne (h1 _) (fun h0 => hi (h2 _ h0.symm))
    linarith [h1 (star w ⬝ᵥ v)]

lemma W26_comm {R : Type*} [Ring R] [StarRing R] (re : R →+ ℝ)
    (h1 : ∀ a : R, 0 ≤ re (star a * a)) (h2 : ∀ a : R, re (star a * a) = 0 → a = 0)
    {n : ℕ} (g : (Matrix (Fin n) (Fin n) R)ˣ)
    (τ : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R)
    (hτ : ∀ A B, τ (A + B) = τ A + τ B) (hτ1 : τ 1 = 1)
    (hg : ∀ X, W26GPD re X → g.1 * X * g.1ᴴ = τ X) :
    g.1 * g.1ᴴ = 1 ∧ ∀ w : Fin n → R,
      g.1 * vecMulVec w (star w) = τ (vecMulVec w (star w)) * g.1 := by
  have hI : g.1 * g.1ᴴ = 1 := by
    have := hg 1 (by simpa using W26_pd re h1 h2 (0 : Fin n → R))
    rwa [Matrix.mul_one, hτ1] at this
  have hinv : g.1ᴴ = (g⁻¹).1 := by
    calc g.1ᴴ = ((g⁻¹).1 * g.1) * g.1ᴴ := by rw [Units.inv_mul, Matrix.one_mul]
      _ = (g⁻¹).1 := by rw [Matrix.mul_assoc, hI, Matrix.mul_one]
  refine ⟨hI, fun w => ?_⟩
  have h := hg _ (W26_pd re h1 h2 w)
  rw [hτ, hτ1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hI] at h
  have h' : g.1 * vecMulVec w (star w) * g.1ᴴ = τ (vecMulVec w (star w)) := add_left_cancel h
  calc g.1 * vecMulVec w (star w) = g.1 * vecMulVec w (star w) * (g.1ᴴ * g.1) := by
        rw [hinv, Units.inv_mul, Matrix.mul_one]
    _ = τ (vecMulVec w (star w)) * g.1 := by rw [← Matrix.mul_assoc, h']

lemma W26_entA {R : Type*} [Ring R] [StarRing R] {n : ℕ} (g : Matrix (Fin n) (Fin n) R)
    (φ : (Fin n → R) → (Fin n → R)) (hφ : ∀ i : Fin n, φ (Pi.single i 1) = Pi.single i 1)
    (hc : ∀ w : Fin n → R, g * vecMulVec w (star w) = vecMulVec (φ w) (φ (star w)) * g)
    (k i : Fin n) (hki : k ≠ i) : g k i = 0 := by
  have := congrFun (congrFun (hc (Pi.single i 1)) k) i
  rw [mul_vecMulVec, vecMulVec_mul, Pi.star_single, star_one, hφ] at this
  simpa [vecMulVec_apply, hki] using this

lemma W26_entB {R : Type*} [Ring R] [StarRing R] {n : ℕ} (g : Matrix (Fin n) (Fin n) R)
    (hc : ∀ w : Fin n → R, g * vecMulVec w (star w) = vecMulVec w (star w) * g)
    (i j : Fin n) (hij : i ≠ j) (q : R) : g i i * star q = star q * g j j := by
  have hA : ∀ k l : Fin n, k ≠ l → g k l = 0 :=
    W26_entA g id (fun _ => rfl) (by simpa using hc)
  have := congrFun (congrFun (hc (Pi.single i 1 + Pi.single j q)) i) j
  rw [mul_vecMulVec, vecMulVec_mul] at this
  simp [vecMulVec_apply, hij, hij.symm, mulVec_add, add_vecMul, Pi.single_apply, hA i j hij] at this
  simpa using this

lemma W26_entC {R : Type*} [CommRing R] [StarRing R] {n : ℕ} (g : Matrix (Fin n) (Fin n) R)
    (hc : ∀ w : Fin n → R, g * vecMulVec w (star w) = vecMulVec (star w) w * g)
    (i j : Fin n) (hij : i ≠ j) (q : R) : g i i * star q = q * g j j := by
  have hA : ∀ k l : Fin n, k ≠ l → g k l = 0 :=
    W26_entA g star (fun i => by simp) (by simpa using hc)
  have := congrFun (congrFun (hc (Pi.single i 1 + Pi.single j q)) i) j
  rw [mul_vecMulVec, vecMulVec_mul] at this
  simp [vecMulVec_apply, hij, hij.symm, mulVec_add, add_vecMul, Pi.single_apply, hA i j hij] at this
  simpa using this

lemma W26_scalar {R : Type*} [Ring R] {m : ℕ} (g : Matrix (Fin (m+1)) (Fin (m+1)) R)
    (hA : ∀ k l : Fin (m+1), k ≠ l → g k l = 0) (hD : ∀ i j : Fin (m+1), i ≠ j → g i i = g j j) :
    g = Matrix.diagonal (fun _ => g 0 0) := by
  ext k l
  by_cases h : k = l
  · subst h
    by_cases h0 : k = 0
    · subst h0; simp
    · simp [hD k 0 h0]
  · simp [diagonal, h, hA k l h]

lemma W26_gram {R : Type*} [Ring R] [StarRing R] {m : ℕ} (a : R)
    (h : Matrix.diagonal (fun _ : Fin (m+1) => a) * (Matrix.diagonal (fun _ : Fin (m+1) => a))ᴴ = 1) :
    a * star a = 1 := by
  have := congrFun (congrFun h 0) 0
  simpa [diagonal_conjTranspose] using this

lemma W26_real_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    X.PosDef ↔ W26GPD (AddMonoidHom.id ℝ) X := by
  rw [posDef_iff_dotProduct_mulVec]; rfl

lemma W26_part2 (n : ℕ) :
    (∀ (g : (Matrix (Fin n) (Fin n) ℝ)ˣ) (X : Matrix (Fin n) (Fin n) ℝ),
        X.PosDef ↔ (g.1 * X * g.1ᵀ).PosDef) ∧
      (∀ (g : (Matrix (Fin n) (Fin n) ℝ)ˣ),
        (∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef → g.1 * X * g.1ᵀ = X) ↔
          g = 1 ∨ g = -1) := by
  have h1 : ∀ a : ℝ, 0 ≤ (AddMonoidHom.id ℝ) (star a * a) := fun a => by
    simpa using mul_self_nonneg a
  have h2 : ∀ a : ℝ, (AddMonoidHom.id ℝ) (star a * a) = 0 → a = 0 := fun a h => by
    simpa using h
  refine ⟨fun g X => ?_, fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · rw [W26_real_iff, W26_real_iff, ← conjTranspose_eq_transpose_of_trivial]
    exact W26_congr_iff _ g X
  · obtain ⟨hI, hc⟩ := W26_comm (AddMonoidHom.id ℝ) h1 h2 g id (fun _ _ => rfl) rfl
      (fun X hX => by
        rw [conjTranspose_eq_transpose_of_trivial]; exact hg X ((W26_real_iff X).2 hX))
    rcases n with _ | m
    · left; ext i; exact Fin.elim0 i
    have hA := W26_entA g.1 id (fun _ => rfl) (by simpa using hc)
    have hB := W26_entB g.1 hc
    have hs := W26_scalar g.1 hA (fun i j hij => by simpa using hB i j hij 1)
    rw [hs] at hI
    have := W26_gram _ hI
    simp only [star_trivial] at this
    rcases mul_self_eq_one_iff.mp this with h | h
    · left; ext k l; rw [hs, h]; simp [diagonal, Matrix.one_apply]
    · right; ext k l; rw [hs, h]; simp [diagonal, Matrix.one_apply]; split_ifs <;> simp
  · rcases hg with rfl | rfl <;> intro X _ <;> simp

lemma W26_cre1 : ∀ a : ℂ, 0 ≤ Complex.reAddGroupHom (star a * a) := fun a => by
  simp [Complex.mul_re]; nlinarith [sq_nonneg a.re, sq_nonneg a.im]

lemma W26_cre2 : ∀ a : ℂ, Complex.reAddGroupHom (star a * a) = 0 → a = 0 := fun a h => by
  simp [Complex.mul_re] at h
  apply Complex.ext <;> simp <;> nlinarith [sq_nonneg a.re, sq_nonneg a.im]

lemma W26_transpose {n : ℕ} (re : ℂ → ℝ) (X : Matrix (Fin n) (Fin n) ℂ) (h : W26GPD re X) :
    W26GPD re Xᵀ := by
  refine ⟨h.1.transpose, fun v hv => ?_⟩
  have hne : star v ≠ 0 := by
    intro h0; apply hv; simpa using congrArg star h0
  have := h.2 _ hne
  convert this using 2
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, star_star]

lemma W26_part3 (n : ℕ) :
      (∀ (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : Matrix (Fin n) (Fin n) ℂ),
        OMA.S_mo_216368.IsHermPosDefC X ↔ OMA.S_mo_216368.IsHermPosDefC (g.1 * X * g.1ᴴ)) ∧
      (∀ (g : (Matrix (Fin n) (Fin n) ℂ)ˣ),
        (∀ X : Matrix (Fin n) (Fin n) ℂ, OMA.S_mo_216368.IsHermPosDefC X → g.1 * X * g.1ᴴ = X) ↔
          ∃ u : ℂ, Complex.normSq u = 1 ∧ g.1 = u • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      (∀ X : Matrix (Fin n) (Fin n) ℂ, OMA.S_mo_216368.IsHermPosDefC X ↔
        OMA.S_mo_216368.IsHermPosDefC Xᵀ) ∧
      (2 ≤ n → ¬ ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
        ∀ X : Matrix (Fin n) (Fin n) ℂ, OMA.S_mo_216368.IsHermPosDefC X → g.1 * X * g.1ᴴ = Xᵀ) := by
  have hiff : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      OMA.S_mo_216368.IsHermPosDefC X ↔ W26GPD Complex.reAddGroupHom X := fun X => Iff.rfl
  refine ⟨fun g X => ?_, fun g => ⟨fun hg => ?_, fun hg => ?_⟩, fun X => ?_, fun hn => ?_⟩
  · rw [hiff, hiff]; exact W26_congr_iff _ g X
  · obtain ⟨hI, hc⟩ := W26_comm Complex.reAddGroupHom W26_cre1 W26_cre2 g id (fun _ _ => rfl) rfl
      (fun X hX => hg X ((hiff X).2 hX))
    rcases n with _ | m
    · exact ⟨1, by simp, by ext i; exact Fin.elim0 i⟩
    have hA := W26_entA g.1 id (fun _ => rfl) (by simpa using hc)
    have hB := W26_entB g.1 hc
    have hs := W26_scalar g.1 hA (fun i j hij => by simpa using hB i j hij 1)
    rw [hs] at hI
    have := W26_gram _ hI
    refine ⟨g.1 0 0, ?_, ?_⟩
    · have e := Complex.mul_conj (g.1 0 0)
      rw [show (starRingEnd ℂ) (g.1 0 0) = star (g.1 0 0) from rfl, this] at e
      exact_mod_cast e.symm
    · rw [smul_one_eq_diagonal]; exact hs
  · obtain ⟨u, hu, hgu⟩ := hg
    intro X _
    rw [hgu]
    simp only [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul]
    have : star u * u = 1 := by
      rw [mul_comm]
      have e := Complex.mul_conj u
      rw [hu] at e
      simpa using e
    rw [this, one_smul]
  · rw [hiff, hiff]
    exact ⟨W26_transpose _ X, fun h => by simpa using W26_transpose _ _ h⟩
  · rintro ⟨g, hg⟩
    obtain ⟨hI, hc⟩ := W26_comm Complex.reAddGroupHom W26_cre1 W26_cre2 g transpose
      (fun A B => transpose_add A B) transpose_one (fun X hX => hg X ((hiff X).2 hX))
    have hc' : ∀ w : Fin n → ℂ, g.1 * vecMulVec w (star w) = vecMulVec (star w) w * g.1 :=
      fun w => by rw [hc w, transpose_vecMulVec]
    have hA := W26_entA g.1 star (fun i => by simp) (by simpa using hc')
    have hC := W26_entC g.1 hc'
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have e1 := hC i0 i1 h01 1
    have e2 := hC i0 i1 h01 Complex.I
    simp only [star_one, mul_one, one_mul] at e1
    rw [← e1] at e2
    have hz : g.1 i0 i0 = 0 := by
      have : (2 * Complex.I) * g.1 i0 i0 = 0 := by
        have : star Complex.I = -Complex.I := by simp
        rw [this] at e2; linear_combination -e2
      rcases mul_eq_zero.mp this with h | h
      · simp at h
      · exact h
    have hcol : ∀ k, g.1 k i0 = 0 := fun k => by
      by_cases hk : k = i0
      · rw [hk, hz]
      · exact hA k i0 hk
    have := congrFun (congrFun (Units.inv_mul g) i0) i0
    rw [mul_apply] at this
    simp [hcol] at this

def W26qre : Quaternion ℝ →+ ℝ where
  toFun := fun q => q.re
  map_zero' := rfl
  map_add' := fun _ _ => rfl

lemma W26_qre1 : ∀ a : Quaternion ℝ, 0 ≤ W26qre (star a * a) := fun a => by
  show 0 ≤ (star a * a).re
  rw [Quaternion.star_mul_self, Quaternion.re_coe]; exact Quaternion.normSq_nonneg

lemma W26_qre2 : ∀ a : Quaternion ℝ, W26qre (star a * a) = 0 → a = 0 := fun a h => by
  change (star a * a).re = 0 at h
  rw [Quaternion.star_mul_self, Quaternion.re_coe] at h
  exact Quaternion.normSq_eq_zero.mp h

open Quaternion in
lemma W26_part4 (n : ℕ) :
      (∀ (g : (Matrix (Fin n) (Fin n) (Quaternion ℝ))ˣ)
          (X : Matrix (Fin n) (Fin n) (Quaternion ℝ)),
        OMA.S_mo_216368.IsHermPosDefH X ↔ OMA.S_mo_216368.IsHermPosDefH (g.1 * X * g.1ᴴ)) ∧
      (2 ≤ n → ∀ (g : (Matrix (Fin n) (Fin n) (Quaternion ℝ))ˣ),
        (∀ X : Matrix (Fin n) (Fin n) (Quaternion ℝ), OMA.S_mo_216368.IsHermPosDefH X →
          g.1 * X * g.1ᴴ = X) ↔ g = 1 ∨ g = -1) := by
  have hiff : ∀ X : Matrix (Fin n) (Fin n) (Quaternion ℝ),
      OMA.S_mo_216368.IsHermPosDefH X ↔ W26GPD W26qre X := fun X => Iff.rfl
  refine ⟨fun g X => ?_, fun hn g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · rw [hiff, hiff]; exact W26_congr_iff _ g X
  · obtain ⟨hI, hc⟩ := W26_comm W26qre W26_qre1 W26_qre2 g id (fun _ _ => rfl) rfl
      (fun X hX => hg X ((hiff X).2 hX))
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hA := W26_entA g.1 id (fun _ => rfl) (by simpa using hc)
    have hB := W26_entB g.1 hc
    have hs := W26_scalar g.1 hA (fun i j hij => by simpa using hB i j hij 1)
    let i1 : Fin (m+1) := ⟨1, by omega⟩
    have h01 : (0 : Fin (m+1)) ≠ i1 := by simp [i1, Fin.ext_iff]
    have e1 : g.1 i1 i1 = g.1 0 0 := by simpa using (hB 0 i1 h01 1).symm
    have hB' : ∀ q : Quaternion ℝ, g.1 0 0 * star q = star q * g.1 0 0 := fun q => by
      have := hB 0 i1 h01 q; rwa [e1] at this
    obtain ⟨u, hu0, hu1, hu2, hu3⟩ : ∃ u : Quaternion ℝ, u.re = 0 ∧ u.imI = 1 ∧ u.imJ = 0 ∧ u.imK = 0 :=
      ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
    obtain ⟨v, hv0, hv1, hv2, hv3⟩ : ∃ u : Quaternion ℝ, u.re = 0 ∧ u.imI = 0 ∧ u.imJ = 1 ∧ u.imK = 0 :=
      ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
    have eI := hB' u
    have eJ := hB' v
    have hI2 := congrArg QuaternionAlgebra.imJ eI
    have hI3 := congrArg QuaternionAlgebra.imK eI
    have hJ1 := congrArg QuaternionAlgebra.imK eJ
    simp [hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3] at hI2 hI3 hJ1
    set a := g.1 0 0 with ha
    rw [hs] at hI
    have hg1 := W26_gram _ hI
    have hre := congrArg QuaternionAlgebra.re hg1
    simp at hre
    have hj : a.imJ = 0 := by linarith
    have hk : a.imK = 0 := by linarith
    have hi : a.imI = 0 := by linarith
    rw [hi, hj, hk] at hre
    have hr : a.re = 1 ∨ a.re = -1 := by
      have : (a.re - 1) * (a.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases hr with hr | hr
    · left
      have : a = 1 := by ext <;> simp [hr, hi, hj, hk]
      apply Units.ext; refine Matrix.ext fun k l => ?_
      rw [hs, this]; simp [diagonal, Matrix.one_apply]
    · right
      have : a = -1 := by ext <;> simp [hr, hi, hj, hk]
      apply Units.ext; refine Matrix.ext fun k l => ?_
      rw [hs, this]; simp [diagonal, Matrix.one_apply]; split_ifs <;> simp
  · rcases hg with rfl | rfl <;> intro X _ <;> simp

section W26P1
open OMA.S_mo_216368

def W26B {n : ℕ} (x y : Fin (n+1) → ℝ) : ℝ := x 0 * y 0 - ∑ i : Fin n, x i.succ * y i.succ

lemma W26_Q_comb {n : ℕ} (a b : ℝ) (y z : Fin (n+1) → ℝ) :
    minkowskiForm n (a • y + b • z) =
      a^2 * minkowskiForm n y + 2 * a * b * W26B y z + b^2 * minkowskiForm n z := by
  have hs : ∑ i : Fin n, ((a • y + b • z) i.succ)^2 = a^2 * ∑ i : Fin n, (y i.succ)^2 +
      2 * a * b * ∑ i : Fin n, y i.succ * z i.succ + b^2 * ∑ i : Fin n, (z i.succ)^2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [minkowskiForm, W26B, hs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma W26_Q_smul {n : ℕ} (a : ℝ) (y : Fin (n+1) → ℝ) :
    minkowskiForm n (a • y) = a^2 * minkowskiForm n y := by
  have := W26_Q_comb a 0 y y
  simpa using this

lemma W26_Q_neg {n : ℕ} (y : Fin (n+1) → ℝ) : minkowskiForm n (-y) = minkowskiForm n y := by
  have := W26_Q_smul (-1) y
  simpa using this

lemma W26_Q_e {n : ℕ} : minkowskiForm n (Pi.single 0 1 : Fin (n+1) → ℝ) = 1 := by
  simp [minkowskiForm, Pi.single_apply, Fin.succ_ne_zero]

lemma W26_B_e {n : ℕ} (x : Fin (n+1) → ℝ) : W26B x (Pi.single 0 1) = x 0 := by
  simp [W26B, Pi.single_apply, Fin.succ_ne_zero]

lemma W26_B_neg {n : ℕ} (x y : Fin (n+1) → ℝ) : W26B (-x) y = - W26B x y := by
  simp [W26B, Finset.sum_neg_distrib]; ring

lemma W26_sum_nonneg {n : ℕ} (x : Fin (n+1) → ℝ) : 0 ≤ ∑ i : Fin n, (x i.succ)^2 :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

lemma W26_revCS {n : ℕ} (u w : Fin (n+1) → ℝ) (hu : IsLorentzCone n u)
    (hw : IsLorentzCone n w) : 0 < W26B u w := by
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hw0, hw1⟩ := hw
  unfold minkowskiForm at hu1 hw1
  unfold W26B
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => u i.succ)
    (fun i => w i.succ)
  have hU := W26_sum_nonneg u
  have hW := W26_sum_nonneg w
  set S := ∑ i : Fin n, u i.succ * w i.succ
  set U := ∑ i : Fin n, u i.succ ^ 2
  set W := ∑ i : Fin n, w i.succ ^ 2
  by_contra h
  push Not at h
  have hp : 0 < u 0 * w 0 := mul_pos hu0 hw0
  have h1 : (u 0 * w 0)^2 ≤ S^2 := by nlinarith
  have h2 : U * W ≤ U * (w 0)^2 := mul_le_mul_of_nonneg_left (by linarith) hU
  have h3 : U * (w 0)^2 < (u 0)^2 * (w 0)^2 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
  nlinarith

lemma W26_B_pres {n : ℕ} (L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hL : ∀ x, minkowskiForm n (L x) = minkowskiForm n x) (x y : Fin (n+1) → ℝ) :
    W26B (L x) (L y) = W26B x y := by
  have h1 := W26_Q_comb 1 1 (L x) (L y)
  have h2 := W26_Q_comb 1 1 x y
  have := hL ((1:ℝ) • x + (1:ℝ) • y)
  rw [map_add, map_smul, map_smul, h1, h2, hL x, hL y] at this
  linarith

lemma W26_orth_cone {n : ℕ} (L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hL : IsOrthochronousLorentz n L) (x : Fin (n+1) → ℝ) (hx : IsLorentzCone n x) :
    IsLorentzCone n (L x) := by
  obtain ⟨hQ, h0⟩ := hL
  refine ⟨?_, by rw [hQ]; exact hx.2⟩
  by_contra hneg
  push Not at hneg
  have hne : L x 0 ≠ 0 := by
    intro h
    have := hx.2
    rw [← hQ x] at this
    unfold minkowskiForm at this
    rw [h] at this
    nlinarith [W26_sum_nonneg (L x)]
  have hlt : L x 0 < 0 := lt_of_le_of_ne hneg hne
  have hc1 : IsLorentzCone n (-(L x)) := ⟨by simp; linarith, by rw [W26_Q_neg, hQ]; exact hx.2⟩
  have hc2 : IsLorentzCone n (L (Pi.single 0 1)) := ⟨h0, by rw [hQ, W26_Q_e]; norm_num⟩
  have := W26_revCS _ _ hc1 hc2
  rw [W26_B_neg, W26_B_pres L hQ, W26_B_e] at this
  linarith [hx.1]

lemma W26_lim (a b c : ℝ) (h : ∀ ε : ℝ, 0 < ε → 0 < a + b * ε + c * ε^2) : 0 ≤ a := by
  by_contra ha
  push Not at ha
  set K := |b| + |c| + 1 with hK
  have hKpos : 0 < K := by positivity
  set ε := min 1 (-a / (2 * K)) with hε
  have hεpos : 0 < ε := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ -a / (2 * K) := min_le_right _ _
  have hε3 : 2 * K * ε ≤ -a := by
    rw [le_div_iff₀ (by positivity)] at hε2; linarith
  have hb : b * ε ≤ |b| * ε := mul_le_mul_of_nonneg_right (le_abs_self b) hεpos.le
  have hc : c * ε^2 ≤ |c| * ε := by
    have : c * ε^2 ≤ |c| * ε^2 := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    have : |c| * ε^2 ≤ |c| * ε := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg c)
    linarith
  have := h ε hεpos
  nlinarith [abs_nonneg b, abs_nonneg c]

lemma W26_null {n : ℕ} (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hT : ∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x)) (v : Fin (n+1) → ℝ)
    (hv0 : v 0 = 1) (hvQ : minkowskiForm n v = 0) : minkowskiForm n (T v) = 0 := by
  have hcone : ∀ ε : ℝ, 0 < ε → IsLorentzCone n ((1:ℝ) • T v + ε • T (Pi.single 0 1)) := by
    intro ε hε
    have : IsLorentzCone n ((1:ℝ) • v + ε • Pi.single 0 1) := by
      refine ⟨by simp [hv0]; linarith, ?_⟩
      rw [W26_Q_comb, hvQ, W26_B_e, hv0, W26_Q_e]; nlinarith
    have := (hT _).1 this
    simpa [map_add, map_smul] using this
  have ha : 0 ≤ T v 0 := W26_lim (T v 0) (T (Pi.single 0 1) 0) 0 (fun ε hε => by
    have := (hcone ε hε).1; simp at this; linarith)
  have hb : 0 ≤ minkowskiForm n (T v) := W26_lim (minkowskiForm n (T v))
    (2 * W26B (T v) (T (Pi.single 0 1))) (minkowskiForm n (T (Pi.single 0 1))) (fun ε hε => by
      have := (hcone ε hε).2
      rw [W26_Q_comb] at this; linarith)
  rcases hb.lt_or_eq with h | h
  · exfalso
    have hTv0 : 0 < T v 0 := by
      rcases ha.lt_or_eq with h' | h'
      · exact h'
      · exfalso
        unfold minkowskiForm at h
        rw [← h'] at h
        nlinarith [W26_sum_nonneg (T v)]
    have := ((hT v).2 ⟨hTv0, h⟩).2
    rw [hvQ] at this
    exact lt_irrefl _ this
  · exact h.symm

lemma W26_key {n : ℕ} (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (hT : ∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x)) (x : Fin (n+1) → ℝ) :
    minkowskiForm n (T x) = minkowskiForm n (T (Pi.single 0 1)) * minkowskiForm n x := by
  have hQx : minkowskiForm n x = (x 0)^2 - ∑ i : Fin n, (x i.succ)^2 := rfl
  by_cases hs : ∑ i : Fin n, (x i.succ)^2 = 0
  · have hxi : ∀ i : Fin n, x i.succ = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x (Fin.succ i)))).1 hs i
        (Finset.mem_univ _)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hx : x = x 0 • (Pi.single 0 1 : Fin (n+1) → ℝ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [hxi, Pi.single_apply, Fin.succ_ne_zero]
    rw [hx, map_smul, W26_Q_smul, W26_Q_smul, W26_Q_e]; ring
  · have hspos : 0 < ∑ i : Fin n, (x i.succ)^2 :=
      lt_of_le_of_ne (W26_sum_nonneg x) (Ne.symm hs)
    set s := ∑ i : Fin n, (x i.succ)^2 with hsdef
    set r := Real.sqrt s with hrdef
    have hr : 0 < r := Real.sqrt_pos.2 hspos
    have hr2 : r^2 = s := Real.sq_sqrt hspos.le
    let w : Fin (n+1) → ℝ := Fin.cons 0 (fun j => x j.succ / r)
    have hw0 : w 0 = 0 := rfl
    have hws : ∀ j : Fin n, w j.succ = x j.succ / r := fun j => rfl
    have hx : x = x 0 • (Pi.single 0 1 : Fin (n+1) → ℝ) + r • w := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hw0]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hws]
        rw [Pi.single_apply, if_neg (Fin.succ_ne_zero j)]
        field_simp
        ring
    have hwsum : ∑ j : Fin n, (w j.succ)^2 = 1 := by
      simp only [hws, div_pow, ← Finset.sum_div]
      rw [hr2]; exact div_self hs
    have hQw : minkowskiForm n w = -1 := by
      show (w 0)^2 - ∑ j : Fin n, (w j.succ)^2 = -1
      rw [hwsum, hw0]; ring
    have hBew : W26B (Pi.single 0 1 : Fin (n+1) → ℝ) w = 0 := by
      simp [W26B, hw0, Pi.single_apply, Fin.succ_ne_zero]
    have hnull : ∀ σ : ℝ, σ^2 = 1 →
        minkowskiForm n (T ((1:ℝ) • Pi.single 0 1 + σ • w)) = 0 := fun σ hσ => by
      apply W26_null T hT
      · simp [hw0]
      · rw [W26_Q_comb, W26_Q_e, hBew, hQw, hσ]; ring
    have h1 := hnull 1 (by norm_num)
    have h2 := hnull (-1) (by norm_num)
    rw [map_add, map_smul, map_smul, W26_Q_comb] at h1 h2
    rw [hx, map_add, map_smul, map_smul, W26_Q_comb, W26_Q_comb, W26_Q_e, hBew, hQw]
    have hB0 : W26B (T (Pi.single 0 1)) (T w) = 0 := by nlinarith
    have hQTw : minkowskiForm n (T w) = - minkowskiForm n (T (Pi.single 0 1)) := by nlinarith
    rw [hB0, hQTw]; ring

open OMA.S_mo_216368 in
lemma W26_part1 (n : Nat) (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) :
    (∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x)) ↔
      ∃! p : ℝ × ((Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)),
        0 < p.1 ∧ IsOrthochronousLorentz n p.2 ∧ ∀ x, T x = p.1 • p.2 x := by
  constructor
  · intro hT
    have he : IsLorentzCone n (Pi.single 0 1 : Fin (n+1) → ℝ) := ⟨by simp, by rw [W26_Q_e]; norm_num⟩
    have hTe := (hT _).1 he
    set c := minkowskiForm n (T (Pi.single 0 1)) with hc
    have hcpos : 0 < c := hTe.2
    set l := Real.sqrt c with hl
    have hlpos : 0 < l := Real.sqrt_pos.2 hcpos
    have hl2 : l^2 = c := Real.sq_sqrt hcpos.le
    let L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
      T.trans (LinearEquiv.smulOfNeZero ℝ _ l⁻¹ (inv_ne_zero hlpos.ne'))
    have hLx : ∀ x, L x = l⁻¹ • T x := fun x => rfl
    have hLor : IsOrthochronousLorentz n L := by
      refine ⟨fun x => ?_, ?_⟩
      · rw [hLx, W26_Q_smul, W26_key T hT x, ← hc, ← hl2]
        field_simp
      · rw [hLx]; simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_pos (inv_pos.2 hlpos) hTe.1
    refine ⟨(l, L), ⟨hlpos, hLor, fun x => ?_⟩, ?_⟩
    · show T x = l • L x
      rw [hLx, smul_smul, mul_inv_cancel₀ hlpos.ne', one_smul]
    · rintro ⟨μ, L'⟩ ⟨hμ, hL', hT'⟩
      simp only at hμ hL' hT'
      have hμl : μ = l := by
        have h1 := congrArg (minkowskiForm n) (hT' (Pi.single 0 1))
        rw [W26_Q_smul, hL'.1, W26_Q_e, ← hc] at h1
        have : μ^2 = l^2 := by rw [hl2]; linarith
        nlinarith
      subst hμl
      refine Prod.ext rfl ?_
      apply LinearEquiv.ext
      intro x
      show L' x = L x
      rw [hLx, hT' x, smul_smul, inv_mul_cancel₀ hlpos.ne', one_smul]
  · rintro ⟨⟨l, L⟩, ⟨hl, hL, hT⟩, -⟩
    simp only at hl hL hT
    intro x
    constructor
    · intro hx
      have := W26_orth_cone L hL x hx
      rw [hT x]
      refine ⟨?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos hl this.1
      · rw [W26_Q_smul]; exact mul_pos (by positivity) this.2
    · intro hx
      rw [hT x] at hx
      have hQ : 0 < minkowskiForm n x := by
        have := hx.2
        rw [W26_Q_smul, hL.1] at this
        exact pos_of_mul_pos_right this (by positivity)
      refine ⟨?_, hQ⟩
      by_contra hneg
      push Not at hneg
      have hne : x 0 ≠ 0 := by
        intro h
        have := hQ
        unfold minkowskiForm at this
        rw [h] at this
        nlinarith [W26_sum_nonneg x]
      have hc1 : IsLorentzCone n (-x) := ⟨by simp; exact lt_of_le_of_ne hneg hne, by rw [W26_Q_neg]; exact hQ⟩
      have := (W26_orth_cone L hL _ hc1).1
      have h2 := hx.1
      simp only [Pi.smul_apply, smul_eq_mul, map_neg, Pi.neg_apply] at this h2
      nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_216368.main := by
  refine ⟨fun n T => W26_part1 n T, W26_part2, W26_part3, W26_part4⟩

end W26P1
