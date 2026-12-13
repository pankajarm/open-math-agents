import OMAStatements.S_mo_7291
import Mathlib

namespace OMA.W31_7291
open Matrix

section
variable {R : Type*} [CommRing R]

def blkM (a b : ℕ) (A : Matrix (Fin a) (Fin a) R) : Matrix (Fin (a + b)) (Fin (a + b)) R :=
  (fromBlocks A 0 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

lemma blkM_mul (a b : ℕ) (A B : Matrix (Fin a) (Fin a) R) :
    blkM a b (A * B) = blkM a b A * blkM a b B := by
  unfold blkM
  rw [submatrix_mul_equiv, fromBlocks_multiply]
  simp

lemma blkM_one (a b : ℕ) : blkM a b (1 : Matrix (Fin a) (Fin a) R) = 1 := by
  unfold blkM
  rw [fromBlocks_one, submatrix_one_equiv]

lemma det_blkM (a b : ℕ) (A : Matrix (Fin a) (Fin a) R) : det (blkM a b A) = det A := by
  unfold blkM
  rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one]

lemma blkM_apply (a b : ℕ) (A : Matrix (Fin a) (Fin a) R) (i j : Fin (a + b)) :
    blkM a b A i j = if hi : i.val < a then if hj : j.val < a then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else 0 else if i = j then 1 else 0 := by
  unfold blkM
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
  refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;>
  simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.one_apply]
  all_goals (intro h; have := congrArg Fin.val h; simp at this; omega)

lemma trace_sub_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (M : Matrix ι ι R) :
    trace (M.submatrix e e) = trace M := by
  simp only [trace, diag, submatrix_apply]
  exact e.sum_comp (fun i => M i i)

lemma trace_fromBlocks' {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι ι R)
    (B : Matrix ι κ R) (C : Matrix κ ι R) (D : Matrix κ κ R) :
    trace (fromBlocks A B C D) = trace A + trace D := by
  simp [trace, Fintype.sum_sum_type]

lemma trace_blkM (a b : ℕ) (A : Matrix (Fin a) (Fin a) R) :
    trace (blkM a b A) = trace A + (b : R) := by
  unfold blkM
  rw [trace_sub_equiv, trace_fromBlocks', trace_one]
  simp

def blkH (a b : ℕ) : SpecialLinearGroup (Fin a) R →* SpecialLinearGroup (Fin (a + b)) R where
  toFun A := ⟨blkM a b (A : Matrix (Fin a) (Fin a) R), by rw [det_blkM]; exact A.2⟩
  map_one' := Subtype.ext (by simp [blkM_one])
  map_mul' A B := Subtype.ext (by simp [blkM_mul]; rfl)

lemma blkH_coe (a b : ℕ) (A : SpecialLinearGroup (Fin a) R) :
    ((blkH a b A : SpecialLinearGroup (Fin (a + b)) R) : Matrix (Fin (a + b)) (Fin (a + b)) R) =
      blkM a b (A : Matrix (Fin a) (Fin a) R) := rfl

lemma blkH_inj (a b : ℕ) : Function.Injective (blkH (R := R) a b) := by
  intro A B h
  ext i j
  have := congrArg (fun M : SpecialLinearGroup (Fin (a + b)) R =>
    (M : Matrix (Fin (a + b)) (Fin (a + b)) R) (Fin.castAdd b i) (Fin.castAdd b j)) h
  simpa [blkH_coe, blkM_apply] using this

lemma blkH_map {S : Type*} [CommRing S] (f : R →+* S) (a b : ℕ)
    (A : SpecialLinearGroup (Fin a) R) :
    blkH a b (SpecialLinearGroup.map f A) = SpecialLinearGroup.map f (blkH a b A) := by
  ext i j
  simp only [blkH_coe, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, map_apply,
    blkM_apply]
  split_ifs <;> simp

def dualH (a : ℕ) : SpecialLinearGroup (Fin a) R →* SpecialLinearGroup (Fin a) R where
  toFun A := ⟨((A⁻¹ : SpecialLinearGroup (Fin a) R) : Matrix (Fin a) (Fin a) R)ᵀ,
    by rw [det_transpose]; exact (A⁻¹).2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' A B := Subtype.ext (by simp [_root_.mul_inv_rev, transpose_mul]; rfl)

lemma dualH_coe (a : ℕ) (A : SpecialLinearGroup (Fin a) R) :
    ((dualH a A : SpecialLinearGroup (Fin a) R) : Matrix (Fin a) (Fin a) R) =
      ((A⁻¹ : SpecialLinearGroup (Fin a) R) : Matrix (Fin a) (Fin a) R)ᵀ := rfl

lemma dualH_inj (a : ℕ) : Function.Injective (dualH (R := R) a) := by
  intro A B h
  have h1 : ((A⁻¹ : SpecialLinearGroup (Fin a) R) : Matrix (Fin a) (Fin a) R) =
      ((B⁻¹ : SpecialLinearGroup (Fin a) R) : Matrix (Fin a) (Fin a) R) := by
    have := congrArg (fun M : SpecialLinearGroup (Fin a) R =>
      ((M : Matrix (Fin a) (Fin a) R))ᵀ) h
    simpa [dualH_coe] using this
  exact inv_injective (Subtype.ext h1)

lemma dualH_map {S : Type*} [CommRing S] (f : R →+* S) (a : ℕ)
    (A : SpecialLinearGroup (Fin a) R) :
    dualH a (SpecialLinearGroup.map f A) = SpecialLinearGroup.map f (dualH a A) := by
  ext i j
  simp only [dualH_coe, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, map_apply,
    transpose_apply, ← map_inv]

def dblM (a k : ℕ) (A : Matrix (Fin a) (Fin a) R) :
    Matrix (Fin (a + (a + k))) (Fin (a + (a + k))) R :=
  (fromBlocks A 0 0 (blkM a k A)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

lemma dblM_mul (a k : ℕ) (A B : Matrix (Fin a) (Fin a) R) :
    dblM a k (A * B) = dblM a k A * dblM a k B := by
  unfold dblM
  rw [submatrix_mul_equiv, fromBlocks_multiply, blkM_mul]
  simp

lemma dblM_one (a k : ℕ) : dblM a k (1 : Matrix (Fin a) (Fin a) R) = 1 := by
  unfold dblM
  rw [blkM_one, fromBlocks_one, submatrix_one_equiv]

lemma det_dblM (a k : ℕ) (A : Matrix (Fin a) (Fin a) R) : det (dblM a k A) = det A * det A := by
  unfold dblM
  rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_blkM]

lemma trace_dblM (a k : ℕ) (A : Matrix (Fin a) (Fin a) R) :
    trace (dblM a k A) = trace A + (trace A + (k : R)) := by
  unfold dblM
  rw [trace_sub_equiv, trace_fromBlocks', trace_blkM]

lemma dblM_apply (a k : ℕ) (A : Matrix (Fin a) (Fin a) R) (i j : Fin (a + (a + k))) :
    dblM a k A i j = if hi1 : i.val < a then
        (if hj1 : j.val < a then A ⟨i.val, hi1⟩ ⟨j.val, hj1⟩ else 0)
      else if hi2 : i.val < 2 * a then
        (if hj2 : a ≤ j.val ∧ j.val < 2 * a then A ⟨i.val - a, by omega⟩ ⟨j.val - a, by omega⟩
          else 0)
      else if i = j then 1 else 0 := by
  unfold dblM
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
  refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;>
  simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, blkM_apply]
  all_goals
    split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd] at *) <;>
      first | rfl | omega

def dblH (a k : ℕ) :
    SpecialLinearGroup (Fin a) R →* SpecialLinearGroup (Fin (a + (a + k))) R where
  toFun A := ⟨dblM a k (A : Matrix (Fin a) (Fin a) R), by
    rw [det_dblM, A.2, one_mul]⟩
  map_one' := Subtype.ext (by simp [dblM_one])
  map_mul' A B := Subtype.ext (by simp [dblM_mul]; rfl)

lemma dblH_coe (a k : ℕ) (A : SpecialLinearGroup (Fin a) R) :
    ((dblH a k A : SpecialLinearGroup (Fin (a + (a + k))) R) :
      Matrix (Fin (a + (a + k))) (Fin (a + (a + k))) R) =
      dblM a k (A : Matrix (Fin a) (Fin a) R) := rfl

lemma dblH_inj (a k : ℕ) : Function.Injective (dblH (R := R) a k) := by
  intro A B h
  ext i j
  have := congrArg (fun M : SpecialLinearGroup (Fin (a + (a + k))) R =>
    (M : Matrix (Fin (a + (a + k))) (Fin (a + (a + k))) R)
      (Fin.castAdd (a + k) i) (Fin.castAdd (a + k) j)) h
  simpa [dblH_coe, dblM_apply] using this

lemma dblH_map {S : Type*} [CommRing S] (f : R →+* S) (a k : ℕ)
    (A : SpecialLinearGroup (Fin a) R) :
    dblH a k (SpecialLinearGroup.map f A) = SpecialLinearGroup.map f (dblH a k A) := by
  ext i j
  simp only [dblH_coe, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, map_apply,
    dblM_apply]
  split_ifs <;> simp

lemma trace_conjU {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι R)ˣ)
    (M : Matrix ι ι R) :
    trace ((g : Matrix ι ι R) * M * ((g⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) = trace M := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

def conjH {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (g : (Matrix ι ι R)ˣ) (φ : G →* SpecialLinearGroup ι R) : G →* SpecialLinearGroup ι R where
  toFun A := ⟨(g : Matrix ι ι R) * ((φ A : SpecialLinearGroup ι R) : Matrix ι ι R) *
      ((g⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R), by
    rw [det_mul, det_mul, (φ A).2, mul_one, ← det_mul, Units.mul_inv, det_one]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' A B := by
    apply Subtype.ext
    rw [map_mul]
    show (g : Matrix ι ι R) * (((φ A : SpecialLinearGroup ι R) : Matrix ι ι R) *
        ((φ B : SpecialLinearGroup ι R) : Matrix ι ι R)) * ((g⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) =
      ((g : Matrix ι ι R) * ((φ A : SpecialLinearGroup ι R) : Matrix ι ι R) *
        ((g⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) *
      ((g : Matrix ι ι R) * ((φ B : SpecialLinearGroup ι R) : Matrix ι ι R) *
        ((g⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R))
    simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]

lemma conjH_coe {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (g : (Matrix ι ι R)ˣ) (φ : G →* SpecialLinearGroup ι R) (A : G) :
    ((conjH g φ A : SpecialLinearGroup ι R) : Matrix ι ι R) =
      (g : Matrix ι ι R) * ((φ A : SpecialLinearGroup ι R) : Matrix ι ι R) *
        ((g⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) := rfl

lemma conjH_inj {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (g : (Matrix ι ι R)ˣ) (φ : G →* SpecialLinearGroup ι R) (hφ : Function.Injective φ) :
    Function.Injective (conjH g φ) := by
  intro A B h
  apply hφ
  apply Subtype.ext
  have h1 := congrArg (fun M : SpecialLinearGroup ι R =>
    ((g⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) * (M : Matrix ι ι R) * (g : Matrix ι ι R)) h
  simp only [conjH_coe, Matrix.mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul,
    Matrix.mul_one] at h1
  exact h1

def M3 : SpecialLinearGroup (Fin 3) R :=
  ⟨!![1, 1, 0; 0, 1, 1; 1, 1, 1], by simp [det_fin_three]⟩

lemma M3_coe : ((M3 : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
    !![1, 1, 0; 0, 1, 1; 1, 1, 1] := rfl

def R2 : SpecialLinearGroup (Fin 2) R :=
  ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

lemma R2_coe : ((R2 : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
    !![0, -1; 1, 0] := rfl

def J2 : SpecialLinearGroup (Fin 2) R :=
  ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩

lemma J2_coe : ((J2 : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
    !![0, 1; -1, 0] := rfl

lemma J2_map {S : Type*} [CommRing S] (f : R →+* S) :
    SpecialLinearGroup.map f (J2 (R := R)) = J2 := by
  ext i j
  simp only [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, map_apply, J2_coe]
  fin_cases i <;> fin_cases j <;> simp

lemma J2_conj (A : SpecialLinearGroup (Fin 2) R) : J2 * A * J2⁻¹ = dualH 2 A := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, J2_coe,
    dualH_coe, transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

lemma M3_tr : trace ((M3 : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = 3 := by
  rw [M3_coe, trace_fin_three]
  simp
  norm_num

lemma M3_tr_inv : trace (((M3 : SpecialLinearGroup (Fin 3) R)⁻¹ : SpecialLinearGroup (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R) = 2 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, M3_coe, adjugate_fin_three, trace_fin_three]
  simp
  norm_num

lemma R2_tr : trace ((R2 : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = 0 := by
  rw [R2_coe, trace_fin_two]
  simp

end
end OMA.W31_7291

open OMA.W31_7291 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_7291.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _ n
    exact SpecialLinearGroup.map_intCast_injective
  · intro p _ n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm.le
    refine ⟨blkH n k, (blkH n k).comp (dualH n), blkH_inj n k,
      (blkH_inj n k).comp (dualH_inj n), ?_, ?_, ⟨blkH n k, blkH_inj n k, ?_⟩,
      ⟨(blkH n k).comp (dualH n), (blkH_inj n k).comp (dualH_inj n), ?_⟩, ?_, ?_⟩
    · intro A i j
      exact blkM_apply n k _ i j
    · intro A i j
      rw [MonoidHom.comp_apply, blkH_coe, blkM_apply, dualH_coe]
      simp only [transpose_apply]
    · intro A
      exact blkH_map _ n k A
    · intro A
      simp only [MonoidHom.comp_apply]
      rw [dualH_map, blkH_map]
    · rintro hn ⟨g, hg⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      have h := congrArg trace (hg (blkH 3 j M3))
      rw [trace_conjU] at h
      have hinv : (blkH (R := ℤ_[p]) 3 j M3)⁻¹ = blkH 3 j M3⁻¹ := (map_inv _ _).symm
      simp only [MonoidHom.comp_apply, blkH_coe, trace_blkM, dualH_coe, trace_transpose,
        hinv] at h
      rw [M3_tr, M3_tr_inv] at h
      have h3 : (3 : ℤ_[p]) = 2 := by linear_combination h
      norm_num at h3
    · intro hn
      subst hn
      refine ⟨blkH 2 k J2, fun A => ?_⟩
      rw [← blkH_map, J2_map, MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul, J2_conj]
  · intro p _ n m φ hφ
    refine ⟨fun g => ⟨conjH g φ, conjH_inj g φ hφ, fun A => rfl⟩, ?_⟩
    intro φZ hZ g
    refine ⟨(MulAut.conj (SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) g)).toMonoidHom.comp φ,
      (MulAut.conj g).toMonoidHom.comp φZ,
      fun A B h => hφ ((MulAut.conj (SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) g)).injective h),
      fun A => rfl, ?_⟩
    intro A
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hZ, map_mul,
      map_inv]
  · intro p _ n m hn hm
    obtain ⟨k, rfl⟩ : ∃ k, m = n + (n + k) := ⟨m - 2 * n, by omega⟩
    refine ⟨blkH n (n + k), dblH n k, blkH_inj _ _, dblH_inj _ _,
      fun A i j => blkM_apply _ _ _ i j, fun A i j => dblM_apply _ _ _ i j,
      ⟨dblH n k, dblH_inj _ _, fun A => dblH_map _ _ _ A⟩, ?_⟩
    rintro ⟨g, hg⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h := congrArg trace (hg (blkH 2 j R2))
    rw [trace_conjU] at h
    simp only [blkH_coe, dblH_coe, trace_blkM, trace_dblM] at h
    rw [R2_tr] at h
    push_cast at h
    have h2 : (2 : ℤ_[p]) = 0 := by linear_combination h
    norm_num at h2
