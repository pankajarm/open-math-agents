import OMAStatements.S_mo_198948
import Mathlib

open scoped TensorProduct

namespace OMA.W3052

open OMA.S_mo_198948

universe u

/-! A two-piece internal direct sum -/

theorem isInternal_two {k M : Type u} [CommRing k] [AddCommGroup M] [Module k M]
    (P Q : Submodule k M) (hd : Disjoint P Q) (ht : P ⊔ Q = ⊤) :
    DirectSum.IsInternal (fun n : ℤ => if n = 0 then P else if n = 1 then Q else ⊥) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro i
    by_cases h0 : i = 0
    · subst h0
      have h : (⨆ (j : ℤ) (_ : j ≠ 0),
          (if j = 0 then P else if j = 1 then Q else ⊥ : Submodule k M)) ≤ Q := by
        refine iSup₂_le fun j hj => ?_
        by_cases h1 : j = 1
        · subst h1; simp
        · simp [hj, h1]
      simpa using hd.mono_right h
    · by_cases h1 : i = 1
      · subst h1
        have h : (⨆ (j : ℤ) (_ : j ≠ 1),
            (if j = 0 then P else if j = 1 then Q else ⊥ : Submodule k M)) ≤ P := by
          refine iSup₂_le fun j hj => ?_
          by_cases h0 : j = 0
          · subst h0; simp
          · simp [hj, h0]
        simpa using hd.symm.mono_right h
      · simp [h0, h1]
  · rw [eq_top_iff, ← ht]
    refine sup_le ?_ ?_
    · exact le_trans (by simp) (le_iSup _ (0 : ℤ))
    · exact le_trans (by simp) (le_iSup _ (1 : ℤ))

/-! Degree-zero cycles -/

theorem d_one {k R : Type u} [CommRing k] [Ring R] [Algebra k R] (dR : DGAlg k R) :
    dR.d 1 = 0 := by
  have h := dR.leibniz dR.one_mem (1 : R)
  simpa using h

def Z0 {k R : Type u} [CommRing k] [Ring R] [Algebra k R] (dR : DGAlg k R) :
    Subalgebra k R where
  carrier := {r | r ∈ dR.deg 0 ∧ dR.d r = 0}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simpa using dR.mul_mem ha hb, ?_⟩
    show dR.d (a * b) = 0
    rw [dR.leibniz ha b, ha', hb']
    simp
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, by simp [ha', hb']⟩
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    refine ⟨Submodule.smul_mem _ _ dR.one_mem, ?_⟩
    show dR.d (c • 1) = 0
    rw [map_smul, d_one dR, smul_zero]

theorem mem_Z0 {k R : Type u} [CommRing k] [Ring R] [Algebra k R] (dR : DGAlg k R) (r : R) :
    r ∈ Z0 dR ↔ r ∈ dR.deg 0 ∧ dR.d r = 0 := Iff.rfl

theorem degZero_deg_zero (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A] (a : A) :
    a ∈ (degZero k A).deg 0 := by
  simp [degZero]

theorem degZero_deg_ne (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A] {n : ℤ}
    (hn : n ≠ 0) (a : A) : a ∈ (degZero k A).deg n ↔ a = 0 := by
  simp [degZero, hn]

theorem degZero_d (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A] (a : A) :
    (degZero k A).d a = 0 := rfl

theorem cof_of_llp (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A]
    (H : HasLLPAgainstSurj k A) : IsCofibrant (degZero k A) := by
  intro R S _ _ _ _ dR dS f hf g hg
  obtain ⟨⟨hfdeg, hfd⟩, hsurj, hH0, _⟩ := hf
  have hgZ : ∀ a, g a ∈ Z0 dS := by
    intro a
    refine ⟨hg.1 0 a (degZero_deg_zero k A a), ?_⟩
    have := hg.2 a
    rw [degZero_d, map_zero] at this
    exact this.symm
  let g' : A →ₐ[k] Z0 dS := g.codRestrict _ hgZ
  have hfZ : ∀ r : Z0 dR, (f.comp (Z0 dR).val) r ∈ Z0 dS := by
    intro r
    obtain ⟨h1, h2⟩ := (mem_Z0 dR r.1).1 r.2
    refine ⟨hfdeg 0 r.1 h1, ?_⟩
    show dS.d (f r.1) = 0
    rw [← hfd, h2, map_zero]
  let f' : Z0 dR →ₐ[k] Z0 dS := (f.comp (Z0 dR).val).codRestrict _ hfZ
  have hf' : Function.Surjective f' := by
    rintro ⟨s, hs⟩
    obtain ⟨hs0, hsd⟩ := (mem_Z0 dS s).1 hs
    obtain ⟨r, hr0, hrd, t, ht, hrt⟩ := hH0 0 s hs0 hsd
    obtain ⟨u, hu, hut⟩ := hsurj (0 + 1) t ht
    have hmem : r - dR.d u ∈ Z0 dR := by
      refine ⟨sub_mem hr0 (dR.d_mem hu), ?_⟩
      rw [map_sub, hrd, dR.d_d, sub_zero]
    refine ⟨⟨r - dR.d u, hmem⟩, ?_⟩
    apply Subtype.ext
    show f (r - dR.d u) = s
    rw [map_sub, hfd, hut, hrt, add_sub_cancel_right]
  obtain ⟨h', hh'⟩ := H f' hf' g'
  refine ⟨(Z0 dR).val.comp h', ⟨?_, ?_⟩, ?_⟩
  · intro n a ha
    by_cases hn : n = 0
    · subst hn; exact ((mem_Z0 dR _).1 (h' a).2).1
    · have : a = 0 := (degZero_deg_ne k A hn a).1 ha
      subst this; simp
  · intro a
    rw [degZero_d, map_zero]
    exact ((mem_Z0 dR _).1 (h' a).2).2.symm
  · ext a
    have := congrArg Subtype.val (AlgHom.congr_fun hh' a)
    exact this


/-! The square-zero dg-algebra over a surjection -/

section Tcon

variable {k R S : Type u} [CommRing k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]

def Tsub (f : R →ₐ[k] S) : Subalgebra k (Matrix (Fin 2) (Fin 2) R) where
  carrier := {M | M 1 0 = 0 ∧ M 1 1 = M 0 0 ∧ f (M 0 1) = 0}
  mul_mem' := by
    rintro M N ⟨hM1, hM2, hM3⟩ ⟨hN1, hN2, hN3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hM1, hN1]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hM1, hN1, hM2, hN2]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hM3, hN3]
  add_mem' := by
    rintro M N ⟨hM1, hM2, hM3⟩ ⟨hN1, hN2, hN3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [hM1, hN1]
    · simp [hM2, hN2]
    · simp [hM3, hN3]
  algebraMap_mem' := by
    intro c
    refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.algebraMap_matrix_apply]

variable (f : R →ₐ[k] S)

theorem T10 (M : Tsub f) : M.1 1 0 = 0 := M.2.1
theorem T11 (M : Tsub f) : M.1 1 1 = M.1 0 0 := M.2.2.1
theorem T01 (M : Tsub f) : f (M.1 0 1) = 0 := M.2.2.2

theorem T_ext {M N : Tsub f} (h0 : M.1 0 0 = N.1 0 0) (h1 : M.1 0 1 = N.1 0 1) : M = N := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0
  · exact h1
  · simp [T10]
  · simp [T11, h0]

def mkT (a b : R) (hb : f b = 0) : Tsub f :=
  ⟨!![a, b; 0, a], by refine ⟨?_, ?_, ?_⟩ <;> simp [hb]⟩

@[simp] theorem mkT00 (a b : R) (hb : f b = 0) : (mkT f a b hb).1 0 0 = a := by simp [mkT]
@[simp] theorem mkT01 (a b : R) (hb : f b = 0) : (mkT f a b hb).1 0 1 = b := by simp [mkT]

theorem mul00 (M N : Tsub f) : (M * N).1 0 0 = M.1 0 0 * N.1 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, T10]

theorem mul01 (M N : Tsub f) : (M * N).1 0 1 = M.1 0 0 * N.1 0 1 + M.1 0 1 * N.1 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, T11]

@[simp] theorem mmul00 (M N : Tsub f) : (M.1 * N.1) 0 0 = M.1 0 0 * N.1 0 0 := mul00 f M N
@[simp] theorem mmul01 (M N : Tsub f) :
    (M.1 * N.1) 0 1 = M.1 0 0 * N.1 0 1 + M.1 0 1 * N.1 0 0 := mul01 f M N

def P0 : Submodule k (Tsub f) where
  carrier := {M | M.1 0 1 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at *
    simp [ha]

def P1 : Submodule k (Tsub f) where
  carrier := {M | M.1 0 0 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at *
    simp [ha]

theorem mem_P0 (M : Tsub f) : M ∈ P0 f ↔ M.1 0 1 = 0 := Iff.rfl
theorem mem_P1 (M : Tsub f) : M ∈ P1 f ↔ M.1 0 0 = 0 := Iff.rfl

theorem P_disj : Disjoint (P0 f) (P1 f) := by
  rw [Submodule.disjoint_def]
  intro M h0 h1
  rw [mem_P0] at h0
  rw [mem_P1] at h1
  apply T_ext f <;> simp [h0, h1]

theorem P_sup : P0 f ⊔ P1 f = ⊤ := by
  rw [eq_top_iff]
  intro M _
  have hb : f (M.1 0 1) = 0 := T01 f M
  have h1 : mkT f (M.1 0 0) 0 (by simp) ∈ P0 f := by simp [mem_P0]
  have h2 : mkT f 0 (M.1 0 1) hb ∈ P1 f := by simp [mem_P1]
  have : M = mkT f (M.1 0 0) 0 (by simp) + mkT f 0 (M.1 0 1) hb := by
    apply T_ext f <;> simp
  rw [this]
  exact Submodule.add_mem_sup h1 h2

def dT : Tsub f →ₗ[k] Tsub f where
  toFun M := mkT f (M.1 0 1) 0 (by simp)
  map_add' := by
    intro a b
    apply T_ext f <;> simp
  map_smul' := by
    intro c a
    apply T_ext f <;> simp

@[simp] theorem dT00 (M : Tsub f) : (dT f M).1 0 0 = M.1 0 1 := by simp [dT]
@[simp] theorem dT01 (M : Tsub f) : (dT f M).1 0 1 = 0 := by simp [dT]

def degT (n : ℤ) : Submodule k (Tsub f) := if n = 0 then P0 f else if n = 1 then P1 f else ⊥

theorem degT_zero : degT f 0 = P0 f := by simp [degT]
theorem degT_one : degT f 1 = P1 f := by simp [degT]
theorem degT_other {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) : degT f n = ⊥ := by simp [degT, h0, h1]

theorem degT_cases (n : ℤ) (M : Tsub f) (h : M ∈ degT f n) :
    (n = 0 ∧ M.1 0 1 = 0) ∨ (n = 1 ∧ M.1 0 0 = 0) ∨ M = 0 := by
  by_cases h0 : n = 0
  · subst h0; rw [degT_zero, mem_P0] at h; exact Or.inl ⟨rfl, h⟩
  · by_cases h1 : n = 1
    · subst h1; rw [degT_one, mem_P1] at h; exact Or.inr (Or.inl ⟨rfl, h⟩)
    · rw [degT_other f h0 h1, Submodule.mem_bot] at h; exact Or.inr (Or.inr h)

def dgT : DGAlg k (Tsub f) where
  deg := degT f
  isInternal := isInternal_two (P0 f) (P1 f) (P_disj f) (P_sup f)
  one_mem := by rw [degT_zero, mem_P0]; simp
  mul_mem := by
    intro m n a b ha hb
    rcases degT_cases f m a ha with ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ | rfl
    · rcases degT_cases f n b hb with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩ | rfl
      · rw [add_zero, degT_zero, mem_P0, mul01, ha', hb']; simp
      · rw [zero_add, degT_one, mem_P1, mul00, hb']; simp
      · simp
    · rcases degT_cases f n b hb with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩ | rfl
      · rw [add_zero, degT_one, mem_P1, mul00, ha']; simp
      · have : a * b = 0 := by
          apply T_ext f
          · rw [mul00, ha']; simp
          · rw [mul01, ha', hb']; simp
        rw [this]; exact Submodule.zero_mem _
      · simp
    · simp
  d := dT f
  d_mem := by
    intro n a ha
    rcases degT_cases f (n + 1) a ha with ⟨h, ha'⟩ | ⟨h, ha'⟩ | rfl
    · have hn : n = -1 := by omega
      subst hn
      have : dT f a = 0 := by apply T_ext f <;> simp [ha']
      rw [this]; exact Submodule.zero_mem _
    · have hn : n = 0 := by omega
      subst hn
      rw [degT_zero, mem_P0]; simp
    · simp
  d_d := by
    intro a
    apply T_ext f <;> simp
  leibniz := by
    intro n a ha b
    rcases degT_cases f n a ha with ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ | rfl
    · apply T_ext f
      · simp [ha']
      · simp [ha']
    · apply T_ext f
      · simp [ha']
      · simp [ha']
    · simp [Units.smul_def]

def piT : Tsub f →ₐ[k] R where
  toFun M := M.1 0 0
  map_one' := by simp
  map_mul' := by intro a b; exact mul00 f a b
  map_zero' := by simp
  map_add' := by intro a b; simp
  commutes' := by intro c; simp [Matrix.algebraMap_matrix_apply]

theorem piT_apply (M : Tsub f) : piT f M = M.1 0 0 := rfl

theorem acyc (hf : Function.Surjective f) :
    IsAcyclicFibration (dgT f) (degZero k S) (f.comp (piT f)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro n a ha
    rcases degT_cases f n a (by exact ha) with ⟨rfl, _⟩ | ⟨rfl, ha'⟩ | rfl
    · exact degZero_deg_zero k S _
    · rw [degZero_deg_ne k S one_ne_zero]
      simp [piT_apply, ha']
    · simp
  · intro a
    rw [degZero_d]
    show f ((dT f a).1 0 0) = 0
    rw [dT00]; exact T01 f a
  · intro n s hs
    by_cases hn : n = 0
    · subst hn
      obtain ⟨r, hr⟩ := hf s
      refine ⟨mkT f r 0 (by simp), ?_, ?_⟩
      · show _ ∈ degT f 0
        rw [degT_zero, mem_P0]; simp
      · simp [piT_apply, hr]
    · rw [degZero_deg_ne k S hn] at hs
      subst hs
      exact ⟨0, Submodule.zero_mem _, by simp⟩
  · intro n s hs _
    by_cases hn : n = 0
    · subst hn
      obtain ⟨r, hr⟩ := hf s
      refine ⟨mkT f r 0 (by simp), ?_, ?_, 0, Submodule.zero_mem _, ?_⟩
      · show _ ∈ degT f 0
        rw [degT_zero, mem_P0]; simp
      · show dT f _ = 0
        apply T_ext f <;> simp
      · simp [piT_apply, hr, degZero_d]
    · rw [degZero_deg_ne k S hn] at hs
      subst hs
      exact ⟨0, Submodule.zero_mem _, by simp, 0, Submodule.zero_mem _, by simp⟩
  · intro n r hr hrd ht
    rcases degT_cases f n r (by exact hr) with ⟨rfl, hr'⟩ | ⟨rfl, hr'⟩ | rfl
    · obtain ⟨t, _, ht'⟩ := ht
      rw [degZero_d] at ht'
      have hb : f (r.1 0 0) = 0 := by simpa [piT_apply] using ht'
      refine ⟨mkT f 0 (r.1 0 0) hb, ?_, ?_⟩
      · show _ ∈ degT f (0 + 1)
        rw [zero_add, degT_one, mem_P1]; simp
      · show r = dT f _
        apply T_ext f <;> simp [hr']
    · have hd : (dT f r).1 0 0 = 0 := by
        have : dT f r = 0 := hrd
        rw [this]; simp
      rw [dT00] at hd
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      show r = dT f 0
      rw [map_zero]
      apply T_ext f <;> simp [hr', hd]
    · exact ⟨0, Submodule.zero_mem _, by simp⟩

end Tcon

theorem llp_of_cof (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A]
    (H : IsCofibrant (degZero k A)) : HasLLPAgainstSurj k A := by
  intro R S _ _ _ _ f hf g
  have hg : IsDGHom (degZero k A) (degZero k S) g := by
    refine ⟨?_, ?_⟩
    · intro n a ha
      by_cases hn : n = 0
      · subst hn; exact degZero_deg_zero k S _
      · rw [degZero_deg_ne k A hn] at ha
        subst ha
        simp
    · intro a
      simp [degZero_d]
  obtain ⟨h, _, hh⟩ := H (dgT f) (degZero k S) (f.comp (piT f)) (acyc f hf) g hg
  exact ⟨(piT f).comp h, by rw [← hh]; rfl⟩

theorem conj1 (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A] :
    IsCofibrant (degZero k A) ↔ HasLLPAgainstSurj k A :=
  ⟨llp_of_cof k A, cof_of_llp k A⟩


/-! Conjuncts 2 and 3: polynomial and free algebras lift along surjections -/

theorem llp_poly (k : Type u) [CommRing k] : HasLLPAgainstSurj k (Polynomial k) := by
  intro R S _ _ _ _ f hf g
  obtain ⟨r, hr⟩ := hf (g Polynomial.X)
  refine ⟨Polynomial.aeval r, ?_⟩
  apply Polynomial.algHom_ext
  simp [hr]

theorem llp_free (k : Type u) [CommRing k] (α : Type u) :
    HasLLPAgainstSurj k (FreeAlgebra k α) := by
  intro R S _ _ _ _ f hf g
  choose r hr using fun a : α => hf (g (FreeAlgebra.ι k a))
  refine ⟨FreeAlgebra.lift k r, ?_⟩
  apply FreeAlgebra.hom_ext
  funext a
  simp [hr]

/-! Conjunct 4: the tensor product -/

noncomputable def tensorIso (k : Type u) [CommRing k] :
    Polynomial k ⊗[k] Polynomial k ≃ₐ[k] MvPolynomial (Fin 2) k :=
  ((polyEquivTensor k (Polynomial k)).symm.trans
    (Polynomial.mapAlgEquiv ((MvPolynomial.finSuccEquiv k 0).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv k (Fin 0)))).symm)).trans
    (MvPolynomial.finSuccEquiv k 1).symm

/-! Conjunct 5: an explicit surjection with no lift -/

section Counter

variable (k : Type u) [CommRing k]

/-- The algebra of matrices `a I + b E01 + c E12 + e E02`. -/
def R4 : Subalgebra k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {M | M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0}
  mul_mem' := by
    rintro M N ⟨hM1, hM2, hM3, hM4, hM5⟩ ⟨hN1, hN2, hN3, hN4, hN5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hM1, hM2, hM3, hM4, hM5, hN1, hN2, hN3, hN4, hN5]
  add_mem' := by
    rintro M N ⟨hM1, hM2, hM3, hM4, hM5⟩ ⟨hN1, hN2, hN3, hN4, hN5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hM1, hM2, hM3, hM4, hM5, hN1, hN2, hN3, hN4, hN5]
  algebraMap_mem' := by
    intro c
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.algebraMap_matrix_apply]

/-- The commutative target `k ⊕ k b ⊕ k c` with `b, c` of square zero product. -/
abbrev S3 := TrivSqZeroExt k (k × k)

theorem R4_10 (M : R4 k) : M.1 1 0 = 0 := M.2.1
theorem R4_20 (M : R4 k) : M.1 2 0 = 0 := M.2.2.1
theorem R4_21 (M : R4 k) : M.1 2 1 = 0 := M.2.2.2.1
theorem R4_11 (M : R4 k) : M.1 1 1 = M.1 0 0 := M.2.2.2.2.1
theorem R4_22 (M : R4 k) : M.1 2 2 = M.1 0 0 := M.2.2.2.2.2

def fR : R4 k →ₐ[k] S3 k where
  toFun M := TrivSqZeroExt.inl (M.1 0 0) + TrivSqZeroExt.inr (M.1 0 1, M.1 1 2)
  map_one' := by
    ext <;> simp
  map_mul' := by
    intro M N
    ext
    · simp [Matrix.mul_apply, Fin.sum_univ_three, R4_10, R4_20]
    · simp [Matrix.mul_apply, Fin.sum_univ_three, R4_10, R4_20, R4_21, R4_11, R4_22]
    · simp [Matrix.mul_apply, Fin.sum_univ_three, R4_10, R4_20, R4_21, R4_11, R4_22]
  map_zero' := by
    ext <;> simp
  map_add' := by
    intro M N
    ext <;> simp
  commutes' := by
    intro c
    ext <;> simp [Matrix.algebraMap_matrix_apply, TrivSqZeroExt.algebraMap_eq_inl]

theorem fR_fst (M : R4 k) : (fR k M).fst = M.1 0 0 := by simp [fR]
theorem fR_snd1 (M : R4 k) : (fR k M).snd.1 = M.1 0 1 := by simp [fR]
theorem fR_snd2 (M : R4 k) : (fR k M).snd.2 = M.1 1 2 := by simp [fR]

theorem fR_surj : Function.Surjective (fR k) := by
  intro x
  refine ⟨⟨!![x.fst, x.snd.1, 0; 0, x.fst, x.snd.2; 0, 0, x.fst], ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
  · ext <;> simp [fR_fst, fR_snd1, fR_snd2]

noncomputable def gR : MvPolynomial (Fin 2) k →ₐ[k] S3 k :=
  MvPolynomial.aeval ![TrivSqZeroExt.inr (1, 0), TrivSqZeroExt.inr (0, 1)]

theorem not_llp [Nontrivial k] : ¬ HasLLPAgainstSurj k (MvPolynomial (Fin 2) k) := by
  intro H
  obtain ⟨h, hh⟩ := H (fR k) (fR_surj k) (gR k)
  set M := h (MvPolynomial.X 0)
  set N := h (MvPolynomial.X 1)
  have hcomm : M * N = N * M := by
    simp only [M, N, ← map_mul, mul_comm]
  have hM : fR k M = TrivSqZeroExt.inr (1, 0) := by
    simp only [M]
    rw [← AlgHom.comp_apply, hh]
    simp [gR]
  have hN : fR k N = TrivSqZeroExt.inr (0, 1) := by
    simp only [N]
    rw [← AlgHom.comp_apply, hh]
    simp [gR]
  have hM00 : M.1 0 0 = 0 := by simpa [fR_fst] using congrArg TrivSqZeroExt.fst hM
  have hM01 : M.1 0 1 = 1 := by
    simpa [fR_snd1] using congrArg (fun x => (TrivSqZeroExt.snd x).1) hM
  have hM12 : M.1 1 2 = 0 := by
    simpa [fR_snd2] using congrArg (fun x => (TrivSqZeroExt.snd x).2) hM
  have hN00 : N.1 0 0 = 0 := by simpa [fR_fst] using congrArg TrivSqZeroExt.fst hN
  have hN01 : N.1 0 1 = 0 := by
    simpa [fR_snd1] using congrArg (fun x => (TrivSqZeroExt.snd x).1) hN
  have hN12 : N.1 1 2 = 1 := by
    simpa [fR_snd2] using congrArg (fun x => (TrivSqZeroExt.snd x).2) hN
  have e := congrArg (fun X : R4 k => X.1 0 2) hcomm
  simp [Matrix.mul_apply, Fin.sum_univ_three, R4_22, hM00, hM01, hM12, hN00, hN01, hN12] at e

end Counter

/-! Conjunct 8: lifting along surjections of commutative algebras -/

theorem comm_llp (k : Type u) [CommRing k] : HasCommLLPAgainstSurj k (MvPolynomial (Fin 2) k) := by
  intro R S _ _ _ _ f hf g
  choose r hr using fun i : Fin 2 => hf (g (MvPolynomial.X i))
  refine ⟨MvPolynomial.aeval r, ?_⟩
  apply MvPolynomial.algHom_ext
  intro i
  simp [hr]

theorem llp_of_equiv (k : Type u) [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (e : A ≃ₐ[k] B) (H : HasLLPAgainstSurj k A) : HasLLPAgainstSurj k B := by
  intro R S _ _ _ _ f hf g
  obtain ⟨h, hh⟩ := H f hf (g.comp e.toAlgHom)
  refine ⟨h.comp e.symm.toAlgHom, ?_⟩
  ext b
  have := AlgHom.congr_fun hh (e.symm b)
  simpa using this

theorem aux : ∀ (k : Type u) [CommRing k] [Nontrivial k],
      (∀ (A : Type u) [Ring A] [Algebra k A],
        IsCofibrant (degZero k A) ↔ HasLLPAgainstSurj k A) ∧
      IsCofibrant (degZero k (Polynomial k)) ∧
      (∀ α : Type u, IsCofibrant (degZero k (FreeAlgebra k α))) ∧
      Nonempty (Polynomial k ⊗[k] Polynomial k ≃ₐ[k] MvPolynomial (Fin 2) k) ∧
      ¬ HasLLPAgainstSurj k (MvPolynomial (Fin 2) k) ∧
      ¬ IsCofibrant (degZero k (MvPolynomial (Fin 2) k)) ∧
      ¬ IsCofibrant (degZero k (Polynomial k ⊗[k] Polynomial k)) ∧
      HasCommLLPAgainstSurj k (MvPolynomial (Fin 2) k) := by
  intro k _ _
  refine ⟨fun A _ _ => conj1 k A, cof_of_llp k _ (llp_poly k),
    fun α => cof_of_llp k _ (llp_free k α), ⟨tensorIso k⟩, not_llp k, ?_, ?_, comm_llp k⟩
  · intro hc
    exact not_llp k (llp_of_cof k _ hc)
  · intro hc
    exact not_llp k (llp_of_equiv k (tensorIso k) (llp_of_cof k _ hc))

end OMA.W3052

theorem OMA.solution : type_of% @OMA.S_mo_198948.main := OMA.W3052.aux
