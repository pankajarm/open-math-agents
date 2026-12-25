import OMAStatements.S_mo_171819
import Mathlib

namespace OMA_H_S

open CategoryTheory Polynomial Abelian

universe w' w v u

section
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{w}]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]

lemma comp_nsmul_id (G : Sheaf J AddCommGrpCat.{w}) (m n : ℕ) (a : Sheaf.H G n) :
    a.comp (Ext.mk₀ (m • 𝟙 G)) (add_zero n) = m • a := by
  have : Ext.mk₀ (m • 𝟙 G) = m • Ext.mk₀ (𝟙 G) := by
    exact map_nsmul (Ext.addEquiv₀.symm) m (𝟙 G)
  rw [this]
  have := map_nsmul (AddMonoidHom.mk' (fun b : Ext G G 0 => a.comp b (add_zero n)) (fun b c => by simp)) m (Ext.mk₀ (𝟙 G))
  simpa using this

lemma crit (M G : Sheaf J AddCommGrpCat.{w}) (m : ℕ)
      (i : M ⟶ G) (h : i ≫ (m • 𝟙 G) = 0) (hS : (ShortComplex.mk i (m • 𝟙 G) h).ShortExact) :
    Subsingleton (Sheaf.H M 2) ↔
        (∀ a : Sheaf.H G 1, ∃ b, m • b = a) ∧ ∀ a : Sheaf.H G 2, m • a = 0 → a = 0 := by
  constructor
  · intro hM
    constructor
    · intro a
      obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ _ hS a (rfl : 1 + 1 = 2)
        (@Subsingleton.elim (Sheaf.H M 2) hM _ _)
      exact ⟨b, (comp_nsmul_id G m 1 b).symm.trans hb⟩
    · intro a ha
      obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₂ _ hS a
        ((comp_nsmul_id G m 2 a).trans ha)
      have : b = 0 := @Subsingleton.elim (Sheaf.H M 2) hM _ _
      rw [← hb, this, Ext.zero_comp]
  · rintro ⟨h1, h2⟩
    refine subsingleton_of_forall_eq 0 fun c => ?_
    have hc : c.comp (Ext.mk₀ i) (add_zero 2) = 0 := by
      apply h2
      rw [← comp_nsmul_id]
      rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, h, Ext.mk₀_zero, Ext.comp_zero]
    obtain ⟨d, hd⟩ := Ext.covariant_sequence_exact₁ _ hS c hc (rfl : 1 + 1 = 2)
    obtain ⟨b, hb⟩ := h1 d
    rw [← hd, ← hb, ← comp_nsmul_id]
    change (b.comp (Ext.mk₀ (m • 𝟙 G)) (add_zero 1)).comp hS.extClass rfl = 0
    rw [Ext.comp_assoc_of_second_deg_zero]
    have := hS.comp_extClass
    simp only at this
    rw [this, Ext.comp_zero]

lemma three (F : ℕ → Sheaf J AddCommGrpCat.{w})
    (hF : ∀ n, 1 ≤ n → ∃ (f : F 1 ⟶ F (n + 1)) (g : F (n + 1) ⟶ F n) (h : f ≫ g = 0),
        (ShortComplex.mk f g h).ShortExact)
    (h3 : Subsingleton (Sheaf.H (F 1) 3)) (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (Sheaf.H (F n) 2) ↔ Subsingleton (Sheaf.H (F 1) 2) := by
  -- surjectivity H^2(F (n+1)) → H^2(F n)
  have surj : ∀ n, 1 ≤ n → Subsingleton (Sheaf.H (F (n+1)) 2) → Subsingleton (Sheaf.H (F n) 2) := by
    intro n hn hs
    obtain ⟨f, g, h, hS⟩ := hF n hn
    refine subsingleton_of_forall_eq 0 fun c => ?_
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ _ hS c (rfl : 2 + 1 = 3)
      (@Subsingleton.elim (Sheaf.H (F 1) 3) h3 _ _)
    have : b = 0 := @Subsingleton.elim (Sheaf.H (F (n+1)) 2) hs _ _
    rw [← hb, this, Ext.zero_comp]
  have up : Subsingleton (Sheaf.H (F 1) 2) → ∀ n, 1 ≤ n → Subsingleton (Sheaf.H (F n) 2) := by
    intro h1 n hn
    induction n, hn using Nat.le_induction with
    | base => exact h1
    | succ n hn ih =>
      obtain ⟨f, g, h, hS⟩ := hF n hn
      refine subsingleton_of_forall_eq 0 fun c => ?_
      obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₂ _ hS c
        (@Subsingleton.elim (Sheaf.H (F n) 2) ih _ _)
      have : b = 0 := @Subsingleton.elim (Sheaf.H (F 1) 2) h1 _ _
      rw [← hb, this, Ext.zero_comp]
  refine ⟨fun hs => ?_, fun h1 => up h1 n hn⟩
  induction n, hn using Nat.le_induction with
  | base => exact hs
  | succ n hn ih => exact ih (surj n hn hs)

end

def T {S : Type*} [CommRing S] (l : ℕ) (c : S) : Matrix (Fin l) (Fin l) S :=
  Matrix.of fun i j => if (i:ℕ) = j+1 then 1 else if (j:ℕ)+1 = l ∧ (i:ℕ) = 0 then c else 0

lemma T_map {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') (l : ℕ) (c : S) :
    f.mapMatrix (T l c) = T l (f c) := by
  ext i j
  simp only [T, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma det_map {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') (l : ℕ) (c : S) (v : Fin l → S) :
    f (∑ i, v i • T l c ^ (i:ℕ)).det = (∑ i, f (v i) • T l (f c) ^ (i:ℕ)).det := by
  rw [RingHom.map_det, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← T_map, ← map_pow]
  ext a b
  simp [Matrix.map_apply]

lemma norm_det {S : Type*} [CommRing S] [Nontrivial S] (l : ℕ) (hl : 0 < l) (c : S) :
    ∃ B : Module.Basis (Fin l) S (AdjoinRoot (X ^ l - C c)),
      (∀ i, B i = AdjoinRoot.root _ ^ (i:ℕ)) ∧
      ∀ v : Fin l → S, Algebra.norm S (∑ i, v i • B i) = (∑ i, v i • T l c ^ (i:ℕ)).det := by
  have hm : (X ^ l - C c).Monic := monic_X_pow_sub_C _ (by omega)
  have hd : (AdjoinRoot.powerBasis' hm).dim = l := by
    simp [AdjoinRoot.powerBasis'_dim]
  let B := (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hd)
  have hB : ∀ i, B i = AdjoinRoot.root _ ^ (i:ℕ) := by
    intro i
    simp only [B, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    simp
  refine ⟨B, hB, fun v => ?_⟩
  have hr : Algebra.leftMulMatrix B (AdjoinRoot.root (X ^ l - C c)) = T l c := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, hB, ← pow_succ']
    simp only [T, Matrix.of_apply]
    by_cases hj : (j:ℕ)+1 < l
    · have : AdjoinRoot.root (X ^ l - C c) ^ ((j:ℕ)+1) = B ⟨j+1, hj⟩ := by rw [hB]
      rw [this, B.repr_self, Finsupp.single_apply]
      have e : (⟨j+1, hj⟩ : Fin l) = i ↔ (i:ℕ) = j+1 := by
        rw [Fin.ext_iff]; exact eq_comm
      simp only [e]
      split_ifs <;> first | rfl | omega
    · have hj' : (j:ℕ)+1 = l := by omega
      have h0 : AdjoinRoot.root (X ^ l - C c) ^ l = c • B ⟨0, hl⟩ := by
        have := AdjoinRoot.eval₂_root (X ^ l - C c)
        rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
        rw [this, hB, Algebra.smul_def, pow_zero, mul_one, AdjoinRoot.algebraMap_eq]
      rw [hj', h0, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
      have e : (⟨0, hl⟩ : Fin l) = i ↔ (i:ℕ) = 0 := by
        rw [Fin.ext_iff]; exact eq_comm
      have ne : ¬ (i:ℕ) = l := by omega
      simp only [e, ne, if_false, true_and, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Algebra.norm_eq_matrix_det B, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hB, map_pow, hr]

lemma four (k : Type) [Field k] (l : ℕ) (hl : 2 ≤ l)
    (a : AdjoinRoot (X ^ l - C (OMA.S_mo_171819.x k))) :
    Algebra.norm (OMA.S_mo_171819.K k) a ≠ OMA.S_mo_171819.y k := by
  intro hN
  let F := RatFunc k
  have hl0 : 0 < l := by omega
  have hirr : Irreducible (X ^ l - C (RatFunc.X : F)) := by
    let q : (k[X])[X] := X ^ l - C X
    have hq : q.Monic := monic_X_pow_sub_C _ (by omega)
    have hqd : q.natDegree = l := natDegree_X_pow_sub_C
    have hP : (Ideal.span {(X : k[X])}).IsPrime :=
      (Ideal.span_singleton_prime X_ne_zero).2 prime_X
    have hi : Irreducible q := by
      apply irreducible_of_eisenstein_criterion hP
      · rw [hq.leadingCoeff, Ideal.mem_span_singleton]
        exact fun h => not_isUnit_X (isUnit_of_dvd_one h)
      · intro n hn
        rw [degree_eq_natDegree hq.ne_zero, hqd] at hn
        have hn' : n < l := by exact_mod_cast hn
        rw [Ideal.mem_span_singleton]
        simp only [q, coeff_sub, coeff_X_pow, coeff_C, if_neg hn'.ne]
        split_ifs <;> simp
      · rw [degree_eq_natDegree hq.ne_zero, hqd]; exact_mod_cast hl0
      · have : q.coeff 0 = -X := by
          simp only [q, coeff_sub, coeff_X_pow, coeff_C, if_neg hl0.ne, if_true, zero_sub]
        rw [this, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg]
        intro h
        have := natDegree_le_of_dvd h X_ne_zero
        rw [natDegree_X_pow, natDegree_X] at this
        omega
      · exact hq.isPrimitive
    have := (hq.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hi
    simpa [q, F, RatFunc.algebraMap_X] using this
  have key : ∀ n, ∀ d : F[X], d.natDegree = n → d ≠ 0 → ∀ w : Fin l → F[X],
      (∑ i, w i • T l (C (RatFunc.X : F)) ^ (i:ℕ)).det = d ^ l * X → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hdn hd w hw
      by_cases h : ∀ i, X ∣ w i
      · choose w' hw' using h
        have e : (∑ i, w i • T l (C (RatFunc.X : F)) ^ (i:ℕ))
            = (X : F[X]) • ∑ i, w' i • T l (C (RatFunc.X : F)) ^ (i:ℕ) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hw' i, mul_smul]
        rw [e, Matrix.det_smul, Fintype.card_fin] at hw
        have hXd : X ∣ d := by
          apply prime_X.dvd_of_dvd_pow (n := l)
          have h2 : (X:F[X])^2 ∣ d ^ l * X := by
            rw [← hw]; exact Dvd.dvd.mul_right (pow_dvd_pow _ hl) _
          rw [pow_two] at h2
          exact (mul_dvd_mul_iff_right X_ne_zero).1 h2
        obtain ⟨d', rfl⟩ := hXd
        have hd' : d' ≠ 0 := right_ne_zero_of_mul hd
        rw [mul_pow, mul_assoc] at hw
        have := mul_left_cancel₀ (pow_ne_zero l X_ne_zero) hw
        rw [natDegree_X_mul hd'] at hdn
        exact ih d'.natDegree (by omega) d' rfl hd' w' this
      · have h0 := congrArg (evalRingHom (0:F)) hw
        rw [det_map] at h0
        simp only [coe_evalRingHom, eval_C, eval_mul, eval_X, mul_zero] at h0
        obtain ⟨B, _, hB⟩ := norm_det l hl0 (RatFunc.X : F)
        rw [← hB] at h0
        have : Fact (Irreducible (X ^ l - C (RatFunc.X : F))) := ⟨hirr⟩
        have : Module.Finite F (AdjoinRoot (X ^ l - C (RatFunc.X : F))) := Module.Finite.of_basis B
        rw [Algebra.norm_eq_zero_iff] at h0
        have := Fintype.linearIndependent_iff.1 B.linearIndependent _ h0
        exact h fun i => X_dvd_iff.2 (by rw [coeff_zero_eq_eval_zero]; exact this i)
  obtain ⟨B, _, hB⟩ := norm_det l hl0 (OMA.S_mo_171819.x k)
  rw [← B.sum_repr a, hB] at hN
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors F[X])
    (fun i => B.repr a i)
  choose w hw using hd
  have hd0 : (d : F[X]) ≠ 0 := nonZeroDivisors.coe_ne_zero d
  refine key _ (d : F[X]) rfl hd0 w ?_
  apply IsFractionRing.injective F[X] (RatFunc F)
  rw [det_map]
  have hx : algebraMap F[X] (RatFunc F) (C RatFunc.X) = OMA.S_mo_171819.x k :=
    RatFunc.algebraMap_C _
  have e : (∑ i, algebraMap F[X] (RatFunc F) (w i) • T l (OMA.S_mo_171819.x k) ^ (i:ℕ))
      = algebraMap F[X] (RatFunc F) d • ∑ i, B.repr a i • T l (OMA.S_mo_171819.x k) ^ (i:ℕ) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hw i, Algebra.smul_def (d:F[X]), mul_smul]
  rw [hx, e, Matrix.det_smul, Fintype.card_fin, hN, map_mul, map_pow, RatFunc.algebraMap_X]
  rfl

end OMA_H_S

open OMA_H_S CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_171819.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ J _ _ M G m i h hS
    refine ⟨crit M G m i h hS, ?_⟩
    intro C' _ J' _ _ G' res hres ⟨a, ha, ha'⟩ hM
    have := ((crit M G m i h hS).1 hM).2 (res a) (by rw [← map_nsmul, ha', map_zero])
    exact ha (hres (this.trans (map_zero res).symm))
  · intro C _ J _ _ F hF h3 n hn
    exact three F hF h3 n hn
  · intro k _ l hl a
    exact four k l hl a
