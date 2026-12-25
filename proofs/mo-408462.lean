import OMAStatements.S_mo_408462
import Mathlib

namespace OMA_H_S
open scoped TensorProduct
open OMA.S_mo_408462

abbrev C (K : Type) [Field K] := (ℕ → Fin 2) → K

def split (K : Type) [Field K] : (Fin 2 → C K) ≃ₗ[K] C K where
  toFun f x := f (x 0) (fun n => x (n+1))
  invFun g j y := g (fun n => Nat.casesOn n j y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := rfl
  right_inv g := by
    funext x
    show g _ = g x
    congr 1
    funext n
    cases n <;> rfl

noncomputable def θ (K : Type) [Field K] :
    M K ⊗[K] Module.End K (C K) ≃ₐ[K] Module.End K (C K) :=
  (Algebra.TensorProduct.comm K (M K) (Module.End K (C K))).trans
    ((matrixEquivTensor (Fin 2) K (Module.End K (C K))).symm.trans
      ((endVecAlgEquivMatrixEnd (Fin 2) K K (C K)).symm.trans ((split K).conjAlgEquiv K)))

noncomputable def F (K : Type) [Field K] : ℕ → Subalgebra K (Module.End K (C K))
  | 0 => ⊥
  | k+1 => ((θ K).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K (M K)) (F K k).val)).range

lemma range_mono {K A B : Type} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (f : M K ⊗[K] A →ₐ[K] B) (S T : Subalgebra K A) (h : S ≤ T) :
    (f.comp (Algebra.TensorProduct.map (AlgHom.id K (M K)) S.val)).range ≤
    (f.comp (Algebra.TensorProduct.map (AlgHom.id K (M K)) T.val)).range := by
  have : Algebra.TensorProduct.map (AlgHom.id K (M K)) S.val =
      (Algebra.TensorProduct.map (AlgHom.id K (M K)) T.val).comp
        (Algebra.TensorProduct.map (AlgHom.id K (M K)) (Subalgebra.inclusion h)) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp
  rw [this]
  rintro x ⟨y, rfl⟩
  exact ⟨Algebra.TensorProduct.map (AlgHom.id K (M K)) (Subalgebra.inclusion h) y, rfl⟩

lemma F_mono (K : Type) [Field K] : Monotone (F K) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => exact bot_le
  | succ k ih => exact range_mono (θ K).toAlgHom _ _ ih

lemma gen (K : Type) [Field K] (R : Type) [Ring R] [Algebra K R]
    (ι : R →ₐ[K] Module.End K (C K)) (ιinj : Function.Injective ι)
    (hF : ∀ k x, x ∈ F K k → ∃ r, ι r = x) (hmem : ∀ r, ∃ k, ι r ∈ F K k) [Nontrivial R] :
    ∃ φ : M K ⊗[K] R ≃ₐ[K] R, IsInfinitePower φ := by
  let f : M K ⊗[K] R →ₐ[K] Module.End K (C K) :=
    (θ K).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id K (M K)) ι)
  have finj : Function.Injective f := by
    refine (θ K).injective.comp ?_
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := M K) ι.toLinearMap
      ιinj
  have hfr : f.range = ι.range := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y, rfl⟩ := (AlgHom.mem_range f).1 hx
      clear hx
      induction y using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | tmul m r =>
        obtain ⟨k, hk⟩ := hmem r
        have : θ K (m ⊗ₜ ι r) ∈ F K (k+1) := ⟨m ⊗ₜ ⟨ι r, hk⟩, rfl⟩
        exact (AlgHom.mem_range ι).2 (hF _ _ this)
    · intro x hx
      obtain ⟨r, rfl⟩ := (AlgHom.mem_range ι).1 hx
      obtain ⟨k, hk⟩ := hmem r
      have : ι r ∈ F K (k+1) := F_mono K (Nat.le_succ k) hk
      have h2 : F K k ≤ ι.range := fun z hz => (AlgHom.mem_range ι).2 (hF k z hz)
      have h3 : F K (k+1) ≤ f.range := by
        rintro z ⟨y, rfl⟩
        induction y using TensorProduct.induction_on with
        | zero => rw [map_zero]; exact zero_mem _
        | add a b ha hb => rw [map_add]; exact add_mem ha hb
        | tmul m s =>
          obtain ⟨t, ht⟩ := hF k s.1 s.2
          refine (AlgHom.mem_range f).2 ⟨m ⊗ₜ t, ?_⟩
          change θ K (m ⊗ₜ ι t) = θ K (m ⊗ₜ s.1)
          rw [ht]
      exact h3 this
  let φ : M K ⊗[K] R ≃ₐ[K] R :=
    (AlgEquiv.ofInjective f finj).trans ((Subalgebra.equivOfEq _ _ hfr).trans
      (AlgEquiv.ofInjective ι ιinj).symm)
  have hφ : ∀ y, ι (φ y) = f y := by
    intro y
    have := (AlgEquiv.ofInjective ι ιinj).apply_symm_apply
      (Subalgebra.equivOfEq _ _ hfr (AlgEquiv.ofInjective f finj y))
    exact congrArg Subtype.val this
  have hp : ∀ k, (finitePower φ k).map ι = F K k := by
    intro k
    induction k with
    | zero => exact Algebra.map_bot ι
    | succ k ih =>
      have h1 : (finitePower φ (k+1)).map ι =
          (f.comp (Algebra.TensorProduct.map (AlgHom.id K (M K)) (finitePower φ k).val)).range := by
        show (AlgHom.range _).map ι = _
        rw [← AlgHom.range_comp]
        congr 1
        apply AlgHom.ext
        intro y
        exact hφ _
      rw [h1]
      apply le_antisymm
      · rintro x ⟨y, rfl⟩
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => rw [map_add]; exact add_mem ha hb
        | tmul m r =>
          have : ι r.1 ∈ F K k := ih ▸ ⟨r.1, r.2, rfl⟩
          exact ⟨m ⊗ₜ ⟨_, this⟩, rfl⟩
      · rintro x ⟨y, rfl⟩
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => rw [map_add]; exact add_mem ha hb
        | tmul m r =>
          have : r.1 ∈ (finitePower φ k).map ι := by
            rw [ih]; exact r.2
          obtain ⟨s, hs, hsr⟩ := this
          refine ⟨m ⊗ₜ ⟨s, hs⟩, ?_⟩
          change θ K (m ⊗ₜ (ι s)) = θ K (m ⊗ₜ r.1)
          exact congrArg (fun z => θ K (m ⊗ₜ[K] z)) hsr
  refine ⟨φ, ?_⟩
  intro x
  obtain ⟨k, hk⟩ := hmem x
  rw [← hp k] at hk
  obtain ⟨s, hs, hsx⟩ := hk
  have : s = x := ιinj hsx
  exact ⟨k, this ▸ hs⟩

lemma exR (K : Type) [Field K] :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra K R) (φ : M K ⊗[K] R ≃ₐ[K] R),
      Nontrivial R ∧ IsInfinitePower φ := by
  let R : Subalgebra K (Module.End K (C K)) := ⨆ k, F K k
  have hF : ∀ k, F K k ≤ R := fun k => le_iSup (F K) k
  have hmem : ∀ x, x ∈ R → ∃ k, x ∈ F K k := by
    intro x hx
    have : (R : Set (Module.End K (C K))) = ⋃ k, (F K k : Set _) :=
      Subalgebra.coe_iSup_of_directed (F_mono K).directed_le
    have hx' : x ∈ (R : Set (Module.End K (C K))) := hx
    rw [this] at hx'
    simpa using hx'
  have hn : Nontrivial (C K) := inferInstance
  have : Nontrivial R := inferInstance
  obtain ⟨φ, h⟩ := gen K R R.val Subtype.val_injective
    (fun k x hx => ⟨⟨x, hF k hx⟩, rfl⟩) (fun r => hmem r.1 r.2)
  exact ⟨R, inferInstance, inferInstance, φ, this, h⟩

section
variable {K R : Type} [Field K] [Ring R] [Algebra K R] (φ : M K ⊗[K] R ≃ₐ[K] R)

lemma fp_mono : Monotone (finitePower φ) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => exact bot_le
  | succ k ih => exact range_mono φ.toAlgHom _ _ ih

noncomputable def σ : R →ₐ[K] R := φ.toAlgHom.comp Algebra.TensorProduct.includeRight

noncomputable def σn : ℕ → (R →ₐ[K] R)
  | 0 => AlgHom.id K R
  | k+1 => (σ φ).comp (σn k)

noncomputable def fpEquiv (k : ℕ) : (M K ⊗[K] finitePower φ k) ≃ₐ[K] finitePower φ (k+1) :=
  AlgEquiv.ofInjective (φ.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K (M K)) (finitePower φ k).val))
    (φ.injective.comp (Module.Flat.lTensor_preserves_injective_linearMap (M := M K)
      (finitePower φ k).val.toLinearMap Subtype.val_injective))

lemma exμ [Nontrivial R] (k : ℕ) : ∃ μ : finitePower φ k ⊗[K] R ≃ₐ[K] R,
    ∀ a r, μ (a ⊗ₜ r) = (a : R) * σn φ k r := by
  induction k with
  | zero =>
    let b : finitePower φ 0 ≃ₐ[K] K := Algebra.botEquiv K R
    refine ⟨(Algebra.TensorProduct.congr b AlgEquiv.refl).trans (Algebra.TensorProduct.lid K R), ?_⟩
    intro a r
    have ha : (a : R) = algebraMap K R (b a) := by
      have h := b.symm_apply_apply a
      conv_lhs => rw [← h]
      have : b.symm (b a) = algebraMap K (finitePower φ 0) (b a) := b.symm.commutes _
      rw [this]
      rfl
    change (b a) • r = (a:R) * r
    rw [ha, Algebra.smul_def]
  | succ k ih =>
    obtain ⟨μ, hμ⟩ := ih
    refine ⟨(Algebra.TensorProduct.congr (fpEquiv φ k).symm AlgEquiv.refl).trans
      ((Algebra.TensorProduct.assoc K K K (M K) (finitePower φ k) R).trans
        ((Algebra.TensorProduct.congr AlgEquiv.refl μ).trans φ)), ?_⟩
    intro a r
    obtain ⟨y, rfl⟩ := (fpEquiv φ k).surjective a
    simp only [AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, AlgEquiv.coe_refl, AlgEquiv.coe_algHom, AlgEquiv.symm_apply_apply, id_eq]
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv =>
      simp only [TensorProduct.add_tmul, map_add, hu, hv, AddMemClass.coe_add, add_mul]
    | tmul m b =>
      have h1 : ((fpEquiv φ k (m ⊗ₜ b) : finitePower φ (k+1)) : R) = φ (m ⊗ₜ (b:R)) := rfl
      have h2 : σn φ (k+1) r = φ (1 ⊗ₜ σn φ k r) := rfl
      rw [h1, h2, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      simp [hμ]

end

lemma cr (K A R : Type) [Field K] [Ring A] [Algebra K A] [Ring R] [Algebra K R]
    (hZ : Subalgebra.center K A = ⊥) (w : A ⊗[K] R)
    (hw : ∀ a : A, (a ⊗ₜ[K] (1:R)) * w = w * (a ⊗ₜ 1)) : ∃ r : R, (1:A) ⊗ₜ[K] r = w := by
  have hw' : w ∈ Subalgebra.centralizer K
      ((Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] R).range : Set (A ⊗[K] R)) := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨a, rfl⟩
    exact hw a
  rw [Subalgebra.centralizer_coe_range_includeLeft_eq_center_tensorProduct K A R, hZ] at hw'
  obtain ⟨t, ht⟩ := (AlgHom.mem_range _).1 hw'
  rw [← ht]
  clear ht hw hw'
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [TensorProduct.tmul_zero, map_zero]⟩
  | add u v hu hv =>
    obtain ⟨r, hr⟩ := hu
    obtain ⟨s, hs⟩ := hv
    exact ⟨r + s, by rw [TensorProduct.tmul_add, hr, hs, map_add]⟩
  | tmul c r =>
    obtain ⟨d, hd⟩ := Algebra.mem_bot.1 c.2
    refine ⟨d • r, ?_⟩
    change _ = (c : A) ⊗ₜ[K] r
    rw [← hd, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

end OMA_H_S

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_408462.main := by
  intro K _
  refine ⟨OMA_H_S.exR K, ?_⟩
  intro R _ _ φ hφ N _ _ _ hZ e
  have : Nontrivial R := by
    rcases subsingleton_or_nontrivial R with h | h
    · exfalso
      have : Subsingleton (N ⊗[K] R) := by
        refine subsingleton_of_forall_eq 0 (fun y => ?_)
        induction y using TensorProduct.induction_on with
        | zero => rfl
        | add a b ha hb => rw [ha, hb, add_zero]
        | tmul n r => rw [Subsingleton.elim r 0, TensorProduct.tmul_zero]
      have : Subsingleton N := e.toEquiv.subsingleton
      exact false_of_nontrivial_of_subsingleton N
    · exact h
  have eM : N ⊗[K] OMA.S_mo_408462.M K ≃ₐ[K] N :=
    (Algebra.TensorProduct.congr e AlgEquiv.refl).trans
      ((Algebra.TensorProduct.assoc K K K N R (OMA.S_mo_408462.M K)).trans
        ((Algebra.TensorProduct.congr AlgEquiv.refl
          ((Algebra.TensorProduct.comm K R (OMA.S_mo_408462.M K)).trans φ)).trans e.symm))
  have eF : ∀ k, Nonempty (N ⊗[K] OMA.S_mo_408462.finitePower φ k ≃ₐ[K] N) := by
    intro k
    induction k with
    | zero =>
      exact ⟨(Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.botEquiv K R)).trans
        (Algebra.TensorProduct.rid K K N)⟩
    | succ k ih =>
      obtain ⟨g⟩ := ih
      exact ⟨(Algebra.TensorProduct.congr AlgEquiv.refl (OMA_H_S.fpEquiv φ k).symm).trans
        ((Algebra.TensorProduct.assoc K K K N (OMA.S_mo_408462.M K)
          (OMA.S_mo_408462.finitePower φ k)).symm.trans
          ((Algebra.TensorProduct.congr eM AlgEquiv.refl).trans g))⟩
  let j : ∀ k, N ⊗[K] OMA.S_mo_408462.finitePower φ k →ₐ[K] N := fun k =>
    e.symm.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id K N)
      (OMA.S_mo_408462.finitePower φ k).val)
  have jinj : ∀ k, Function.Injective (j k) := fun k =>
    e.symm.injective.comp (Module.Flat.lTensor_preserves_injective_linearMap (M := N)
      (OMA.S_mo_408462.finitePower φ k).val.toLinearMap Subtype.val_injective)
  have mono : Monotone (fun k => (j k).range) := by
    intro a b hab
    have h := OMA_H_S.fp_mono φ hab
    have : j a = (j b).comp (Algebra.TensorProduct.map (AlgHom.id K N)
        (Subalgebra.inclusion h)) := by
      apply Algebra.TensorProduct.ext'
      intro n x
      simp [j]
    rintro x ⟨y, rfl⟩
    rw [this]
    exact ⟨_, rfl⟩
  refine ⟨fun k => (j k).range, mono, ?_, ?_⟩
  · intro x
    have : ∀ y : N ⊗[K] R, ∃ k, e.symm y ∈ (j k).range := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => exact ⟨0, by rw [map_zero]; exact zero_mem _⟩
      | add a b ha hb =>
        obtain ⟨k, hk⟩ := ha
        obtain ⟨l, hl⟩ := hb
        refine ⟨max k l, ?_⟩
        rw [map_add]
        exact add_mem (mono (le_max_left _ _) hk) (mono (le_max_right _ _) hl)
      | tmul n r =>
        obtain ⟨k, hk⟩ := hφ r
        exact ⟨k, n ⊗ₜ ⟨r, hk⟩, rfl⟩
    simpa using this (e x)
  · intro k
    obtain ⟨g⟩ := eF k
    obtain ⟨μ, hμ⟩ := OMA_H_S.exμ φ k
    let G : (N ⊗[K] OMA.S_mo_408462.finitePower φ k) ⊗[K] R ≃ₐ[K] N :=
      (Algebra.TensorProduct.assoc K K K N (OMA.S_mo_408462.finitePower φ k) R).trans
        ((Algebra.TensorProduct.congr AlgEquiv.refl μ).trans e.symm)
    have hG : ∀ a, G (a ⊗ₜ 1) = j k a := by
      intro a
      induction a using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
      | tmul n x =>
        change e.symm (n ⊗ₜ μ (x ⊗ₜ 1)) = e.symm (n ⊗ₜ (x : R))
        rw [hμ, map_one, mul_one]
    let ES := AlgEquiv.ofInjective (j k) (jinj k)
    have hZA : Subalgebra.center K (N ⊗[K] OMA.S_mo_408462.finitePower φ k) = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      have : g z ∈ Subalgebra.center K N := by
        rw [Subalgebra.mem_center_iff]
        intro b
        have := congrArg g (Subalgebra.mem_center_iff.1 hz (g.symm b))
        simpa using this
      rw [hZ] at this
      obtain ⟨c, hc⟩ := Algebra.mem_bot.1 this
      refine Algebra.mem_bot.2 ⟨c, g.injective ?_⟩
      rw [g.commutes, hc]
    let h : R →ₐ[K] N := G.toAlgHom.comp Algebra.TensorProduct.includeRight
    have hinj : Function.Injective h := by
      have : Nontrivial (N ⊗[K] OMA.S_mo_408462.finitePower φ k) := g.toEquiv.nontrivial
      exact G.injective.comp (Algebra.TensorProduct.includeRight_injective
        (algebraMap K _).injective)
    have hC : Subalgebra.centralizer K ((j k).range : Set N) = h.range := by
      have key2 := OMA_H_S.cr K (N ⊗[K] OMA.S_mo_408462.finitePower φ k) R hZA
      apply le_antisymm
      · intro x hx
        obtain ⟨r, hr⟩ := key2 (G.symm x) (by
          intro a
          apply G.injective
          rw [map_mul, map_mul, G.apply_symm_apply, hG]
          exact Subalgebra.mem_centralizer_iff K |>.1 hx _ ⟨a, rfl⟩)
        refine ⟨r, ?_⟩
        change G (1 ⊗ₜ r) = x
        rw [hr, G.apply_symm_apply]
      · rintro x ⟨r, rfl⟩
        rw [Subalgebra.mem_centralizer_iff]
        rintro _ ⟨a, rfl⟩
        change j k a * G (1 ⊗ₜ r) = G (1 ⊗ₜ r) * j k a
        rw [← hG, ← map_mul, ← map_mul]
        simp
    let EC : R ≃ₐ[K] Subalgebra.centralizer K ((j k).range : Set N) :=
      (AlgEquiv.ofInjective h hinj).trans (Subalgebra.equivOfEq _ _ hC.symm)
    refine ⟨⟨ES.symm.trans g⟩, ⟨EC.symm⟩, ?_⟩
    have hm : ∀ t, Submodule.mulMap (Subalgebra.toSubmodule (j k).range)
        (Subalgebra.toSubmodule (Subalgebra.centralizer K ((j k).range : Set N)))
        (TensorProduct.congr ES.toLinearEquiv EC.toLinearEquiv t) = G t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a r =>
        change j k a * G (1 ⊗ₜ r) = G (a ⊗ₜ r)
        rw [← hG, ← map_mul]
        simp
    have : ⇑(Submodule.mulMap (Subalgebra.toSubmodule (j k).range)
        (Subalgebra.toSubmodule (Subalgebra.centralizer K ((j k).range : Set N))))
        = G ∘ (TensorProduct.congr ES.toLinearEquiv EC.toLinearEquiv).symm := by
      funext t
      have := hm ((TensorProduct.congr ES.toLinearEquiv EC.toLinearEquiv).symm t)
      rw [LinearEquiv.apply_symm_apply] at this
      exact this
    rw [this]
    exact G.bijective.comp (LinearEquiv.bijective _)
