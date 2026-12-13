import OMAStatements.S_mo_315234
import Mathlib
-- Credit: @pankajarm

namespace X211W4C

open OMA.S_mo_315234

theorem part1 :
    (∀ (S : Type) [CommRing S] (A : ℕ → S → Prop)
       (φ ψ : S ≃+* S) (hφ : IsGradedAut A φ) (hψ : IsGradedAut A ψ),
       (∀ P : ProjPt A, projMap A (RingEquiv.refl S) (fun _ _ => Iff.rfl) P = P) ∧
       (∀ P : ProjPt A,
         projMap A (ψ.trans φ) (fun d s => (hψ d s).trans (hφ d (ψ s))) P =
           projMap A ψ hψ (projMap A φ hφ P)) ∧
       (∀ P : ProjPt A,
         projMap A φ.symm (fun d s => by
           constructor
           · intro h; exact (hφ d (φ.symm s)).mpr (by rw [φ.apply_symm_apply]; exact h)
           · intro h; have h' := (hφ d (φ.symm s)).mp h; rw [φ.apply_symm_apply] at h'; exact h')
           (projMap A φ hφ P) = P)) := by
  intro S _ A φ ψ hφ hψ
  refine ⟨fun P => Subtype.ext rfl, fun P => Subtype.ext rfl, fun P => ?_⟩
  apply Subtype.ext
  funext s
  show P.1 (φ (φ.symm s)) = P.1 s
  rw [φ.apply_symm_apply]

theorem part2 :
    (∀ (S : Type) [CommRing S] (A : ℕ → S → Prop)
       (φ : S ≃+* S) (hφ : IsGradedAut A φ)
       (d k : ℕ) (f : S) (x y : HomogFrac A d k),
       FracEq f x y ↔ FracEq (φ f) (mapFrac φ hφ x) (mapFrac φ hφ y)) := by
  intro S _ A φ hφ d k f x y
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have h := congrArg φ hr
    simp only [map_mul, map_pow, map_sub, map_zero] at h
    exact h
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    apply φ.injective
    simp only [map_mul, map_pow, map_sub, map_zero]
    exact hr

theorem sec_congr {S : Type} [CommRing S] {A : ℕ → S → Prop} {k : ℕ} (s : GlobalSec A k)
    (d : ℕ) (f g : S) (hd : 1 ≤ d) (hf : A d f) (hg : A d g) (h : f = g) :
    s.1 d f hd hf = s.1 d g hd hg := by
  subst h; rfl

theorem part3 :
    (∀ (S : Type) [CommRing S] (A : ℕ → S → Prop)
       (φ : S ≃+* S) (hφ : IsGradedAut A φ) (k : ℕ),
       (∀ a : { x : S // A k x },
         pullbackSec A φ hφ k (canonSec A k a) =
           canonSec A k ⟨φ a.1, (hφ k a.1).mp a.2⟩) ∧
       (∀ s : GlobalSec A k,
         pullbackSec A φ.symm (fun d u => by
           constructor
           · intro h; exact (hφ d (φ.symm u)).mpr (by rw [φ.apply_symm_apply]; exact h)
           · intro h; have h' := (hφ d (φ.symm u)).mp h; rw [φ.apply_symm_apply] at h'; exact h')
           k (pullbackSec A φ hφ k s) = s) ∧
       (∀ (ψ : S ≃+* S) (hψ : IsGradedAut A ψ),
         (∀ a b : { x : S // A k x }, GlobalSecEq A k (canonSec A k a) (canonSec A k b) → a = b) →
         (∀ s : GlobalSec A k, GlobalSecEq A k (pullbackSec A φ hφ k s) (pullbackSec A ψ hψ k s)) →
         ∀ a : S, A k a → φ a = ψ a)) := by
  intro S _ A φ hφ k
  have hcan : ∀ (χ : S ≃+* S) (hχ : IsGradedAut A χ) (a : { x : S // A k x }),
      pullbackSec A χ hχ k (canonSec A k a) = canonSec A k ⟨χ a.1, (hχ k a.1).mp a.2⟩ := by
    intro χ hχ a
    apply Subtype.ext
    funext d f hd hf
    rfl
  refine ⟨hcan φ hφ, fun s => ?_, fun ψ hψ hinj hpb a ha => ?_⟩
  · apply Subtype.ext
    funext d f hd hf
    apply Subtype.ext
    have hd' : A d (φ.symm (φ.symm.symm f)) := by
      rw [RingEquiv.symm_symm, φ.symm_apply_apply]; exact hf
    have e := sec_congr s d (φ.symm (φ.symm.symm f)) f hd hd' hf
      (by rw [RingEquiv.symm_symm, φ.symm_apply_apply])
    show ((φ.symm (φ (s.1 d (φ.symm (φ.symm.symm f)) hd hd').1.1)),
      (s.1 d (φ.symm (φ.symm.symm f)) hd hd').1.2) = (s.1 d f hd hf).1
    rw [e, φ.symm_apply_apply]
  · have h := hpb (canonSec A k ⟨a, ha⟩)
    rw [hcan φ hφ, hcan ψ hψ] at h
    have := hinj _ _ h
    exact congrArg Subtype.val this

theorem list_mem {S : Type} [CommRing S] (P : S → Prop) (h0 : P 0)
    (hadd : ∀ a b : S, P a → P b → P (a + b)) (l : List S) (hl : ∀ x ∈ l, P x) : P l.sum := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    rw [List.sum_cons]
    exact hadd _ _ (hl a (by simp)) (ih (fun x hx => hl x (by simp [hx])))

theorem part4 :
    (∀ (S : Type) [CommRing S] (A : ℕ → S → Prop)
       (u : Sˣ) (σ : S ≃+* S) (hσ : IsGradedAut A σ),
       (∀ (d : ℕ) (a : S), A d a → σ a = (u : S) ^ d * a) →
       (∀ P : ProjPt A, projMap A σ hσ P = P) ∧
       (∀ (d m : ℕ) (f a : S), A d f → A (m * d) a → f ^ m * σ a = (σ f) ^ m * a)) := by
  intro S _ A u σ hσ hu
  refine ⟨fun P => ?_, fun d m f a hf ha => ?_⟩
  · obtain ⟨h0, hadd, hmul, _, _, hhom, _⟩ := P.2
    have hscale : ∀ d a, A d a → (P.1 (σ a) ↔ P.1 a) := by
      intro d a ha
      rw [hu d a ha]
      constructor
      · intro h
        have := hmul (((u⁻¹ : Sˣ) : S) ^ d) _ h
        rwa [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul] at this
      · intro h; exact hmul _ _ h
    have hsymm : ∀ d x, A d x → (P.1 (σ.symm x) ↔ P.1 x) := by
      intro d x hx
      have hx' : A d (σ.symm x) := (hσ d (σ.symm x)).mpr (by rw [σ.apply_symm_apply]; exact hx)
      have := hscale d _ hx'
      rw [σ.apply_symm_apply] at this
      exact this.symm
    apply Subtype.ext
    funext s
    apply propext
    show P.1 (σ s) ↔ P.1 s
    constructor
    · intro hs
      obtain ⟨l, hl, hm⟩ := (hhom (σ s)).mp hs
      have : s = σ.symm (σ s) := (σ.symm_apply_apply s).symm
      rw [this, hl, map_list_sum, List.map_map]
      apply list_mem P.1 h0 hadd
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (hsymm x.1 x.2.1 x.2.2).mpr (hm x hx)
    · intro hs
      obtain ⟨l, hl, hm⟩ := (hhom s).mp hs
      rw [hl, map_list_sum, List.map_map]
      apply list_mem P.1 h0 hadd
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (hscale x.1 x.2.1 x.2.2).mpr (hm x hx)
  · rw [hu _ _ ha, hu _ _ hf, mul_pow, ← pow_mul, mul_comm m d]
    ring

/-- the sign flip -/
noncomputable def sgn : Polynomial ℤ ≃+* Polynomial ℤ :=
  (Polynomial.algEquivAevalNegX : Polynomial ℤ ≃ₐ[ℤ] Polynomial ℤ).toRingEquiv

theorem sgn_monomial (d : ℕ) (c : ℤ) :
    sgn (Polynomial.monomial d c) = Polynomial.monomial d ((-1) ^ d * c) := by
  simp only [sgn, AlgEquiv.coe_ringEquiv,
    Polynomial.algEquivAevalNegX_apply, Polynomial.aeval_monomial]
  rw [neg_pow, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp
  ring

theorem sgn_sgn (p : Polynomial ℤ) : sgn (sgn p) = p := by
  simp only [sgn, AlgEquiv.coe_ringEquiv,
    Polynomial.algEquivAevalNegX_apply]
  rw [← Polynomial.comp_eq_aeval, ← Polynomial.comp_eq_aeval]
  exact Polynomial.comp_neg_X_comp_neg_X p

theorem sgn_graded : IsGradedAut polyGrading sgn := by
  intro d s
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, sgn_monomial d c⟩
  · rintro ⟨c, hc⟩
    refine ⟨(-1) ^ d * c, ?_⟩
    rw [← sgn_sgn s, hc, sgn_monomial]

theorem sgn_scale (d : ℕ) (a : Polynomial ℤ) (ha : polyGrading d a) :
    sgn a = (((-1 : (Polynomial ℤ)ˣ)) : Polynomial ℤ) ^ d * a := by
  obtain ⟨c, rfl⟩ := ha
  rw [sgn_monomial, Units.val_neg, Units.val_one, ← Polynomial.C_mul_monomial]
  simp

theorem grading : IsNatGrading polyGrading := by
  refine ⟨fun d => ⟨0, by simp⟩, ?_, ?_, ⟨1, by simp⟩, ?_⟩
  · rintro d a b ⟨c, rfl⟩ ⟨c', rfl⟩
    exact ⟨c + c', by simp⟩
  · rintro d a ⟨c, rfl⟩
    exact ⟨-c, by simp⟩
  · rintro d₁ d₂ a b ⟨c, rfl⟩ ⟨c', rfl⟩
    exact ⟨c * c', Polynomial.monomial_mul_monomial _ _ _ _⟩

theorem zero_proj : IsProjPrime polyGrading (fun s => s = 0) := by
  refine ⟨rfl, ?_, ?_, one_ne_zero, ?_, ?_, ⟨1, Polynomial.X, le_rfl, ⟨1, Polynomial.monomial_one_one_eq_X.symm⟩,
    Polynomial.X_ne_zero⟩⟩
  · rintro a b rfl rfl; simp
  · rintro r a rfl; simp
  · intro a b h; exact mul_eq_zero.mp h
  · intro s
    constructor
    · rintro rfl; exact ⟨[], by simp, by simp⟩
    · rintro ⟨l, rfl, hl⟩
      apply list_mem (fun s : Polynomial ℤ => s = 0) rfl (by rintro a b rfl rfl; simp)
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hl x hx

theorem part5 :
    (IsNatGrading polyGrading ∧
     Nonempty (ProjPt polyGrading) ∧
     ∃ (σ : Polynomial ℤ ≃+* Polynomial ℤ) (hσ : IsGradedAut polyGrading σ),
       σ ≠ RingEquiv.refl (Polynomial ℤ) ∧
       (∀ P : ProjPt polyGrading, projMap polyGrading σ hσ P = P) ∧
       (∀ (d m : ℕ) (f a : Polynomial ℤ),
         polyGrading d f → polyGrading (m * d) a → f ^ m * σ a = (σ f) ^ m * a)) := by
  refine ⟨grading, ⟨⟨_, zero_proj⟩⟩, sgn, sgn_graded, ?_,
    (part4 _ polyGrading (-1) sgn sgn_graded sgn_scale)⟩
  intro h
  have h1 := congrArg (fun e : Polynomial ℤ ≃+* Polynomial ℤ => e (Polynomial.monomial 1 1)) h
  simp only [sgn_monomial, RingEquiv.refl_apply] at h1
  have h2 := congrArg (fun p => Polynomial.coeff p 1) h1
  simp at h2

end X211W4C

theorem OMA.solution : type_of% @OMA.S_mo_315234.main :=
  ⟨X211W4C.part1, X211W4C.part2, X211W4C.part3, X211W4C.part4, X211W4C.part5⟩
