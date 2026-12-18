import OMAStatements.S_mo_272476

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ZeroObject TensorProduct

universe u v

namespace Mo272476Proof

-- Helper: a direct summand of a projective object is projective.
private lemma projective_of_retract {C : Type*} [Category C] {X Y : C} [Projective Y]
    (i : X ⟶ Y) (r : Y ⟶ X) (h : i ≫ r = 𝟙 X) : Projective X :=
  Projective.mk fun {E B} f e _ =>
    ⟨i ≫ Projective.factorThru (r ≫ f) e, by
      rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, h, Category.id_comp]⟩

-- Helper: if `Rep.trivial k G k` is projective, then `Subsingleton G` (for a finite p-group in char p).
private lemma subsingleton_of_projective_trivial
    (k : Type u) (G : Type v) [Field k] [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) [CharP k p] (hG : IsPGroup p G)
    (hProj : Projective (Rep.trivial k G k)) : Subsingleton G := by
  haveI : Fintype G := Fintype.ofFinite G
  let e : G ≃ Fin (Nat.card G) := Finite.equivFin G
  let R : Rep.{u} k G := Rep.of
    { toFun := fun g =>
        { toFun := fun (f : Fin (Nat.card G) → k) i => f (e (g⁻¹ * e.symm i))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by ext f i; simp
      map_mul' := fun g₁ g₂ => by ext f i; simp [mul_assoc] }
  let ε : R ⟶ Rep.trivial k G k :=
    Rep.ofHom
      { toLinearMap :=
          { toFun := fun (f : Fin (Nat.card G) → k) => ∑ i : Fin (Nat.card G), f i
            map_add' := fun x y => by simp [Finset.sum_add_distrib]
            map_smul' := fun c x => by simp [Finset.mul_sum] }
        isIntertwining' := fun g => by
          apply LinearMap.ext
          intro f
          change ∑ i : Fin (Nat.card G), f (e (g⁻¹ * e.symm i)) = ∑ i : Fin (Nat.card G), f i
          exact Equiv.sum_comp (e.symm.trans ((Equiv.mulLeft g⁻¹).trans e)) f }
  have hε_epi : Epi ε := by
    rw [Rep.epi_iff_surjective]
    intro c
    refine ⟨fun i => if i = e 1 then c else 0, ?_⟩
    simp [ε]
  let s : Rep.trivial k G k ⟶ R := Projective.factorThru (𝟙 _) ε
  have hs : s ≫ ε = 𝟙 _ := Projective.factorThru_comp (𝟙 _) ε
  have h1 : ε.hom (s.hom (1 : k)) = 1 := by
    have := ConcreteCategory.congr_hom hs (1 : k)
    simpa using this
  have hinv : ∀ i : Fin (Nat.card G), s.hom (1 : k) i = s.hom (1 : k) (e 1) := by
    intro i
    have hcomm := LinearMap.congr_fun (s.hom.isIntertwining' (e.symm i)) (1 : k)
    have hcomm' := congrFun hcomm i
    simpa [R, Rep.trivial] using hcomm'
  have hsum : ε.hom (s.hom (1 : k)) = (Nat.card G : k) * s.hom (1 : k) (e 1) := by
    change ∑ i : Fin (Nat.card G), s.hom (1 : k) i = _
    simp [hinv]
  rw [hsum] at h1
  have hcard_ne : (Nat.card G : k) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have : Fact p.Prime := ⟨hp⟩
  rcases IsPGroup.iff_card.mp hG with ⟨m, hm⟩
  have hm0 : m = 0 := by
    by_contra hm_ne
    have hp_dvd : p ∣ Nat.card G := by
      rw [hm]
      exact dvd_pow_self p hm_ne
    exact hcard_ne ((CharP.cast_eq_zero_iff k p (Nat.card G)).mpr hp_dvd)
  rw [hm0, pow_zero] at hm
  rw [Nat.card_eq_fintype_card] at hm
  exact Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hm)

-- Helper: if `¬ Subsingleton G`, then every composite `k ⟶ Q ⟶ k` through a projective `Q` is 0.
private lemma comp_through_projective_eq_zero
    (k : Type u) (G : Type v) [Field k] [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) [CharP k p] (hG : IsPGroup p G)
    (hNotSub : ¬ Subsingleton G)
    (Q : Rep.{u} k G) [Projective Q]
    (f : Rep.trivial k G k ⟶ Q) (g : Q ⟶ Rep.trivial k G k) :
    f ≫ g = 0 := by
  haveI : Fintype G := Fintype.ofFinite G
  have hp_dvd : p ∣ Nat.card G := by
    have : Fact p.Prime := ⟨hp⟩
    rcases IsPGroup.iff_card.mp hG with ⟨m, hm⟩
    have hm_ne : m ≠ 0 := by
      intro hm0
      rw [hm0, pow_zero, Nat.card_eq_fintype_card] at hm
      exact hNotSub (Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hm))
    rw [hm]
    exact dvd_pow_self p hm_ne
  have hcard_zero : (Nat.card G : k) = 0 :=
    (CharP.cast_eq_zero_iff k p (Nat.card G)).mpr hp_dvd
  let e : G ≃ Fin (Nat.card G) := Finite.equivFin G
  let F : Rep.{u} k G := Rep.of
    { toFun := fun g =>
        { toFun := fun (v : Q →₀ (Fin (Nat.card G) → k)) =>
            Finsupp.mapRange (fun (w : Fin (Nat.card G) → k) i => w (e (g⁻¹ * e.symm i))) (by ext i; rfl) v
          map_add' := fun x y => by ext q i; simp [Finsupp.mapRange_apply]
          map_smul' := fun c x => by ext q i; simp [Finsupp.mapRange_apply] }
      map_one' := by ext v q i; simp [Finsupp.mapRange_apply]
      map_mul' := fun g₁ g₂ => by ext v q i; simp [Finsupp.mapRange_apply, mul_assoc] }
  let π : F ⟶ Q := Rep.ofHom
    { toLinearMap :=
        { toFun := fun v => v.sum fun q w => ∑ i : Fin (Nat.card G), w i • Q.ρ (e.symm i) q
          map_add' := fun x y => by
            simp [Finsupp.sum_add_index', Finset.sum_add_distrib, add_smul]
          map_smul' := fun c x => by
            simp [Finsupp.sum_smul_index', Finsupp.smul_sum, Finset.smul_sum, mul_smul] }
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro v
        change (Finsupp.mapRange (fun (w : Fin (Nat.card G) → k) i => w (e (g⁻¹ * e.symm i))) (by ext i; rfl) v).sum
          (fun q w => ∑ i, w i • Q.ρ (e.symm i) q) = Q.ρ g (v.sum fun q w => ∑ i, w i • Q.ρ (e.symm i) q)
        rw [Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
        refine Finsupp.sum_congr fun q _ => ?_
        rw [map_sum]
        have hperm := Equiv.sum_comp (e.symm.trans ((Equiv.mulLeft g⁻¹).trans e))
          (fun i => (v q i) • Q.ρ (g * e.symm i) q)
        simpa [map_smul, Module.End.mul_apply, map_mul] using hperm }
  have hπ_epi : Epi π := by
    rw [Rep.epi_iff_surjective]
    intro q
    refine ⟨Finsupp.single q (fun i => if i = e 1 then 1 else 0), ?_⟩
    simp [π]
  let s : Q ⟶ F := Projective.factorThru (𝟙 Q) π
  have hs : s ≫ π = 𝟙 Q := Projective.factorThru_comp (𝟙 Q) π
  have hfg : f ≫ g = (f ≫ s) ≫ (π ≫ g) := by
    rw [Category.assoc, ← Category.assoc s π g, hs, Category.id_comp]
  rw [hfg]
  ext
  let v : Q →₀ (Fin (Nat.card G) → k) := (f ≫ s).hom (1 : k)
  have hv_inv : ∀ (q : Q) (i : Fin (Nat.card G)), v q i = v q (e 1) := by
    intro q i
    have hcomm := LinearMap.congr_fun ((f ≫ s).hom.isIntertwining' (e.symm i)) (1 : k)
    have hcomm' := congrFun (Finsupp.ext_iff.mp hcomm q) i
    simpa [F, Rep.trivial, v, Finsupp.mapRange_apply] using hcomm'
  change g.hom (v.sum fun q w => ∑ i : Fin (Nat.card G), w i • Q.ρ (e.symm i) q) = 0
  rw [map_finsuppSum]
  refine Finset.sum_eq_zero fun q _ => ?_
  dsimp only
  rw [map_sum]
  have hq : ∀ i : Fin (Nat.card G), g.hom (v q i • Q.ρ (e.symm i) q) = v q (e 1) * g.hom q := by
    intro i
    rw [map_smul, hv_inv q i]
    have hg := LinearMap.congr_fun (g.hom.isIntertwining' (e.symm i)) q
    simpa [Rep.trivial, smul_eq_mul] using congrArg (v q (e 1) * ·) hg
  simp_rw [hq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hcard_zero, zero_mul, zero_mul]

-- Helper: `k ⊕ k` cannot be a direct summand of `k ⊕ Q` when `¬ Subsingleton G`.
private lemma not_biproduct_trivial_retract
    (k : Type u) (G : Type v) [Field k] [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) [CharP k p] (hG : IsPGroup p G)
    (hNotSub : ¬ Subsingleton G)
    (Q : Rep.{u} k G) [Projective Q]
    (i₁ i₂ : Rep.trivial k G k ⟶ Rep.trivial k G k ⊞ Q)
    (p₁ p₂ : Rep.trivial k G k ⊞ Q ⟶ Rep.trivial k G k)
    (h11 : i₁ ≫ p₁ = 𝟙 _) (h22 : i₂ ≫ p₂ = 𝟙 _) (h12 : i₁ ≫ p₂ = 0) : False := by
  have hcomp : ∀ (i : Rep.trivial k G k ⟶ Rep.trivial k G k ⊞ Q)
      (q : Rep.trivial k G k ⊞ Q ⟶ Rep.trivial k G k),
      i ≫ q = (i ≫ biprod.fst) ≫ (biprod.inl ≫ q) := by
    intro i q
    have hsplit : 𝟙 (Rep.trivial k G k ⊞ Q) = biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr :=
      biprod.total.symm
    calc i ≫ q = i ≫ 𝟙 _ ≫ q := by simp
      _ = i ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ q := by rw [hsplit]
      _ = (i ≫ biprod.fst) ≫ (biprod.inl ≫ q) + (i ≫ biprod.snd) ≫ (biprod.inr ≫ q) := by
            rw [Preadditive.add_comp, Preadditive.comp_add]
            simp only [Category.assoc]
      _ = (i ≫ biprod.fst) ≫ (biprod.inl ≫ q) := by
            rw [comp_through_projective_eq_zero k G p hp hG hNotSub Q (i ≫ biprod.snd) (biprod.inr ≫ q), add_zero]
  let u₁ : k := (i₁ ≫ biprod.fst).hom 1
  let u₂ : k := (i₂ ≫ biprod.fst).hom 1
  let w₁ : k := (biprod.inl ≫ p₁).hom 1
  let w₂ : k := (biprod.inl ≫ p₂).hom 1
  have eval_comp : ∀ (a b : Rep.trivial k G k ⟶ Rep.trivial k G k),
      (a ≫ b).hom 1 = a.hom 1 * b.hom 1 := by
    intro a b
    have := map_smul b.hom (a.hom 1) (1 : k)
    simpa [smul_eq_mul] using this
  have eq11 : u₁ * w₁ = 1 := by
    rw [← eval_comp]
    exact ConcreteCategory.congr_hom (hcomp i₁ p₁ ▸ h11) (1 : k)
  have eq22 : u₂ * w₂ = 1 := by
    rw [← eval_comp]
    exact ConcreteCategory.congr_hom (hcomp i₂ p₂ ▸ h22) (1 : k)
  have eq12 : u₁ * w₂ = 0 := by
    rw [← eval_comp]
    exact ConcreteCategory.congr_hom (hcomp i₁ p₂ ▸ h12) (1 : k)
  have hw2 : w₂ = 0 := by
    calc w₂ = (u₁ * w₁) * w₂ := by rw [eq11, one_mul]
      _ = w₁ * (u₁ * w₂) := by ring
      _ = 0 := by rw [eq12, mul_zero]
  rw [hw2, mul_zero] at eq22
  exact zero_ne_one eq22

-- Helper: if `X` is a direct summand of `k ⊕ Q` and `X` is NOT projective, then `k` is a direct summand of `X`.
private lemma trivial_retract_of_not_projective
    (k : Type u) (G : Type v) [Field k] [Group G]
    (Q : Rep.{u} k G) [Projective Q]
    (X : Rep.{u} k G) (i : X ⟶ Rep.trivial k G k ⊞ Q) (r : Rep.trivial k G k ⊞ Q ⟶ X)
    (hir : i ≫ r = 𝟙 X) (hNotProj : ¬ Projective X) :
    ∃ (a : Rep.trivial k G k ⟶ X) (b : X ⟶ Rep.trivial k G k), a ≫ b = 𝟙 _ := by
  let i_k : X ⟶ Rep.trivial k G k := i ≫ biprod.fst
  let r_k : Rep.trivial k G k ⟶ X := biprod.inl ≫ r
  let i_Q : X ⟶ Q := i ≫ biprod.snd
  let r_Q : Q ⟶ X := biprod.inr ≫ r
  let c : k := (r_k ≫ i_k).hom 1
  by_cases hc : c = 0
  · exfalso
    have hrk_ik : r_k ≫ i_k = 0 := by
      ext
      simpa [c] using hc
    have hsum : i_k ≫ r_k + i_Q ≫ r_Q = 𝟙 X := by
      have hsplit : 𝟙 (Rep.trivial k G k ⊞ Q) = biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr :=
        biprod.total.symm
      calc i_k ≫ r_k + i_Q ≫ r_Q
          = i ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ r := by
              rw [Preadditive.add_comp, Preadditive.comp_add]
              simp only [i_k, r_k, i_Q, r_Q, Category.assoc]
        _ = i ≫ 𝟙 _ ≫ r := by rw [← hsplit]
        _ = i ≫ r := by rw [Category.id_comp]
        _ = 𝟙 X := hir
    let f : X ⟶ X := i_k ≫ r_k
    have hf2 : f ≫ f = 0 := by
      calc f ≫ f = i_k ≫ (r_k ≫ i_k) ≫ r_k := by simp [f, Category.assoc]
        _ = 0 := by rw [hrk_ik]; simp
    have hret : i_Q ≫ (r_Q ≫ (𝟙 X + f)) = 𝟙 X := by
      have hiQ : i_Q ≫ r_Q = 𝟙 X - f := eq_sub_of_add_eq' hsum
      rw [← Category.assoc, hiQ, Preadditive.comp_add, Preadditive.sub_comp, Preadditive.sub_comp]
      simp [hf2]
    exact hNotProj (projective_of_retract i_Q (r_Q ≫ (𝟙 X + f)) hret)
  · refine ⟨r_k, c⁻¹ • i_k, ?_⟩
    ext
    change c⁻¹ * c = 1
    exact inv_mul_cancel₀ hc

-- Helper: `∑ i, b.dualBasis i ⊗ₜ b i` is `G`-invariant in `N* ⊗ N`.
private lemma dual_tensor_coev_inv
    (k : Type u) (G : Type v) [Field k] [Group G]
    (N : Rep.{u} k G) [Module.Finite k N] (g : G) :
    let b := Module.finBasis k N
    TensorProduct.map (N.ρ.dual g) (N.ρ g) (∑ i, (b.dualBasis i) ⊗ₜ[k] (b i)) =
      ∑ i, (b.dualBasis i) ⊗ₜ[k] (b i) := by
  intro b
  rw [map_sum]
  have hdual : ∀ i, N.ρ.dual g (b.dualBasis i) = ∑ j, b.repr (N.ρ g⁻¹ (b j)) i • b.dualBasis j := by
    intro i
    apply b.ext
    intro j₀
    simp [Representation.dual_apply, Module.Dual.transpose_apply, Module.Basis.dualBasis_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
  simp_rw [TensorProduct.map_tmul, hdual, TensorProduct.sum_tmul, TensorProduct.smul_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← TensorProduct.tmul_sum]
  congr 1
  have hlin : ∑ i, b.repr (N.ρ g⁻¹ (b j)) i • N.ρ g (b i) =
      N.ρ g (∑ i, b.repr (N.ρ g⁻¹ (b j)) i • b i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
  rw [hlin, b.sum_repr]
  have := LinearMap.congr_fun (show N.ρ g ∘ₗ N.ρ g⁻¹ = LinearMap.id by
    rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl) (b j)
  simpa using this

-- Helper: `N ⊗ P` is projective when `N` is finite-dimensional and `P` is projective.
private lemma projective_tensor_left
    (k : Type u) (G : Type v) [Field k] [Group G]
    (N P : Rep.{u} k G) [Module.Finite k N] [Projective P] :
    Projective (N ⊗ P) := by
  let b := Module.finBasis k N
  refine Projective.mk fun {E B} h f hf => ?_
  have hf_surj : Function.Surjective f.hom := (Rep.epi_iff_surjective f).mp hf
  -- `Rep.of N.ρ.dual ⊗ f` is epi:
  have hNf_epi : Epi (𝟙 (Rep.of N.ρ.dual) ⊗ₘ f) := by
    rw [Rep.epi_iff_surjective]
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul φ y =>
      rcases hf_surj y with ⟨x, rfl⟩
      exact ⟨φ ⊗ₜ[k] x, rfl⟩
    | add z₁ z₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨w₁, rfl⟩
      rcases ih₂ with ⟨w₂, rfl⟩
      exact ⟨w₁ + w₂, map_add _ _ _⟩
  -- Construct `h' : P ⟶ Rep.of N.ρ.dual ⊗ B` sending `p ↦ ∑ i, b.dualBasis i ⊗ₜ h (b i ⊗ₜ p)`.
  let h' : P ⟶ Rep.of N.ρ.dual ⊗ B :=
    Rep.ofHom
      { toLinearMap :=
          { toFun := fun p => ∑ i, (b.dualBasis i) ⊗ₜ[k] (h.hom ((b i) ⊗ₜ[k] p))
            map_add' := fun p₁ p₂ => by
              simp [TensorProduct.tmul_add, map_add, Finset.sum_add_distrib]
            map_smul' := fun c p => by
              simp [TensorProduct.tmul_smul, map_smul, Finset.smul_sum] }
        isIntertwining' := fun g => by
          ext p
          simp only [LinearMap.comp_apply, Module.End.mul_apply, Rep.tensor_ρ,
            LinearMap.coe_mk, AddHom.coe_mk, map_sum, TensorProduct.map_tmul]
          have hcoev := dual_tensor_coev_inv k G N g
          -- Apply `(id ⊗ h) ∘ (id ⊗ (id ⊗ P.ρ g))` to `coev`!
          let ψ : (Module.Dual k N) ⊗[k] N →ₗ[k] (Module.Dual k N) ⊗[k] B :=
            TensorProduct.map LinearMap.id
              { toFun := fun x => h.hom (x ⊗ₜ[k] P.ρ g p)
                map_add' := fun x₁ x₂ => by simp [TensorProduct.add_tmul, map_add]
                map_smul' := fun c x => by
                  rw [← TensorProduct.smul_tmul', map_smul]; rfl }
          have h1 := congrArg ψ hcoev
          simp only [ψ, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
            LinearMap.coe_mk, AddHom.coe_mk] at h1
          rw [← h1]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          have hh := LinearMap.congr_fun (h.hom.isIntertwining' g) ((b i) ⊗ₜ[k] p)
          simpa [Rep.tensor_ρ] using hh }
  let g' : P ⟶ Rep.of N.ρ.dual ⊗ E := Projective.factorThru h' (𝟙 (Rep.of N.ρ.dual) ⊗ₘ f)
  have hg' : g' ≫ (𝟙 (Rep.of N.ρ.dual) ⊗ₘ f) = h' :=
    Projective.factorThru_comp h' (𝟙 (Rep.of N.ρ.dual) ⊗ₘ f)
  -- Construct `ev_E : N ⊗ (N* ⊗ E) →ₗ[k] E` sending `x ⊗ₜ (φ ⊗ₜ e) ↦ φ x • e`.
  let ev_lin (Z : Rep.{u} k G) : N →ₗ[k] ((Module.Dual k N) ⊗[k] Z →ₗ[k] Z) :=
    { toFun := fun x => TensorProduct.lift
        { toFun := fun φ => (φ x) • LinearMap.id
          map_add' := fun φ₁ φ₂ => by ext z; simp [add_smul]
          map_smul' := fun c φ => by ext z; simp [mul_smul] }
      map_add' := fun x₁ x₂ => by
        apply TensorProduct.ext'
        intro φ z
        simp [add_smul]
      map_smul' := fun c x => by
        apply TensorProduct.ext'
        intro φ z
        simp [mul_smul] }
  let g_lin : N ⊗[k] P →ₗ[k] E :=
    TensorProduct.lift
      { toFun := fun x => (ev_lin E x).comp g'.hom.toLinearMap
        map_add' := fun x₁ x₂ => by ext p; simp [map_add]
        map_smul' := fun c x => by ext p; simp [map_smul] }
  have hg_G : ∀ g : G, E.ρ g ∘ₗ g_lin = g_lin ∘ₗ (N ⊗ P : Rep.{u} k G).ρ g := by
    intro g
    apply TensorProduct.ext'
    intro x p
    simp only [LinearMap.comp_apply, g_lin, TensorProduct.lift.tmul, Rep.tensor_ρ,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    have hg'_G := LinearMap.congr_fun (g'.hom.isIntertwining' g) p
    simp only [LinearMap.comp_apply, Rep.tensor_ρ] at hg'_G
    rw [Representation.tprod_apply] at hg'_G
    rw [hg'_G]
    generalize g'.hom.toLinearMap p = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul φ e =>
      simp only [ev_lin, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul,
        LinearMap.smul_apply, LinearMap.id_apply, map_smul, Representation.dual_apply]
      rw [TensorProduct.map_tmul, TensorProduct.lift.tmul]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply,
        Module.Dual.transpose_apply, LinearMap.comp_apply]
      have hinv : N.ρ g⁻¹ (N.ρ g x) = x := by
        have h1 : N.ρ g⁻¹ ∘ₗ N.ρ g = LinearMap.id := by
          rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
        exact LinearMap.congr_fun h1 x
      rw [hinv]
    | add w₁ w₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  let liftHom : (N ⊗ P : Rep.{u} k G) ⟶ E :=
    Rep.ofHom { toLinearMap := g_lin, isIntertwining' := fun g => (hg_G g).symm }
  refine ⟨liftHom, ?_⟩
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext'
  intro x p
  change f.hom (ev_lin E x (g'.hom p)) = h.hom (x ⊗ₜ[k] p)
  have hf_ev : ∀ w : (Module.Dual k N) ⊗[k] E,
      f.hom (ev_lin E x w) = ev_lin B x ((𝟙 (Rep.of N.ρ.dual) ⊗ₘ f).hom w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul φ e =>
      simp [ev_lin, map_smul]
    | add w₁ w₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  rw [hf_ev]
  have hgf : (𝟙 (Rep.of N.ρ.dual) ⊗ₘ f).hom (g'.hom p) = h'.hom p :=
    ConcreteCategory.congr_hom hg' p
  rw [hgf]
  change ev_lin B x (∑ i, b.dualBasis i ⊗ₜ[k] h.hom (b i ⊗ₜ[k] p)) = h.hom (x ⊗ₜ[k] p)
  simp only [ev_lin, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
    TensorProduct.lift.tmul, LinearMap.smul_apply, LinearMap.id_apply]
  have hx : x = ∑ i, b.dualBasis i x • b i := by
    have hdb : ∀ i, b.dualBasis i x = b.repr x i := fun i => by
      have := b.sum_repr x
      rw [← this, map_sum]
      simp [Finsupp.single_apply]
    simp_rw [hdb]
    exact (b.sum_repr x).symm
  conv_rhs => rw [hx, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TensorProduct.smul_tmul', map_smul]

-- Helper: `N` is a direct summand of `N ⊗ (N* ⊗ N)`, so if `N* ⊗ N` is projective, then `N` is projective.
private lemma projective_of_dual_tensor_self
    (k : Type u) (G : Type v) [Field k] [Group G]
    (N : Rep.{u} k G) [Module.Finite k N]
    (hProj : Projective (Rep.of N.ρ.dual ⊗ N)) : Projective N := by
  haveI : Projective (N ⊗ (Rep.of N.ρ.dual ⊗ N)) := projective_tensor_left k G N (Rep.of N.ρ.dual ⊗ N)
  let b := Module.finBasis k N
  let ι : N ⟶ N ⊗ (Rep.of N.ρ.dual ⊗ N) :=
    Rep.ofHom
      { toLinearMap :=
          { toFun := fun x => x ⊗ₜ[k] (∑ i, (b.dualBasis i) ⊗ₜ[k] (b i))
            map_add' := fun x₁ x₂ => by simp [TensorProduct.add_tmul]
            map_smul' := fun c x => by simp [TensorProduct.smul_tmul'] }
        isIntertwining' := fun g => by
          ext x
          simp only [LinearMap.comp_apply, Rep.tensor_ρ, Representation.tprod_apply,
            LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.map_tmul]
          rw [Representation.tprod_apply, dual_tensor_coev_inv k G N g] }
  let r_curried : N →ₗ[k] ((Module.Dual k N) ⊗[k] N →ₗ[k] N) :=
    { toFun := fun x => TensorProduct.lift
        { toFun := fun φ => (φ x) • LinearMap.id
          map_add' := fun φ₁ φ₂ => by ext y; simp [add_smul]
          map_smul' := fun c φ => by ext y; simp [mul_smul] }
      map_add' := fun x₁ x₂ => by
        apply TensorProduct.ext'
        intro φ y
        simp [add_smul]
      map_smul' := fun c x => by
        apply TensorProduct.ext'
        intro φ y
        simp [mul_smul] }
  let r_lin : N ⊗[k] ((Module.Dual k N) ⊗[k] N) →ₗ[k] N := TensorProduct.lift r_curried
  let r : N ⊗ (Rep.of N.ρ.dual ⊗ N) ⟶ N :=
    Rep.ofHom
      { toLinearMap := r_lin
        isIntertwining' := fun g => by
          apply TensorProduct.ext'
          intro x w
          induction w using TensorProduct.induction_on with
          | zero => simp
          | tmul φ y =>
            simp only [LinearMap.comp_apply, Rep.tensor_ρ, Representation.tprod_apply,
              TensorProduct.map_tmul, r_lin, r_curried, TensorProduct.lift.tmul, LinearMap.coe_mk,
              AddHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
            rw [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply,
              Representation.dual_apply, Module.Dual.transpose_apply]
            have hinv : N.ρ g⁻¹ (N.ρ g x) = x := by
              have h1 : N.ρ g⁻¹ ∘ₗ N.ρ g = LinearMap.id := by
                rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
              exact LinearMap.congr_fun h1 x
            simp only [LinearMap.comp_apply, hinv]
          | add w₁ w₂ ih₁ ih₂ =>
            simp only [LinearMap.comp_apply, Rep.tensor_ρ, Representation.tprod_apply,
              TensorProduct.map_tmul] at ih₁ ih₂ ⊢
            rw [map_add, TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add, map_add, ih₁, ih₂] }
  have hir : ι ≫ r = 𝟙 N := by
    ext x
    change r_lin (x ⊗ₜ[k] ∑ i, b.dualBasis i ⊗ₜ[k] b i) = x
    simp only [r_lin, r_curried, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, LinearMap.smul_apply, LinearMap.id_apply]
    have hdb : ∀ i, b.dualBasis i x = b.repr x i := fun i => by
      have := b.sum_repr x
      rw [← this, map_sum]
      simp [Finsupp.single_apply]
    simp_rw [hdb]
    exact b.sum_repr x
  exact projective_of_retract ι r hir

-- Helper: dual of a morphism in `Rep k G`.
private noncomputable def dualMap {k : Type u} {G : Type v} [Field k] [Group G]
    {X Y : Rep.{u} k G} (f : X ⟶ Y) : Rep.of Y.ρ.dual ⟶ Rep.of X.ρ.dual :=
  Rep.ofHom
    { toLinearMap := f.hom.toLinearMap.dualMap
      isIntertwining' := fun g => by
        ext φ x
        simp only [LinearMap.comp_apply, Representation.dual_apply, LinearMap.dualMap_apply]
        have hf := LinearMap.congr_fun (f.hom.isIntertwining' g⁻¹) x
        simpa [Module.Dual.transpose_apply] using (congrArg φ hf).symm }

private lemma dualMap_comp {k : Type u} {G : Type v} [Field k] [Group G]
    {X Y Z : Rep.{u} k G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    dualMap (f ≫ g) = dualMap g ≫ dualMap f := by
  ext φ x; rfl

private lemma dualMap_id {k : Type u} {G : Type v} [Field k] [Group G] (X : Rep.{u} k G) :
    dualMap (𝟙 X) = 𝟙 (Rep.of X.ρ.dual) := by
  ext φ x; rfl

private lemma dualMap_zero {k : Type u} {G : Type v} [Field k] [Group G] (X Y : Rep.{u} k G) :
    dualMap (0 : X ⟶ Y) = 0 := by
  ext φ x; simp [dualMap]

-- Helper: `IsZero X` in `Rep k G` iff `Module.finrank k X = 0` (for finite-dim `X`).
private lemma finrank_pos_of_not_isZero {k : Type u} {G : Type v} [Field k] [Group G]
    (X : Rep.{u} k G) [Module.Finite k X] (hX : ¬ IsZero X) :
    0 < Module.finrank k X := by
  by_contra h0
  push Not at h0
  have hfin : Module.finrank k X = 0 := Nat.eq_zero_of_le_zero h0
  have : Subsingleton X := Module.finrank_zero_iff.mp hfin
  apply hX
  rw [IsZero.iff_id_eq_zero]
  ext x; exact Subsingleton.elim _ _

-- Helper: `Module.finrank k (X ⊞ Y) = Module.finrank k X + Module.finrank k Y`.
private lemma finrank_biprod {k : Type u} {G : Type v} [Field k] [Group G]
    (X Y : Rep.{u} k G) [Module.Finite k X] [Module.Finite k Y] :
    Module.finrank k (X ⊞ Y : Rep.{u} k G) = Module.finrank k X + Module.finrank k Y := by
  let fst : (X ⊞ Y : Rep.{u} k G) ⟶ X := biprod.fst
  let snd : (X ⊞ Y : Rep.{u} k G) ⟶ Y := biprod.snd
  let inl : X ⟶ (X ⊞ Y : Rep.{u} k G) := biprod.inl
  let inr : Y ⟶ (X ⊞ Y : Rep.{u} k G) := biprod.inr
  let e : ((X ⊞ Y : Rep.{u} k G) : Type u) ≃ₗ[k] (X × Y) :=
    { toFun := fun z => (fst.hom z, snd.hom z)
      invFun := fun xy => inl.hom xy.1 + inr.hom xy.2
      map_add' := fun z₁ z₂ => by simp [map_add]
      map_smul' := fun c z => by simp [map_smul]
      left_inv := fun z => by
        have h := ConcreteCategory.congr_hom (biprod.total (X := X) (Y := Y)) z
        exact h
      right_inv := fun ⟨x, y⟩ => by
        apply Prod.ext
        · change fst.hom (inl.hom x + inr.hom y) = x
          rw [map_add]
          have h1 := ConcreteCategory.congr_hom (biprod.inl_fst (X := X) (Y := Y)) x
          have h2 := ConcreteCategory.congr_hom (biprod.inr_fst (X := X) (Y := Y)) y
          change fst.hom (inl.hom x) = x at h1
          change fst.hom (inr.hom y) = 0 at h2
          rw [h1, h2, add_zero]
        · change snd.hom (inl.hom x + inr.hom y) = y
          rw [map_add]
          have h3 := ConcreteCategory.congr_hom (biprod.inl_snd (X := X) (Y := Y)) x
          have h4 := ConcreteCategory.congr_hom (biprod.inr_snd (X := X) (Y := Y)) y
          change snd.hom (inl.hom x) = 0 at h3
          change snd.hom (inr.hom y) = y at h4
          rw [h3, h4, zero_add] }
  rw [e.finrank_eq, Module.finrank_prod]

-- Helper: a split epimorphism `b : X ⟶ Y` with section `a : Y ⟶ X` (`a ≫ b = 𝟙 Y`) gives `X ≅ Y ⊞ kernel b`.
private noncomputable def isoBiprodKernelOfSplit {k : Type u} {G : Type v} [Field k] [Group G]
    {X Y : Rep.{u} k G} (a : Y ⟶ X) (b : X ⟶ Y) (hab : a ≫ b = 𝟙 Y) :
    X ≅ Y ⊞ kernel b := by
  let p : X ⟶ kernel b := kernel.lift b (𝟙 X - b ≫ a) (by simp [Preadditive.sub_comp, Category.assoc, hab])
  have hpa : a ≫ p = 0 := by
    apply equalizer.hom_ext
    simp only [p, Category.assoc, kernel.lift_ι, Preadditive.comp_sub, Category.comp_id, zero_comp]
    rw [← Category.assoc, hab, Category.id_comp, sub_self]
  have hkp : kernel.ι b ≫ p = 𝟙 (kernel b) := by
    apply equalizer.hom_ext
    simp [p, Preadditive.comp_sub, Category.assoc]
  have htot : b ≫ a + p ≫ kernel.ι b = 𝟙 X := by
    simp [p]
  exact
    { hom := biprod.lift b p
      inv := biprod.desc a (kernel.ι b)
      hom_inv_id := by simp [htot]
      inv_hom_id := by
        apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [hab, hpa, hkp] }

-- Helper: Case `Subsingleton G` (every `Rep k G` is projective, and `M ≠ 0` splits off a 1-dim `Rep.trivial k G k`).
private lemma main_subsingleton
    (k : Type u) (G : Type v) [Field k] [Group G] [Subsingleton G]
    (M : Rep.{u} k G) [Module.Finite k M]
    (Q : Rep.{u} k G) (e : (Rep.of M.ρ.dual ⊗ M) ≅ (Rep.trivial k G k ⊞ Q)) :
    ∃ A P : Rep.{u} k G, Indecomposable A ∧ Projective P ∧ Nonempty (M ≅ A ⊞ P) := by
  have hAllProj : ∀ X : Rep.{u} k G, Projective X := by
    intro X
    refine Projective.mk fun {E B} h f hf => ?_
    have hf_surj : Function.Surjective f.hom := (Rep.epi_iff_surjective f).mp hf
    rcases f.hom.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf_surj) with ⟨s, hs⟩
    refine ⟨Rep.ofHom
      { toLinearMap := s.comp h.hom.toLinearMap
        isIntertwining' := fun g => by
          have hg : g = 1 := Subsingleton.elim g 1
          subst hg
          ext x
          simp }, ?_⟩
    ext x
    have := LinearMap.congr_fun hs (h.hom x)
    simpa using this
  -- `M` is nonzero since `M* ⊗ M ≅ k ⊞ Q`.
  have hM_ne : ¬ IsZero M := by
    intro h0
    have hM0 : Subsingleton M := by
      have hid := (IsZero.iff_id_eq_zero _).mp h0
      refine ⟨fun x y => ?_⟩
      have hx := ConcreteCategory.congr_hom hid x
      have hy := ConcreteCategory.congr_hom hid y
      simpa using hx.trans hy.symm
    have hT0 : ∀ z : (Rep.of M.ρ.dual ⊗ M : Rep.{u} k G), z = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul φ m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
      | add z₁ z₂ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
    have hcomp : (biprod.inl (X := Rep.trivial k G k) (Y := Q) ≫ e.inv) ≫ (e.hom ≫ biprod.fst) = 𝟙 (Rep.trivial k G k) := by
      simp
    have h1 := ConcreteCategory.congr_hom hcomp (1 : k)
    have hz : (biprod.inl (X := Rep.trivial k G k) (Y := Q) ≫ e.inv).hom (1 : k) = 0 := hT0 _
    change (e.hom ≫ biprod.fst).hom ((biprod.inl (X := Rep.trivial k G k) (Y := Q) ≫ e.inv).hom (1 : k)) = 1 at h1
    rw [hz, map_zero] at h1
    exact zero_ne_one h1
  have hpos : 0 < Module.finrank k M := finrank_pos_of_not_isZero M hM_ne
  let b := Module.finBasis k M
  let i0 : Fin (Module.finrank k M) := ⟨0, hpos⟩
  let a : Rep.trivial k G k ⟶ M :=
    Rep.ofHom
      { toLinearMap := LinearMap.toSpanSingleton k M (b i0)
        isIntertwining' := fun g => by rw [Subsingleton.elim g 1]; ext; simp }
  let c : M ⟶ Rep.trivial k G k :=
    Rep.ofHom
      { toLinearMap := b.dualBasis i0
        isIntertwining' := fun g => by rw [Subsingleton.elim g 1]; ext; simp }
  have hac : a ≫ c = 𝟙 (Rep.trivial k G k) := by
    ext
    simp [a, c]
  have hIndec : Indecomposable (Rep.trivial k G k) := by
    refine ⟨?_, fun Y Z iso => ?_⟩
    · intro h0
      have hid := (IsZero.iff_id_eq_zero _).mp h0
      have := ConcreteCategory.congr_hom hid (1 : k)
      simp at this
    · have : Module.Finite k Y :=
        Module.Finite.of_surjective (iso.hom ≫ biprod.fst).hom.toLinearMap
          ((Rep.epi_iff_surjective _).mp inferInstance)
      have : Module.Finite k Z :=
        Module.Finite.of_surjective (iso.hom ≫ biprod.snd).hom.toLinearMap
          ((Rep.epi_iff_surjective _).mp inferInstance)
      have hlin : (Rep.trivial k G k : Type u) ≃ₗ[k] (Y ⊞ Z : Rep.{u} k G) :=
        { toFun := iso.hom.hom
          invFun := iso.inv.hom
          map_add' := map_add _
          map_smul' := map_smul _
          left_inv := fun x => by simp
          right_inv := fun x => by simp }
      have h1 : 1 = Module.finrank k Y + Module.finrank k Z := by
        have := hlin.finrank_eq
        rw [finrank_biprod (k := k) (G := G)] at this
        simpa [Rep.trivial] using this
      by_cases hY : IsZero Y
      · exact Or.inl hY
      · by_cases hZ : IsZero Z
        · exact Or.inr hZ
        · exfalso
          have := finrank_pos_of_not_isZero Y hY
          have := finrank_pos_of_not_isZero Z hZ
          omega
  exact ⟨Rep.trivial k G k, kernel c, hIndec, hAllProj (kernel c), ⟨isoBiprodKernelOfSplit a c hac⟩⟩

-- Main induction for `¬ Subsingleton G`.
private lemma main_not_subsingleton
    (k : Type u) (G : Type v) [Field k] [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) [CharP k p] (hG : IsPGroup p G)
    (hNotSub : ¬ Subsingleton G) :
    ∀ (n : ℕ) (M : Rep.{u} k G) [Module.Finite k M], Module.finrank k M = n →
      ∀ (Q : Rep.{u} k G) [Projective Q]
        (e : (Rep.of M.ρ.dual ⊗ M) ≅ (Rep.trivial k G k ⊞ Q)),
        ∃ A P : Rep.{u} k G, Indecomposable A ∧ Projective P ∧ Nonempty (M ≅ A ⊞ P) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ hfin Q _ e
    have hNotProjK : ¬ Projective (Rep.trivial k G k) := fun hP =>
      hNotSub (subsingleton_of_projective_trivial k G p hp hG hP)
    have hM_not_proj : ¬ Projective M := by
      intro hPM
      have : Projective (Rep.of M.ρ.dual ⊗ M) := projective_tensor_left k G (Rep.of M.ρ.dual) M
      have : Projective (Rep.trivial k G k ⊞ Q) := Projective.of_iso e this
      exact hNotProjK (projective_of_retract (Y := Rep.trivial k G k ⊞ Q) biprod.inl biprod.fst biprod.inl_fst)
    have hM_not_zero : ¬ IsZero M := by
      intro h0
      exact hM_not_proj (Projective.of_iso h0.isoZero.symm inferInstance)
    by_cases hIndec : Indecomposable M
    · exact ⟨M, 0, hIndec, inferInstance, ⟨{
        hom := biprod.lift (𝟙 M) 0
        inv := biprod.fst
        hom_inv_id := by simp
        inv_hom_id := by
          apply biprod.hom_ext
          · simp
          · exact Subsingleton.elim _ _ }⟩⟩
    · -- `M` is not indecomposable and not zero, so `M ≅ M₁ ⊞ M₂` with `M₁ ≠ 0` and `M₂ ≠ 0`.
      have hdecomp : ∃ M₁ M₂ : Rep.{u} k G, ¬ IsZero M₁ ∧ ¬ IsZero M₂ ∧ Nonempty (M ≅ M₁ ⊞ M₂) := by
        by_contra hall
        push Not at hall
        apply hIndec
        refine ⟨hM_not_zero, fun M₁ M₂ iso => ?_⟩
        by_contra hboth
        push Not at hboth
        exact (hall M₁ M₂ hboth.1 hboth.2).elim iso
      rcases hdecomp with ⟨M₁, M₂, hM₁_ne, hM₂_ne, ⟨eM⟩⟩
      have : Module.Finite k M₁ :=
        Module.Finite.of_surjective (eM.hom ≫ biprod.fst).hom.toLinearMap
          ((Rep.epi_iff_surjective _).mp inferInstance)
      have : Module.Finite k M₂ :=
        Module.Finite.of_surjective (eM.hom ≫ biprod.snd).hom.toLinearMap
          ((Rep.epi_iff_surjective _).mp inferInstance)
      have hfin_eq : Module.finrank k M = Module.finrank k M₁ + Module.finrank k M₂ := by
        have hlin : (M : Type u) ≃ₗ[k] (M₁ ⊞ M₂ : Rep.{u} k G) :=
          { toFun := eM.hom.hom
            invFun := eM.inv.hom
            map_add' := map_add _
            map_smul' := map_smul _
            left_inv := fun x => by simp
            right_inv := fun x => by simp }
        rw [hlin.finrank_eq, finrank_biprod]
      have hpos₁ : 0 < Module.finrank k M₁ := finrank_pos_of_not_isZero M₁ hM₁_ne
      have hpos₂ : 0 < Module.finrank k M₂ := finrank_pos_of_not_isZero M₂ hM₂_ne
      -- Construct orthogonal retractions of `M₁* ⊗ M₁` and `M₂* ⊗ M₂` into `k ⊞ Q`.
      let ι₁ : M₁ ⟶ M := biprod.inl ≫ eM.inv
      let π₁ : M ⟶ M₁ := eM.hom ≫ biprod.fst
      let ι₂ : M₂ ⟶ M := biprod.inr ≫ eM.inv
      let π₂ : M ⟶ M₂ := eM.hom ≫ biprod.snd
      have h11 : ι₁ ≫ π₁ = 𝟙 M₁ := by simp [ι₁, π₁]
      have h22 : ι₂ ≫ π₂ = 𝟙 M₂ := by simp [ι₂, π₂]
      have h12 : ι₁ ≫ π₂ = 0 := by simp [ι₁, π₂]
      let I₁ : Rep.of M₁.ρ.dual ⊗ M₁ ⟶ Rep.trivial k G k ⊞ Q := (dualMap π₁ ⊗ₘ ι₁) ≫ e.hom
      let R₁ : Rep.trivial k G k ⊞ Q ⟶ Rep.of M₁.ρ.dual ⊗ M₁ := e.inv ≫ (dualMap ι₁ ⊗ₘ π₁)
      let I₂ : Rep.of M₂.ρ.dual ⊗ M₂ ⟶ Rep.trivial k G k ⊞ Q := (dualMap π₂ ⊗ₘ ι₂) ≫ e.hom
      let R₂ : Rep.trivial k G k ⊞ Q ⟶ Rep.of M₂.ρ.dual ⊗ M₂ := e.inv ≫ (dualMap ι₂ ⊗ₘ π₂)
      have hIR₁ : I₁ ≫ R₁ = 𝟙 _ := by
        simp only [I₁, R₁, Category.assoc, Iso.hom_inv_id_assoc]
        rw [MonoidalCategory.tensorHom_comp_tensorHom, ← dualMap_comp, h11, dualMap_id, MonoidalCategory.id_tensorHom_id]
      have hIR₂ : I₂ ≫ R₂ = 𝟙 _ := by
        simp only [I₂, R₂, Category.assoc, Iso.hom_inv_id_assoc]
        rw [MonoidalCategory.tensorHom_comp_tensorHom, ← dualMap_comp, h22, dualMap_id, MonoidalCategory.id_tensorHom_id]
      have hIR₁₂ : I₁ ≫ R₂ = 0 := by
        simp only [I₁, R₂, Category.assoc, Iso.hom_inv_id_assoc]
        rw [MonoidalCategory.tensorHom_comp_tensorHom, h12]
        simp
      -- At least one of `M₁, M₂` must be projective!
      have hOrProj : Projective M₁ ∨ Projective M₂ := by
        by_contra hboth
        push Not at hboth
        have hNP₁ : ¬ Projective (Rep.of M₁.ρ.dual ⊗ M₁) := fun hP =>
          hboth.1 (projective_of_dual_tensor_self k G M₁ hP)
        have hNP₂ : ¬ Projective (Rep.of M₂.ρ.dual ⊗ M₂) := fun hP =>
          hboth.2 (projective_of_dual_tensor_self k G M₂ hP)
        rcases trivial_retract_of_not_projective k G Q _ I₁ R₁ hIR₁ hNP₁ with ⟨a₁, b₁, hab₁⟩
        rcases trivial_retract_of_not_projective k G Q _ I₂ R₂ hIR₂ hNP₂ with ⟨a₂, b₂, hab₂⟩
        exact not_biproduct_trivial_retract k G p hp hG hNotSub Q
          (a₁ ≫ I₁) (a₂ ≫ I₂) (R₁ ≫ b₁) (R₂ ≫ b₂)
          (by rw [Category.assoc, ← Category.assoc I₁, hIR₁, Category.id_comp, hab₁])
          (by rw [Category.assoc, ← Category.assoc I₂, hIR₂, Category.id_comp, hab₂])
          (by rw [Category.assoc, ← Category.assoc I₁, hIR₁₂]; simp)
      -- Helper to finish when `N₁` is non-projective and `N₂` is projective with `M ≅ N₁ ⊞ N₂`:
      have finish : ∀ (N₁ N₂ : Rep.{u} k G) [Module.Finite k N₁] [Projective N₂],
          Module.finrank k N₁ < n →
          Nonempty (M ≅ N₁ ⊞ N₂) →
          ∃ A P : Rep.{u} k G, Indecomposable A ∧ Projective P ∧ Nonempty (M ≅ A ⊞ P) := by
        intro N₁ N₂ _ _ hlt ⟨eN⟩
        have hN₁_np : ¬ Projective N₁ := by
          intro hPN₁
          have : Projective (N₁ ⊞ N₂) := inferInstance
          exact hM_not_proj (Projective.of_iso eN.symm this)
        have hT₁_np : ¬ Projective (Rep.of N₁.ρ.dual ⊗ N₁) := fun hP =>
          hN₁_np (projective_of_dual_tensor_self k G N₁ hP)
        let j₁ : N₁ ⟶ M := biprod.inl ≫ eN.inv
        let q₁ : M ⟶ N₁ := eN.hom ≫ biprod.fst
        have hjq : j₁ ≫ q₁ = 𝟙 N₁ := by simp [j₁, q₁]
        let J₁ : Rep.of N₁.ρ.dual ⊗ N₁ ⟶ Rep.trivial k G k ⊞ Q := (dualMap q₁ ⊗ₘ j₁) ≫ e.hom
        let S₁ : Rep.trivial k G k ⊞ Q ⟶ Rep.of N₁.ρ.dual ⊗ N₁ := e.inv ≫ (dualMap j₁ ⊗ₘ q₁)
        have hJS : J₁ ≫ S₁ = 𝟙 _ := by
          simp only [J₁, S₁, Category.assoc, Iso.hom_inv_id_assoc]
          rw [MonoidalCategory.tensorHom_comp_tensorHom, ← dualMap_comp, hjq, dualMap_id, MonoidalCategory.id_tensorHom_id]
        rcases trivial_retract_of_not_projective k G Q _ J₁ S₁ hJS hT₁_np with ⟨a, b, hab⟩
        let eT₁ : Rep.of N₁.ρ.dual ⊗ N₁ ≅ Rep.trivial k G k ⊞ kernel b := isoBiprodKernelOfSplit a b hab
        have hQ₁_proj : Projective (kernel b) := by
          by_contra hNP
          let I_Q₁ : kernel b ⟶ Rep.trivial k G k ⊞ Q := biprod.inr ≫ eT₁.inv ≫ J₁
          let R_Q₁ : Rep.trivial k G k ⊞ Q ⟶ kernel b := S₁ ≫ eT₁.hom ≫ biprod.snd
          have hIRQ₁ : I_Q₁ ≫ R_Q₁ = 𝟙 (kernel b) := by
            simp only [I_Q₁, R_Q₁, Category.assoc]
            rw [← Category.assoc J₁, hJS, Category.id_comp, Iso.inv_hom_id_assoc, biprod.inr_snd]
          rcases trivial_retract_of_not_projective k G Q (kernel b) I_Q₁ R_Q₁ hIRQ₁ hNP with ⟨a', b', hab'⟩
          exact not_biproduct_trivial_retract k G p hp hG hNotSub Q
            (a ≫ J₁) (a' ≫ I_Q₁) (S₁ ≫ b) (R_Q₁ ≫ b')
            (by rw [Category.assoc, ← Category.assoc J₁, hJS, Category.id_comp, hab])
            (by rw [Category.assoc, ← Category.assoc I_Q₁, hIRQ₁, Category.id_comp, hab'])
            (by
              have h0 : a ≫ eT₁.hom ≫ biprod.snd = 0 := by
                dsimp [eT₁, isoBiprodKernelOfSplit]
                apply equalizer.hom_ext
                simp only [Category.assoc, biprod.lift_snd, kernel.lift_ι, Preadditive.comp_sub,
                  Category.comp_id, zero_comp]
                rw [← Category.assoc, hab, Category.id_comp, sub_self]
              calc (a ≫ J₁) ≫ (R_Q₁ ≫ b')
                  = a ≫ (J₁ ≫ S₁) ≫ eT₁.hom ≫ biprod.snd ≫ b' := by simp [R_Q₁, Category.assoc]
                _ = (a ≫ eT₁.hom ≫ biprod.snd) ≫ b' := by rw [hJS]; simp [Category.assoc]
                _ = 0 := by rw [h0]; simp)
        rcases ih (Module.finrank k N₁) hlt N₁ rfl (kernel b) eT₁ with ⟨A, P₁, hA, hP₁, ⟨eN₁⟩⟩
        refine ⟨A, P₁ ⊞ N₂, hA, inferInstance, ⟨?_⟩⟩
        exact eN ≪≫ biprod.mapIso eN₁ (Iso.refl N₂) ≪≫ biprod.associator A P₁ N₂
      rcases hOrProj with hP₁ | hP₂
      · exact finish M₂ M₁ (by omega) ⟨eM ≪≫ biprod.braiding M₁ M₂⟩
      · exact finish M₁ M₂ (by omega) ⟨eM⟩

end Mo272476Proof

theorem OMA.solution : type_of% @OMA.S_mo_272476.main := by
  intro k G _ _ _ p hp _ hG M _ Q hQ e
  by_cases hSub : Subsingleton G
  · exact Mo272476Proof.main_subsingleton k G M Q e
  · exact Mo272476Proof.main_not_subsingleton k G p hp hG hSub (Module.finrank k M) M rfl Q e
