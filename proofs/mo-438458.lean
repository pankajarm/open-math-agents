import OMAStatements.S_mo_438458

open MeasureTheory

namespace OMA.P_mo_438458

open OMA.S_mo_438458

lemma isReduced_adeles (k : Type) [Field k] [NumberField k] : IsReduced (Adeles k) := by
  -- Adeles k = InfiniteAdeleRing k × FiniteAdeleRing (RingOfIntegers k) k
  -- Both are subrings of products of fields (completions), hence reduced
  refine ⟨fun x ⟨n, hn⟩ => ?_⟩
  rcases x with ⟨x_inf, x_fin⟩
  have h1 : x_inf ^ n = 0 := congrArg Prod.fst hn
  have h2 : x_fin ^ n = 0 := congrArg Prod.snd hn
  have hx1 : x_inf = 0 := by
    funext v
    have hv : (x_inf v) ^ n = 0 := congrFun h1 v
    exact eq_zero_of_pow_eq_zero hv
  have hx2 : x_fin = 0 := by
    apply Subtype.ext
    funext v
    have hv : (x_fin.val v) ^ n = 0 := congrArg (fun z => z.val v) h2
    exact eq_zero_of_pow_eq_zero hv
  exact Prod.ext hx1 hx2

lemma det_one_add_nilpotent {R : Type} [CommRing R] [IsReduced R]
    {L : Type} [AddCommGroup L] [Module R L] [Module.Free R L] [Module.Finite R L]
    (T : Module.End R L) (hN : IsNilpotent (T - 1)) :
    LinearMap.det T = 1 := by
  -- Show (LinearMap.det T - 1) ∈ nilradical R = ⊥ by checking at every prime ideal 𝔭
  have hnil : IsNilpotent (LinearMap.det T - 1) := by
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro P hP
    haveI : P.IsPrime := hP
    let K := FractionRing (R ⧸ P)
    let φ : R →+* K := (algebraMap (R ⧸ P) K).comp (Ideal.Quotient.mk P)
    have hker : RingHom.ker φ = P := by
      ext r
      simp only [RingHom.mem_ker, φ, RingHom.comp_apply]
      rw [map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ P) K), Ideal.Quotient.eq_zero_iff_mem]
    rw [← hker, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    -- Choose a finite basis of L and pass to matrices over K
    let b := Module.Free.chooseBasis R L
    let A := LinearMap.toMatrixAlgEquiv b T
    have hdet : LinearMap.det T = A.det := (LinearMap.det_toMatrix b T).symm
    rw [hdet, RingHom.map_det]
    change (A.map φ).det = 1
    -- Matrix M = A.map φ - 1 is nilpotent over the field K
    let M := A.map φ - 1
    have hM_nil : IsNilpotent M := by
      rcases hN with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hmat : (A - 1) ^ m = 0 := by
        have h1 : A - 1 = LinearMap.toMatrixAlgEquiv b (T - 1) := by
          rw [map_sub, map_one]
        rw [h1, ← map_pow, hm, map_zero]
      have hmap : M = φ.mapMatrix (A - 1) := by
        simp [M, map_sub, map_one]
      rw [hmap, ← map_pow, hmat, map_zero]
    -- Over the field K, M.charpoly = X ^ d (via AlgebraicClosure K: every root is an eigenvalue, hence 0)
    have hchar : M.charpoly = Polynomial.X ^ Fintype.card (Module.Free.ChooseBasisIndex R L) := by
      let K' := AlgebraicClosure K
      let ψ : K →+* K' := algebraMap K K'
      apply Polynomial.map_injective ψ ψ.injective
      rw [Polynomial.map_pow, Polynomial.map_X]
      have hsplit : Polynomial.Splits (M.charpoly.map ψ) := IsAlgClosed.splits _
      have hmonic : (M.charpoly.map ψ).Monic := (Matrix.charpoly_monic M).map ψ
      have hroots : ∀ r ∈ (M.charpoly.map ψ).roots, r = 0 := by
        intro r hr
        have heval0 : (M.charpoly.map ψ).eval r = 0 := (Polynomial.mem_roots hmonic.ne_zero).mp hr
        have hM'_char : (M.map ψ).charpoly = M.charpoly.map ψ := by
          rw [Matrix.charpoly, Matrix.charpoly]
          change (M.map ψ).charmatrix.det = (Polynomial.mapRingHom ψ) M.charmatrix.det
          rw [RingHom.map_det]
          congr 1; ext i j
          simp [Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.diagonal_apply,
            Matrix.scalar_apply, apply_ite]
        rw [← hM'_char, Matrix.eval_charpoly] at heval0
        obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heval0
        have heig : (M.map ψ).mulVec v = r • v := by
          ext i
          have hi := congrFun hv0 i
          simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
            Matrix.scalar_apply, Pi.zero_apply, sub_eq_zero] at hi
          exact hi.symm
        rcases hM_nil with ⟨m, hm⟩
        have hM'_pow : (M.map ψ) ^ m = 0 := by
          have : M.map ψ = ψ.mapMatrix M := rfl
          rw [this, ← map_pow, hm, map_zero]
        have hpow_v : ∀ n : ℕ, ((M.map ψ) ^ n).mulVec v = (r ^ n) • v := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ]
        have hrm : (r ^ m) • v = 0 := by
          rw [← hpow_v m, hM'_pow, Matrix.zero_mulVec]
        rcases smul_eq_zero.mp hrm with hrm0 | hv0'
        · exact eq_zero_of_pow_eq_zero hrm0
        · exact absurd hv0' hv_ne
      have hroots_eq : (M.charpoly.map ψ).roots =
          Multiset.replicate (M.charpoly.map ψ).natDegree 0 := by
        rw [Multiset.eq_replicate]
        exact ⟨hsplit.natDegree_eq_card_roots.symm, hroots⟩
      have hprod := hsplit.eq_prod_roots
      rw [hmonic.leadingCoeff, map_one, one_mul, hroots_eq] at hprod
      simp only [Multiset.map_replicate, Multiset.prod_replicate, sub_zero, map_zero] at hprod
      rw [hprod, Polynomial.natDegree_map_eq_of_injective ψ.injective, Matrix.charpoly_natDegree_eq_dim]
    have hdet_eq : (A.map φ).det = (-1 : K) ^ Fintype.card (Module.Free.ChooseBasisIndex R L) * M.charpoly.eval (-1) := by
      have hA : A.map φ = 1 + M := by simp [M]
      rw [hA, Matrix.eval_charpoly]
      have hneg : Matrix.scalar (Module.Free.ChooseBasisIndex R L) (-1 : K) - M = (-1 : K) • (1 + M) := by
        ext i j
        simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, sub_eq_add_neg]
        split_ifs <;> ring
      rw [hneg, Matrix.det_smul, ← mul_assoc, ← mul_pow]
      have hneg1 : (-1 : K) * (-1 : K) = 1 := by ring
      rw [hneg1, one_pow, one_mul]
    rw [hdet_eq, hchar, Polynomial.eval_pow, Polynomial.eval_X, ← mul_pow]
    have hneg1 : (-1 : K) * (-1 : K) = 1 := by ring
    rw [hneg1, one_pow]
  have h0 : LinearMap.det T - 1 = 0 := isNilpotent_iff_eq_zero.mp hnil
  exact sub_eq_zero.mp h0

lemma unipotent_prodCongr {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {u₁ u₂ : V ≃ₗ[R] V} (h₁ : Unipotent u₁) (h₂ : Unipotent u₂) :
    Unipotent (LinearEquiv.prodCongr u₁ u₂) := by
  rcases h₁ with ⟨m₁, hm₁⟩
  rcases h₂ with ⟨m₂, hm₂⟩
  refine ⟨max m₁ m₂, ?_⟩
  have hpow : ∀ n : ℕ, ∀ v : V × V,
      (((LinearEquiv.prodCongr u₁ u₂).toLinearMap - 1) ^ n) v =
        (((u₁.toLinearMap - 1) ^ n) v.1, ((u₂.toLinearMap - 1) ^ n) v.2) := by
    intro n
    induction n with
    | zero => intro ⟨v₁, v₂⟩; rfl
    | succ n ih =>
      intro ⟨v₁, v₂⟩
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      rfl
  apply LinearMap.ext
  rintro ⟨v₁, v₂⟩
  apply Prod.ext
  · have h := congrArg Prod.fst (hpow (max m₁ m₂) (v₁, v₂))
    dsimp only at h
    have hm : (u₁.toLinearMap - 1) ^ (max m₁ m₂) = 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left m₁ m₂)
      rw [hd, pow_add, hm₁, zero_mul]
    rw [h, hm]; rfl
  · have h := congrArg Prod.snd (hpow (max m₁ m₂) (v₁, v₂))
    dsimp only at h
    have hm : (u₂.toLinearMap - 1) ^ (max m₁ m₂) = 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right m₁ m₂)
      rw [hd, pow_add, hm₂, zero_mul]
    rw [h, hm]; rfl

lemma unipotent_conj {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    (γ u : W ≃ₗ[R] W) (hu : Unipotent u) :
    Unipotent (γ * u * γ⁻¹) := by
  rcases hu with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hconj : (γ * u * γ⁻¹).toLinearMap - 1 =
      γ.toLinearMap * (u.toLinearMap - 1) * γ⁻¹.toLinearMap := by
    ext w
    simp [LinearEquiv.mul_apply]
  have hpow : ∀ n : ℕ,
      (γ.toLinearMap * (u.toLinearMap - 1) * γ⁻¹.toLinearMap) ^ n =
        γ.toLinearMap * (u.toLinearMap - 1) ^ n * γ⁻¹.toLinearMap := by
    intro n
    induction n with
    | zero =>
      ext w
      simp [LinearEquiv.mul_apply]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      ext w
      simp [Module.End.mul_apply]
  rw [hconj, hpow, hm, mul_zero, zero_mul]

lemma unipotent_restrict {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    (L : Submodule R W) (p : W ≃ₗ[R] W) (hp : ∀ v ∈ L, p v ∈ L) (hu : Unipotent p) :
    IsNilpotent (p.toLinearMap.restrict hp - 1) := by
  rcases hu with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hpow : ∀ n : ℕ, ∀ v : L,
      (((p.toLinearMap.restrict hp - 1) ^ n) v : W) = ((p.toLinearMap - 1) ^ n) (v : W) := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
      rfl
  ext v
  have := hpow m v
  rw [hm] at this
  exact this

end OMA.P_mo_438458

theorem OMA.solution : type_of% @OMA.S_mo_438458.main := by
  intro k _ _ V _ _ G H embed hEmbed L _ _ γ N₁ N₂ M N₁k N₂k Mk h₁ h₂ hStab
    modulus hModulus ω hω f hSection φ₁ φ₂ g₁ g₂ _ _ _ μ₁ μ₂ μM _ _
  haveI : IsReduced (OMA.S_mo_438458.Adeles k) := OMA.P_mo_438458.isReduced_adeles k
  have hpart1 : ∀ (n₁ : N₁) (n₂ : N₂),
      modulus (OMA.S_mo_438458.detOn L (γ * embed (n₁.val, n₂.val) * γ⁻¹).val
        (hStab n₁ n₂)) = 1 := by
    intro n₁ n₂
    have hu_emb : OMA.S_mo_438458.Unipotent (embed (n₁.val, n₂.val)).val := by
      rw [hEmbed]
      exact OMA.P_mo_438458.unipotent_prodCongr (h₁ n₁) (h₂ n₂)
    have hu_conj : OMA.S_mo_438458.Unipotent (γ * embed (n₁.val, n₂.val) * γ⁻¹).val := by
      have heq : (γ * embed (n₁.val, n₂.val) * γ⁻¹).val =
          γ.val * (embed (n₁.val, n₂.val)).val * γ.val⁻¹ := rfl
      rw [heq]
      exact OMA.P_mo_438458.unipotent_conj γ.val (embed (n₁.val, n₂.val)).val hu_emb
    have hnil := OMA.P_mo_438458.unipotent_restrict L _ (hStab n₁ n₂) hu_conj
    have hdet : OMA.S_mo_438458.detOn L (γ * embed (n₁.val, n₂.val) * γ⁻¹).val (hStab n₁ n₂) = 1 :=
      OMA.P_mo_438458.det_one_add_nilpotent _ hnil
    rw [hdet, hModulus]
  have hpart2 : ∀ (n₁ : N₁) (n₂ : N₂) (x : H),
      f (γ * embed (n₁.val, n₂.val) * x) = f (γ * x) := by
    intro n₁ n₂ x
    have hmul : γ * embed (n₁.val, n₂.val) * x = (γ * embed (n₁.val, n₂.val) * γ⁻¹) * (γ * x) := by
      group
    rw [hmul, hSection _ _ (hStab n₁ n₂), hpart1 n₁ n₂, hω, one_mul]
  refine ⟨hpart1, hpart2, ?_⟩
  refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  have hrew : (fun n : OMA.S_mo_438458.LeftQuot N₁k × OMA.S_mo_438458.LeftQuot N₂k =>
      f (γ * embed (n.1.out.val, n.2.out.val) * embed m.out.val * embed (g₁, g₂)) *
        (φ₁ (n.1.out.val * m.out.val.1 * g₁) * φ₂ (n.2.out.val * m.out.val.2 * g₂))) =
      fun n => f (γ * embed m.out.val * embed (g₁, g₂)) *
        (φ₁ (n.1.out.val * m.out.val.1 * g₁) * φ₂ (n.2.out.val * m.out.val.2 * g₂)) := by
    ext ⟨n₁, n₂⟩
    have h1 : γ * embed (n₁.out.val, n₂.out.val) * embed m.out.val * embed (g₁, g₂) =
        γ * embed (n₁.out.val, n₂.out.val) * (embed m.out.val * embed (g₁, g₂)) := by group
    rw [h1, hpart2 n₁.out n₂.out (embed m.out.val * embed (g₁, g₂)), ← mul_assoc γ]
  dsimp only
  rw [hrew, integral_const_mul]
  congr 1
  exact integral_prod_mul
    (f := fun n₁ : OMA.S_mo_438458.LeftQuot N₁k => φ₁ (n₁.out.val * m.out.val.1 * g₁))
    (g := fun n₂ : OMA.S_mo_438458.LeftQuot N₂k => φ₂ (n₂.out.val * m.out.val.2 * g₂))
