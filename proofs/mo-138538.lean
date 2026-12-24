import OMAStatements.S_mo_138538
import Mathlib

namespace OMA_H_S
open CategoryTheory CategoryTheory.Limits OMA.S_mo_138538

lemma swindle (C : Type 1) [Category.{0} C] [Abelian C] [HasProductsOfShape ℕ C] (X : C) :
    ∃ S : ShortComplex C, S.ShortExact ∧ S.X₁ = X ∧ S.X₂ = S.X₃ := by
  let Y : C := ∏ᶜ fun _ : ℕ => X
  let i : X ⟶ Y := Pi.lift fun n => Nat.casesOn n (𝟙 X) (fun _ => 0)
  let g : Y ⟶ Y := Pi.lift fun n => Pi.π (fun _ : ℕ => X) (n+1)
  let r : Y ⟶ X := Pi.π (fun _ : ℕ => X) 0
  let s : Y ⟶ Y := Pi.lift fun n => Nat.casesOn n 0 (fun m => Pi.π (fun _ : ℕ => X) m)
  have w : i ≫ g = 0 := by
    refine Pi.hom_ext _ _ fun n => ?_
    simp [i, g]
  let S : ShortComplex C := ShortComplex.mk i g w
  have sp : S.Splitting :=
    { r := r
      s := s
      f_r := by
        change i ≫ r = 𝟙 X
        simp [i, r]
      s_g := by
        change s ≫ g = 𝟙 Y
        refine Pi.hom_ext _ _ fun n => ?_
        simp [s, g, Y]
      id := by
        change r ≫ i + g ≫ s = 𝟙 Y
        refine Pi.hom_ext _ _ fun n => ?_
        cases n with
        | zero => simp [r, i, g, s, Y]
        | succ m => simp [r, i, g, s, Y] }
  exact ⟨S, sp.shortExact, rfl, rfl⟩

lemma sub (C : Type 1) [Category.{0} C] [Abelian C] [HasProductsOfShape ℕ C] : Subsingleton (K0 C) := by
  have h0 : ∀ X : C, (QuotientAddGroup.mk (FreeAbelianGroup.of X) : FreeAbelianGroup C ⧸ k0Rel C) = 0 := by
    intro X
    obtain ⟨S, hS, h1, h2⟩ := swindle C X
    rw [QuotientAddGroup.eq_zero_iff]
    have : FreeAbelianGroup.of S.X₂ - FreeAbelianGroup.of S.X₁ - FreeAbelianGroup.of S.X₃ ∈ k0Rel C :=
      AddSubgroup.subset_closure ⟨S, hS, rfl⟩
    rw [h2, h1] at this
    have e : FreeAbelianGroup.of S.X₃ - FreeAbelianGroup.of X - FreeAbelianGroup.of S.X₃ = -FreeAbelianGroup.of X := by abel
    rw [e] at this
    exact neg_mem_iff.mp this
  have h : ∀ y : FreeAbelianGroup C ⧸ k0Rel C, y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    induction x using FreeAbelianGroup.induction_on with
    | zero => rfl
    | of x => exact h0 x
    | neg x ih => rw [QuotientAddGroup.mk_neg, ih, neg_zero]
    | add a b ha hb => rw [QuotientAddGroup.mk_add, ha, hb, add_zero]
  exact ⟨fun a b => (h a).trans (h b).symm⟩

lemma rep (k : Type) [Field k] (R : CommAlgCat.{0} k) : ∃ P : CommAlgCat.{0} k, ∀ A : CommAlgCat.{0} k, Nonempty ((P ⟶ A) ≃ (ℕ → (R ⟶ A))) := by
  let rels : Set (MvPolynomial (ℕ × R) k) :=
    {p | (∃ n a b, p = MvPolynomial.X (n, a+b) - MvPolynomial.X (n,a) - MvPolynomial.X (n,b)) ∨
         (∃ n a b, p = MvPolynomial.X (n, a*b) - MvPolynomial.X (n,a) * MvPolynomial.X (n,b)) ∨
         (∃ n c, p = MvPolynomial.X (n, algebraMap k R c) - MvPolynomial.C c)}
  let I := Ideal.span rels
  let q := Ideal.Quotient.mkₐ k I
  have hq : ∀ p ∈ rels, q p = 0 := fun p hp =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
  let ι : ℕ → (R →ₐ[k] MvPolynomial (ℕ × R) k ⧸ I) := fun n =>
    { toFun := fun a => q (MvPolynomial.X (n,a))
      map_one' := by
        have := hq _ (Or.inr (Or.inr ⟨n, 1, rfl⟩))
        rw [map_sub, sub_eq_zero, map_one, map_one, map_one] at this
        exact this
      map_mul' := fun a b => by
        have := hq _ (Or.inr (Or.inl ⟨n, a, b, rfl⟩))
        rw [map_sub, sub_eq_zero, map_mul] at this
        exact this
      map_zero' := by
        have := hq _ (Or.inr (Or.inr ⟨n, 0, rfl⟩))
        rw [map_sub, sub_eq_zero, map_zero, map_zero, map_zero] at this
        exact this
      map_add' := fun a b => by
        have := hq _ (Or.inl ⟨n, a, b, rfl⟩)
        rw [map_sub, map_sub, sub_sub, sub_eq_zero] at this
        exact this
      commutes' := fun c => by
        have := hq _ (Or.inr (Or.inr ⟨n, c, rfl⟩))
        rw [map_sub, sub_eq_zero] at this
        exact this }
  refine ⟨CommAlgCat.of k (MvPolynomial (ℕ × R) k ⧸ I), fun A => ⟨?_⟩⟩
  have hI : ∀ (g : ℕ → (R →ₐ[k] A)) (p : MvPolynomial (ℕ × R) k), p ∈ I →
      MvPolynomial.aeval (fun x : ℕ × R => g x.1 x.2) p = 0 := by
    intro g p hp
    have : I ≤ RingHom.ker (MvPolynomial.aeval (R := k) (fun x : ℕ × R => g x.1 x.2)) := by
      refine Ideal.span_le.mpr ?_
      rintro p (⟨n,a,b,rfl⟩ | ⟨n,a,b,rfl⟩ | ⟨n,c,rfl⟩)
      · simp [RingHom.mem_ker]
      · simp [RingHom.mem_ker]
      · simp [RingHom.mem_ker]
    exact this hp
  let E : ((MvPolynomial (ℕ × R) k ⧸ I) →ₐ[k] A) ≃ (ℕ → (R →ₐ[k] A)) :=
    { toFun := fun φ n => φ.comp (ι n)
      invFun := fun g => Ideal.Quotient.liftₐ I (MvPolynomial.aeval (fun x : ℕ × R => g x.1 x.2)) (hI g)
      left_inv := fun φ => by
        refine Ideal.Quotient.algHom_ext k ?_
        refine MvPolynomial.algHom_ext fun x => ?_
        exact MvPolynomial.aeval_X _ _
      right_inv := fun g => by
        funext n
        refine AlgHom.ext fun a => ?_
        change MvPolynomial.aeval (fun x : ℕ × R => g x.1 x.2) (MvPolynomial.X (n,a)) = g n a
        exact MvPolynomial.aeval_X _ _ }
  exact
    { toFun := fun φ n => CommAlgCat.ofHom (E φ.hom n)
      invFun := fun g => CommAlgCat.ofHom (E.symm fun n => (g n).hom)
      left_inv := fun φ => by
        apply CommAlgCat.hom_ext
        exact E.symm_apply_apply φ.hom
      right_inv := fun g => by
        funext n
        apply CommAlgCat.hom_ext
        exact congrFun (E.apply_symm_apply fun n => (g n).hom) n }

lemma gm (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A] :
    ∃ e : (AddMonoidAlgebra k (ℕ →₀ ℤ) →ₐ[k] A) ≃ (ℕ → Aˣ), ∀ (φ : AddMonoidAlgebra k (ℕ →₀ ℤ) →ₐ[k] A) (n : ℕ), (e φ n : A) = φ (AddMonoidAlgebra.single (Finsupp.single n 1) 1) := by
  let E1 := (AddMonoidAlgebra.lift k A (ℕ →₀ ℤ)).symm
  let E2 : (Multiplicative (ℕ →₀ ℤ) →* A) ≃ (Multiplicative (ℕ →₀ ℤ) →* Aˣ) :=
    { toFun := fun f => f.toHomUnits
      invFun := fun g => (Units.coeHom A).comp g
      left_inv := fun f => by ext; simp
      right_inv := fun g => by
        refine MonoidHom.ext fun x => Units.ext ?_
        simp }
  let E3 : (Multiplicative (ℕ →₀ ℤ) →* Aˣ) ≃ ((ℕ →₀ ℤ) →+ Additive Aˣ) := AddMonoidHom.toMultiplicativeLeft.symm
  let E4 : ((ℕ →₀ ℤ) →+ Additive Aˣ) ≃ (ℕ → (ℤ →+ Additive Aˣ)) := Finsupp.liftAddHom.symm.toEquiv
  let E5 : (ℕ → (ℤ →+ Additive Aˣ)) ≃ (ℕ → Aˣ) :=
    Equiv.piCongrRight fun _ => (zmultiplesHom (Additive Aˣ)).symm.trans Additive.toMul
  refine ⟨E1.trans (E2.trans (E3.trans (E4.trans E5))), fun φ n => ?_⟩
  rfl

lemma finab (p : ℕ) (hp : Nat.Prime p) : ∃ χ : K0FinAb →+ ℤ, Function.Surjective χ ∧ ¬ Subsingleton K0FinAb := by
  haveI : Fact p.Prime := ⟨hp⟩
  let F : FreeAbelianGroup {G : AddCommGrpCat.{0} // Finite G} →+ ℤ :=
    FreeAbelianGroup.lift fun G => (padicValNat p (Nat.card G.1) : ℤ)
  have hF : k0FinAbRel ≤ F.ker := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro x ⟨A, B, C, f, g, hfg, hS, rfl⟩
    have hi : Function.Injective f := (AddCommGrpCat.mono_iff_injective f).mp hS.mono_f
    have hs : Function.Surjective g := (AddCommGrpCat.epi_iff_surjective g).mp hS.epi_g
    have he := (ShortComplex.ab_exact_iff_function_exact _).mp hS.exact
    haveI := A.2
    haveI := B.2
    haveI := C.2
    have hc : Nat.card B.1 = Nat.card A.1 * Nat.card C.1 := by
      have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.hom.ker
      have h2 : Nat.card (B.1 ⧸ g.hom.ker) = Nat.card C.1 :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g.hom hs).toEquiv
      have h3 : Nat.card g.hom.ker = Nat.card A.1 := by
        have : g.hom.ker = f.hom.range := by
          ext y
          exact he y
        rw [this]
        exact (Nat.card_congr (AddMonoidHom.ofInjective (f := f.hom) hi).toEquiv).symm
      rw [h1, h2, h3, mul_comm]
    have : padicValNat p (Nat.card B.1) = padicValNat p (Nat.card A.1) + padicValNat p (Nat.card C.1) := by
      rw [hc, padicValNat.mul Nat.card_pos.ne' Nat.card_pos.ne']
    change F _ = 0
    simp only [F, map_sub, FreeAbelianGroup.lift_apply_of, this]
    push_cast
    ring
  let χ : K0FinAb →+ ℤ := QuotientAddGroup.lift k0FinAbRel F hF
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let Z : {G : AddCommGrpCat.{0} // Finite G} := ⟨AddCommGrpCat.of (ZMod p), inferInstanceAs (Finite (ZMod p))⟩
  have h1 : χ (QuotientAddGroup.mk (FreeAbelianGroup.of Z)) = 1 := by
    change F (FreeAbelianGroup.of Z) = 1
    have : Nat.card Z.1 = p := Nat.card_zmod p
    simp only [F, FreeAbelianGroup.lift_apply_of, this, padicValNat.self hp.one_lt, Nat.cast_one]
  have hs : Function.Surjective χ := fun n =>
    ⟨n • (QuotientAddGroup.mk (FreeAbelianGroup.of Z) : FreeAbelianGroup _ ⧸ k0FinAbRel), by
      erw [map_zsmul, h1]; simp⟩
  refine ⟨χ, hs, fun h => ?_⟩
  obtain ⟨a, ha⟩ := hs 0
  obtain ⟨b, hb⟩ := hs 1
  rw [Subsingleton.elim a b, hb] at ha
  exact one_ne_zero ha

lemma finvect (k : Type) [Field k] : ∃ χ : K0FinVect k →+ ℤ, Function.Surjective χ ∧ ¬ Subsingleton (K0FinVect k) := by
  let F : FreeAbelianGroup {V : ModuleCat.{0} k // FiniteDimensional k V} →+ ℤ :=
    FreeAbelianGroup.lift fun V => (Module.finrank k V.1 : ℤ)
  have hF : k0FinVectRel k ≤ F.ker := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro x ⟨A, B, C, f, g, hfg, hS, rfl⟩
    have hi : Function.Injective f := (ModuleCat.mono_iff_injective f).mp hS.mono_f
    have hs : Function.Surjective g := (ModuleCat.epi_iff_surjective g).mp hS.epi_g
    have he := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp hS.exact
    haveI := A.2
    haveI := B.2
    haveI := C.2
    have : Module.finrank k B.1 = Module.finrank k A.1 + Module.finrank k C.1 := by
      have h := LinearMap.finrank_range_add_finrank_ker g.hom
      have h2 : LinearMap.range g.hom = ⊤ := LinearMap.range_eq_top.mpr hs
      have h3 : LinearMap.ker g.hom = LinearMap.range f.hom := he.symm
      rw [h2, h3, finrank_top, LinearMap.finrank_range_of_inj hi] at h
      omega
    change F _ = 0
    simp only [F, map_sub, FreeAbelianGroup.lift_apply_of, this]
    push_cast
    ring
  let χ : K0FinVect k →+ ℤ := QuotientAddGroup.lift (k0FinVectRel k) F hF
  let Z : {V : ModuleCat.{0} k // FiniteDimensional k V} := ⟨ModuleCat.of k k, inferInstanceAs (FiniteDimensional k k)⟩
  have h1 : χ (QuotientAddGroup.mk (FreeAbelianGroup.of Z)) = 1 := by
    change F (FreeAbelianGroup.of Z) = 1
    have : Module.finrank k Z.1 = 1 := Module.finrank_self k
    simp [F, this]
  have hs : Function.Surjective χ := fun n =>
    ⟨n • (QuotientAddGroup.mk (FreeAbelianGroup.of Z) : FreeAbelianGroup _ ⧸ k0FinVectRel k), by
      erw [map_zsmul, h1]; simp⟩
  refine ⟨χ, hs, fun h => ?_⟩
  obtain ⟨a, ha⟩ := hs 0
  obtain ⟨b, hb⟩ := hs 1
  rw [Subsingleton.elim a b, hb] at ha
  exact one_ne_zero ha

end OMA_H_S

open CategoryTheory CategoryTheory.Limits OMA.S_mo_138538 in
theorem OMA.solution : type_of% @OMA.S_mo_138538.main := by
  refine ⟨?_, OMA_H_S.sub AddCommGrpCat.{0}, fun k _ R => OMA_H_S.rep k R, ?_, OMA_H_S.finab, fun k _ => OMA_H_S.finvect k⟩
  · intro C _ _ _
    refine ⟨OMA_H_S.sub C, fun H _ f hf X => ?_⟩
    obtain ⟨S, hS, h1, h2⟩ := OMA_H_S.swindle C X
    have := hf S hS
    rw [h2, h1] at this
    exact right_eq_add.mp this
  · intro k _ A _ _
    refine ⟨?_, OMA_H_S.gm k A⟩
    constructor
    · intro a b h
      exact MvPolynomial.algHom_ext fun n => congrFun h n
    · intro g
      exact ⟨MvPolynomial.aeval g, funext fun n => MvPolynomial.aeval_X g n⟩
