import OMAStatements.S_mo_240299
import Mathlib

namespace OMA_H_S
open TensorProduct

theorem zero_of_fib {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (P : Type*) [AddCommGroup P] [Module R P] [Module B P] [IsScalarTower R B P] [Module.Finite B P]
    (h : ∀ t : PrimeSpectrum R, Subsingleton (t.asIdeal.ResidueField ⊗[R] P)) : Subsingleton P := by
  by_contra hc
  rw [not_subsingleton_iff_nontrivial] at hc
  obtain ⟨q, hq⟩ := (Module.nonempty_support_iff (R := B) (M := P)).mpr hc
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hq
  refine (not_subsingleton_iff_nontrivial.mpr hq) ?_
  let p : PrimeSpectrum R := ⟨q.asIdeal.comap (algebraMap R B), inferInstance⟩
  letI : Algebra p.asIdeal.ResidueField q.asIdeal.ResidueField :=
    (Ideal.ResidueField.map p.asIdeal q.asIdeal (algebraMap R B) rfl).toAlgebra
  haveI : IsScalarTower R p.asIdeal.ResidueField q.asIdeal.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun r => by
      rw [RingHom.algebraMap_toAlgebra, Ideal.ResidueField.map_algebraMap,
        ← IsScalarTower.algebraMap_apply]
  have := h p
  have h1 : Subsingleton (q.asIdeal.ResidueField ⊗[R] P) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R p.asIdeal.ResidueField
      q.asIdeal.ResidueField q.asIdeal.ResidueField P).symm.toEquiv.subsingleton
  refine subsingleton_of_forall_eq 0 fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul a x =>
    have : a ⊗ₜ[R] x = 0 := Subsingleton.elim _ _
    have := congrArg (TensorProduct.AlgebraTensorModule.lift
      (((TensorProduct.mk B q.asIdeal.ResidueField P).restrictScalars₁₂ B R))) this
    simpa using this
  | add a b ha hb => rw [ha, hb, add_zero]

end OMA_H_S

open TensorProduct OMA.S_mo_240299 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_240299.main := by
  intro A R _ _ _ _ ι X
  have key : ∀ Q : FlatQuotient X, (∀ t, RegularAt Q t) →
      Function.Surjective Q.φ ∧
      ∀ i, LinearMap.ker (Q.q i) =
        Submodule.span (X.B i) (X.e i '' (LinearMap.ker Q.φ : Set (R ⊗[A] X.M))) := by
    intro Q hQ
    have nat : ∀ (t : PrimeSpectrum R) i m,
        fib t (Q.ev i) (fib t Q.φ m) = fib t ((Q.q i).restrictScalars R) (fib t (X.e i) m) := by
      intro t i m
      have : Q.ev i ∘ₗ Q.φ = (Q.q i).restrictScalars R ∘ₗ X.e i := LinearMap.ext (Q.ev_φ i)
      have := congrArg (fun f => LinearMap.lTensor t.asIdeal.ResidueField f m) this
      simpa only [LinearMap.lTensor_comp, LinearMap.comp_apply] using this
    have fs : ∀ t : PrimeSpectrum R, Function.Surjective (fib t Q.φ) := by
      intro t n
      have hs : ∀ i, ∃ x, fib t ((Q.q i).restrictScalars R) x = fib t (Q.ev i) n := fun i =>
        LinearMap.lTensor_surjective _ (g := (Q.q i).restrictScalars R) (Q.q_surj i) _
      choose x hx using hs
      have comm : ∀ i j, fib t (Q.qo i j) (fib t (X.resl i j) (x i) - fib t (X.resr i j) (x j)) = 0 := by
        intro i j
        have h1 : Q.qo i j ∘ₗ X.resl i j = Q.resl i j ∘ₗ (Q.q i).restrictScalars R :=
          LinearMap.ext (Q.q_resl i j)
        have h2 : Q.qo i j ∘ₗ X.resr i j = Q.resr i j ∘ₗ (Q.q j).restrictScalars R :=
          LinearMap.ext (Q.q_resr i j)
        have h3 : Q.resl i j ∘ₗ Q.ev i = Q.resr i j ∘ₗ Q.ev j := LinearMap.ext (Q.ev_compat i j)
        have e1 := congrArg (fun f => LinearMap.lTensor t.asIdeal.ResidueField f (x i)) h1
        have e2 := congrArg (fun f => LinearMap.lTensor t.asIdeal.ResidueField f (x j)) h2
        have e3 := congrArg (fun f => LinearMap.lTensor t.asIdeal.ResidueField f n) h3
        simp only [LinearMap.lTensor_comp, LinearMap.comp_apply] at e1 e2 e3
        rw [map_sub]
        unfold fib at hx ⊢
        rw [e1, e2, hx, hx, e3, sub_self]
      obtain ⟨g, hg, hd⟩ := (hQ t).h1 x comm
      have gl : IsGlobal X t (fun i => x i - g i) := by
        intro i j
        rw [map_sub, map_sub]
        rw [sub_eq_sub_iff_sub_eq_sub]
        exact hd i j
      obtain ⟨m, hm⟩ := (hQ t).sections _ gl
      refine ⟨m, ?_⟩
      rw [← sub_eq_zero]
      apply (hQ t).sectionsF
      intro i
      rw [map_sub, nat, hm, map_sub, hg i, sub_zero, hx, sub_self]
    have surj : Function.Surjective Q.φ := by
      have : Subsingleton (Q.N ⧸ LinearMap.range Q.φ) := by
        apply OMA_H_S.zero_of_fib (R := R) (B := R)
        intro t
        refine subsingleton_of_forall_eq 0 fun z => ?_
        obtain ⟨n, rfl⟩ := LinearMap.lTensor_surjective t.asIdeal.ResidueField
          (Submodule.mkQ_surjective (LinearMap.range Q.φ)) z
        obtain ⟨m, rfl⟩ := fs t n
        unfold fib
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.range_mkQ_comp,
          LinearMap.lTensor_zero, LinearMap.zero_apply]
      rw [← LinearMap.range_eq_top]
      exact Submodule.Quotient.subsingleton_iff.mp this
    refine ⟨surj, fun i => ?_⟩
    set H := Submodule.span (X.B i) (X.e i '' (LinearMap.ker Q.φ : Set (R ⊗[A] X.M))) with hH
    have hle : H ≤ LinearMap.ker (Q.q i) := by
      rw [hH, Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker] at hm ⊢
      rw [← Q.ev_φ, hm, map_zero]
    refine le_antisymm ?_ hle
    haveI : IsNoetherianRing (X.B i) := Algebra.FiniteType.isNoetherianRing R (X.B i)
    haveI : IsNoetherian (X.B i) (X.E i) := isNoetherian_of_isNoetherianRing_of_finite _ _
    set K := LinearMap.ker (Q.q i) with hK
    let H' : Submodule (X.B i) K := H.comap K.subtype
    have : Subsingleton (K ⧸ H') := by
      apply OMA_H_S.zero_of_fib (R := R) (B := X.B i)
      intro t
      let k := t.asIdeal.ResidueField
      let j : H →ₗ[R] K := (Submodule.inclusion hle).restrictScalars R
      let ι' : K →ₗ[R] X.E i := K.subtype.restrictScalars R
      have inj : Function.Injective (ι'.lTensor k) := by
        refine LinearMap.lTensor_injective_of_exact_of_flat ((Q.q i).restrictScalars R) (Q.q_surj i)
          ι' Subtype.val_injective ?_ k
        intro y
        exact ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
      have sj : Function.Surjective (j.lTensor k) := by
        have main : ∀ y, fib t ((Q.q i).restrictScalars R) y = 0 →
            y ∈ LinearMap.range ((ι' ∘ₗ j).lTensor k) := by
          intro y hy
          refine (Submodule.span_le (p := LinearMap.range ((ι' ∘ₗ j).lTensor k))).mpr ?_
            ((hQ t).generated i y hy)
          rintro _ ⟨b, x, gl, ker, rfl⟩
          obtain ⟨m, hm⟩ := (hQ t).sections x gl
          have m0 : fib t Q.φ m = 0 := by
            apply (hQ t).sectionsF
            intro i'
            rw [nat, hm, ker]
          obtain ⟨σ, hσ⟩ := Module.projective_lifting_property Q.φ LinearMap.id surj
          let r : (R ⊗[A] X.M) →ₗ[R] LinearMap.ker Q.φ :=
            LinearMap.codRestrict (LinearMap.ker Q.φ) (LinearMap.id - σ ∘ₗ Q.φ) (fun c => by
              have := LinearMap.congr_fun hσ (Q.φ c)
              simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
              simp [this])
          have hr : (LinearMap.ker Q.φ).subtype ∘ₗ r = LinearMap.id - σ ∘ₗ Q.φ := rfl
          obtain ⟨w, hw⟩ : ∃ w, (LinearMap.ker Q.φ).subtype.lTensor k w = m := by
            refine ⟨r.lTensor k m, ?_⟩
            rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hr, LinearMap.lTensor_sub,
              LinearMap.lTensor_id, LinearMap.lTensor_comp, LinearMap.sub_apply,
              LinearMap.comp_apply]
            unfold fib at m0
            rw [m0, map_zero, sub_zero, LinearMap.id_apply]
          rw [← hm i, ← hw]
          clear hw m0 hm
          unfold fib
          induction w using TensorProduct.induction_on with
          | zero => simp
          | tmul a z =>
            have hz : b • X.e i z.1 ∈ H :=
              H.smul_mem b (Submodule.subset_span ⟨z.1, z.2, rfl⟩)
            exact ⟨a ⊗ₜ[R] (⟨_, hz⟩ : H), by simp [ι', j]⟩
          | add a c ha hc =>
            simp only [map_add]
            exact add_mem ha hc
        intro z
        obtain ⟨w, hw⟩ := main (ι'.lTensor k z) (by
          have : (Q.q i).restrictScalars R ∘ₗ ι' = 0 := LinearMap.ext fun a => a.2
          unfold fib
          rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, this, LinearMap.lTensor_zero,
            LinearMap.zero_apply])
        refine ⟨w, inj ?_⟩
        rw [← hw, LinearMap.lTensor_comp, LinearMap.comp_apply]
      refine subsingleton_of_forall_eq 0 fun z => ?_
      obtain ⟨n, rfl⟩ := LinearMap.lTensor_surjective k (g := H'.mkQ.restrictScalars R)
        (Submodule.mkQ_surjective H') z
      obtain ⟨m, rfl⟩ := sj n
      have : H'.mkQ.restrictScalars R ∘ₗ j = 0 := by
        ext a
        exact (Submodule.Quotient.mk_eq_zero H').mpr a.2
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, this, LinearMap.lTensor_zero,
        LinearMap.zero_apply]
    have htop : H' = ⊤ := Submodule.Quotient.subsingleton_iff.mp this
    intro x hx
    have : (⟨x, hx⟩ : K) ∈ H' := htop ▸ Submodule.mem_top
    exact this
  refine ⟨key, fun Q Q' h h' e i => ?_⟩
  rw [(key Q h).2 i, (key Q' h').2 i, e]
