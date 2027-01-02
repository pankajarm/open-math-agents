import OMAStatements.S_mo_329889_c2
import Mathlib.Tactic.Ring

open CategoryTheory OMA.S_mo_329889_c2

private lemma regular (R S : Type) [Ring R] [Ring S] (f : R →+* S) :
    (ModuleCat.restrictScalars.{0} f).IsEquivalence ↔ Function.Bijective f := by
  constructor
  · intro hf
    let T := ModuleCat.restrictScalars.{0} f
    let M := T.objPreimage (ModuleCat.of R R)
    let e : T.obj M ≃ₗ[R] R := (T.objObjPreimageIso (ModuleCat.of R R)).toLinearEquiv
    let m : M := e.symm 1
    have hm : e m = 1 := e.apply_symm_apply _
    have left (a : R) : e (f a • m) = a := by
      change e (a • (show T.obj M from m)) = a
      rw [map_smul, hm, smul_eq_mul, mul_one]
    let U := ModuleCat.of S S
    let g : T.obj M →ₗ[R] T.obj U :=
      { toFun := fun x => f (e x)
        map_add' := by intros; rw [map_add,map_add]; rfl
        map_smul' := by
          intro a x
          change f (e (a • x)) = f a * f (e x)
          rw [map_smul,smul_eq_mul,map_mul] }
    let p : T.obj M ⟶ T.obj U := ModuleCat.ofHom (X := T.obj M) (Y := T.obj U) g
    let w : M ⟶ U := T.preimage p
    have hw (x : M) : w x = f (e x) := by
      have h : T.map w = p := T.map_preimage p
      exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) x
    constructor
    · intro a b hab
      rw [← left a, ← left b, hab]
    · intro s
      refine ⟨e (s • m), ?_⟩
      have hone : (w m : S) = 1 := (hw m).trans ((congrArg f hm).trans (map_one f))
      exact (hw _).symm.trans ((map_smul w.hom s m).trans
        (show s * (w m : S) = s by rw [hone, mul_one]))
  · intro hf
    let e := RingEquiv.ofBijective f hf
    exact ModuleCat.restrictScalars_isEquivalence_of_ringEquiv e

private lemma groupAlg (G H : Type) [Group G] [Group H] (f : G →* H) :
    Function.Bijective (MonoidAlgebra.mapDomainRingHom ℚ f) ↔ Function.Bijective f := by
  constructor
  · intro h
    constructor
    · intro a b hab
      apply (MonoidAlgebra.single_left_inj (one_ne_zero : (1:ℚ) ≠ 0)).mp
      apply h.1
      simp [hab]
    · intro b
      obtain ⟨x,hx⟩ := h.2 (MonoidAlgebra.single b 1)
      by_contra hb
      have hz : (MonoidAlgebra.mapDomainRingHom ℚ f x).coeff b = 0 :=
        Finsupp.mapDomain_of_notMem_range x.coeff b hb
      rw [hx] at hz
      simp at hz
  · intro h
    exact (MonoidAlgebra.mapDomainRingEquiv ℚ (MulEquiv.ofBijective f h)).bijective

private lemma erase {G : Type} [Group G] (n : ℕ) (c : (Fin (n+2) → G) → ℚ)
    (hc : ∀ x, δ c x = 0) (g : G) (x : Fin (n+2) → G) :
    (∑ i : Fin (n+2), (-1 : ℚ)^i.val * c (Fin.cons g (i.removeNth x))) = c x := by
  have h := hc (Fin.cons g x)
  rw [δ, Fin.sum_univ_succ] at h
  have h0 : (0 : Fin (n+3)).removeNth (α := fun _ => G) (Fin.cons g x) = x := by
    funext i
    simp [Fin.removeNth]
  have he (i : Fin (n+2)) :
      i.succ.removeNth (α := fun _ => G) (Fin.cons g x) = Fin.cons g (i.removeNth x) :=
    Fin.cons_comp_succ_succAbove g x i
  simp only [h0, he, Fin.val_zero, Fin.val_succ, pow_zero, one_mul,
    pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib] at h
  exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h)).symm

theorem OMA.solution : type_of% @OMA.S_mo_329889_c2.main := by
  refine ⟨regular, ?_, ?_⟩
  · intro G H _ _ f
    rw [regular, groupAlg]
  intro G _ _ n c hin hc
  let u (x : Fin (n+1) → G) := (Fintype.card G : ℚ)⁻¹ * ∑ g : G, c (Fin.cons g x)
  refine ⟨u,?_,?_⟩
  · intro a x
    unfold u
    congr 1
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft a)
    intro g
    have h : Fin.cons (a * g) (fun i => a * x i) =
        (fun i => a * (Fin.cons g x : Fin (n+2) → G) i) := by
      funext i
      cases i using Fin.cases <;> simp
    change c (Fin.cons g x) = c (Fin.cons (a * g) (fun i => a * x i))
    rw [h,hin]
  · funext x
    have hn : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    calc
      δ u x = (Fintype.card G : ℚ)⁻¹ * ∑ i : Fin (n+2),
          ∑ g : G, (-1 : ℚ)^i.val * c (Fin.cons g (i.removeNth x)) := by
            simp only [δ, u, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro g _
            ring
      _ = c x := by
        rw [Finset.sum_comm]
        simp only [erase n c hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
