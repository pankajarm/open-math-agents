import OMAStatements.S_mo_250653
import Mathlib

namespace OMA_H_S
open OMA.S_mo_250653

lemma geom (p : ℕ) : Nonempty (GeomPi1 p ≃* FreeGroup (Fin p)) := by
  let P : FreeGroup (Fin p) := (List.ofFn (fun i : Fin p => FreeGroup.of i)).prod
  let f : Fin (p+1) → FreeGroup (Fin p) := Fin.snoc (fun i => FreeGroup.of i) P⁻¹
  have hf : ∀ r ∈ geomRels p, FreeGroup.lift f r = 1 := by
    intro r hr
    rw [geomRels, Set.mem_singleton_iff] at hr
    subst hr
    rw [map_list_prod, List.map_ofFn, List.ofFn_succ', List.prod_concat]
    simp [Function.comp_def, f, P]
  let a : GeomPi1 p →* FreeGroup (Fin p) := PresentedGroup.toGroup hf
  let b : FreeGroup (Fin p) →* GeomPi1 p :=
    FreeGroup.lift (fun i => PresentedGroup.of i.castSucc)
  have rel : (List.ofFn (fun i : Fin p => (PresentedGroup.of i.castSucc : GeomPi1 p))).prod
      * PresentedGroup.of (Fin.last p) = 1 := by
    have h : PresentedGroup.mk (geomRels p)
        (List.ofFn (fun i : Fin (p + 1) => FreeGroup.of i)).prod = 1 :=
      PresentedGroup.one_of_mem rfl
    rw [map_list_prod, List.map_ofFn, List.ofFn_succ', List.prod_concat] at h
    exact h
  refine ⟨MonoidHom.toMulEquiv a b ?_ ?_⟩
  · apply PresentedGroup.ext
    intro x
    induction x using Fin.lastCases with
    | last =>
      have : b P = (List.ofFn (fun i : Fin p => (PresentedGroup.of i.castSucc : GeomPi1 p))).prod := by
        simp only [P, map_list_prod, List.map_ofFn]
        congr 2
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, a, PresentedGroup.toGroup.of, f,
        Fin.snoc_last, map_inv, this]
      exact inv_eq_of_mul_eq_one_right rel
    | cast i => simp [a, b, f]
  · apply FreeGroup.ext_hom
    intro i
    simp [a, b, f]

lemma arith (p : ℕ) (hp : 2 ≤ p) : Nonempty (Abelianization (ArithPi1 p) ≃*
        Multiplicative ℤ × (Fin p → Multiplicative (ZMod (p - 1)))) := by
  let T := Multiplicative ℤ × (Fin p → Multiplicative (ZMod (p - 1)))
  let f : Fin p ⊕ Unit → T := Sum.elim
    (fun i => (1, Pi.mulSingle i (Multiplicative.ofAdd 1)))
    (fun _ => (Multiplicative.ofAdd 1, 1))
  have hz : ∀ x : Multiplicative (ZMod (p-1)), x ^ p = x := by
    intro x
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, nsmul_eq_mul]
    have : (p : ZMod (p-1)) = 1 := by
      have h := ZMod.natCast_self (p-1)
      rwa [Nat.cast_sub (by omega), Nat.cast_one, sub_eq_zero] at h
    rw [this, one_mul]
  have hf : ∀ r ∈ arithRels p, FreeGroup.lift f r = 1 := by
    rintro r ⟨i, rfl⟩
    simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
    have : (f (Sum.inl i))^p = f (Sum.inl i) := by
      refine Prod.ext (one_pow _) (funext fun j => ?_)
      exact hz _
    rw [this, mul_comm (f _), mul_inv_cancel_right, mul_inv_cancel]
  let a : Abelianization (ArithPi1 p) →* T := Abelianization.lift (PresentedGroup.toGroup hf)
  let g : Fin p → Abelianization (ArithPi1 p) := fun i =>
    Abelianization.of (PresentedGroup.of (Sum.inl i))
  let F : Abelianization (ArithPi1 p) := Abelianization.of (PresentedGroup.of (Sum.inr ()))
  have hg : ∀ i, (g i)^(p-1) = 1 := by
    intro i
    have h : PresentedGroup.mk (arithRels p) (FreeGroup.of (Sum.inr ()) * FreeGroup.of (Sum.inl i) *
      (FreeGroup.of (Sum.inr ()))⁻¹ * ((FreeGroup.of (Sum.inl i)) ^ p)⁻¹) = 1 :=
      PresentedGroup.one_of_mem ⟨i, rfl⟩
    have h' := congrArg Abelianization.of h
    simp only [map_mul, map_inv, map_pow, map_one] at h'
    change F * g i * F⁻¹ * (g i ^ p)⁻¹ = 1 at h'
    rw [mul_comm F, mul_inv_cancel_right, mul_inv_eq_one] at h'
    have e : g i ^ p = g i ^ (p-1) * g i := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [e] at h'
    exact right_eq_mul.1 h'
  let z : (i : Fin p) → ZMod (p-1) →+ Additive (Abelianization (ArithPi1 p)) := fun i =>
    ZMod.lift (p-1) ⟨zmultiplesHom _ (Additive.ofMul (g i)), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hg, ofMul_one]⟩
  have z1 : ∀ i, z i 1 = Additive.ofMul (g i) := by
    intro i
    have := ZMod.lift_coe (p-1) ⟨zmultiplesHom _ (Additive.ofMul (g i)), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hg, ofMul_one]⟩ 1
    simpa [z] using this
  let c : (i : Fin p) → Multiplicative (ZMod (p-1)) →* Abelianization (ArithPi1 p) := fun i =>
    AddMonoidHom.toMultiplicativeLeft (z i)
  let b : T →* Abelianization (ArithPi1 p) :=
    MonoidHom.coprod (zpowersHom _ F) (∏ i, (c i).comp (Pi.evalMonoidHom _ i))
  have bd : ∀ (n : Multiplicative ℤ) (v : Fin p → Multiplicative (ZMod (p - 1))),
      b (n, v) = F ^ n.toAdd * ∏ i, c i (v i) := by
    intro n v
    change _ * (∏ i, (c i).comp (Pi.evalMonoidHom _ i)) v = _
    rw [MonoidHom.finsetProd_apply]
    rfl
  have bg : ∀ i, b (f (Sum.inl i)) = g i := by
    intro i
    simp only [f, Sum.elim_inl, bd, toAdd_one, zpow_zero, one_mul]
    rw [Finset.prod_eq_single i]
    · rw [Pi.mulSingle_eq_same]
      exact congrArg Additive.toMul (z1 i)
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, map_one]
    · simp
  refine ⟨MonoidHom.toMulEquiv a b ?_ ?_⟩
  · apply Abelianization.hom_ext
    apply PresentedGroup.ext
    rintro (i | u)
    · change b (a (g i)) = g i
      have : a (g i) = f (Sum.inl i) := by simp [a, g]
      rw [this, bg]
    · change b (a F) = F
      have : a F = f (Sum.inr ()) := by simp [a, F]
      rw [this]
      simp [f, bd]
  · have h1 : (a.comp b).comp (MonoidHom.inl _ _) = MonoidHom.inl _ _ := by
      apply MonoidHom.ext_mint
      change a (b (Multiplicative.ofAdd 1, 1)) = (Multiplicative.ofAdd 1, 1)
      rw [bd]
      simp [a, F, f]
    have h2 : ∀ i, ((a.comp b).comp (MonoidHom.inr _ _)).comp (MonoidHom.mulSingle _ i)
        = (MonoidHom.inr (Multiplicative ℤ) (Fin p → Multiplicative (ZMod (p - 1)))).comp
          (MonoidHom.mulSingle (fun _ : Fin p => Multiplicative (ZMod (p - 1))) i) := by
      intro i
      have key : (a.comp b) (f (Sum.inl i)) = f (Sum.inl i) := by
        rw [MonoidHom.comp_apply, bg]; simp [a, g]
      refine MonoidHom.ext fun x => ?_
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
      have ex : x = (Multiplicative.ofAdd (1 : ZMod (p-1)))^k := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_zpow, toAdd_ofAdd, zsmul_one, hk]
      have e : (MonoidHom.inr (Multiplicative ℤ) (Fin p → Multiplicative (ZMod (p - 1))))
          (Pi.mulSingle i x) = (f (Sum.inl i))^k := by
        rw [ex, Pi.mulSingle_zpow]
        exact Prod.ext (one_zpow _).symm rfl
      change (a.comp b) ((MonoidHom.inr (Multiplicative ℤ) (Fin p → Multiplicative (ZMod (p - 1))))
        (Pi.mulSingle i x)) = (MonoidHom.inr (Multiplicative ℤ) (Fin p → Multiplicative (ZMod (p - 1))))
        (Pi.mulSingle i x)
      rw [e, map_zpow, key]
    have h3 : (a.comp b).comp (MonoidHom.inr _ _) = MonoidHom.inr _ _ :=
      MonoidHom.functions_ext _ _ _ (fun i x => DFunLike.congr_fun (h2 i) x)
    ext1 ⟨m, v⟩
    have e : ((m, v) : T) = MonoidHom.inl _ _ m * MonoidHom.inr _ _ v := by simp
    rw [e, map_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun h1 m) (DFunLike.congr_fun h3 v)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_250653.main := by
  intro p hp
  have hc : Nat.Coprime p (p-1) := (Nat.coprime_self_sub_right (by omega)).2 (Nat.coprime_one_right p)
  refine ⟨OMA_H_S.geom p, OMA_H_S.arith p hp, hc, hc.pow_right _, fun m hm => ?_⟩
  have := (ZMod.unitOfCoprime p hm).mulLeft_bijective
  simpa [Units.mulLeft, ZMod.coe_unitOfCoprime] using this
