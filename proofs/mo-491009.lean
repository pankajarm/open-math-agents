import OMAStatements.S_mo_491009
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Dimension.Free

namespace OMA.S_mo_491009_Proof

open OMA.S_mo_491009

private lemma zmod2_add_self : ∀ a : ZMod 2, a + a = 0 := by decide

private lemma zmod2_mul_self : ∀ a : ZMod 2, a * a = a := by decide

private lemma zmod2_eq_of_add_eq_zero : ∀ {a b : ZMod 2}, a + b = 0 → a = b := by decide

private def j2ToFun (g : ℕ) : J2 g →ₗ[ZMod 2] (Fin (2 * g) → ZMod 2) :=
  Submodule.liftQ (Submodule.span (ZMod 2) {allOnesVec g})
    { toFun := fun v i => v.1 ⟨i.1, by omega⟩ + v.1 ⟨2 * g + 1, by omega⟩
      map_add' := fun u v => by ext i; simp; ring
      map_smul' := fun c v => by ext i; simp [mul_add] }
    (by
      intro v hv
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      ext i
      change c * 1 + c * 1 = 0
      exact zmod2_add_self (c * 1))

private def j2InvFun (g : ℕ) : (Fin (2 * g) → ZMod 2) →ₗ[ZMod 2] J2 g where
  toFun w :=
    Submodule.Quotient.mk
      ⟨fun k =>
        if hk : k.1 < 2 * g then w ⟨k.1, hk⟩
        else if k.1 = 2 * g then ∑ i : Fin (2 * g), w i
        else 0,
       by
         change ∑ k : Fin (2 * g + 2),
           (if hk : k.1 < 2 * g then w ⟨k.1, hk⟩
            else if k.1 = 2 * g then ∑ i : Fin (2 * g), w i
            else 0) = 0
         rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
         have h1 :
             (∑ x : Fin (2 * g),
               if hk : x.castSucc.castSucc.1 < 2 * g then w ⟨x.castSucc.castSucc.1, hk⟩
               else if x.castSucc.castSucc.1 = 2 * g then ∑ i : Fin (2 * g), w i
               else 0) = ∑ i : Fin (2 * g), w i := by
           apply Finset.sum_congr rfl
           intro x _
           simp only [Fin.val_castSucc, x.2, ↓reduceDIte]
         have h2 :
             (if hk : (Fin.last (2 * g)).castSucc.1 < 2 * g then w ⟨(Fin.last (2 * g)).castSucc.1, hk⟩
              else if (Fin.last (2 * g)).castSucc.1 = 2 * g then ∑ i : Fin (2 * g), w i
              else 0) = ∑ i : Fin (2 * g), w i := by
           simp
         have h3 :
             (if hk : (Fin.last (2 * g + 1)).1 < 2 * g then w ⟨(Fin.last (2 * g + 1)).1, hk⟩
              else if (Fin.last (2 * g + 1)).1 = 2 * g then ∑ i : Fin (2 * g), w i
              else 0) = 0 := by
           simp
         rw [h1, h2, h3, add_zero]
         exact zmod2_add_self _⟩
  map_add' w₁ w₂ := by
    rw [← Submodule.Quotient.mk_add]
    congr 1
    ext k
    by_cases hk : k.1 < 2 * g
    · simp [hk]
    · by_cases hk2 : k.1 = 2 * g
      · simp [hk, hk2, Finset.sum_add_distrib]
      · simp [hk, hk2]
  map_smul' c w := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    congr 1
    ext k
    by_cases hk : k.1 < 2 * g
    · simp [hk]
    · by_cases hk2 : k.1 = 2 * g
      · simp [hk, hk2, Finset.mul_sum]
      · simp [hk, hk2]

private lemma finrank_J2 (g : ℕ) : Module.finrank (ZMod 2) (J2 g) = 2 * g := by
  let e : J2 g ≃ₗ[ZMod 2] (Fin (2 * g) → ZMod 2) :=
    LinearEquiv.ofLinear (j2ToFun g) (j2InvFun g)
      (by
        ext w i
        simp [j2ToFun, j2InvFun, i.2])
      (by
        apply Submodule.linearMap_qext
        ext v
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply]
        change j2InvFun g (j2ToFun g (Submodule.Quotient.mk v)) = Submodule.Quotient.mk v
        simp only [j2InvFun, j2ToFun, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Submodule.Quotient.eq]
        rw [Submodule.mem_span_singleton]
        refine ⟨v.1 ⟨2 * g + 1, by omega⟩, ?_⟩
        ext k
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, allOnesVec, mul_one,
          Submodule.coe_sub, Pi.sub_apply, j2InvFun, j2ToFun, Submodule.liftQ_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hk : k.1 < 2 * g
        · simp only [hk, ↓reduceDIte]
          have hsub : v.1 k + v.1 ⟨2 * g + 1, by omega⟩ - v.1 k = v.1 ⟨2 * g + 1, by omega⟩ := by
            ring
          exact hsub.symm
        · by_cases hk2 : k.1 = 2 * g
          · have hlt : ¬ (2 * g < 2 * g) := lt_irrefl _
            simp only [hk2, hlt, ↓reduceDIte, ↓reduceIte]
            have hsum : ∑ i : Fin (2 * g + 2), v.1 i = 0 := v.2
            rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum
            have hk_eq : k = (Fin.last (2 * g)).castSucc := by
              ext; simp [hk2]
            rw [hk_eq]
            have hlast : (⟨2 * g + 1, by omega⟩ : Fin (2 * g + 2)) = Fin.last (2 * g + 1) := by
              ext; simp
            rw [hlast]
            have hsum2 :
                (∑ i : Fin (2 * g), (v.1 ⟨i.1, by omega⟩ + v.1 (Fin.last (2 * g + 1)))) =
                  (∑ i : Fin (2 * g), v.1 i.castSucc.castSucc) +
                    (2 * g : ℕ) • v.1 (Fin.last (2 * g + 1)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              rfl
            have h2g : (2 * g : ℕ) • v.1 (Fin.last (2 * g + 1)) = 0 := by
              rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
              have h2 : (2 : ZMod 2) = 0 := rfl
              rw [h2, zero_mul, zero_mul]
            rw [hsum2, h2g, add_zero]
            have h1 : (∑ i : Fin (2 * g), v.1 i.castSucc.castSucc) -
                v.1 (Fin.last (2 * g)).castSucc = v.1 (Fin.last (2 * g + 1)) := by
              have hadd : (∑ i : Fin (2 * g), v.1 i.castSucc.castSucc) -
                  v.1 (Fin.last (2 * g)).castSucc + v.1 (Fin.last (2 * g + 1)) = 0 := by
                have hz := zmod2_add_self (v.1 (Fin.last (2 * g)).castSucc)
                calc
                  (∑ i : Fin (2 * g), v.1 i.castSucc.castSucc) -
                      v.1 (Fin.last (2 * g)).castSucc + v.1 (Fin.last (2 * g + 1))
                      = (∑ i : Fin (2 * g), v.1 i.castSucc.castSucc) +
                          v.1 (Fin.last (2 * g)).castSucc + v.1 (Fin.last (2 * g + 1)) -
                          (v.1 (Fin.last (2 * g)).castSucc + v.1 (Fin.last (2 * g)).castSucc) := by ring
                  _ = 0 - 0 := by rw [hsum, hz]
                  _ = 0 := sub_self 0
              exact zmod2_eq_of_add_eq_zero hadd
            exact h1.symm
          · simp only [hk, hk2, ↓reduceDIte, ↓reduceIte]
            have hk_eq : k = ⟨2 * g + 1, by omega⟩ := by
              ext; simp only [Fin.val_mk]; omega
            rw [hk_eq]
            have hadd : ((0 : ZMod 2) - v.1 ⟨2 * g + 1, by omega⟩) + v.1 ⟨2 * g + 1, by omega⟩ = 0 := by
              ring
            exact (zmod2_eq_of_add_eq_zero hadd).symm)
  rw [e.finrank_eq, Module.finrank_eq_card_basis (Pi.basisFun (ZMod 2) (Fin (2 * g))),
    Fintype.card_fin]

private lemma weilForm_mk (g : ℕ) (u w : evenSubmodule g) :
    weilForm g (Submodule.Quotient.mk u) (Submodule.Quotient.mk w) =
      ∑ i : Fin (2 * g + 2), u.1 i * w.1 i :=
  rfl

private lemma weilForm_alt (g : ℕ) (x : J2 g) : weilForm g x x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ u =>
      rw [weilForm_mk]
      have h : (∑ i : Fin (2 * g + 2), u.1 i * u.1 i) = ∑ i : Fin (2 * g + 2), u.1 i :=
        Finset.sum_congr rfl fun i _ => zmod2_mul_self (u.1 i)
      rw [h]
      exact u.2

private lemma weilForm_nondeg (g : ℕ) (x : J2 g) (hx : ∀ y : J2 g, weilForm g x y = 0) :
    x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ u =>
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
      refine ⟨u.1 ⟨0, by omega⟩, ?_⟩
      ext i
      have hpair := hx (ePair g ⟨0, by omega⟩ i)
      rw [ePair, weilForm_mk] at hpair
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpair
      have heq := zmod2_eq_of_add_eq_zero hpair
      simpa [allOnesVec] using heq

private lemma weilForm_ePair (g : ℕ) (i j k l : Fin (2 * g + 2)) (hij : i ≠ j) (hkl : k ≠ l) :
    weilForm g (ePair g i j) (ePair g k l) =
      ((({i, j} : Finset (Fin (2 * g + 2))) ∩ {k, l}).card : ZMod 2) := by
  rw [ePair, ePair, weilForm_mk]
  have hlhs :
      (∑ m : Fin (2 * g + 2),
        ((Pi.single i (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) m +
         (Pi.single j (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) m) *
        ((Pi.single k (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) m +
         (Pi.single l (1 : ZMod 2) : Fin (2 * g + 2) → ZMod 2) m)) =
      (if i = k then (1 : ZMod 2) else 0) + (if i = l then 1 else 0) +
      (if j = k then 1 else 0) + (if j = l then 1 else 0) := by
    simp only [add_mul, mul_add, Finset.sum_add_distrib, Pi.single_apply]
    have h1 : ∀ a b : Fin (2 * g + 2),
        (∑ m : Fin (2 * g + 2), (if m = a then (1 : ZMod 2) else 0) * (if m = b then 1 else 0)) =
        if a = b then 1 else 0 := by
      intro a b
      rw [Finset.sum_eq_single a]
      · simp
      · intro m _ hma; simp [hma]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [h1 i k, h1 i l, h1 j k, h1 j l]
    ring
  simp only [Pi.add_apply]
  rw [hlhs]
  have hmem : ∀ x : Fin (2 * g + 2),
      (if x ∈ ({k, l} : Finset (Fin (2 * g + 2))) then (1 : ZMod 2) else 0) =
        (if x = k then 1 else 0) + (if x = l then 1 else 0) := by
    intro x
    by_cases hxk : x = k <;> by_cases hxl : x = l
    · exact absurd (hxk.symm.trans hxl) hkl
    · simp [hxk, hkl]
    · simp [hxl, hkl.symm]
    · simp [hxk, hxl]
  have hcard :
      ((({i, j} : Finset (Fin (2 * g + 2))) ∩ {k, l}).card : ZMod 2) =
        (if i ∈ ({k, l} : Finset (Fin (2 * g + 2))) then (1 : ZMod 2) else 0) +
        (if j ∈ ({k, l} : Finset (Fin (2 * g + 2))) then (1 : ZMod 2) else 0) := by
    rw [show ({i, j} : Finset (Fin (2 * g + 2))) ∩ {k, l} =
          Finset.filter (fun x => x ∈ ({k, l} : Finset (Fin (2 * g + 2)))) {i, j} from by ext x; simp,
      Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Finset.sum_pair hij]
    simp
  rw [hcard, hmem i, hmem j]
  ring

private lemma sign_zmod2_add {K : Type} [Field K] (a b : ZMod 2) :
    (if a + b = 0 then (1 : K) else -1) =
      (if a = 0 then (1 : K) else -1) * (if b = 0 then (1 : K) else -1) := by
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [h10, h11]

private lemma sign_zmod2_natCast {K : Type} [Field K] (n : ℕ) :
    (if (n : ZMod 2) = 0 then (1 : K) else -1) = (-1 : K) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ, sign_zmod2_add, ih, pow_succ]
      have h1 : (1 : ZMod 2) ≠ 0 := by decide
      simp [h1]

private lemma part3 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (g : ℕ) :
    (∀ x y z : J2 g, weilPairingK K g (x + y) z = weilPairingK K g x z * weilPairingK K g y z) ∧
    (∀ x y z : J2 g, weilPairingK K g x (y + z) = weilPairingK K g x y * weilPairingK K g x z) ∧
    (∀ x : J2 g, weilPairingK K g x x = 1) ∧
    (∀ x : J2 g, (∀ y : J2 g, weilPairingK K g x y = 1) → x = 0) ∧
    (∀ i j k l : Fin (2 * g + 2), i ≠ j → k ≠ l →
      weilPairingK K g (ePair g i j) (ePair g k l) =
        (-1 : K) ^ (({i, j} : Finset (Fin (2 * g + 2))) ∩ {k, l}).card) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    unfold weilPairingK
    rw [map_add, LinearMap.add_apply, sign_zmod2_add]
  · intro x y z
    unfold weilPairingK
    rw [map_add, sign_zmod2_add]
  · intro x
    unfold weilPairingK
    rw [weilForm_alt]
    simp
  · intro x hx
    apply weilForm_nondeg g x
    intro y
    have hy := hx y
    unfold weilPairingK at hy
    by_contra hne
    rw [if_neg hne] at hy
    have h20 : (2 : K) = 0 := by
      have : (1 : K) + 1 = 0 := by
        calc (1 : K) + 1 = (-1 : K) + 1 := by rw [hy]
        _ = 0 := by ring
      simpa [one_add_one_eq_two] using this
    exact h2 h20
  · intro i j k l hij hkl
    unfold weilPairingK
    rw [weilForm_ePair g i j k l hij hkl, sign_zmod2_natCast]

private lemma part4 (K : Type) [Field K] (g : ℕ) (c : Fin (2 * g + 2) → K)
    (hc : Function.Injective c) :
    (∀ i j k l : Fin (2 * g + 2),
      i ≠ j → k ≠ l → Disjoint ({i, j} : Finset (Fin (2 * g + 2))) {k, l} →
      (weierstrassRat c i j (c k) / weierstrassRat c i j (c l)) /
        (weierstrassRat c k l (c i) / weierstrassRat c k l (c j)) =
        weilPairingK K g (ePair g i j) (ePair g k l)) ∧
    (∀ i j l : Fin (2 * g + 2),
      i ≠ j → i ≠ l → j ≠ l →
      ((c i - c l) / (c i - c j)) /
        ((weierstrassRat c i l (c j))⁻¹ * weierstrassRat c i j (c l)) =
        weilPairingK K g (ePair g i j) (ePair g i l)) := by
  constructor
  · intro i j k l hij hkl hdisj
    have hcard : (({i, j} : Finset (Fin (2 * g + 2))) ∩ {k, l}).card = 0 := by
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
    have hrhs : weilPairingK K g (ePair g i j) (ePair g k l) = 1 := by
      unfold weilPairingK
      rw [weilForm_ePair g i j k l hij hkl, hcard]
      simp
    rw [hrhs]
    have hik : i ≠ k := by
      rintro rfl
      exact Finset.disjoint_left.mp hdisj (show i ∈ ({i, j} : Finset _) by simp) (by simp)
    have hil : i ≠ l := by
      rintro rfl
      exact Finset.disjoint_left.mp hdisj (show i ∈ ({i, j} : Finset _) by simp) (by simp)
    have hjk : j ≠ k := by
      rintro rfl
      exact Finset.disjoint_left.mp hdisj (show j ∈ ({i, j} : Finset _) by simp) (by simp)
    have hjl : j ≠ l := by
      rintro rfl
      exact Finset.disjoint_left.mp hdisj (show j ∈ ({i, j} : Finset _) by simp) (by simp)
    have h1 : c k - c i ≠ 0 := sub_ne_zero.mpr (hc.ne hik.symm)
    have h2 : c k - c j ≠ 0 := sub_ne_zero.mpr (hc.ne hjk.symm)
    have h3 : c l - c i ≠ 0 := sub_ne_zero.mpr (hc.ne hil.symm)
    have h4 : c l - c j ≠ 0 := sub_ne_zero.mpr (hc.ne hjl.symm)
    have h5 : c i - c k ≠ 0 := sub_ne_zero.mpr (hc.ne hik)
    have h6 : c i - c l ≠ 0 := sub_ne_zero.mpr (hc.ne hil)
    have h7 : c j - c k ≠ 0 := sub_ne_zero.mpr (hc.ne hjk)
    have h8 : c j - c l ≠ 0 := sub_ne_zero.mpr (hc.ne hjl)
    unfold weierstrassRat
    field_simp
    ring
  · intro i j l hij hil hjl
    have hinter : ({i, j} : Finset (Fin (2 * g + 2))) ∩ {i, l} = {i} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx1 | hx1, hx2 | hx2⟩
        · exact hx1
        · exact hx1
        · exact hx2
        · exact absurd (hx1.symm.trans hx2) hjl
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
    have hrhs : weilPairingK K g (ePair g i j) (ePair g i l) = -1 := by
      unfold weilPairingK
      rw [weilForm_ePair g i j i l hij hil, hinter, Finset.card_singleton]
      have h1 : ((1 : ℕ) : ZMod 2) ≠ 0 := by decide
      simp [h1]
    rw [hrhs]
    have h1 : c i - c l ≠ 0 := sub_ne_zero.mpr (hc.ne hil)
    have h2 : c i - c j ≠ 0 := sub_ne_zero.mpr (hc.ne hij)
    have h3 : c j - c i ≠ 0 := sub_ne_zero.mpr (hc.ne hij.symm)
    have h4 : c j - c l ≠ 0 := sub_ne_zero.mpr (hc.ne hjl)
    have h5 : c l - c i ≠ 0 := sub_ne_zero.mpr (hc.ne hil.symm)
    have h6 : c l - c j ≠ 0 := sub_ne_zero.mpr (hc.ne hjl.symm)
    unfold weierstrassRat
    field_simp
    ring

end OMA.S_mo_491009_Proof

open OMA.S_mo_491009 OMA.S_mo_491009_Proof

theorem OMA.solution : type_of% @OMA.S_mo_491009.main :=
  ⟨finrank_J2,
   fun g => ⟨weilForm_alt g, weilForm_nondeg g, weilForm_ePair g⟩,
   part3,
   part4⟩
