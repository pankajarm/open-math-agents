import OMAStatements.S_mo_234713_c2
open OMA.S_mo_234713_c2
open scoped LinearAlgebra.Projectivization

variable {K : Type} [Field K] {r : ℕ}

private lemma fiberCount (x : V K r) (hx : x ≠ 0) :
    Nat.card {y : V K r // x ⬝ᵥ y = 0} = Nat.card K ^ r := by
  let L : V K r →ₗ[K] K := {
    toFun := fun y => x ⬝ᵥ y
    map_add' := fun _ _ => dotProduct_add _ _ _
    map_smul' := fun c y => dotProduct_smul c x y }
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  have hr : LinearMap.range L = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro b
    refine ⟨Pi.single i (b / x i), ?_⟩
    change x ⬝ᵥ Pi.single i (b / x i) = b
    rw [dotProduct_single, mul_div_cancel₀ _ hi]
  have h := L.finrank_range_add_finrank_ker
  rw [hr, finrank_top, Module.finrank_self] at h
  have hh : Module.finrank K (V K r) = r+1 := by simp [V]
  have hk : Module.finrank K (LinearMap.ker L) = r := by omega
  change Nat.card (LinearMap.ker L) = _
  rw [Module.natCard_eq_pow_finrank (K := K), hk]

private lemma coneCount (K : Type) [Field K] [Finite K] (r : ℕ) :
    Nat.card {v : V K r × V K r // isotropic v} =
    Nat.card K ^ (2*r+1) + Nat.card K ^ r * (Nat.card K - 1) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hv : Nat.card (V K r) = Nat.card K ^ (r+1) := by simp [V]
  let e := Equiv.subtypeProdEquivSigmaSubtype (fun x y : V K r => x ⬝ᵥ y = 0)
  refine (Nat.card_congr e).trans ?_
  rw [Nat.card_sigma]
  have h : ∀ x : V K r, Nat.card {y : V K r // x ⬝ᵥ y = 0} =
      Nat.card K ^ r + if x = 0 then Nat.card K ^ r * (Nat.card K - 1) else 0 := by
    intro x
    by_cases hx : x = 0
    · subst x
      have hz : Nat.card {y : V K r // (0 : V K r) ⬝ᵥ y = 0} = Nat.card (V K r) :=
        Nat.card_congr (Equiv.subtypeUnivEquiv (fun y => by simp))
      rw [hz, hv, if_pos rfl, pow_succ]
      have he : Nat.card K = 1 + (Nat.card K - 1) := by omega
      conv_lhs => rhs; rw [he]
      rw [mul_add, mul_one]
    · rw [if_neg hx, add_zero, fiberCount x hx]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hv, smul_eq_mul, ← pow_add]
  simp [show r+1+r = 2*r+1 by omega]

theorem OMA.solution : type_of% @OMA.S_mo_234713_c2.main := by
  classical
  intro K _ _ r
  let B := V K r × V K r
  let A := {v : B // isotropic v}
  let Z := {p : ℙ K B // isotropic p.rep}
  let z : A := ⟨0, by simp [isotropic]⟩
  let e : {v : A // v ≠ z} ≃ {v : {u : B // u ≠ 0} // isotropic v.1} :=
    { toFun := fun v => ⟨⟨v.1.1, fun h => v.2 (Subtype.ext h)⟩,v.1.2⟩
      invFun := fun v => ⟨⟨v.1.1,v.2⟩, fun h => v.1.2 (congrArg Subtype.val h)⟩ }
  let f := Projectivization.nonZeroEquivProjectivizationProdUnits K B
  have hv : ∀ v : {u : B // u ≠ 0}, isotropic v.1 ↔ isotropic (f v).1.rep := by
    intro v
    change isotropic v.1 ↔ isotropic (Projectivization.mk K v.1 v.2).rep
    obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep K v.1 v.2
    rw [← ha]
    change isotropic v.1 ↔ isotropic ((a : K) • v.1)
    change _ ↔ ((a : K) • v.1.1) ⬝ᵥ ((a : K) • v.1.2) = 0
    rw [smul_dotProduct, dotProduct_smul]
    simp [isotropic, a.ne_zero]
  let g : {v : A // v ≠ z} ≃ Z × Kˣ :=
    (e.trans (f.subtypeEquiv (q := fun p => isotropic p.1.rep) hv)).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (α := ℙ K B) (β := Kˣ) (p := fun p => isotropic p.rep))
  have hz : Nat.card {v : A // v ≠ z} = Nat.card A - 1 := by
    let : Fintype A := Fintype.ofFinite A
    simp only [Nat.card_eq_fintype_card]
    simp
  have h := Nat.card_congr g
  rw [hz, Nat.card_prod, Nat.card_units] at h
  have hc : Nat.card A = _ := coneCount K r
  have hp := Projectivization.card' K (Fin (2*r+1) → K)
  rw [Nat.card_fun, Nat.card_fin] at hp
  have hq : 1 < Nat.card K := Finite.one_lt_card
  refine Nat.mul_right_cancel (m := Nat.card K - 1) (by omega) ?_
  change Nat.card Z * _ = _
  rw [← h, hc, hp, add_mul]
  omega
