import OMAStatements.S_mo_155161
import Mathlib.Tactic

namespace W17P155161
open OMA.S_mo_155161

lemma reyn_apply {k G : Type} [Field k] [Group G] [Fintype G] (M : GModule k G) (x : M.carrier) :
    reynolds M x = ((Fintype.card G : k)⁻¹) • ∑ g : G, M.act g x := rfl

lemma reyn_inv {k G : Type} [Field k] [Group G] [Fintype G] (M : GModule k G) (x : M.carrier) (g : G) :
    M.act g (reynolds M x) = reynolds M x := by
  rw [reyn_apply, map_smul, map_sum]
  congr 1
  simp_rw [← M.act_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)

lemma reyn_fix {k G : Type} [Field k] [Group G] [Fintype G] (hc : (Fintype.card G : k) ≠ 0)
    (M : GModule k G) (x : M.carrier)
    (hx : ∀ g : G, M.act g x = x) : reynolds M x = x := by
  rw [reyn_apply]
  simp_rw [hx]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

lemma reyn_nat {k G : Type} [Field k] [Group G] [Fintype G] (M N : GModule k G)
    (f : GLinearMap M N) (x : M.carrier) :
    f.toLinearMap (reynolds M x) = reynolds N (f.toLinearMap x) := by
  rw [reyn_apply, reyn_apply, map_smul, map_sum]
  simp_rw [f.map_act]

lemma inv_exact {k G : Type} [Field k] [Group G] [Fintype G] (hc : (Fintype.card G : k) ≠ 0)
    (A B C : GModule k G) (f : GLinearMap A B) (g : GLinearMap B C)
    (h : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap) :
    LinearMap.range (invMap f) = LinearMap.ker (invMap g) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change g.toLinearMap (f.toLinearMap x.1) = 0
    have : f.toLinearMap x.1 ∈ LinearMap.ker g.toLinearMap := h ▸ LinearMap.mem_range_self _ _
    exact this
  · intro hy
    rw [LinearMap.mem_ker] at hy
    have hy' : y.1 ∈ LinearMap.ker g.toLinearMap := by
      rw [LinearMap.mem_ker]; exact congrArg Subtype.val hy
    rw [← h] at hy'
    obtain ⟨a, ha⟩ := hy'
    refine ⟨⟨reynolds A a, fun g' => reyn_inv A a g'⟩, ?_⟩
    apply Subtype.ext
    change f.toLinearMap (reynolds A a) = y.1
    rw [reyn_nat, ha, reyn_fix hc _ _ y.2]

lemma inv_surj {k G : Type} [Field k] [Group G] [Fintype G] (hc : (Fintype.card G : k) ≠ 0)
    (M N : GModule k G) (f : GLinearMap M N) (hf : Function.Surjective f.toLinearMap) :
    Function.Surjective (invMap f) := by
  intro y
  obtain ⟨a, ha⟩ := hf y.1
  refine ⟨⟨reynolds M a, fun g' => reyn_inv M a g'⟩, ?_⟩
  apply Subtype.ext
  change f.toLinearMap (reynolds M a) = y.1
  rw [reyn_nat, ha, reyn_fix hc _ _ y.2]

lemma h1_zero {k G : Type} [Field k] [Group G] [Fintype G] (hc : (Fintype.card G : k) ≠ 0)
    (M : GModule k G) (c : G → M.carrier) (hcoc : IsOneCocycle M c) : IsOneCoboundary M c := by
  refine ⟨-((Fintype.card G : k)⁻¹ • ∑ h : G, c h), fun g => ?_⟩
  have key : ∑ h : G, M.act g (c h) = ∑ h : G, c h - (Fintype.card G : k) • c g := by
    have : ∀ h, M.act g (c h) = c (g * h) - c g := fun h => by rw [hcoc]; abel
    simp_rw [this]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  rw [map_neg, map_smul, map_sum, key, smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul]
  abel


lemma cohom_act_mk {k G : Type} [Field k] [Group G] (C : GComplex k G) (n : ℤ) (g : G)
    (z : cocycles C n) :
    (cohomGModule C n).act g (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (cocyclesAct C n g z) := rfl

lemma reyn_cocycle {k G : Type} [Field k] [Group G] [Fintype G] (C : GComplex k G) (n : ℤ)
    (z : cocycles C n) :
    (C.d (n + 1)).toLinearMap (reynolds (C.obj (n + 1)) z.1) = 0 := by
  rw [reyn_nat]
  have : (C.d (n + 1)).toLinearMap z.1 = 0 := z.2
  rw [this, map_zero]

lemma reyn_mk {k G : Type} [Field k] [Group G] [Fintype G] (hc : (Fintype.card G : k) ≠ 0)
    (C : GComplex k G) (n : ℤ) (z : cocycles C n)
    (hz : ∀ g, (cohomGModule C n).act g (Submodule.Quotient.mk z) = Submodule.Quotient.mk z) :
    (Submodule.Quotient.mk (⟨reynolds (C.obj (n + 1)) z.1, reyn_cocycle C n z⟩ : cocycles C n) :
      Cohom C n) = Submodule.Quotient.mk z := by
  have e : (⟨reynolds (C.obj (n + 1)) z.1, reyn_cocycle C n z⟩ : cocycles C n) =
      (Fintype.card G : k)⁻¹ • ∑ g : G, cocyclesAct C n g z := by
    apply Subtype.ext
    rw [Submodule.coe_smul, Submodule.coe_sum]
    rfl
  rw [e, Submodule.Quotient.mk_smul]
  have h2 : (Submodule.Quotient.mk (∑ g : G, cocyclesAct C n g z) : Cohom C n) =
      ∑ g : G, Submodule.Quotient.mk (cocyclesAct C n g z) :=
    map_sum (Submodule.mkQ (coboundaries C n)) _ _
  rw [h2]
  have : ∀ g, (Submodule.Quotient.mk (cocyclesAct C n g z) : Cohom C n) =
      Submodule.Quotient.mk z := fun g => (cohom_act_mk C n g z).symm.trans (hz g)
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

lemma comp_bij {k G : Type} [Field k] [Group G] [Fintype G] (hc : (Fintype.card G : k) ≠ 0)
    (C : GComplex k G) (n : ℤ) : Function.Bijective (cohomComparison C n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have h1 : (Submodule.Quotient.mk (invCocyclesToCocycles C n z) : Cohom C n) = 0 :=
      congrArg Subtype.val hq
    rw [Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨x, hx⟩ := h1
    have hx' : (C.d n).toLinearMap x = z.1.1 := congrArg Subtype.val hx
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨⟨reynolds (C.obj n) x, fun g => reyn_inv _ x g⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change (C.d n).toLinearMap (reynolds (C.obj n) x) = z.1.1
    rw [reyn_nat, hx', reyn_fix hc _ _ z.1.2]
  · intro q
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ q.1
    have hinv : ∀ g, (cohomGModule C n).act g (Submodule.Quotient.mk z) =
        Submodule.Quotient.mk z := by
      intro g; rw [hz]; exact q.2 g
    refine ⟨Submodule.Quotient.mk ⟨⟨reynolds (C.obj (n + 1)) z.1, fun g => reyn_inv _ _ g⟩, ?_⟩, ?_⟩
    · apply Subtype.ext
      exact reyn_cocycle C n z
    · apply Subtype.ext
      rw [← hz]
      exact reyn_mk hc C n z hinv


lemma qiso {k G : Type} [Field k] [Group G] [Fintype G] (hc : (Fintype.card G : k) ≠ 0)
    {C D : GComplex k G} (φ : GComplexMap C D)
    (hφ : ∀ n : ℤ, Function.Bijective (inducedCohomMap φ n)) (n : ℤ) :
    Function.Bijective (inducedCohomInvMap φ n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [inducedCohomInvMap, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨y, hy⟩ := hq
    have hy' : (D.d n).toLinearMap y.1 = (φ.f (n + 1)).toLinearMap z.1.1 :=
      congrArg (fun w => w.1.1) hy
    have h0 : inducedCohomMap φ n (Submodule.Quotient.mk (invCocyclesToCocycles C n z)) = 0 := by
      rw [inducedCohomMap, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨y.1, Subtype.ext hy'⟩
    have h1 := (hφ n).1 (h0.trans (map_zero _).symm)
    rw [Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨x, hx⟩ := h1
    have hx' : (C.d n).toLinearMap x = z.1.1 := congrArg Subtype.val hx
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨⟨reynolds (C.obj n) x, fun g => reyn_inv _ x g⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change (C.d n).toLinearMap (reynolds (C.obj n) x) = z.1.1
    rw [reyn_nat, hx', reyn_fix hc _ _ z.1.2]
  · intro q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨q0, hq0⟩ := (hφ n).2 (Submodule.Quotient.mk (invCocyclesToCocycles D n w))
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q0
    rw [inducedCohomMap, Submodule.mapQ_apply, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero] at hq0
    obtain ⟨y, hy⟩ := hq0
    have hy' : (D.d n).toLinearMap y = (φ.f (n + 1)).toLinearMap z.1 - w.1.1 :=
      congrArg Subtype.val hy
    refine ⟨Submodule.Quotient.mk ⟨⟨reynolds (C.obj (n + 1)) z.1, fun g => reyn_inv _ _ g⟩, ?_⟩, ?_⟩
    · apply Subtype.ext
      exact reyn_cocycle C n z
    · rw [inducedCohomInvMap, Submodule.mapQ_apply, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨⟨reynolds (D.obj n) y, fun g => reyn_inv _ y g⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change (D.d n).toLinearMap (reynolds (D.obj n) y) =
        (φ.f (n + 1)).toLinearMap (reynolds (C.obj (n + 1)) z.1) - w.1.1
      rw [reyn_nat (D.obj n) (D.obj (n + 1)) (D.d n), hy', map_sub,
        reyn_nat (C.obj (n + 1)) (D.obj (n + 1)) (φ.f (n + 1)), reyn_fix hc _ _ w.1.2]


lemma aug_cohom_zero {k : Type} [Field k] (p : ℕ) (hp : 2 ≤ p)
    (q : Cohom (augComplex k p hp) 0) : q = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨(Pi.single (⟨0, by omega⟩ : Fin p) (z.1 : k) : Fin p → k), ?_⟩
  apply Subtype.ext
  have key : ∀ a : k, ∑ i : Fin p, (Pi.single (⟨0, by omega⟩ : Fin p) a : Fin p → k) i = a := by
    intro a; simp
  exact key z.1

lemma aug_inv_const {k : Type} [Field k] (p : ℕ) (hp : 2 ≤ p)
    (x : invSubmodule ((augComplex k p hp).obj 0)) (i : Fin p) :
    (x.1 : Fin p → k) i = (x.1 : Fin p → k) ⟨0, by omega⟩ := by
  have h := x.2 (CyclicGroup.mk i)
  have h2 := congrFun h ⟨0, by omega⟩
  change (x.1 : Fin p → k) ⟨(0 + i.1) % p, _⟩ = _ at h2
  rw [← h2]
  exact congrArg _ (Fin.ext (by simp [Nat.mod_eq_of_lt i.2]))

lemma aug_part {k : Type} [Field k] (p : ℕ) (hp : 2 ≤ p) (hpk : (p : k) = 0) :
    (∀ x : invSubmodule (cohomGModule (augComplex k p hp) 0), x = 0) ∧
      (∃ y : CohomInv (augComplex k p hp) 0, y ≠ 0) ∧
      IsEmpty (CohomInv (augComplex k p hp) 0 ≃ₗ[k]
        invSubmodule (cohomGModule (augComplex k p hp) 0)) := by
  have ha : ∀ x : invSubmodule (cohomGModule (augComplex k p hp) 0), x = 0 := by
    intro x
    apply Subtype.ext
    exact aug_cohom_zero p hp x.1
  have hb : ∃ y : CohomInv (augComplex k p hp) 0, y ≠ 0 := by
    refine ⟨Submodule.Quotient.mk ⟨⟨(1 : k), fun g => rfl⟩, ?_⟩, ?_⟩
    · apply Subtype.ext
      rfl
    · intro h
      rw [Submodule.Quotient.mk_eq_zero] at h
      obtain ⟨x, hx⟩ := h
      have h1 : ∑ i : Fin p, (x.1 : Fin p → k) i = 1 := congrArg (fun w => w.1.1) hx
      have h2 : ∑ i : Fin p, (x.1 : Fin p → k) i = 0 := by
        rw [Finset.sum_congr rfl (fun i _ => aug_inv_const p hp x i), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpk, zero_mul]
      rw [h2] at h1
      exact zero_ne_one h1
  refine ⟨ha, hb, ⟨fun e => ?_⟩⟩
  obtain ⟨y, hy⟩ := hb
  apply hy
  have := ha (e y)
  rwa [LinearEquiv.map_eq_zero_iff] at this

end W17P155161

open W17P155161 OMA.S_mo_155161 in
theorem OMA.solution : type_of% @OMA.S_mo_155161.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k G _ _ _ hc
    exact ⟨fun M x g => reyn_inv M x g, fun M x hx => reyn_fix hc M x hx,
      fun M N f x => reyn_nat M N f x, fun A B C f g h => inv_exact hc A B C f g h,
      fun M N f hf => inv_surj hc M N f hf, fun M c hcoc => h1_zero hc M c hcoc⟩
  · intro k G _ _ _ hc C n
    exact comp_bij hc C n
  · intro k G _ _ _ hc C D φ hφ n
    exact qiso hc φ hφ n
  · intro k _ p hp hpk
    exact aug_part p hp hpk
