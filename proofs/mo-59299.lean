import OMAStatements.S_mo_59299
import Mathlib

open scoped MonoidAlgebra

private def rightCosetSetoid {G : Type*} [Group G] (H : Subgroup G) : Setoid G where
  r g₁ g₂ := g₁ * g₂⁻¹ ∈ H
  iseqv :=
    { refl := fun g => by simp
      symm := fun {a b} h => by
        have h' := H.inv_mem h
        simpa [mul_inv_rev] using h'
      trans := fun {a b c} h₁ h₂ => by
        have h' := H.mul_mem h₁ h₂
        simpa [mul_assoc] using h' }

private lemma rightCoset_rel_mul_left {G : Type*} [Group G] (H : Subgroup G)
    (h : H) (g : G) : (rightCosetSetoid H).r ((h : G) * g) g := by
  show ((h : G) * g) * g⁻¹ ∈ H
  simp

private lemma B_sum_hermitian {k Q V : Type*} [CommRing k] [StarRing k]
    [AddCommGroup V] [Module k V]
    (B : V →ₗ[k] V →ₛₗ[starRingEnd k] k)
    (hHerm : ∀ v w, star (B v w) = B w v)
    (f g : Q →₀ V) :
    star (f.sum fun c v => B v (g c)) = g.sum fun c w => B w (f c) := by
  classical
  let s := f.support ∪ g.support
  have hf : (f.sum fun c v => B v (g c)) = ∑ c ∈ s, B (f c) (g c) := by
    rw [Finsupp.sum]
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro c _ hc
    simp [Finsupp.notMem_support_iff.mp hc]
  have hg : (g.sum fun c w => B w (f c)) = ∑ c ∈ s, B (g c) (f c) := by
    rw [Finsupp.sum]
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro c _ hc
    simp [Finsupp.notMem_support_iff.mp hc]
  rw [hf, hg, star_sum]
  refine Finset.sum_congr rfl fun c _ => hHerm (f c) (g c)

theorem OMA.solution : type_of% @OMA.S_mo_59299.main := by
  intro k G V _ _ _ H _ _ ρ B hHerm hInv
  classical
  let S := rightCosetSetoid H
  let Q := Quotient S
  let mkQ : G → Q := Quotient.mk S
  let rep : Q → G := fun c => Quotient.out c
  have hrep : ∀ g : G, rep (mkQ g) * g⁻¹ ∈ H := fun g =>
    Quotient.exact (Quotient.out_eq (mkQ g))
  let coeff : G → H := fun g => ⟨rep (mkQ g) * g⁻¹, hrep g⟩
  have hmkQ_mul : ∀ (h : H) (g : G), mkQ ((h : G) * g) = mkQ g := fun h g =>
    Quotient.sound (rightCoset_rel_mul_left H h g)
  have hcoeff_mul : ∀ (h : H) (g : G), coeff ((h : G) * g) * h = coeff g := by
    intro h g
    ext
    change rep (mkQ ((h : G) * g)) * ((h : G) * g)⁻¹ * (h : G) = rep (mkQ g) * g⁻¹
    rw [hmkQ_mul h g]
    group
  -- Define Φ : IndV H.subtype ρ →ₗ[k] (Q →₀ V)
  let baseBilin : MonoidAlgebra k G →ₗ[k] V →ₗ[k] (Q →₀ V) :=
    (Finsupp.linearCombination k
      (fun g : G => (Finsupp.lsingle (mkQ g) : V →ₗ[k] (Q →₀ V)).comp (ρ (coeff g)))).comp
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  let baseTensor : TensorProduct k (MonoidAlgebra k G) V →ₗ[k] (Q →₀ V) :=
    TensorProduct.lift baseBilin
  have hbase_single : ∀ (g : G) (v : V),
      baseBilin (MonoidAlgebra.single g 1) v = Finsupp.single (mkQ g) (ρ (coeff g) v) := by
    intro g v
    have hc : (MonoidAlgebra.coeffLinearEquiv k) (MonoidAlgebra.single g 1) =
        Finsupp.single g (1 : k) := rfl
    change (Finsupp.linearCombination k
      (fun g : G => (Finsupp.lsingle (mkQ g) : V →ₗ[k] (Q →₀ V)).comp (ρ (coeff g)))
      ((MonoidAlgebra.coeffLinearEquiv k) (MonoidAlgebra.single g 1))) v = _
    rw [hc, Finsupp.linearCombination_single, one_smul]
    rfl
  have hbase_inv : ∀ (h : H),
      baseTensor ∘ₗ (Representation.tprod ((Representation.leftRegular k G).comp H.subtype) ρ) h =
        baseTensor := by
    intro h
    refine TensorProduct.ext <| MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring <|
      LinearMap.ext fun v => ?_
    change baseBilin ((Representation.leftRegular k G (h : G)) (MonoidAlgebra.single g 1)) (ρ h v) =
      baseBilin (MonoidAlgebra.single g 1) v
    have hreg : Representation.leftRegular k G (h : G) (MonoidAlgebra.single g 1) =
        MonoidAlgebra.single ((h : G) * g) 1 := by
      simp [Representation.leftRegular, Representation.ofMulAction_single]
    rw [hreg, hbase_single, hbase_single, hmkQ_mul h g]
    congr 1
    rw [← Module.End.mul_apply, ← map_mul, hcoeff_mul h g]
  let Φ : Representation.IndV H.subtype ρ →ₗ[k] (Q →₀ V) :=
    Representation.Coinvariants.lift _ baseTensor hbase_inv
  have hΦ_mk : ∀ (g : G) (v : V),
      Φ (Representation.IndV.mk H.subtype ρ g v) = Finsupp.single (mkQ g) (ρ (coeff g) v) := by
    intro g v
    exact hbase_single g v
  -- Define left inverse Ψ : (Q →₀ V) →ₗ[k] IndV H.subtype ρ
  let Ψ : (Q →₀ V) →ₗ[k] Representation.IndV H.subtype ρ :=
    Finsupp.lsum k (fun c : Q => Representation.IndV.mk H.subtype ρ (rep c))
  have hΨ_Φ : Ψ ∘ₗ Φ = LinearMap.id := by
    refine Representation.IndV.hom_ext H.subtype ρ fun g => LinearMap.ext fun v => ?_
    change Ψ (Φ (Representation.IndV.mk H.subtype ρ g v)) = Representation.IndV.mk H.subtype ρ g v
    rw [hΦ_mk]
    simp only [Ψ, Finsupp.lsum_single]
    have hrel : Representation.IndV.mk H.subtype ρ ((coeff g : G) * g) (ρ (coeff g) v) =
        Representation.IndV.mk H.subtype ρ g v := by
      simpa [Representation.IndV.mk, Representation.leftRegular,
        Representation.ofMulAction_single] using
        Representation.Coinvariants.mk_self_apply
          (Representation.tprod ((Representation.leftRegular k G).comp H.subtype) ρ)
          (coeff g) (TensorProduct.tmul k (MonoidAlgebra.single g 1) v)
    have hmul : (coeff g : G) * g = rep (mkQ g) := by
      change (rep (mkQ g) * g⁻¹) * g = rep (mkQ g)
      group
    rw [← hmul]
    exact hrel
  have hΦ_inj : Function.Injective Φ :=
    Function.LeftInverse.injective (f := Φ) (g := Ψ) (fun x => LinearMap.congr_fun hΨ_Φ x)
  have hΦ_surj : Function.Surjective Φ := by
    intro f
    refine ⟨Ψ f, ?_⟩
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
    | single c v =>
      simp only [Ψ, Finsupp.lsum_single, hΦ_mk]
      have hout : mkQ (rep c) = c := Quotient.out_eq c
      have hcoeff_rep : coeff (rep c) = 1 := by
        ext
        change rep (mkQ (rep c)) * (rep c)⁻¹ = 1
        rw [hout, mul_inv_cancel]
      rw [hout, hcoeff_rep, map_one, Module.End.one_apply]
  -- Define orthogonal direct sum sesquilinear form B_sum on Q →₀ V
  let B_sum : (Q →₀ V) →ₗ[k] (Q →₀ V) →ₛₗ[starRingEnd k] k :=
    { toFun := fun f =>
        { toFun := fun g => f.sum fun c v => B v (g c)
          map_add' := fun g₁ g₂ => by
            simp only [Finsupp.coe_add, Pi.add_apply, map_add]
            rw [Finsupp.sum_add]
          map_smul' := fun r g => by
            simp only [Finsupp.coe_smul, Pi.smul_apply, map_smulₛₗ, smul_eq_mul]
            rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum] }
      map_add' := fun f₁ f₂ => LinearMap.ext fun g => by
        change (f₁ + f₂).sum (fun c v => B v (g c)) =
          f₁.sum (fun c v => B v (g c)) + f₂.sum (fun c v => B v (g c))
        exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp)
      map_smul' := fun r f => LinearMap.ext fun g => by
        change (r • f).sum (fun c v => B v (g c)) = r * f.sum (fun c v => B v (g c))
        rw [Finsupp.sum_smul_index' (fun _ => by simp)]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum] }
  -- Pull back B_sum along Φ
  let B_G : Representation.IndV H.subtype ρ →ₗ[k]
      Representation.IndV H.subtype ρ →ₛₗ[starRingEnd k] k :=
    { toFun := fun x => (B_sum (Φ x)).comp Φ
      map_add' := fun x₁ x₂ => by ext y; simp
      map_smul' := fun r x => by ext y; simp }
  -- Helper formula for B_G on generators
  have hB_G_mk : ∀ (g₁ g₂ : G) (v₁ v₂ : V),
      B_G (Representation.IndV.mk H.subtype ρ g₁ v₁)
          (Representation.IndV.mk H.subtype ρ g₂ v₂) =
        if h : g₂ * g₁⁻¹ ∈ H then B (ρ ⟨g₂ * g₁⁻¹, h⟩ v₁) v₂ else 0 := by
    intro g₁ g₂ v₁ v₂
    change (Φ (Representation.IndV.mk H.subtype ρ g₁ v₁)).sum
      (fun c v => B v (Φ (Representation.IndV.mk H.subtype ρ g₂ v₂) c)) = _
    rw [hΦ_mk, hΦ_mk, Finsupp.sum_single_index (by simp)]
    by_cases h : g₂ * g₁⁻¹ ∈ H
    · rw [dif_pos h]
      have hq : mkQ g₂ = mkQ g₁ := Quotient.sound h
      rw [hq, Finsupp.single_eq_same]
      have hInv' : ∀ (a : H) (u w : V), B (ρ a u) (ρ a w) = B u w := fun a u w => by
        rw [hInv, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rw [← hInv' (coeff g₂)⁻¹ (ρ (coeff g₁) v₁) (ρ (coeff g₂) v₂)]
      simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      have hprod : (coeff g₂)⁻¹ * coeff g₁ = ⟨g₂ * g₁⁻¹, h⟩ := by
        ext
        change (rep (mkQ g₂) * g₂⁻¹)⁻¹ * (rep (mkQ g₁) * g₁⁻¹) = g₂ * g₁⁻¹
        rw [hq]
        group
      rw [hprod]
    · rw [dif_neg h]
      have hne : mkQ g₁ ≠ mkQ g₂ := fun heq => h (Quotient.exact heq.symm)
      rw [Finsupp.single_eq_of_ne hne, map_zero]
  refine ⟨B_G, ?_, ?_, ?_, ?_⟩
  · -- 1. Hermitian
    intro x y
    exact B_sum_hermitian B hHerm (Φ x) (Φ y)
  · -- 2. G-hermitian: B_G (ind g x) y = B_G x (ind g⁻¹ y)
    intro g x y
    have h_aux : ∀ x' : Representation.IndV H.subtype ρ,
        ∀ y' : Representation.IndV H.subtype ρ,
          B_G (Representation.ind H.subtype ρ g x') y' =
            B_G x' (Representation.ind H.subtype ρ g⁻¹ y') := by
      intro x'
      have hx_lin : ((B_G ∘ₗ Representation.ind H.subtype ρ g) :
          Representation.IndV H.subtype ρ →ₗ[k]
            Representation.IndV H.subtype ρ →ₛₗ[starRingEnd k] k) =
          { toFun := fun z => (B_G z).comp (Representation.ind H.subtype ρ g⁻¹)
            map_add' := fun a b => by ext w; simp
            map_smul' := fun r a => by ext w; simp } := by
        refine Representation.IndV.hom_ext H.subtype ρ fun g₁ => LinearMap.ext fun v₁ => ?_
        ext y'
        change B_G (Representation.ind H.subtype ρ g (Representation.IndV.mk H.subtype ρ g₁ v₁)) y' =
          B_G (Representation.IndV.mk H.subtype ρ g₁ v₁) (Representation.ind H.subtype ρ g⁻¹ y')
        revert y'
        intro y'
        refine Representation.Coinvariants.induction_on y' fun t => ?_
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add t₁ t₂ ht₁ ht₂ =>
          simp only [map_add]
          rw [ht₁, ht₂]
        | tmul a v₂ =>
          have ha : a = (MonoidAlgebra.coeffLinearEquiv k).symm (MonoidAlgebra.coeffLinearEquiv k a) := by
            simp
          rw [ha]
          generalize MonoidAlgebra.coeffLinearEquiv k a = f
          induction f using Finsupp.induction_linear with
          | zero => simp
          | add f₁ f₂ hf₁ hf₂ =>
            simp only [map_add, TensorProduct.add_tmul]
            rw [hf₁, hf₂]
          | single g₂ r =>
            have hsingle : (MonoidAlgebra.coeffLinearEquiv k).symm (Finsupp.single g₂ r) =
                r • MonoidAlgebra.single g₂ 1 := by
              change MonoidAlgebra.single g₂ r = r • MonoidAlgebra.single g₂ 1
              simp [MonoidAlgebra.smul_single]
            rw [hsingle, TensorProduct.smul_tmul]
            change B_G (Representation.ind H.subtype ρ g (Representation.IndV.mk H.subtype ρ g₁ v₁))
                (Representation.IndV.mk H.subtype ρ g₂ (r • v₂)) =
              B_G (Representation.IndV.mk H.subtype ρ g₁ v₁)
                (Representation.ind H.subtype ρ g⁻¹ (Representation.IndV.mk H.subtype ρ g₂ (r • v₂)))
            rw [Representation.ind_mk, Representation.ind_mk, inv_inv, hB_G_mk, hB_G_mk]
            have hmul : g₂ * (g₁ * g⁻¹)⁻¹ = (g₂ * g) * g₁⁻¹ := by group
            by_cases hmem : (g₂ * g) * g₁⁻¹ ∈ H
            · have hmem' : g₂ * (g₁ * g⁻¹)⁻¹ ∈ H := hmul.symm ▸ hmem
              rw [dif_pos hmem', dif_pos hmem]
              have hsub : (⟨g₂ * (g₁ * g⁻¹)⁻¹, hmem'⟩ : H) = ⟨(g₂ * g) * g₁⁻¹, hmem⟩ := by
                ext; exact hmul
              rw [hsub]
            · have hmem' : g₂ * (g₁ * g⁻¹)⁻¹ ∉ H := hmul.symm ▸ hmem
              rw [dif_neg hmem', dif_neg hmem]
      exact fun y' => LinearMap.congr_fun (LinearMap.congr_fun hx_lin x') y'
    exact h_aux x y
  · -- 3. Compatibility with B via IndV.mk 1
    intro v w
    rw [hB_G_mk]
    have h1 : (1 : G) * (1 : G)⁻¹ ∈ H := by simp
    rw [dif_pos h1]
    have h1eq : (⟨(1 : G) * (1 : G)⁻¹, h1⟩ : H) = 1 := by ext; simp
    rw [h1eq, map_one, Module.End.one_apply]
  · -- 4. Non-degeneracy preservation
    intro hnd x hx
    apply hΦ_inj
    rw [map_zero]
    ext c
    apply hnd
    intro w
    obtain ⟨y, hy⟩ := hΦ_surj (Finsupp.single c w)
    have hxy := hx y
    change (Φ x).sum (fun c' v => B v (Φ y c')) = 0 at hxy
    rw [hy] at hxy
    have hval : ((Φ x).sum fun c' v => B v (Finsupp.single c w c')) = B (Φ x c) w := by
      rw [Finsupp.sum]
      by_cases hc : c ∈ (Φ x).support
      · rw [Finset.sum_eq_single c]
        · rw [Finsupp.single_eq_same]
        · intro b _ hbc
          rw [Finsupp.single_eq_of_ne hbc, map_zero]
        · intro hnc; exact (hnc hc).elim
      · have h0 : Φ x c = 0 := Finsupp.notMem_support_iff.mp hc
        rw [h0, map_zero, LinearMap.zero_apply]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbc : b ≠ c := fun h => hc (h ▸ hb)
        rw [Finsupp.single_eq_of_ne hbc, map_zero]
    rw [← hval]
    exact hxy
