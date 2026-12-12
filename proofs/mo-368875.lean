import OMAStatements.S_mo_368875
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_368875
open MvPolynomial

variable (K : Type*) [CommRing K]

theorem x7_bp0 : blowupProjMap K (X 0) = X 0 := by simp [blowupProjMap]
theorem x7_bp1 : blowupProjMap K (X 1) = X 0 * X 1 := by simp [blowupProjMap]
theorem x7_cq (i : Fin 4) : closureQuotMap K (X i) = ![X 0, X 0 * X 1, X 0, X 1] i := by
  fin_cases i <;> simp [closureQuotMap]
theorem x7_bd (i : Fin 4) : blowupDiagMap K (X i) = AddMonoidAlgebra.single (![((1:ℤ), (0:ℕ)), (1, 1), (1, 0), (0, 1)] i) 1 := by
  fin_cases i <;> simp [blowupDiagMap]
theorem x7_fc (i : Fin 2) : firstChartIncl K (X i) = X (Fin.castLE (by omega) i) := by
  fin_cases i <;> simp [firstChartIncl]

/-- generic: P - σ P ∈ I -/
theorem x7_sub_mem {σ : Type*} (f : MvPolynomial σ K →+* MvPolynomial σ K)
    (hC : ∀ a, f (C a) = C a) (I : Ideal (MvPolynomial σ K)) (hX : ∀ i, X i - f (X i) ∈ I) :
    ∀ P, P - f P ∈ I := by
  intro P
  induction P using MvPolynomial.induction_on with
  | C a => simp [hC]
  | add p q hp hq =>
    have := I.add_mem hp hq
    rw [map_add]; convert this using 1; ring
  | mul_X p i hp =>
    have h := I.add_mem (I.mul_mem_right (X i) hp) (I.mul_mem_left (f p) (hX i))
    rw [map_mul]; convert h using 1; ring


def x7_f4 : (Fin 2 →₀ ℕ) →+ ℤ × ℕ where
  toFun m := ((m 0 : ℤ), m 1)
  map_zero' := by simp
  map_add' a b := by simp

def x7_f2 : (Fin 1 →₀ ℕ) →+ ℤ where
  toFun m := (m 0 : ℤ)
  map_zero' := by simp
  map_add' a b := by simp

theorem x7_f4_inj : Function.Injective x7_f4 := by
  intro a b h
  simp only [x7_f4, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq, Nat.cast_inj] at h
  refine Finsupp.ext fun i => ?_
  fin_cases i
  · exact h.1
  · exact h.2

theorem x7_f2_inj : Function.Injective x7_f2 := by
  intro a b h
  simp only [x7_f2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Nat.cast_inj] at h
  refine Finsupp.ext fun i => ?_
  fin_cases i; exact h

noncomputable def x7_j4 : MvPolynomial (Fin 2) K →+* AddMonoidAlgebra K (ℤ × ℕ) :=
  AddMonoidAlgebra.mapDomainRingHom K x7_f4

noncomputable def x7_j2 : MvPolynomial (Fin 1) K →+* AddMonoidAlgebra K ℤ :=
  AddMonoidAlgebra.mapDomainRingHom K x7_f2

theorem x7_j4_X (i : Fin 2) : x7_j4 K (X i) = AddMonoidAlgebra.single (x7_f4 (Finsupp.single i 1)) 1 := by
  simp [x7_j4, X, monomial]

theorem x7_j2_X (i : Fin 1) : x7_j2 K (X i) = AddMonoidAlgebra.single (x7_f2 (Finsupp.single i 1)) 1 := by
  simp [x7_j2, X, monomial]

theorem x7_j4_C (a : K) : x7_j4 K (C a) = AddMonoidAlgebra.single 0 a := by
  rw [C_apply]
  show AddMonoidAlgebra.mapDomain x7_f4 (AddMonoidAlgebra.single 0 a) = _
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]

theorem x7_j2_C (a : K) : x7_j2 K (C a) = AddMonoidAlgebra.single 0 a := by
  rw [C_apply]
  show AddMonoidAlgebra.mapDomain x7_f2 (AddMonoidAlgebra.single 0 a) = _
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]

theorem x7_bd_fac : blowupDiagMap K = (x7_j4 K).comp (closureQuotMap K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply]
    simp only [closureQuotMap, eval₂Hom_C, x7_j4_C, blowupDiagMap]
    rfl
  · intro i
    rw [RingHom.comp_apply, x7_cq, x7_bd]
    fin_cases i <;> simp [x7_j4_X, AddMonoidAlgebra.single_mul_single, x7_f4]

theorem x7_do_fac : doubledOriginMap K =
    (x7_j2 K).comp (rename (fun _ : Fin 2 => (0 : Fin 1))).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C, x7_j2_C, doubledOriginMap, eval₂Hom_C]
    rfl
  · intro i
    simp [doubledOriginMap, x7_j2_X, x7_f2]


theorem x7_j2_inj : Function.Injective (x7_j2 K) := AddMonoidAlgebra.mapDomain_injective x7_f2_inj
theorem x7_j4_inj : Function.Injective (x7_j4 K) := AddMonoidAlgebra.mapDomain_injective x7_f4_inj

theorem x7_part2 [Nontrivial K] : ¬ Function.Surjective (doubledOriginMap K) ∧
      (∀ P : MvPolynomial (Fin 2) K,
        doubledOriginMap K P = 0 ↔
        ∃ Q : MvPolynomial (Fin 2) K, P = (MvPolynomial.X 1 - MvPolynomial.X 0) * Q) := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨P, hP⟩ := h (AddMonoidAlgebra.single (-1) 1)
    have := congrArg (fun x => x.coeff (-1)) hP
    simp only [x7_do_fac, RingHom.comp_apply] at this
    have hne : (-1 : ℤ) ∉ Set.range x7_f2 := by
      rintro ⟨m, hm⟩
      simp [x7_f2] at hm
    rw [x7_j2, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain,
      Finsupp.mapDomain_of_notMem_range _ _ hne] at this
    simp at this
  · intro P
    constructor
    · intro h
      rw [x7_do_fac, RingHom.comp_apply] at h
      have h1 : rename (fun _ : Fin 2 => (0 : Fin 1)) P = 0 :=
        x7_j2_inj K (by rw [map_zero]; exact h)
      have h2 := x7_sub_mem K (rename (fun _ : Fin 2 => (0 : Fin 2))).toRingHom (by simp)
        (Ideal.span {X 1 - X 0}) (by
          intro i; fin_cases i
          · simp
          · simp) P
      have h3 : (rename (fun _ : Fin 2 => (0 : Fin 2))).toRingHom P = 0 := by
        have : (rename (fun _ : Fin 2 => (0 : Fin 2))) P =
            rename (fun _ : Fin 1 => (0 : Fin 2)) (rename (fun _ : Fin 2 => (0 : Fin 1)) P) := by
          rw [rename_rename]; rfl
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [this, h1, map_zero]
      rw [h3, sub_zero] at h2
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h2
      exact ⟨a, by rw [← ha, mul_comm]⟩
    · rintro ⟨Q, rfl⟩
      simp [doubledOriginMap]

noncomputable def x7_sec : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 4) K :=
  (rename ![(0 : Fin 4), 3]).toRingHom

theorem x7_sec_right : (closureQuotMap K).comp (x7_sec K) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [x7_sec, closureQuotMap]
  · intro i; fin_cases i <;> simp [x7_sec, closureQuotMap]

theorem x7_sec0 : x7_sec K (X 0) = X 0 := by simp [x7_sec]
theorem x7_sec1 : x7_sec K (X 1) = X 3 := by simp [x7_sec]
theorem x7_cq0 : closureQuotMap K (X 0) = X 0 := by simp [closureQuotMap]
theorem x7_cq1 : closureQuotMap K (X 1) = X 0 * X 1 := by simp [closureQuotMap]
theorem x7_cq2 : closureQuotMap K (X 2) = X 0 := by simp [closureQuotMap]
theorem x7_cq3 : closureQuotMap K (X 3) = X 1 := by simp [closureQuotMap]

theorem x7_cq_ker (P : MvPolynomial (Fin 4) K) : closureQuotMap K P = 0 ↔
    ∃ Q₁ Q₂ : MvPolynomial (Fin 4) K,
      P = (X 2 - X 0) * Q₁ + (X 1 - X 0 * X 3) * Q₂ := by
  constructor
  · intro h
    have h2 := x7_sub_mem K ((x7_sec K).comp (closureQuotMap K))
      (by intro a; simp [x7_sec, closureQuotMap])
      (Ideal.span {X 2 - X 0, X 1 - X 0 * X 3}) (by
        intro i
        rw [RingHom.comp_apply]
        fin_cases i
        · rw [show ((⟨0, by omega⟩ : Fin 4)) = 0 from rfl, x7_cq0, x7_sec0, sub_self]
          exact Ideal.zero_mem _
        · rw [show ((⟨1, by omega⟩ : Fin 4)) = 1 from rfl, x7_cq1, map_mul, x7_sec0, x7_sec1]
          exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
        · rw [show ((⟨2, by omega⟩ : Fin 4)) = 2 from rfl, x7_cq2, x7_sec0]
          exact Ideal.subset_span (Set.mem_insert _ _)
        · rw [show ((⟨3, by omega⟩ : Fin 4)) = 3 from rfl, x7_cq3, x7_sec1, sub_self]
          exact Ideal.zero_mem _) P
    rw [RingHom.comp_apply, h, map_zero, sub_zero] at h2
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h2
    exact ⟨a, b, by rw [← hab]; ring⟩
  · rintro ⟨Q₁, Q₂, rfl⟩
    simp [x7_cq0, x7_cq1, x7_cq2, x7_cq3]


universe w in
theorem x7_dual (L : Type w) [CommRing L] [Nontrivial L] : ∃ (D : Type w) (_ : CommRing D) (q : D →+* L),
        Function.Surjective q ∧
        (∀ a b : D, q a = 0 → q b = 0 → a * b = 0) ∧
        ∃ α₀ α₁ : MvPolynomial (Fin 2) L →+* D,
          α₀.comp (blowupProjMap L) = α₁.comp (blowupProjMap L) ∧
          q.comp α₀ = q.comp α₁ ∧
          α₀ ≠ α₁ := by
  refine ⟨DualNumber L, inferInstance, (TrivSqZeroExt.fstHom L L L).toRingHom, ?_, ?_,
    (MvPolynomial.aeval ![(0 : DualNumber L), 0]).toRingHom,
    (MvPolynomial.aeval ![(0 : DualNumber L), DualNumber.eps]).toRingHom, ?_, ?_, ?_⟩
  · intro a; exact ⟨TrivSqZeroExt.inl a, by simp⟩
  · intro a b ha hb
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TrivSqZeroExt.fstHom_apply] at ha hb
    ext <;> simp [ha, hb]
  · apply MvPolynomial.ringHom_ext
    · intro a; simp [blowupProjMap]
    · intro i; fin_cases i <;> simp [blowupProjMap]
  · apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; fin_cases i <;> simp
  · intro h
    have := congrArg (fun f => TrivSqZeroExt.snd (f (X 1))) h
    simp at this

theorem x7_ev : ∃ ev : K → (MvPolynomial (Fin 2) K →+* K),
        Function.Injective ev ∧
        ∀ a : K, ev a (blowupProjMap K (MvPolynomial.X 0)) = 0 ∧
                 ev a (blowupProjMap K (MvPolynomial.X 1)) = 0 := by
  refine ⟨fun a => MvPolynomial.eval ![0, a], ?_, ?_⟩
  · intro a b h
    have := DFunLike.congr_fun h (X 1)
    simpa using this
  · intro a
    rw [x7_bp0, x7_bp1]
    simp

theorem x7_nofib [Nontrivial K] : ¬ ∃ φ : MvPolynomial (Fin 2) K →+* K,
        φ (blowupProjMap K (MvPolynomial.X 0)) = 0 ∧
        φ (blowupProjMap K (MvPolynomial.X 1)) = 1 := by
  rintro ⟨φ, h0, h1⟩
  rw [x7_bp1, map_mul, ← x7_bp0, h0, zero_mul] at h1
  exact zero_ne_one h1

theorem x7_comp1 : (closureQuotMap K).comp (firstChartIncl K) = blowupProjMap K := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [closureQuotMap, firstChartIncl, blowupProjMap]
  · intro i; fin_cases i <;> simp [closureQuotMap, firstChartIncl, blowupProjMap]

theorem x7_surj : Function.Surjective (closureQuotMap K) := fun Q =>
  ⟨x7_sec K Q, by rw [← RingHom.comp_apply, x7_sec_right]; rfl⟩

theorem x7_bd_iff (P : MvPolynomial (Fin 4) K) : blowupDiagMap K P = 0 ↔ closureQuotMap K P = 0 := by
  rw [x7_bd_fac, RingHom.comp_apply]
  constructor
  · intro h; exact x7_j4_inj K (by rw [h, map_zero])
  · intro h; rw [h, map_zero]

section top
open Topology Filter Set

variable {S ι : Type*} [TopologicalSpace S] (U : ι → Set S)

theorem x7_L (hU : ∀ i, IsOpen (U i)) (a b : Σ i, U i) (hab : a.2.1 = b.2.1)
    (A B : Set (Σ i, U i)) (hA : A ∈ 𝓝 a) (hB : B ∈ 𝓝 b) :
    {a' | ∃ b', a' ∈ A ∧ b' ∈ B ∧ a'.2.1 = b'.2.1} ∈ 𝓝 a := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  have hA' : (Sigma.mk (β := fun k => ↥(U k)) i) ⁻¹' A ∈ 𝓝 x :=
    (continuous_sigmaMk (σ := fun k => ↥(U k))).continuousAt hA
  have hB' : (Sigma.mk (β := fun k => ↥(U k)) j) ⁻¹' B ∈ 𝓝 y :=
    (continuous_sigmaMk (σ := fun k => ↥(U k))).continuousAt hB
  have hTA : Subtype.val '' ((Sigma.mk (β := fun k => ↥(U k)) i) ⁻¹' A) ∈ 𝓝 x.1 :=
    (hU i).isOpenMap_subtype_val.image_mem_nhds hA'
  have hTB : Subtype.val '' ((Sigma.mk (β := fun k => ↥(U k)) j) ⁻¹' B) ∈ 𝓝 x.1 := by
    rw [show x.1 = y.1 from hab]
    exact (hU j).isOpenMap_subtype_val.image_mem_nhds hB'
  have hN : Sigma.mk (β := fun k => ↥(U k)) i '' (Subtype.val ⁻¹' (Subtype.val '' (Sigma.mk (β := fun k => ↥(U k)) i ⁻¹' A) ∩
      Subtype.val '' (Sigma.mk (β := fun k => ↥(U k)) j ⁻¹' B))) ∈ 𝓝 (⟨i, x⟩ : Σ i, U i) :=
    isOpenMap_sigmaMk.image_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (inter_mem hTA hTB))
  refine mem_of_superset hN ?_
  rintro _ ⟨z, ⟨⟨z1, hz1, hz1e⟩, ⟨w, hw, hwe⟩⟩, rfl⟩
  have : z1 = z := Subtype.ext hz1e
  subst this
  exact ⟨⟨j, w⟩, hz1, hw, hwe.symm⟩

theorem x7_top (hU : ∀ i, IsOpen (U i)) (hcov : (⋃ i, U i) = Set.univ) :
      (∀ a, (a, a) ∈ coverRel U) ∧
      (∀ a b, (a, b) ∈ coverRel U → (b, a) ∈ coverRel U) ∧
      (∀ a b c, (a, b) ∈ coverRel U → (b, c) ∈ coverRel U → (a, c) ∈ coverRel U) ∧
      IsOpenMap (fun p : coverRel U => p.1.1) ∧
      IsOpenMap (fun p : coverRel U => p.1.2) ∧
      (∃ f : Quot (fun a b => (a, b) ∈ coverRel U) → S, Function.Bijective f) ∧
      (IsClosed (coverRel U) ↔ IsClosed (Set.diagonal S)) := by
  have hπo : IsOpenMap (fun a : (Σ i, U i) => a.2.1) :=
    isOpenMap_sigma.mpr fun i => (hU i).isOpenMap_subtype_val
  have hπc : Continuous (fun a : (Σ i, U i) => a.2.1) :=
    continuous_sigma fun i => continuous_subtype_val
  have hπs : Function.Surjective (fun a : (Σ i, U i) => a.2.1) := by
    intro s
    have : s ∈ ⋃ i, U i := by rw [hcov]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp this
    exact ⟨⟨i, ⟨s, hi⟩⟩, rfl⟩
  refine ⟨fun a => rfl, fun a b h => Eq.symm h, fun a b c h1 h2 => Eq.trans h1 h2, ?_, ?_, ?_, ?_⟩
  · intro W hW
    obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hW
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨⟨a, b⟩, hab⟩, hp, rfl⟩
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp (ht.mem_nhds hp)
    refine mem_of_superset (x7_L U hU a b hab A B hA hB) ?_
    rintro a' ⟨b', ha', hb', he⟩
    exact ⟨⟨(a', b'), he⟩, hAB ⟨ha', hb'⟩, rfl⟩
  · intro W hW
    obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hW
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨⟨a, b⟩, hab⟩, hp, rfl⟩
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp (ht.mem_nhds hp)
    refine mem_of_superset (x7_L U hU b a (Eq.symm hab) B A hB hA) ?_
    rintro b' ⟨a', hb', ha', he⟩
    exact ⟨⟨(a', b'), he.symm⟩, hAB ⟨ha', hb'⟩, rfl⟩
  · refine ⟨Quot.lift (fun a => a.2.1) (fun a b h => h), ?_, ?_⟩
    · rintro ⟨a⟩ ⟨b⟩ h
      exact Quot.sound h
    · intro s
      obtain ⟨a, ha⟩ := hπs s
      exact ⟨Quot.mk _ a, ha⟩
  · have hpre : coverRel U = Prod.map (fun a : (Σ i, U i) => a.2.1) (fun a : (Σ i, U i) => a.2.1) ⁻¹'
        Set.diagonal S := by
      ext p; rfl
    constructor
    · intro hC
      rw [← isOpen_compl_iff]
      have hsurj : Function.Surjective (Prod.map (fun a : (Σ i, U i) => a.2.1) (fun a : (Σ i, U i) => a.2.1)) :=
        hπs.prodMap hπs
      have : (Set.diagonal S)ᶜ = Prod.map (fun a : (Σ i, U i) => a.2.1) (fun a : (Σ i, U i) => a.2.1) ''
          (coverRel U)ᶜ := by
        rw [hpre, ← Set.preimage_compl, Set.image_preimage_eq _ hsurj]
      rw [this]
      exact (hπo.prodMap hπo) _ hC.isOpen_compl
    · intro hD
      rw [hpre]
      exact hD.preimage (hπc.prodMap hπc)

end top

end OMA.S_mo_368875

open OMA.S_mo_368875 in
theorem OMA.solution : type_of% @OMA.S_mo_368875.main := by
  refine ⟨fun U hU hcov => x7_top U hU hcov, fun K _ _ => x7_part2 K, ?_⟩
  intro K _ _
  exact ⟨fun P => (x7_bd_iff K P).trans (x7_cq_ker K P), x7_bd_iff K, x7_surj K, x7_comp1 K,
    x7_dual K, x7_ev K, x7_nofib K⟩
