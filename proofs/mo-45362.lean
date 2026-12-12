import OMAStatements.S_mo_45362
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_45362

namespace OMA.X172C

section Loc

variable {R : Type} [CommRing R] (S : Submonoid R)

theorem locMap_mk {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (m : M) (s : S) :
    locMap S f (LocalizedModule.mk m s) = LocalizedModule.mk (f m) s := rfl

theorem locMap_eq {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    locMap S f = IsLocalizedModule.map S (LocalizedModule.mkLinearMap S M)
      (LocalizedModule.mkLinearMap S N) f := by
  ext x
  induction x using LocalizedModule.induction_on with
  | h m s => rw [locMap_mk, IsLocalizedModule.map_LocalizedModules]

theorem part1 {A B C : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : IsExact f g) : IsExact (locMap S f) (locMap S g) := by
  have ex : Function.Exact f g := LinearMap.exact_iff.2 h.symm
  have := LocalizedModule.map_exact S f g ex
  rw [← locMap_eq, ← locMap_eq] at this
  exact (LinearMap.exact_iff.1 this).symm

theorem mk_zero_iff {M : Type} [AddCommGroup M] [Module R M] (a : M) (b : S) :
    LocalizedModule.mk a b = 0 ↔ ∃ u : S, u • a = 0 := by
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
  simp

variable {M0 M1 M2 : Type} [AddCommGroup M0] [Module R M0] [AddCommGroup M1] [Module R M1]
  [AddCommGroup M2] [Module R M2]

abbrev Hm (d0 : M0 →ₗ[R] M1) (d1 : M1 →ₗ[R] M2) : Type :=
  ↥(LinearMap.ker d1) ⧸ (LinearMap.range d0).comap (LinearMap.ker d1).subtype

noncomputable def kerMap (d1 : M1 →ₗ[R] M2) : LinearMap.ker d1 →ₗ[R] LinearMap.ker (locMap S d1) :=
  (LocalizedModule.mkLinearMap S M1).restrict (fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    show LocalizedModule.mk (d1 x) 1 = 0
    rw [hx, LocalizedModule.zero_mk])

theorem kerMap_apply (d1 : M1 →ₗ[R] M2) (x : LinearMap.ker d1) :
    (kerMap S d1 x).1 = LocalizedModule.mk x.1 1 := rfl

theorem ker_lift (d1 : M1 →ₗ[R] M2) (a : M1) (b : S)
    (hz : locMap S d1 (LocalizedModule.mk a b) = 0) : ∃ u : S, d1 (u • a) = 0 := by
  rw [locMap_mk, mk_zero_iff] at hz
  obtain ⟨u, hu⟩ := hz
  refine ⟨u, ?_⟩
  rw [Submonoid.smul_def] at hu ⊢
  rw [map_smul]
  exact hu

theorem smul_mk_eq {M : Type} [AddCommGroup M] [Module R M] (s : S) (a : M) (b : S) :
    s • LocalizedModule.mk a (s * b) = LocalizedModule.mk a b := by
  rw [Submonoid.smul_def, LocalizedModule.smul'_mk, ← Submonoid.smul_def,
    LocalizedModule.mk_cancel_common_left]

theorem kerMap_loc (d1 : M1 →ₗ[R] M2) : IsLocalizedModule S (kerMap S d1) where
  map_units s := by
    rw [Module.End.isUnit_iff]
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨z, hz⟩ hy
      rw [Module.algebraMap_end_apply] at hy
      apply Subtype.ext
      have hy' := congrArg Subtype.val hy
      change (s : R) • z = 0 at hy'
      show z = 0
      induction z using LocalizedModule.induction_on with
      | h a b =>
        rw [LocalizedModule.smul'_mk, mk_zero_iff] at hy'
        obtain ⟨u, hu⟩ := hy'
        rw [mk_zero_iff]
        refine ⟨u * s, ?_⟩
        rw [Submonoid.smul_def] at hu ⊢
        rw [Submonoid.coe_mul, mul_smul]
        exact hu
    · rintro ⟨z, hz⟩
      induction z using LocalizedModule.induction_on with
      | h a b =>
        obtain ⟨u, hu⟩ := ker_lift S d1 a b hz
        refine ⟨⟨LocalizedModule.mk a (s * b), ?_⟩, ?_⟩
        · rw [LinearMap.mem_ker, locMap_mk, mk_zero_iff]
          refine ⟨u, ?_⟩
          rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def]
          exact hu
        · apply Subtype.ext
          rw [Module.algebraMap_end_apply]
          exact smul_mk_eq S s a b
  surj := by
    rintro ⟨z, hz⟩
    induction z using LocalizedModule.induction_on with
    | h a b =>
      obtain ⟨u, hu⟩ := ker_lift S d1 a b hz
      refine ⟨(⟨u • a, hu⟩, u * b), ?_⟩
      apply Subtype.ext
      show (u * b) • LocalizedModule.mk a b = LocalizedModule.mk (u • a) 1
      rw [Submonoid.smul_def, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, smul_smul, Submonoid.coe_mul]
      rw [mul_comm]
  exists_of_eq := by
    intro x1 x2 h
    have h' := congrArg Subtype.val h
    rw [kerMap_apply, kerMap_apply, LocalizedModule.mk_eq] at h'
    obtain ⟨u, hu⟩ := h'
    refine ⟨u, Subtype.ext ?_⟩
    simp only [one_smul] at hu
    exact hu

noncomputable def psiH (d0 : M0 →ₗ[R] M1) (d1 : M1 →ₗ[R] M2) :
    Hm d0 d1 →ₗ[R] Hm (locMap S d0) (locMap S d1) :=
  Submodule.mapQ _ _ (kerMap S d1) (by
    intro x hx
    rw [Submodule.mem_comap] at hx
    obtain ⟨w, hw⟩ := hx
    rw [Submodule.mem_comap, Submodule.mem_comap]
    exact ⟨LocalizedModule.mk w 1, by rw [locMap_mk, hw]; rfl⟩)

theorem psiH_mk (d0 : M0 →ₗ[R] M1) (d1 : M1 →ₗ[R] M2) (z : LinearMap.ker d1) :
    psiH S d0 d1 (Submodule.Quotient.mk z) = Submodule.Quotient.mk (kerMap S d1 z) := rfl

theorem memQ (d0 : M0 →ₗ[R] M1) (d1 : M1 →ₗ[R] M2) (z : LinearMap.ker d1) :
    z ∈ (LinearMap.range d0).comap (LinearMap.ker d1).subtype ↔ ∃ w, d0 w = z.1 := by
  rw [Submodule.mem_comap]
  rfl

theorem psiH_zero (d0 : M0 →ₗ[R] M1) (d1 : M1 →ₗ[R] M2) (x : Hm d0 d1)
    (hx : psiH S d0 d1 x = 0) : ∃ c : S, c • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    rw [psiH_mk, Submodule.Quotient.mk_eq_zero, memQ] at hx
    obtain ⟨w, hw⟩ := hx
    induction w using LocalizedModule.induction_on with
    | h m t =>
      rw [locMap_mk, kerMap_apply, LocalizedModule.mk_eq] at hw
      obtain ⟨u, hu⟩ := hw
      refine ⟨u * t, ?_⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, memQ]
      refine ⟨(u : R) • m, ?_⟩
      simp only [one_smul, Submonoid.smul_def, smul_smul] at hu
      rw [map_smul, hu]
      rfl

theorem psiH_loc (d0 : M0 →ₗ[R] M1) (d1 : M1 →ₗ[R] M2) : IsLocalizedModule S (psiH S d0 d1) where
  map_units s := by
    rw [Module.End.isUnit_iff]
    constructor
    · rw [injective_iff_map_eq_zero]
      intro y hy
      rw [Module.algebraMap_end_apply] at hy
      induction y using Submodule.Quotient.induction_on with
      | H z =>
        obtain ⟨zz, hz⟩ := z
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, memQ] at hy
        rw [Submodule.Quotient.mk_eq_zero, memQ]
        obtain ⟨w, hw⟩ := hy
        induction zz using LocalizedModule.induction_on with
        | h a b =>
        induction w using LocalizedModule.induction_on with
        | h m t =>
          change LocalizedModule.mk (d0 m) t = (s : R) • LocalizedModule.mk a b at hw
          rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq] at hw
          obtain ⟨u, hu⟩ := hw
          refine ⟨LocalizedModule.mk ((u : R) • m) (u * t * s), ?_⟩
          rw [locMap_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp only [one_smul, Submonoid.smul_def, smul_smul, Submonoid.coe_mul, map_smul] at hu ⊢
          rw [show (b : R) * u = u * b by ring, hu, mul_assoc]
    · intro y
      induction y using Submodule.Quotient.induction_on with
      | H z =>
        obtain ⟨zz, hz⟩ := z
        induction zz using LocalizedModule.induction_on with
        | h a b =>
          obtain ⟨u, hu⟩ := ker_lift S d1 a b hz
          refine ⟨Submodule.Quotient.mk ⟨LocalizedModule.mk a (s * b), ?_⟩, ?_⟩
          · rw [LinearMap.mem_ker, locMap_mk, mk_zero_iff]
            refine ⟨u, ?_⟩
            rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def]
            exact hu
          · rw [Module.algebraMap_end_apply, ← Submodule.Quotient.mk_smul]
            congr 1
            apply Subtype.ext
            exact smul_mk_eq S s a b
  surj := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H z =>
      obtain ⟨zz, hz⟩ := z
      induction zz using LocalizedModule.induction_on with
      | h a b =>
        obtain ⟨u, hu⟩ := ker_lift S d1 a b hz
        refine ⟨(Submodule.Quotient.mk ⟨u • a, hu⟩, u * b), ?_⟩
        rw [psiH_mk, ← Submodule.Quotient.mk_smul]
        congr 1
        apply Subtype.ext
        show (u * b) • LocalizedModule.mk a b = LocalizedModule.mk (u • a) 1
        rw [Submonoid.smul_def, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [one_smul, Submonoid.smul_def, smul_smul, Submonoid.coe_mul]
        rw [mul_comm]
  exists_of_eq := by
    intro x1 x2 h
    obtain ⟨c, hc⟩ := psiH_zero S d0 d1 (x1 - x2) (by rw [map_sub, h, sub_self])
    exact ⟨c, by rw [smul_sub, sub_eq_zero] at hc; exact hc⟩

end Loc

theorem part2 (R : Type) [CommRing R] (S : Submonoid R) (C : CochainComplexR R) :
      (let _ := C.addCommGroup 0; let _ := C.module 0
       let _ := C.addCommGroup 1; let _ := C.module 1
       Nonempty (LocalizedModule S (Cohomology C 0) ≃ₗ[R]
         Cohomology (locComplex S C) 0)) ∧
      (∀ i : ℕ,
        let _ := C.addCommGroup i; let _ := C.module i
        let _ := C.addCommGroup (i + 1); let _ := C.module (i + 1)
        let _ := C.addCommGroup (i + 2); let _ := C.module (i + 2)
        Nonempty (LocalizedModule S (Cohomology C (i + 1)) ≃ₗ[R]
          Cohomology (locComplex S C) (i + 1))) := by
  refine ⟨?_, ?_⟩
  · let _ := C.addCommGroup 0; let _ := C.module 0
    let _ := C.addCommGroup 1; let _ := C.module 1
    have := kerMap_loc S (C.d 0)
    exact ⟨IsLocalizedModule.iso S (kerMap S (C.d 0))⟩
  · intro i
    let _ := C.addCommGroup i; let _ := C.module i
    let _ := C.addCommGroup (i + 1); let _ := C.module (i + 1)
    let _ := C.addCommGroup (i + 2); let _ := C.module (i + 2)
    have := psiH_loc S (C.d i) (C.d (i + 1))
    exact ⟨IsLocalizedModule.iso S (psiH S (C.d i) (C.d (i + 1)))⟩

theorem five (R : Type) [CommRing R]
      (A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type)
      [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
      [AddCommGroup A₃] [Module R A₃] [AddCommGroup A₄] [Module R A₄]
      [AddCommGroup A₅] [Module R A₅]
      [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
      [AddCommGroup B₃] [Module R B₃] [AddCommGroup B₄] [Module R B₄]
      [AddCommGroup B₅] [Module R B₅]
      (f₁ : A₁ →ₗ[R] A₂) (f₂ : A₂ →ₗ[R] A₃) (f₃ : A₃ →ₗ[R] A₄) (f₄ : A₄ →ₗ[R] A₅)
      (g₁ : B₁ →ₗ[R] B₂) (g₂ : B₂ →ₗ[R] B₃) (g₃ : B₃ →ₗ[R] B₄) (g₄ : B₄ →ₗ[R] B₅)
      (α₁ : A₁ →ₗ[R] B₁) (α₂ : A₂ →ₗ[R] B₂) (α₃ : A₃ →ₗ[R] B₃)
      (α₄ : A₄ →ₗ[R] B₄) (α₅ : A₅ →ₗ[R] B₅) :
      IsExact f₁ f₂ → IsExact f₂ f₃ → IsExact f₃ f₄ →
      IsExact g₁ g₂ → IsExact g₂ g₃ → IsExact g₃ g₄ →
      (∀ x, g₁ (α₁ x) = α₂ (f₁ x)) →
      (∀ x, g₂ (α₂ x) = α₃ (f₂ x)) →
      (∀ x, g₃ (α₃ x) = α₄ (f₃ x)) →
      (∀ x, g₄ (α₄ x) = α₅ (f₄ x)) →
      Function.Surjective α₁ → Function.Bijective α₂ →
      Function.Bijective α₄ → Function.Injective α₅ →
      Function.Bijective α₃ := by
  intro e1 e2 e3 e4 e5 e6 c1 c2 c3 c4 s1 b2 b4 i5
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ α₁ α₂ α₃ α₄ α₅
    (LinearMap.ext c1) (LinearMap.ext c2) (LinearMap.ext c3) (LinearMap.ext c4)
    (LinearMap.exact_iff.2 e1.symm) (LinearMap.exact_iff.2 e2.symm) (LinearMap.exact_iff.2 e3.symm)
    (LinearMap.exact_iff.2 e4.symm) (LinearMap.exact_iff.2 e5.symm) (LinearMap.exact_iff.2 e6.symm)
    s1 b2 b4 i5

theorem mvstep {R : Type} [CommRing R] {X : Type} (F G : MVCohomology R X) (φ : MVMorphism F G)
    (U V : Set X) (hU : ∀ i, Function.Bijective (φ.map U i))
    (hV : ∀ i, Function.Bijective (φ.map V i))
    (hI : ∀ i, Function.Bijective (φ.map (U ∩ V) i)) :
    ∀ i, Function.Bijective (φ.map (U ∪ V) i) := by
  intro i
  cases i with
  | zero =>
      let _ := F.addCommGroup (U ∪ V) (0); let _ := F.module (U ∪ V) (0)
      let _ := G.addCommGroup (U ∪ V) (0); let _ := G.module (U ∪ V) (0)
      let _ := F.addCommGroup (U) (0); let _ := F.module (U) (0)
      let _ := G.addCommGroup (U) (0); let _ := G.module (U) (0)
      let _ := F.addCommGroup (V) (0); let _ := F.module (V) (0)
      let _ := G.addCommGroup (V) (0); let _ := G.module (V) (0)
      let _ := F.addCommGroup (U ∩ V) (0); let _ := F.module (U ∩ V) (0)
      let _ := G.addCommGroup (U ∩ V) (0); let _ := G.module (U ∩ V) (0)
      constructor
      · intro x y hxy
        apply F.res0_inj U V
        have h1 := φ.comm_res U V 0 x
        have h2 := φ.comm_res U V 0 y
        rw [hxy, h2] at h1
        exact Prod.ext ((hU 0).1 (congrArg Prod.fst h1).symm) ((hV 0).1 (congrArg Prod.snd h1).symm)
      · intro y
        obtain ⟨a, ha⟩ := (hU 0).2 (G.res U V 0 y).1
        obtain ⟨b, hb⟩ := (hV 0).2 (G.res U V 0 y).2
        have hd : F.diff U V 0 (a, b) = 0 := by
          apply (hI 0).1
          rw [map_zero, ← φ.comm_diff U V 0 (a, b)]
          have hp : ((φ.map U 0 a, φ.map V 0 b) : G.H U 0 × G.H V 0) = G.res U V 0 y := Prod.ext ha hb
          rw [hp]
          have ex : LinearMap.range (G.res U V 0) = LinearMap.ker (G.diff U V 0) := G.exact_res_diff U V 0
          have hm : G.res U V 0 y ∈ LinearMap.ker (G.diff U V 0) := ex ▸ LinearMap.mem_range_self _ y
          exact hm
        have ex : LinearMap.range (F.res U V 0) = LinearMap.ker (F.diff U V 0) := F.exact_res_diff U V 0
        have hm : ((a, b) : F.H U 0 × F.H V 0) ∈ LinearMap.range (F.res U V 0) := ex ▸ hd
        obtain ⟨x, hx⟩ := hm
        refine ⟨x, G.res0_inj U V ?_⟩
        rw [φ.comm_res, hx]
        exact Prod.ext ha hb
  | succ i =>
      let _ := F.addCommGroup (U) (i); let _ := F.module (U) (i)
      let _ := G.addCommGroup (U) (i); let _ := G.module (U) (i)
      let _ := F.addCommGroup (V) (i); let _ := F.module (V) (i)
      let _ := G.addCommGroup (V) (i); let _ := G.module (V) (i)
      let _ := F.addCommGroup (U ∩ V) (i); let _ := F.module (U ∩ V) (i)
      let _ := G.addCommGroup (U ∩ V) (i); let _ := G.module (U ∩ V) (i)
      let _ := F.addCommGroup (U ∪ V) (i + 1); let _ := F.module (U ∪ V) (i + 1)
      let _ := G.addCommGroup (U ∪ V) (i + 1); let _ := G.module (U ∪ V) (i + 1)
      let _ := F.addCommGroup (U) (i + 1); let _ := F.module (U) (i + 1)
      let _ := G.addCommGroup (U) (i + 1); let _ := G.module (U) (i + 1)
      let _ := F.addCommGroup (V) (i + 1); let _ := F.module (V) (i + 1)
      let _ := G.addCommGroup (V) (i + 1); let _ := G.module (V) (i + 1)
      let _ := F.addCommGroup (U ∩ V) (i + 1); let _ := F.module (U ∩ V) (i + 1)
      let _ := G.addCommGroup (U ∩ V) (i + 1); let _ := G.module (U ∩ V) (i + 1)
      exact five R _ _ _ _ _ _ _ _ _ _ (F.diff U V i) (F.conn U V i) (F.res U V (i + 1))
        (F.diff U V (i + 1)) (G.diff U V i) (G.conn U V i) (G.res U V (i + 1)) (G.diff U V (i + 1))
        (LinearMap.prodMap (φ.map U i) (φ.map V i)) (φ.map (U ∩ V) i) (φ.map (U ∪ V) (i + 1))
        (LinearMap.prodMap (φ.map U (i + 1)) (φ.map V (i + 1))) (φ.map (U ∩ V) (i + 1))
        (F.exact_diff_conn U V i) (F.exact_conn_res U V i) (F.exact_res_diff U V (i + 1))
        (G.exact_diff_conn U V i) (G.exact_conn_res U V i) (G.exact_res_diff U V (i + 1))
        (fun p => φ.comm_diff U V i p) (fun x => φ.comm_conn U V i x)
        (fun x => φ.comm_res U V (i + 1) x) (fun p => φ.comm_diff U V (i + 1) p)
        ((hU i).prodMap (hV i)).2 (hI i) ((hU (i + 1)).prodMap (hV (i + 1))) (hI (i + 1)).1

theorem unionList_cons {X : Type} (B : Set X) (L : List (Set X)) :
    unionList (B :: L) = B ∪ unionList L := rfl

theorem unionList_append {X : Type} (L1 L2 : List (Set X)) :
    unionList (L1 ++ L2) = unionList L1 ∪ unionList L2 := by
  induction L1 with
  | nil => simp [unionList]
  | cons A L ih => rw [List.cons_append, unionList_cons, unionList_cons, ih, Set.union_assoc]

theorem subset_unionList {X : Type} (L : List (Set X)) (A : Set X) (h : A ∈ L) :
    A ⊆ unionList L := by
  induction L with
  | nil => simp at h
  | cons B L ih =>
    rw [unionList_cons]
    rcases List.mem_cons.1 h with h | h
    · subst h; exact Set.subset_union_left
    · exact (ih h).trans Set.subset_union_right

theorem inter_unionList {X : Type} (B : Set X) (L : List (Set X)) :
    B ∩ unionList L = unionList (L.map (B ∩ ·)) := by
  induction L with
  | nil => simp [unionList]
  | cons A L ih => rw [List.map_cons, unionList_cons, unionList_cons, Set.inter_union_distrib_left, ih]

theorem tier1 {R : Type} [CommRing R] {X : Type} (F G : MVCohomology R X) (φ : MVMorphism F G)
    (IsAffine : Set X → Prop) (h0 : IsAffine ∅)
    (hsep : ∀ U₀ V₁ V₂, IsAffine U₀ → IsAffine V₁ → IsAffine V₂ →
        V₁ ⊆ U₀ → V₂ ⊆ U₀ → IsAffine (V₁ ∩ V₂))
    (hbij : ∀ U, IsAffine U → ∀ i, Function.Bijective (φ.map U i))
    (U₀ : Set X) (hU₀ : IsAffine U₀) :
    ∀ n (L : List (Set X)), L.length = n → (∀ A ∈ L, IsAffine A ∧ A ⊆ U₀) →
      ∀ i, Function.Bijective (φ.map (unionList L) i) := by
  intro n
  induction n with
  | zero =>
    intro L hL _
    rw [List.length_eq_zero_iff] at hL
    subst hL
    exact hbij ∅ h0
  | succ n ih =>
    intro L hL hA
    cases L with
    | nil => simp at hL
    | cons B L =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
      have hB := hA B List.mem_cons_self
      have hL' : ∀ A ∈ L, IsAffine A ∧ A ⊆ U₀ := fun A hA' => hA A (List.mem_cons_of_mem _ hA')
      rw [unionList_cons]
      refine mvstep F G φ B (unionList L) (hbij B hB.1) (ih L hL hL') ?_
      rw [inter_unionList]
      refine ih _ (by rw [List.length_map, hL]) ?_
      intro A hA'
      obtain ⟨A', hA'', rfl⟩ := List.mem_map.1 hA'
      have h2 := hL' A' hA''
      exact ⟨hsep U₀ B A' hU₀ hB.1 h2.1 hB.2 h2.2, Set.inter_subset_left.trans hB.2⟩

theorem cover_inter {X : Type} (IsAffine : Set X → Prop)
    (hqs : ∀ U V, IsAffine U → IsAffine V →
        ∃ W : List (Set X), unionList W = U ∩ V ∧ ∀ A ∈ W, IsAffine A)
    (B : Set X) (hB : IsAffine B) :
    ∀ L : List (Set X), (∀ A ∈ L, IsAffine A) →
      ∃ W : List (Set X), unionList W = B ∩ unionList L ∧ ∀ A ∈ W, IsAffine A ∧ A ⊆ B := by
  intro L
  induction L with
  | nil => intro _; exact ⟨[], by simp [unionList], by simp⟩
  | cons A L ih =>
    intro hL
    obtain ⟨W2, hW2, hW2'⟩ := ih (fun A' h => hL A' (List.mem_cons_of_mem _ h))
    obtain ⟨W1, hW1, hW1'⟩ := hqs B A hB (hL A List.mem_cons_self)
    refine ⟨W1 ++ W2, ?_, ?_⟩
    · rw [unionList_append, hW1, hW2, unionList_cons, Set.inter_union_distrib_left]
    · intro A' hA'
      rcases List.mem_append.1 hA' with h | h
      · exact ⟨hW1' A' h, (subset_unionList W1 A' h).trans (hW1 ▸ Set.inter_subset_left)⟩
      · exact hW2' A' h

theorem part4 (R : Type) [CommRing R] (X : Type)
      (F G : MVCohomology R X) (φ : MVMorphism F G)
      (IsAffine : Set X → Prop) :
      IsAffine ∅ →
      (∀ U₀ V₁ V₂, IsAffine U₀ → IsAffine V₁ → IsAffine V₂ →
        V₁ ⊆ U₀ → V₂ ⊆ U₀ → IsAffine (V₁ ∩ V₂)) →
      (∀ U V, IsAffine U → IsAffine V →
        ∃ W : List (Set X), unionList W = U ∩ V ∧ ∀ A ∈ W, IsAffine A) →
      (∀ U, IsAffine U → ∀ i, Function.Bijective (φ.map U i)) →
      ∀ (L : List (Set X)), (∀ U ∈ L, IsAffine U) →
        ∀ i : ℕ, Function.Bijective (φ.map (unionList L) i) := by
  intro h0 hsep hqs hbij L
  induction L with
  | nil => intro _; exact hbij ∅ h0
  | cons B L ih =>
    intro hL
    have hB := hL B List.mem_cons_self
    have hL' : ∀ A ∈ L, IsAffine A := fun A h => hL A (List.mem_cons_of_mem _ h)
    rw [unionList_cons]
    refine mvstep F G φ B (unionList L) (hbij B hB) (ih hL') ?_
    obtain ⟨W, hW, hW'⟩ := cover_inter IsAffine hqs B hB L hL'
    rw [← hW]
    exact tier1 F G φ IsAffine h0 hsep hbij B hB W.length W rfl hW'

end OMA.X172C

theorem OMA.solution : type_of% @OMA.S_mo_45362.main :=
  ⟨fun _ _ S _ _ _ _ _ _ _ _ _ f g h => OMA.X172C.part1 S f g h, OMA.X172C.part2, OMA.X172C.five,
    OMA.X172C.part4⟩
