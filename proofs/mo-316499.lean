import OMAStatements.S_mo_316499
import Mathlib

theorem OMA.W252.alg {V U W : Type} [AddCommGroup V] [Module ℤ V] [AddCommGroup U] [Module ℤ U]
    [AddCommGroup W] [Module ℤ W] (φ : V →ₗ[ℤ] U) (ψ : U →ₗ[ℤ] W)
    (h1 : LinearMap.ker φ = LinearMap.range (LinearMap.id + (LinearMap.id : V →ₗ[ℤ] V)))
    (h2 : LinearMap.ker ψ = LinearMap.range φ)
    (h3 : LinearMap.range ψ = LinearMap.ker (LinearMap.id + (LinearMap.id : W →ₗ[ℤ] W)))
    (h2u : ∀ u : U, u + u = 0) :
    Nonempty (U ≃+ (V ⧸ LinearMap.range (LinearMap.id + (LinearMap.id : V →ₗ[ℤ] V))) ×
      LinearMap.ker (LinearMap.id + (LinearMap.id : W →ₗ[ℤ] W))) := by
  let _ : Module (ZMod 2) U := AddCommGroup.zmodModule (n := 2) (fun x => by rw [two_nsmul]; exact h2u x)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K2 : Submodule (ZMod 2) U := AddSubgroup.toZModSubmodule 2 (LinearMap.ker ψ).toAddSubgroup
  have hK2 : ∀ x, x ∈ K2 ↔ ψ x = 0 := fun x => Iff.rfl
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl K2
  let e1 : (K2 × C) ≃ₗ[ZMod 2] U := Submodule.prodEquivOfIsCompl K2 C hC
  let e2a : K2 ≃+ LinearMap.range φ :=
    { Equiv.subtypeEquivRight (fun x => by rw [hK2, ← LinearMap.mem_ker, h2]) with
      map_add' := fun _ _ => rfl }
  let LE :=
    φ.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ h1)
  let e2b : LinearMap.range φ ≃+ (V ⧸ LinearMap.range (LinearMap.id + (LinearMap.id : V →ₗ[ℤ] V))) :=
    { toEquiv := LE.toEquiv, map_add' := LE.map_add }
  let F : C →+ LinearMap.ker (LinearMap.id + (LinearMap.id : W →ₗ[ℤ] W)) :=
    { toFun := fun c => ⟨ψ c, by rw [← h3]; exact ⟨c, rfl⟩⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hFinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc' : ψ c = 0 := congr_arg Subtype.val hc
    have : (c : U) ∈ K2 := (hK2 _).2 hc'
    have h0 : (c : U) = 0 := (Submodule.disjoint_def.1 hC.disjoint) _ this c.2
    exact Subtype.ext h0
  have hFsurj : Function.Surjective F := by
    rintro ⟨w, hw⟩
    rw [← h3] at hw
    obtain ⟨u, rfl⟩ := hw
    have hu : u ∈ K2 ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
    refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
    show ψ z = ψ (y + z)
    rw [map_add, (hK2 y).1 hy, zero_add]
  let e3 : C ≃+ LinearMap.ker (LinearMap.id + (LinearMap.id : W →ₗ[ℤ] W)) :=
    AddEquiv.ofBijective F ⟨hFinj, hFsurj⟩
  exact ⟨e1.toAddEquiv.symm.trans (AddEquiv.prodCongr (e2a.trans e2b) e3)⟩

open CategoryTheory in
theorem OMA.W252.exact_of {k G : Type} [CommRing k] [Group G] (S : ShortComplex (Rep k G))
    (h : ∀ x : S.X₂, S.g.hom x = 0 → ∃ y : S.X₁, S.f.hom y = x) : S.Exact := by
  apply (forget₂ _ (ModuleCat k)).reflects_exact_of_faithful
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range]
  intro x hx
  exact h x hx

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_316499.main := by
  intro G _ χ n
  let R := OMA.S_mo_316499.signRep χ
  let T := Rep.trivial ℤ G (ZMod 2)
  let gl : (ℤ →ₗ[ℤ] ZMod 2) := (Int.castAddHom (ZMod 2)).toIntLinearMap
  have hgl : ∀ (g : G) (v : ℤ), gl (R.ρ g v) = T.ρ g (gl v) := by
    intro g v
    show ((((χ g : ℤ) • v : ℤ)) : ZMod 2) = ((v : ℤ) : ZMod 2)
    rcases Int.units_eq_one_or (χ g) with h | h <;> simp [h]
  let gR : R ⟶ T := Rep.ofHom (gl.intertwiningMap_of_isIntertwiningMap R.ρ T.ρ hgl)
  have hgR : ∀ v : ℤ, gR.hom v = (v : ZMod 2) := fun v => rfl
  let fR : R ⟶ R := 𝟙 R + 𝟙 R
  have hfR : ∀ v : ℤ, fR.hom v = v + v := fun v => rfl
  have hzero : fR ≫ gR = 0 := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
    show gR.hom (fR.hom v) = 0
    rw [hfR, hgR]
    push_cast
    exact ZModModule.add_self _
  let S : ShortComplex (Rep ℤ G) := ShortComplex.mk fR gR hzero
  have hS : S.ShortExact := by
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · refine OMA.W252.exact_of S (fun (x : ℤ) hx => ?_)
      have hx' : ((x : ℤ) : ZMod 2) = 0 := hx
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx'
      exact ⟨k, by show k + k = x; omega⟩
    · refine (Rep.mono_iff_injective _).2 (fun (a b : ℤ) h => ?_)
      have h' : a + a = b + b := h
      show a = b
      omega
    · refine (Rep.epi_iff_surjective _).2 (fun (z : ZMod 2) => ?_)
      obtain ⟨y, hy⟩ := ZMod.intCast_surjective z
      exact ⟨y, hy⟩
  have hadd : ∀ (A : Rep ℤ G) (m : ℕ),
      (groupCohomology.functor ℤ G m).map (𝟙 A + 𝟙 A) = 𝟙 _ + 𝟙 _ := by
    intro A m
    show HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor ℤ G).map (𝟙 A + 𝟙 A)) m = _
    rw [CategoryTheory.Functor.map_add, HomologicalComplex.homologyMap_add, CategoryTheory.Functor.map_id,
      HomologicalComplex.homologyMap_id]
    rfl
  have E2 := (groupCohomology.mapShortComplex₂_exact hS n)
  have E3 := (groupCohomology.mapShortComplex₃_exact hS (rfl : n + 1 = n + 1))
  have E1 := (groupCohomology.mapShortComplex₁_exact hS (rfl : n + 1 = n + 1))
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at E1 E2 E3
  intro V W U
  refine OMA.W252.alg ((groupCohomology.mapShortComplex₂ S n).g.hom)
    (groupCohomology.δ hS n (n + 1) rfl).hom ?_ ?_ ?_ ?_
  · refine Eq.trans E2.symm ?_
    show LinearMap.range ((groupCohomology.functor ℤ G n).map (𝟙 R + 𝟙 R)).hom = _
    rw [hadd]
    rfl
  · exact E3.symm
  · refine Eq.trans E1 ?_
    show LinearMap.ker ((groupCohomology.functor ℤ G (n + 1)).map (𝟙 R + 𝟙 R)).hom = _
    rw [hadd]
    rfl
  · intro u
    have h0 : (𝟙 T + 𝟙 T : T ⟶ T) = 0 := by
      refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
      exact ZModModule.add_self _
    have := congr_arg (fun φ => φ.hom u) (hadd T n)
    simp only [h0, CategoryTheory.Functor.map_zero] at this
    exact this.symm
