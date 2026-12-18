import OMAStatements.S_mo_372841

open scoped MultiplierAlgebra
open DoubleCentralizer
open OMA.S_mo_372841

namespace OMA.P_mo_372841

/-- On any unital C*-algebra, `embed A` has a two-sided inverse `m ↦ m.fst 1`. -/
private noncomputable def unembed (A : Type) [CStarAlgebra A] : 𝓜(ℂ, A) →⋆ₙₐ[ℂ] A where
  toFun m := m.fst 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_mul' m n := by
    change m.fst (n.fst 1) = m.fst 1 * n.fst 1
    have h1 : m.snd 1 = m.fst 1 := by
      have h := m.central 1 1
      simpa only [mul_one, one_mul] using h
    have h2 := m.central 1 (n.fst 1)
    rw [one_mul, h1] at h2
    exact h2.symm
  map_star' m := by
    change star (m.snd (star (1 : A))) = star (m.fst 1)
    rw [star_one]
    have h := m.central 1 1
    simp only [one_mul, mul_one] at h
    rw [h]

private lemma unembed_embed {A : Type} [CStarAlgebra A] (a : A) :
    unembed A (embed A a) = a := by
  change a * 1 = a
  exact mul_one a

private lemma embed_unembed {A : Type} [CStarAlgebra A] (m : 𝓜(ℂ, A)) :
    embed A (unembed A m) = m := by
  have h1 : m.snd 1 = m.fst 1 := by
    have h := m.central 1 1
    simpa only [mul_one, one_mul] using h
  ext a
  · change m.fst 1 * a = m.fst a
    rw [← h1, m.central 1 a, one_mul]
  · change a * m.fst 1 = m.snd a
    rw [← m.central a 1, mul_one]

/-- Any non-unital *-algebra hom from a finite-dimensional unital C*-algebra lifts to a `GeneralizedHom`. -/
private noncomputable def liftHom {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
    [FiniteDimensional ℂ A] (φ : A →⋆ₙₐ[ℂ] B) : GeneralizedHom A B where
  hom := (embed B).comp (φ.comp (unembed A))
  continuous := by
    letI : TopologicalSpace 𝓜(ℂ, A) := strictTopology A
    letI : TopologicalSpace 𝓜(ℂ, B) := strictTopology B
    unfold strictTopology
    rw [continuous_induced_rng]
    have hcont_unembed : @Continuous 𝓜(ℂ, A) A (strictTopology A) inferInstance (unembed A) := by
      have h1 : @Continuous 𝓜(ℂ, A) ((A → A) × (A → A)) (strictTopology A) inferInstance
          (fun m => ((fun a => m.fst a), (fun a => m.snd a))) := continuous_induced_dom
      exact ((continuous_apply (1 : A)).comp continuous_fst).comp h1
    have hcont_φ : Continuous φ :=
      ({ toFun := φ, map_add' := map_add φ, map_smul' := map_smul φ } : A →ₗ[ℂ] B).continuous_of_finiteDimensional
    have hcont_comp : @Continuous 𝓜(ℂ, A) B (strictTopology A) inferInstance
        (fun m => φ (unembed A m)) := hcont_φ.comp hcont_unembed
    refine Continuous.prodMk ?_ ?_
    · rw [continuous_pi_iff]
      intro b
      exact hcont_comp.mul continuous_const
    · rw [continuous_pi_iff]
      intro b
      exact continuous_const.mul hcont_comp

private lemma liftHom_embed {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
    [FiniteDimensional ℂ A] (φ : A →⋆ₙₐ[ℂ] B) (a : A) :
    (liftHom φ).hom (embed A a) = embed B (φ a) := by
  simp [liftHom, unembed_embed]

private abbrev E2 := EuclideanSpace ℂ (Fin 2)
private abbrev A2 := E2 →L[ℂ] E2

/-- Matrix unit `e_{ij}` in `A2 = E2 →L[ℂ] E2`: sends `v ↦ v j • δ_i`. -/
private noncomputable def matUnit (i j : Fin 2) : A2 :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun v => (v.ofLp j) • EuclideanSpace.single i (1 : ℂ)
      map_add' := fun x y => by simp [add_smul]
      map_smul' := fun c x => by simp [mul_smul] })

private lemma matUnit_apply (i j : Fin 2) (v : E2) :
    matUnit i j v = (v.ofLp j) • EuclideanSpace.single i (1 : ℂ) := rfl

private lemma matUnit_mul (i j k l : Fin 2) :
    matUnit i j * matUnit k l = if j = k then matUnit i l else 0 := by
  ext v r
  simp only [matUnit_apply, ContinuousLinearMap.mul_apply]
  split_ifs with hjk
  · subst hjk
    simp [matUnit_apply]
  · simp [Ne.symm hjk]

private lemma matUnit_star (i j : Fin 2) :
    star (matUnit i j) = matUnit j i := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [matUnit_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma matUnit_ne_zero (i j : Fin 2) : matUnit i j ≠ 0 := by
  intro h
  have h1 := congrArg (fun T : A2 => (T (EuclideanSpace.single j (1 : ℂ))).ofLp i) h
  simp [matUnit_apply, EuclideanSpace.single_apply] at h1

private lemma matUnit_decomp (T : A2) :
    T = ∑ i : Fin 2, ∑ j : Fin 2,
      ((T (EuclideanSpace.single j (1 : ℂ))).ofLp i) • matUnit i j := by
  ext v r
  have hv : v = ∑ j : Fin 2, (v.ofLp j) • EuclideanSpace.single j (1 : ℂ) := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_two]
  conv_lhs => rw [hv]
  simp only [Fin.sum_univ_two, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, matUnit_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases r <;> simp <;> ring

private noncomputable def e00 : A2 := matUnit 0 0
private noncomputable def e01 : A2 := matUnit 0 1
private noncomputable def e11 : A2 := matUnit 1 1

/-- Self-adjoint unitary `U = e00 - e11` in `A2`. -/
private noncomputable def U2 : A2 := e00 - e11

private lemma U2_star : star U2 = U2 := by
  unfold U2 e00 e11
  rw [ContinuousLinearMap.star_eq_adjoint, map_sub,
    ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
    matUnit_star, matUnit_star]

private lemma U2_mul_self : U2 * U2 = 1 := by
  ext v r
  fin_cases r <;> simp [U2, e00, e11, matUnit_apply]

private lemma U2_conj_e00 : U2 * e00 * U2 = e00 := by
  simp [U2, e00, e11, mul_sub, sub_mul, matUnit_mul]

private lemma U2_conj_e01 : U2 * e01 * U2 = -e01 := by
  simp [U2, e00, e01, e11, mul_sub, sub_mul, matUnit_mul]

/-- Corner inclusion `ℂ →⋆ₙₐ[ℂ] A2`, `z ↦ z • e00`. -/
private noncomputable def cornerMap : ℂ →⋆ₙₐ[ℂ] A2 where
  toFun z := z • e00
  map_add' x y := add_smul x y e00
  map_smul' c x := by simp [mul_smul]
  map_zero' := zero_smul ℂ e00
  map_mul' x y := by
    have he : e00 * e00 = e00 := by simp [e00, matUnit_mul]
    simp [smul_mul_smul_comm, he]
  map_star' x := by
    have hs : star e00 = e00 := by simp [e00, matUnit_star]
    simp [star_smul, hs]

private noncomputable def jHom : GeneralizedHom ℂ A2 := liftHom cornerMap

private lemma isFullCorner_jHom : IsFullCorner jHom := by
  constructor
  · intro x y hxy
    simp only [jHom, liftHom_embed] at hxy
    have h1 := congrArg (unembed A2) hxy
    simp only [unembed_embed, cornerMap, NonUnitalStarAlgHom.coe_mk] at h1
    have h2 := congrArg (fun T : A2 => (T (EuclideanSpace.single 0 (1 : ℂ))).ofLp 0) h1
    simpa [e00, matUnit_apply] using h2
  · refine ⟨embed A2 e00, ?_, ?_, ?_, ?_⟩
    · rw [← map_star]; congr 1; simp [e00, matUnit_star]
    · rw [← map_mul]; congr 1; simp [e00, matUnit_mul]
    · ext m
      simp only [Set.mem_range, jHom, liftHom_embed]
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨z • e00, ?_⟩
        congr 1
        change e00 * (z • e00 * e00) = z • e00
        have he : e00 * e00 = e00 := by simp [e00, matUnit_mul]
        simp [mul_smul_comm, smul_mul_assoc, he]
      · rintro ⟨T, rfl⟩
        refine ⟨(T (EuclideanSpace.single 0 (1 : ℂ))).ofLp 0, ?_⟩
        congr 1
        change (T (EuclideanSpace.single 0 (1 : ℂ))).ofLp 0 • e00 = e00 * (T * e00)
        ext v r
        fin_cases r <;> simp [e00, matUnit_apply, mul_comm]
    · have htop : Submodule.span ℂ (Set.range fun xy : A2 × A2 => xy.1 * (embed A2 e00).fst xy.2) = ⊤ := by
        rw [eq_top_iff]
        intro T _
        rw [matUnit_decomp T]
        refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ ?_
        refine Submodule.subset_span ?_
        refine ⟨(matUnit i 0, matUnit 0 j), ?_⟩
        change matUnit i 0 * (e00 * matUnit 0 j) = matUnit i j
        simp [e00, matUnit_mul]
      rw [htop]
      exact dense_univ

/-- Diagonal map `v : A2 →⋆ₙₐ[ℂ] (A2 × A2)`, `x ↦ (x, x)`. -/
private noncomputable def vMap : A2 →⋆ₙₐ[ℂ] (A2 × A2) where
  toFun x := (x, x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- Twisted map `u : A2 →⋆ₙₐ[ℂ] (A2 × A2)`, `x ↦ (x, U2 * x * U2)`. -/
private noncomputable def uMap : A2 →⋆ₙₐ[ℂ] (A2 × A2) where
  toFun x := (x, U2 * x * U2)
  map_add' x y := by ext <;> simp [mul_add, add_mul]
  map_smul' c x := by ext <;> simp [mul_smul_comm, smul_mul_assoc]
  map_zero' := by ext <;> simp
  map_mul' x y := by
    refine Prod.ext rfl ?_
    calc U2 * (x * y) * U2
        = U2 * x * 1 * y * U2 := by simp [mul_assoc]
      _ = U2 * x * (U2 * U2) * y * U2 := by rw [U2_mul_self]
      _ = (U2 * x * U2) * (U2 * y * U2) := by simp [mul_assoc]
  map_star' x := by
    refine Prod.ext rfl ?_
    simp [star_mul, U2_star, mul_assoc]

private lemma disproof_main : ¬ (type_of% @OMA.S_mo_372841.main) := by
  intro hmain
  rcases hmain ℂ A2 A2 jHom jHom isFullCorner_jHom with ⟨D, _, g, i, hpush, hfull⟩
  rcases hfull with ⟨_, p, _, hpp, hrange, _⟩
  -- `i.hom (embed A2 1)` lies in `range (fun d => embed D (p.fst (p.snd d)))`
  have h1mem : i.hom (embed A2 1) ∈ Set.range (fun d : D => embed D (p.fst (p.snd d))) := by
    rw [← hrange]
    exact ⟨1, rfl⟩
  rcases h1mem with ⟨d1, hd1⟩
  let d2 : D := p.fst (p.snd d1)
  have hd2 : i.hom (embed A2 1) = embed D d2 := hd1.symm
  -- `i.hom (embed A2 1) * g.hom (embed A2 e01) * i.hom (embed A2 1)` lies in the corner `p D p`
  have hcorner : i.hom (embed A2 1) * g.hom (embed A2 e01) * i.hom (embed A2 1) ∈
      Set.range (fun b : A2 => i.hom (embed A2 b)) := by
    rw [hrange]
    have hleft_zero : ∀ y : D, (∀ c : D, c * y = 0) → y = 0 := by
      intro y hy
      have hsy : star y * y = 0 := hy (star y)
      have hn : ‖y‖ * ‖y‖ = 0 := by
        rw [← CStarRing.norm_star_mul_self, hsy, norm_zero]
      exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    have hright_zero : ∀ y : D, (∀ c : D, y * c = 0) → y = 0 := by
      intro y hy
      have hys : y * star y = 0 := hy (star y)
      have hn : ‖y‖ * ‖y‖ = 0 := by
        rw [← CStarRing.norm_self_mul_star, hys, norm_zero]
      exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    have hmul_coe : ∀ (q : 𝓜(ℂ, D)) (x : D), q * embed D x = embed D (q.fst x) := by
      intro q x
      ext a
      · change q.fst (x * a) = q.fst x * a
        refine sub_eq_zero.mp (hleft_zero _ fun c => ?_)
        rw [mul_sub, ← q.central, ← mul_assoc, q.central, mul_assoc, sub_self]
      · change q.snd a * x = a * q.fst x
        exact q.central a x
    have hcoe_mul : ∀ (x : D) (q : 𝓜(ℂ, D)), embed D x * q = embed D (q.snd x) := by
      intro x q
      ext a
      · change x * q.fst a = q.snd x * a
        exact (q.central x a).symm
      · change q.snd (a * x) = a * q.snd x
        refine sub_eq_zero.mp (hright_zero _ fun c => ?_)
        rw [sub_mul, q.central, mul_assoc, ← q.central, ← mul_assoc, sub_self]
    have hp_d2 : p * embed D d2 = embed D d2 := by
      have h : embed D d2 = p * (embed D d1 * p) := by
        rw [hcoe_mul, hmul_coe]
      rw [h, ← mul_assoc, hpp]
    have hd2_p : embed D d2 * p = embed D d2 := by
      have h : embed D d2 = p * (embed D d1 * p) := by
        rw [hcoe_mul, hmul_coe]
      rw [h, mul_assoc, mul_assoc, hpp]
    let m : 𝓜(ℂ, D) := g.hom (embed A2 e01)
    let d3 : D := d2 * m.fst d2
    refine ⟨d3, ?_⟩
    dsimp only
    have hd3_eq : embed D d3 = embed D d2 * m * embed D d2 := by
      rw [mul_assoc, hmul_coe, ← map_mul]
    rw [hd2, ← hd3_eq, ← hmul_coe, ← hcoe_mul, hd3_eq]
    calc p * (embed D d2 * m * embed D d2) * p
        = (p * embed D d2) * m * (embed D d2 * p) := by simp only [mul_assoc]
      _ = embed D d2 * m * embed D d2 := by rw [hp_d2, hd2_p]
  rcases hcorner with ⟨b, hb⟩
  -- Apply pushout universal property with `C = A2 × A2`, `u = liftHom uMap`, `v = liftHom vMap`
  have hcomm : (liftHom uMap).hom.comp jHom.hom = (liftHom vMap).hom.comp jHom.hom := by
    refine NonUnitalStarAlgHom.ext fun m => ?_
    rw [← embed_unembed m]
    simp only [NonUnitalStarAlgHom.comp_apply, jHom, liftHom_embed]
    congr 1
    refine Prod.ext rfl ?_
    change U2 * (unembed ℂ m • e00) * U2 = unembed ℂ m • e00
    simp [mul_smul_comm, smul_mul_assoc, U2_conj_e00]
  rcases hpush.2 (A2 × A2) (liftHom uMap) (liftHom vMap) hcomm with ⟨w, ⟨hwg, hwi⟩, _⟩
  have hwb := congrArg w.hom hb
  simp only [map_mul] at hwb
  have hwi' : ∀ x, w.hom (i.hom x) = (liftHom vMap).hom x := fun x =>
    congrArg (fun f : 𝓜(ℂ, A2) →⋆ₙₐ[ℂ] 𝓜(ℂ, A2 × A2) => f x) hwi
  have hwg' : ∀ x, w.hom (g.hom x) = (liftHom uMap).hom x := fun x =>
    congrArg (fun f : 𝓜(ℂ, A2) →⋆ₙₐ[ℂ] 𝓜(ℂ, A2 × A2) => f x) hwg
  simp only [hwi', hwg', liftHom_embed] at hwb
  rw [← map_mul, ← map_mul] at hwb
  have heq := congrArg (unembed (A2 × A2)) hwb
  simp only [unembed_embed] at heq
  have hv1 : vMap 1 = (1 : A2 × A2) := rfl
  rw [hv1, one_mul, mul_one] at heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  change b = e01 at h1
  change b = U2 * e01 * U2 at h2
  rw [U2_conj_e01, h1] at h2
  have h3 := congrArg (fun T : A2 => (T (EuclideanSpace.single 1 (1 : ℂ))).ofLp 0) h2
  simp [e01, matUnit_apply] at h3
  norm_num at h3

end OMA.P_mo_372841

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372841.main) :=
  OMA.P_mo_372841.disproof_main
