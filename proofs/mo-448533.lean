import OMAStatements.S_mo_448533

noncomputable section

namespace OMA_mo_448533_Proof

open OMA.S_mo_448533 CategoryTheory Set Simplicial unitInterval

universe u

/-! ### Part 3: No `Fin 2 → X` with `i ≤ j ↔ Nonempty (Path (f i) (f j))` -/

private theorem part3 (X : TopCat.{u}) :
    ¬ ∃ f : Fin 2 → X, ∀ i j, i ≤ j ↔ Nonempty (Path (f i) (f j)) := by
  rintro ⟨f, hf⟩
  have h01 : Nonempty (Path (f 0) (f 1)) := (hf 0 1).mp (by decide)
  rcases h01 with ⟨p⟩
  have h10 : (1 : Fin 2) ≤ (0 : Fin 2) := (hf 1 0).mpr ⟨p.symm⟩
  exact absurd h10 (by decide)

/-! ### Part 4: `¬ PathFunctorExists` -/

private lemma samePath_trans {X : Type*} [TopologicalSpace X] {p q r : C(I, X)}
    (hpq : SamePath p q) (hqr : SamePath q r) : SamePath p r := by
  rcases hpq with ⟨e₁, f₁, g₁, he₁0, he₁1, hsm₁, hf₁, hg₁, hfe₁, hge₁, hpq⟩
  rcases hqr with ⟨e₂, f₂, g₂, he₂0, he₂1, hsm₂, hf₂, hg₂, hfe₂, hge₂, hqr⟩
  refine ⟨e₁.trans e₂, f₂ ∘ f₁, g₁ ∘ g₂,
    by simp [he₁0, he₂0], by simp [he₁1, he₂1], hsm₂.comp hsm₁, ?_, ?_, ?_, ?_, ?_⟩
  · refine hf₂.comp hf₁ fun x hx => ?_
    have h1 : f₁ x = (e₁ ⟨x, hx⟩ : ℝ) := hfe₁ ⟨x, hx⟩
    rw [h1]
    exact (e₁ ⟨x, hx⟩).2
  · refine hg₁.comp hg₂ fun x hx => ?_
    have h2 : g₂ x = (e₂.symm ⟨x, hx⟩ : ℝ) := hge₂ ⟨x, hx⟩
    rw [h2]
    exact (e₂.symm ⟨x, hx⟩).2
  · intro t
    simp only [Function.comp_apply, Homeomorph.trans_apply]
    rw [hfe₁ t, hfe₂ (e₁ t)]
  · intro t
    simp only [Function.comp_apply, Homeomorph.symm_trans_apply]
    rw [hge₂ t, hge₁ (e₂.symm t)]
  · intro t
    simp only [Homeomorph.trans_apply]
    rw [hpq t, hqr (e₁ t)]

private theorem part4 : ¬ PathFunctorExists := by
  rintro ⟨one, mul, _, hmul_ep, hmul_one_l, _, _, _, hnat_one, hnat_mul⟩
  let c0 : C(TopCat.of PUnit.{1}, TopCat.of ℝ) := ContinuousMap.const _ (0 : ℝ)
  have hone0 : ∀ t : I, one (TopCat.of ℝ) (0 : ℝ) t = 0 := by
    have hsp := hnat_one (TopCat.of PUnit.{1}) (TopCat.of ℝ) c0 PUnit.unit
    rcases hsp with ⟨e, _, _, _, _, _, _, _, _, _, hpt⟩
    intro t
    have h1 := hpt (e.symm t)
    simp only [Homeomorph.apply_symm_apply, ContinuousMap.comp_apply, c0,
      ContinuousMap.const_apply] at h1
    exact h1.symm
  let p : C(I, TopCat.of ℝ) := ⟨fun t => (t : ℝ), continuous_subtype_val⟩
  let q : C(I, TopCat.of ℝ) := ⟨fun t => 1 + (t : ℝ), continuous_const.add continuous_subtype_val⟩
  have hpq_ep : p 1 = q 0 := by simp [p, q]
  let m : C(I, TopCat.of ℝ) := mul (TopCat.of ℝ) p q
  have hm0 : m 0 = 0 := by
    have := (hmul_ep (TopCat.of ℝ) p q hpq_ep).1
    simpa [m, p] using this
  let f : C(TopCat.of ℝ, TopCat.of ℝ) :=
    ⟨fun x => max (0 : ℝ) (x - 1), continuous_const.max (continuous_id.sub continuous_const)⟩
  have hfp : f.comp p = one (TopCat.of ℝ) (0 : ℝ) := by
    ext t
    rw [hone0 t]
    simp only [ContinuousMap.comp_apply, f, p, ContinuousMap.coe_mk]
    exact max_eq_left (sub_nonpos.mpr t.2.2)
  have hfq : f.comp q = p := by
    ext t
    simp only [ContinuousMap.comp_apply, f, q, p, ContinuousMap.coe_mk, add_sub_cancel_left]
    exact max_eq_right t.2.1
  have hsp1 : SamePath (f.comp m) (mul (TopCat.of ℝ) (one (TopCat.of ℝ) (0 : ℝ)) p) := by
    have h := hnat_mul (TopCat.of ℝ) (TopCat.of ℝ) f p q hpq_ep
    rwa [hfp, hfq] at h
  have hsp2 : SamePath (mul (TopCat.of ℝ) (one (TopCat.of ℝ) (p 0)) p) p :=
    hmul_one_l (TopCat.of ℝ) p
  have hp0 : p 0 = (0 : ℝ) := rfl
  rw [hp0] at hsp2
  have hsp : SamePath (f.comp m) p := samePath_trans hsp1 hsp2
  rcases hsp with ⟨e, _, _, he0, _, hsm, _, _, _, _, hpt⟩
  have hm_gt : ∀ t : I, 0 < t → (1 : ℝ) < m t := by
    intro t ht
    have he_pos : (0 : ℝ) < (e t : ℝ) := by
      have h := hsm ht
      rw [he0] at h
      exact h
    have hft : f (m t) = (e t : ℝ) := hpt t
    simp only [f, ContinuousMap.coe_mk] at hft
    by_contra hle
    push Not at hle
    have : max (0 : ℝ) (m t - 1) = 0 := max_eq_left (sub_nonpos.mpr hle)
    linarith
  have hcont : ContinuousAt m 0 := m.continuous.continuousAt
  have hmem : Set.Iio (1 : ℝ) ∈ nhds (m 0) :=
    isOpen_Iio.mem_nhds (by rw [hm0]; norm_num)
  have hev := hcont.preimage_mem_nhds hmem
  rw [Metric.mem_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hball⟩
  let t : I := ⟨min (ε / 2) 1, ⟨by positivity, min_le_right _ _⟩⟩
  have ht_pos : (0 : I) < t := by
    show (0 : ℝ) < min (ε / 2) 1
    exact lt_min (by linarith) (by norm_num)
  have ht_ball : t ∈ Metric.ball (0 : I) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have h1 : (t : ℝ) = min (ε / 2) 1 := rfl
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    rw [h1, h0, sub_zero, abs_of_pos (lt_min (by linarith) (by norm_num))]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hlt : m t < 1 := hball ht_ball
  exact absurd (hm_gt t ht_pos) (not_lt.mpr hlt.le)

/-! ### Part 1: Path components of `SSet.toTop.obj K` are open -/

private def stdV0 (n : SimplexCategory) : stdSimplex ℝ (Fin (n.len + 1)) :=
  ⟨fun i => if i = 0 then 1 else 0,
   fun i => by dsimp; split_ifs <;> norm_num,
   by simp⟩

private structure IndBool.{v} where
  val : ULift.{v} Bool

private instance : TopologicalSpace IndBool.{u} := ⊤

private lemma joined_stdSimplex {n : ℕ} (a b : stdSimplex ℝ (Fin n)) : Joined a b := by
  refine ⟨⟨⟨fun t => ⟨fun i => (1 - (t : ℝ)) * a.1 i + (t : ℝ) * b.1 i, ?_, ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (a.2.1 i)) (mul_nonneg t.2.1 (b.2.1 i))
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, a.2.2, b.2.2, mul_one]
    ring
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  · ext i; simp
  · ext i; simp

private lemma isOpen_pathComponent_toTop (K : SSet.{u}) (y : SSet.toTop.obj K) :
    IsOpen (pathComponent y) := by
  classical
  let : TopologicalSpace (ULift.{u} Bool) := ⊥
  have : DiscreteTopology (ULift.{u} Bool) := ⟨rfl⟩
  let χ : SSet.toTop.obj K → ULift.{u} Bool := fun z => ULift.up (decide (Joined y z))
  let B : TopCat.{u} := TopCat.of (ULift.{u} Bool)
  let φ : K ⟶ TopCat.toSSet.obj B :=
    { app := fun n => TypeCat.ofHom fun s =>
        let pt : SSet.toTop.obj K :=
          TopCat.toSSetObjEquiv (SSet.toTop.obj K) n ((sSetTopAdj.unit.app K).app n s)
            (stdV0 n.unop)
        (TopCat.toSSetObjEquiv B n).symm (ContinuousMap.const _ (χ pt))
      naturality := fun m n f => by
        ext s
        apply (TopCat.toSSetObjEquiv B n).injective
        ext t : 1
        have hnat := ConcreteCategory.congr_hom ((sSetTopAdj.unit.app K).naturality f) s
        have hjoin : Joined
            (TopCat.toSSetObjEquiv (SSet.toTop.obj K) n
              ((sSetTopAdj.unit.app K).app n (K.map f s)) (stdV0 n.unop))
            (TopCat.toSSetObjEquiv (SSet.toTop.obj K) m
              ((sSetTopAdj.unit.app K).app m s) (stdV0 m.unop)) := by
          change Joined
            (TopCat.toSSetObjEquiv (SSet.toTop.obj K) n
              ((((𝟭 SSet).obj K).map f ≫ (sSetTopAdj.unit.app K).app n) s) (stdV0 n.unop))
            (TopCat.toSSetObjEquiv (SSet.toTop.obj K) m
              ((sSetTopAdj.unit.app K).app m s) (stdV0 m.unop))
          rw [hnat]
          change Joined
            (TopCat.toSSetObjEquiv (SSet.toTop.obj K) m
              ((sSetTopAdj.unit.app K).app m s) (stdSimplex.map f.unop (stdV0 n.unop)))
            (TopCat.toSSetObjEquiv (SSet.toTop.obj K) m
              ((sSetTopAdj.unit.app K).app m s) (stdV0 m.unop))
          exact (joined_stdSimplex _ _).map
            (TopCat.toSSetObjEquiv (SSet.toTop.obj K) m
              ((sSetTopAdj.unit.app K).app m s)).continuous
        change χ _ = χ _
        simp only [χ]
        exact congrArg (fun b => ULift.up (decide b))
          (propext ⟨fun h => h.trans hjoin, fun h => h.trans hjoin.symm⟩) }
  let g : SSet.toTop.obj K ⟶ B := (sSetTopAdj.homEquiv K B).symm φ
  -- Show g = χ pointwise using the indiscrete topology on ULift Bool
  have hg_eq : ∀ z : SSet.toTop.obj K, g z = χ z := by
    let BInd : TopCat.{u} := TopCat.of IndBool.{u}
    let gInd : SSet.toTop.obj K ⟶ BInd := TopCat.ofHom ⟨fun z => ⟨g z⟩, continuous_top⟩
    let χInd : SSet.toTop.obj K ⟶ BInd := TopCat.ofHom ⟨fun z => ⟨χ z⟩, continuous_top⟩
    have heq_adj : (sSetTopAdj.homEquiv K BInd) gInd = (sSetTopAdj.homEquiv K BInd) χInd := by
      ext n s
      apply (TopCat.toSSetObjEquiv BInd n).injective
      ext t : 1
      have h1 : TopCat.toSSetObjEquiv B n (((sSetTopAdj.homEquiv K B) g).app n s) t =
          TopCat.toSSetObjEquiv B n (φ.app n s) t := by
        rw [(sSetTopAdj.homEquiv K B).apply_symm_apply]
      change (⟨g (TopCat.toSSetObjEquiv (SSet.toTop.obj K) n
          ((sSetTopAdj.unit.app K).app n s) t)⟩ : IndBool.{u}) =
        ⟨χ (TopCat.toSSetObjEquiv (SSet.toTop.obj K) n
          ((sSetTopAdj.unit.app K).app n s) t)⟩
      change g (TopCat.toSSetObjEquiv (SSet.toTop.obj K) n
          ((sSetTopAdj.unit.app K).app n s) t) =
        χ (TopCat.toSSetObjEquiv (SSet.toTop.obj K) n
          ((sSetTopAdj.unit.app K).app n s) (stdV0 n.unop)) at h1
      apply congrArg IndBool.mk
      rw [h1]
      have hjoin : Joined
          (TopCat.toSSetObjEquiv (SSet.toTop.obj K) n
            ((sSetTopAdj.unit.app K).app n s) (stdV0 n.unop))
          (TopCat.toSSetObjEquiv (SSet.toTop.obj K) n
            ((sSetTopAdj.unit.app K).app n s) t) :=
        (joined_stdSimplex _ _).map
          (TopCat.toSSetObjEquiv (SSet.toTop.obj K) n
            ((sSetTopAdj.unit.app K).app n s)).continuous
      simp only [χ]
      exact congrArg (fun b => ULift.up (decide b))
        (propext ⟨fun h => h.trans hjoin, fun h => h.trans hjoin.symm⟩)
    have hEq := (sSetTopAdj.homEquiv K BInd).injective heq_adj
    intro z
    exact congrArg IndBool.val (ConcreteCategory.congr_hom hEq z)
  have hpre : pathComponent y = g ⁻¹' {ULift.up true} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hg_eq z, χ]
    constructor
    · intro h; exact congrArg ULift.up (decide_eq_true h)
    · intro h; exact of_decide_eq_true (congrArg ULift.down h)
  rw [hpre]
  exact (isOpen_discrete {ULift.up true}).preimage g.hom.continuous

private theorem part1 :
    ¬ ∀ X : TopCat.{0}, ∃ (D : Type u) (_ : SmallCategory D),
      Nonempty (ContinuousMap.HomotopyEquiv X (SSet.toTop.obj (nerve D))) := by
  intro hall
  rcases hall (TopCat.of (ℕ → Bool)) with ⟨D, hD, ⟨e⟩⟩
  let x₀ : ℕ → Bool := fun _ => false
  have hopenY : IsOpen (pathComponent (e.toFun x₀)) := isOpen_pathComponent_toTop (nerve D) _
  have hopenX : IsOpen (e.toFun ⁻¹' pathComponent (e.toFun x₀)) :=
    hopenY.preimage e.toFun.continuous
  have hpre_eq : e.toFun ⁻¹' pathComponent (e.toFun x₀) = {x₀} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hjoin
      have h1 : Joined (e.invFun (e.toFun x₀)) (e.invFun (e.toFun x)) :=
        hjoin.map e.invFun.continuous
      have h2 : Joined (e.invFun (e.toFun x₀)) x₀ :=
        ⟨(e.left_inv.some.evalAt x₀)⟩
      have h3 : Joined (e.invFun (e.toFun x)) x :=
        ⟨(e.left_inv.some.evalAt x)⟩
      have hx : Joined x₀ x := h2.symm.trans (h1.trans h3)
      rcases hx with ⟨γ⟩
      have hsub_cc : Set.range γ ⊆ connectedComponent x₀ :=
        (isPreconnected_range γ.continuous).subset_connectedComponent ⟨0, γ.source⟩
      have hx_cc : x ∈ connectedComponent x₀ := hsub_cc ⟨1, γ.target⟩
      exact (TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _)
        isPreconnected_connectedComponent mem_connectedComponent hx_cc).symm
    · rintro rfl
      exact Joined.refl _
  rw [hpre_eq] at hopenX
  have hnhds : ({x₀} : Set (ℕ → Bool)) ∈ nhds x₀ := hopenX.mem_nhds rfl
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  rcases hnhds with ⟨I_fin, t, ht, hsub⟩
  let N : ℕ := I_fin.sup id + 1
  have hN : N ∉ I_fin := fun hmem => by
    have : N ≤ I_fin.sup id := Finset.le_sup (f := id) hmem
    omega
  let x₁ : ℕ → Bool := fun n => if n = N then true else false
  have hx₁_mem : x₁ ∈ Set.pi (I_fin : Set ℕ) t := by
    intro n hn
    have hne : n ≠ N := fun h => hN (h ▸ hn)
    have hx₁n : x₁ n = x₀ n := by simp [x₁, x₀, hne]
    rw [hx₁n]
    exact mem_of_mem_nhds (ht n)
  have hx₁_eq : x₁ = x₀ := hsub hx₁_mem
  have := congrFun hx₁_eq N
  simp [x₁, x₀] at this

/-! ### Part 2: `Nonempty (Path (vertex x) (vertex y)) ↔ Zigzag x y` -/

private theorem part2 (D : Type u) [SmallCategory D] (x y : D) :
    Nonempty (Path (vertex x) (vertex y)) ↔ Zigzag x y := by
  constructor
  · intro ⟨p⟩
    let Q := Quot (fun a b : D => Nonempty (a ⟶ b) ∨ Nonempty (b ⟶ a))
    let : TopologicalSpace Q := ⊥
    have : DiscreteTopology Q := ⟨rfl⟩
    let QTop : TopCat.{u} := TopCat.of Q
    let φ : nerve D ⟶ TopCat.toSSet.obj QTop :=
      { app := fun n => TypeCat.ofHom fun s =>
          (TopCat.toSSetObjEquiv QTop n).symm (ContinuousMap.const _ (Quot.mk _ (s.obj 0)))
        naturality := fun m n f => by
          ext s
          apply (TopCat.toSSetObjEquiv QTop n).injective
          ext t : 1
          change Quot.mk _ (s.obj (f.unop.toOrderHom 0)) = Quot.mk _ (s.obj 0)
          have hle : (0 : Fin _) ≤ f.unop.toOrderHom 0 := Fin.zero_le _
          exact (Quot.sound (r := fun a b : D => Nonempty (a ⟶ b) ∨ Nonempty (b ⟶ a))
            (Or.inl ⟨s.map (homOfLE hle)⟩)).symm }
    let g : SSet.toTop.obj (nerve D) ⟶ QTop :=
      (sSetTopAdj.homEquiv (nerve D) QTop).symm φ
    have hg_vertex : ∀ z : D, g (vertex z) = Quot.mk _ z := by
      intro z
      have h1 : TopCat.toSSetObj₀Equiv
          (((sSetTopAdj.homEquiv (nerve D) QTop) g).app (Opposite.op ⦋0⦌) (nerveEquiv.symm z)) =
          TopCat.toSSetObj₀Equiv (φ.app (Opposite.op ⦋0⦌) (nerveEquiv.symm z)) := by
        rw [(sSetTopAdj.homEquiv (nerve D) QTop).apply_symm_apply]
      change g (vertex z) = Quot.mk _ z at h1
      exact h1
    have hEq : g (vertex x) = g (vertex y) := by
      let γ := p.map g.hom.continuous
      have hsub_cc : Set.range γ ⊆ connectedComponent (g (vertex x)) :=
        (isPreconnected_range γ.continuous).subset_connectedComponent ⟨0, γ.source⟩
      have hy_cc : g (vertex y) ∈ connectedComponent (g (vertex x)) := hsub_cc ⟨1, γ.target⟩
      exact TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _)
        isPreconnected_connectedComponent mem_connectedComponent hy_cc
    rw [hg_vertex x, hg_vertex y] at hEq
    -- Quot.mk _ x = Quot.mk _ y ↔ Relation.EqvGen _ x y ↔ Zigzag x y
    have hrel : Relation.EqvGen (fun a b : D => Nonempty (a ⟶ b) ∨ Nonempty (b ⟶ a)) x y :=
      Quot.eq.mp hEq
    clear p hEq
    induction hrel with
    | rel a b hab =>
      rcases hab with h | h
      · exact Relation.ReflTransGen.single (Or.inl h)
      · exact Relation.ReflTransGen.single (Or.inr h)
    | refl a => exact Relation.ReflTransGen.refl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · intro hzig
    have hstep : ∀ {a b : D}, (a ⟶ b) → Nonempty (Path (vertex a) (vertex b)) := by
      intro a b f
      let s : (nerve D).obj (Opposite.op ⦋1⦌) := ComposableArrows.mk₁ f
      let γ : C(stdSimplex ℝ (Fin 2), SSet.toTop.obj (nerve D)) :=
        TopCat.toSSetObjEquiv (SSet.toTop.obj (nerve D)) (Opposite.op ⦋1⦌)
          ((sSetTopAdj.unit.app (nerve D)).app (Opposite.op ⦋1⦌) s)
      have hs0 : (nerve D).map (SimplexCategory.δ (1 : Fin 2)).op s = nerveEquiv.symm a := by
        apply ComposableArrows.ext₀
        rfl
      have hs1 : (nerve D).map (SimplexCategory.δ (0 : Fin 2)).op s = nerveEquiv.symm b := by
        apply ComposableArrows.ext₀
        rfl
      have h0 : γ (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) default) = vertex a := by
        have hnat := ConcreteCategory.congr_hom
          ((sSetTopAdj.unit.app (nerve D)).naturality (SimplexCategory.δ (1 : Fin 2)).op) s
        have hval := congrArg TopCat.toSSetObj₀Equiv hnat
        simp only [Functor.id_obj, Functor.comp_obj,
          types_comp_apply, TopCat.toSSetObj₀Equiv_apply, TopCat.toSSetObjEquiv_naturality_apply]
          at hval
        rw [hs0] at hval
        exact hval.symm
      have h1 : γ (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) default) = vertex b := by
        have hnat := ConcreteCategory.congr_hom
          ((sSetTopAdj.unit.app (nerve D)).naturality (SimplexCategory.δ (0 : Fin 2)).op) s
        have hval := congrArg TopCat.toSSetObj₀Equiv hnat
        simp only [Functor.id_obj, Functor.comp_obj,
          types_comp_apply, TopCat.toSSetObj₀Equiv_apply, TopCat.toSSetObjEquiv_naturality_apply]
          at hval
        rw [hs1] at hval
        exact hval.symm
      have hjoin : Joined (vertex a) (vertex b) := by
        rw [← h0, ← h1]
        exact (joined_stdSimplex _ _).map γ.continuous
      exact hjoin
    induction hzig with
    | refl => exact ⟨Path.refl _⟩
    | tail _ hstep' ih =>
      rcases ih with ⟨p1⟩
      rcases hstep' with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · rcases hstep f with ⟨p2⟩
        exact ⟨p1.trans p2⟩
      · rcases hstep f with ⟨p2⟩
        exact ⟨p1.trans p2.symm⟩

end OMA_mo_448533_Proof

theorem OMA.solution : type_of% @OMA.S_mo_448533.main :=
  ⟨OMA_mo_448533_Proof.part1,
   OMA_mo_448533_Proof.part2,
   OMA_mo_448533_Proof.part3,
   OMA_mo_448533_Proof.part4⟩
