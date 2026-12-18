import OMAStatements.S_mo_347189

open OMA.S_mo_347189

namespace OMA.P_mo_347189

/-! ### Part 1: Induced homology bracket and zig-zag quasi-isomorphism invariance -/

private lemma br_mem_ker {L : Type} [AddCommGroup L] [Module ℚ L]
    {d σ : L →ₗ[ℚ] L} {br : L →ₗ[ℚ] L →ₗ[ℚ] L}
    (hdgla : IsDGLA d σ br) (x y : LinearMap.ker d) :
    br x.1 y.1 ∈ LinearMap.ker d := by
  rw [LinearMap.mem_ker]
  have hleib := hdgla.2.2.2 x.1 y.1
  rw [LinearMap.mem_ker.mp x.2, LinearMap.mem_ker.mp y.2, map_zero, LinearMap.zero_apply,
    map_zero, add_zero] at hleib
  exact hleib

private def homologyBracket {L : Type} [AddCommGroup L] [Module ℚ L]
    (d σ : L →ₗ[ℚ] L) (br : L →ₗ[ℚ] L →ₗ[ℚ] L) (hdgla : IsDGLA d σ br) :
    Homology d →ₗ[ℚ] Homology d →ₗ[ℚ] Homology d :=
  let B := (LinearMap.range d).comap (LinearMap.ker d).subtype
  let mkH := Submodule.mkQ B
  let onKer : LinearMap.ker d →ₗ[ℚ] Homology d →ₗ[ℚ] Homology d :=
    { toFun := fun x =>
        Submodule.liftQ B
          (mkH.comp
            ({ toFun := fun y => ⟨br x.1 y.1, br_mem_ker hdgla x y⟩
               map_add' := fun y₁ y₂ => by ext; exact map_add (br x.1) y₁.1 y₂.1
               map_smul' := fun c y => by ext; exact map_smul (br x.1) c y.1 } :
              LinearMap.ker d →ₗ[ℚ] LinearMap.ker d))
          (by
            rintro ⟨y, hy⟩ ⟨v, hv⟩
            rw [LinearMap.mem_ker]
            change Submodule.Quotient.mk (⟨br x.1 y, br_mem_ker hdgla x ⟨y, hy⟩⟩ : LinearMap.ker d) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨br (σ x.1) v, ?_⟩
            change d (br (σ x.1) v) = br x.1 y
            rw [hdgla.2.2.2 (σ x.1) v, hdgla.2.1 x.1]
            have hds : d (σ x.1) = 0 := by
              have h1 := hdgla.2.2.1 x.1
              rw [LinearMap.mem_ker.mp x.2, map_zero] at h1
              exact neg_eq_zero.mp h1.symm
            rw [hds, map_zero, LinearMap.zero_apply, zero_add]
            exact congrArg (br x.1) hv)
      map_add' := fun x₁ x₂ => by
        apply Submodule.linearMap_qext
        ext y
        change Submodule.Quotient.mk (p := B) (⟨br (x₁.1 + x₂.1) y.1, br_mem_ker hdgla (x₁ + x₂) y⟩ : LinearMap.ker d) =
          Submodule.Quotient.mk (p := B) (⟨br x₁.1 y.1, br_mem_ker hdgla x₁ y⟩ : LinearMap.ker d) +
          Submodule.Quotient.mk (p := B) (⟨br x₂.1 y.1, br_mem_ker hdgla x₂ y⟩ : LinearMap.ker d)
        rw [← Submodule.Quotient.mk_add]
        congr 1; ext
        change br (x₁.1 + x₂.1) y.1 = br x₁.1 y.1 + br x₂.1 y.1
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun c x => by
        apply Submodule.linearMap_qext
        ext y
        change Submodule.Quotient.mk (p := B) (⟨br (c • x.1) y.1, br_mem_ker hdgla (c • x) y⟩ : LinearMap.ker d) =
          c • Submodule.Quotient.mk (p := B) (⟨br x.1 y.1, br_mem_ker hdgla x y⟩ : LinearMap.ker d)
        rw [← Submodule.Quotient.mk_smul]
        congr 1; ext
        change br (c • x.1) y.1 = c • br x.1 y.1
        rw [map_smul, LinearMap.smul_apply] }
  Submodule.liftQ B onKer (by
    rintro ⟨x, hx⟩ ⟨u, hu⟩
    rw [LinearMap.mem_ker]
    apply Submodule.linearMap_qext
    ext y
    change Submodule.Quotient.mk (⟨br x y.1, br_mem_ker hdgla ⟨x, hx⟩ y⟩ : LinearMap.ker d) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨br u y.1, ?_⟩
    change d (br u y.1) = br x y.1
    rw [hdgla.2.2.2 u y.1, LinearMap.mem_ker.mp y.2, map_zero, add_zero]
    exact congrArg (fun z => br z y.1) hu)

private lemma homologyBracket_mk {L : Type} [AddCommGroup L] [Module ℚ L]
    (d σ : L →ₗ[ℚ] L) (br : L →ₗ[ℚ] L →ₗ[ℚ] L) (hdgla : IsDGLA d σ br)
    (x y : LinearMap.ker d) :
    homologyBracket d σ br hdgla (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨br x.1 y.1, br_mem_ker hdgla x y⟩ := rfl

private lemma inducedHomology_mk {L₁ L₂ : Type} [AddCommGroup L₁] [Module ℚ L₁]
    [AddCommGroup L₂] [Module ℚ L₂]
    {d₁ : L₁ →ₗ[ℚ] L₁} {d₂ : L₂ →ₗ[ℚ] L₂} (f : L₁ →ₗ[ℚ] L₂)
    (hf : ∀ x : L₁, d₂ (f x) = f (d₁ x)) (x : LinearMap.ker d₁) :
    inducedHomology f hf (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨f x.1, by rw [LinearMap.mem_ker, hf, LinearMap.mem_ker.mp x.2, map_zero]⟩ := rfl

private lemma homologyAbelian_iff_hbr_eq_zero {L : Type} [AddCommGroup L] [Module ℚ L]
    {d σ : L →ₗ[ℚ] L} {br : L →ₗ[ℚ] L →ₗ[ℚ] L} (hdgla : IsDGLA d σ br) :
    HomologyAbelian d br ↔ ∀ a b : Homology d, homologyBracket d σ br hdgla a b = 0 := by
  constructor
  · intro hab a b
    rcases Submodule.Quotient.mk_surjective _ a with ⟨x, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ b with ⟨y, rfl⟩
    rw [homologyBracket_mk, Submodule.Quotient.mk_eq_zero]
    exact hab x.1 y.1 (LinearMap.mem_ker.mp x.2) (LinearMap.mem_ker.mp y.2)
  · intro h0 x y hx hy
    have h := h0 (Submodule.Quotient.mk ⟨x, hx⟩) (Submodule.Quotient.mk ⟨y, hy⟩)
    rw [homologyBracket_mk, Submodule.Quotient.mk_eq_zero] at h
    exact h

private lemma inducedHomology_hbr {L₁ L₂ : Type} [AddCommGroup L₁] [Module ℚ L₁]
    [AddCommGroup L₂] [Module ℚ L₂]
    {d₁ σ₁ : L₁ →ₗ[ℚ] L₁} {br₁ : L₁ →ₗ[ℚ] L₁ →ₗ[ℚ] L₁}
    {d₂ σ₂ : L₂ →ₗ[ℚ] L₂} {br₂ : L₂ →ₗ[ℚ] L₂ →ₗ[ℚ] L₂}
    (hdgla₁ : IsDGLA d₁ σ₁ br₁) (hdgla₂ : IsDGLA d₂ σ₂ br₂)
    {f : L₁ →ₗ[ℚ] L₂} (hmor : IsDGLAMor d₁ br₁ d₂ br₂ f) (a b : Homology d₁) :
    inducedHomology f hmor.1 (homologyBracket d₁ σ₁ br₁ hdgla₁ a b) =
      homologyBracket d₂ σ₂ br₂ hdgla₂ (inducedHomology f hmor.1 a) (inducedHomology f hmor.1 b) := by
  rcases Submodule.Quotient.mk_surjective _ a with ⟨x, rfl⟩
  rcases Submodule.Quotient.mk_surjective _ b with ⟨y, rfl⟩
  rw [homologyBracket_mk, inducedHomology_mk, inducedHomology_mk, inducedHomology_mk, homologyBracket_mk]
  congr 1; ext; exact hmor.2 x.1 y.1

private lemma homologyAbelian_iff_of_quasiIso {L₁ L₂ : Type} [AddCommGroup L₁] [Module ℚ L₁]
    [AddCommGroup L₂] [Module ℚ L₂]
    {d₁ σ₁ : L₁ →ₗ[ℚ] L₁} {br₁ : L₁ →ₗ[ℚ] L₁ →ₗ[ℚ] L₁}
    {d₂ σ₂ : L₂ →ₗ[ℚ] L₂} {br₂ : L₂ →ₗ[ℚ] L₂ →ₗ[ℚ] L₂}
    (hdgla₁ : IsDGLA d₁ σ₁ br₁) (hdgla₂ : IsDGLA d₂ σ₂ br₂)
    {f : L₁ →ₗ[ℚ] L₂} (hf : IsQuasiIso d₁ br₁ d₂ br₂ f) :
    HomologyAbelian d₁ br₁ ↔ HomologyAbelian d₂ br₂ := by
  rcases hf with ⟨hmor, hbij⟩
  rw [homologyAbelian_iff_hbr_eq_zero hdgla₁, homologyAbelian_iff_hbr_eq_zero hdgla₂]
  constructor
  · intro h1 a₂ b₂
    rcases hbij.2 a₂ with ⟨a₁, rfl⟩
    rcases hbij.2 b₂ with ⟨b₁, rfl⟩
    rw [← inducedHomology_hbr hdgla₁ hdgla₂ hmor, h1 a₁ b₁, map_zero]
  · intro h2 a₁ b₁
    apply hbij.1
    rw [inducedHomology_hbr hdgla₁ hdgla₂ hmor, h2, map_zero]

private lemma homologyAbelian_iff_of_step {L₁ L₂ : Type} [AddCommGroup L₁] [Module ℚ L₁]
    [AddCommGroup L₂] [Module ℚ L₂]
    {d₁ σ₁ : L₁ →ₗ[ℚ] L₁} {br₁ : L₁ →ₗ[ℚ] L₁ →ₗ[ℚ] L₁}
    {d₂ σ₂ : L₂ →ₗ[ℚ] L₂} {br₂ : L₂ →ₗ[ℚ] L₂ →ₗ[ℚ] L₂}
    (hdgla₁ : IsDGLA d₁ σ₁ br₁) (hdgla₂ : IsDGLA d₂ σ₂ br₂)
    (hstep : QuasiIsoStep d₁ br₁ d₂ br₂) :
    HomologyAbelian d₁ br₁ ↔ HomologyAbelian d₂ br₂ := by
  rcases hstep with ⟨f, hf⟩ | ⟨f, hf⟩
  · exact homologyAbelian_iff_of_quasiIso hdgla₁ hdgla₂ hf
  · exact (homologyAbelian_iff_of_quasiIso hdgla₂ hdgla₁ hf).symm

private lemma part1b (L : Type) [AddCommGroup L] [Module ℚ L]
    (d σ : L →ₗ[ℚ] L) (br : L →ₗ[ℚ] L →ₗ[ℚ] L)
    (hdgla : IsDGLA d σ br) (hzz : ZigZagAbelian d br) :
    HomologyAbelian d br := by
  rcases hzz with ⟨k, V, hAG, hMod, ds, σs, brs, hdg, h0, hsteps, hlast⟩
  have hchain : ∀ (i : ℕ) (hi : i < k + 1),
      @HomologyAbelian (V ⟨i, hi⟩) (hAG ⟨i, hi⟩) (hMod ⟨i, hi⟩) (ds ⟨i, hi⟩) (brs ⟨i, hi⟩) ↔
      @HomologyAbelian (V (Fin.last k)) (hAG (Fin.last k)) (hMod (Fin.last k)) (ds (Fin.last k)) (brs (Fin.last k)) := by
    intro i hi
    have hdown : ∀ (m : ℕ) (hm : m ≤ k),
        @HomologyAbelian (V ⟨k - m, by omega⟩) (hAG ⟨k - m, by omega⟩) (hMod ⟨k - m, by omega⟩)
          (ds ⟨k - m, by omega⟩) (brs ⟨k - m, by omega⟩) ↔
        @HomologyAbelian (V (Fin.last k)) (hAG (Fin.last k)) (hMod (Fin.last k))
          (ds (Fin.last k)) (brs (Fin.last k)) := by
      intro m
      induction m with
      | zero =>
        intro _; simp [Fin.last]
      | succ m ih =>
        intro hm
        let t : Fin k := ⟨k - (m + 1), by omega⟩
        have hcast : t.castSucc = ⟨k - (m + 1), by omega⟩ := rfl
        have hsucc : t.succ = ⟨k - m, by omega⟩ := Fin.ext (by dsimp [t, Fin.succ]; omega)
        have hst := hsteps t
        have hstep_iff :
            @HomologyAbelian (V t.castSucc) (hAG t.castSucc) (hMod t.castSucc) (ds t.castSucc) (brs t.castSucc) ↔
            @HomologyAbelian (V t.succ) (hAG t.succ) (hMod t.succ) (ds t.succ) (brs t.succ) := by
          let := hAG t.castSucc
          let := hMod t.castSucc
          let := hAG t.succ
          let := hMod t.succ
          exact homologyAbelian_iff_of_step (hdg t.castSucc) (hdg t.succ) hst
        rw [hcast, hsucc] at hstep_iff
        exact hstep_iff.trans (ih (by omega))
    have hki : k - (k - i) = i := by omega
    have h := hdown (k - i) (by omega)
    have hfin : (⟨k - (k - i), by omega⟩ : Fin (k + 1)) = ⟨i, hi⟩ := Fin.ext hki
    rw [hfin] at h
    exact h
  let := hAG 0
  let := hMod 0
  rw [homologyAbelian_iff_of_step hdgla (hdg 0) h0]
  have h0' := hchain 0 (Nat.zero_lt_succ k)
  change @HomologyAbelian (V 0) (hAG 0) (hMod 0) (ds 0) (brs 0) ↔ _ at h0'
  rw [h0']
  let := hAG (Fin.last k)
  let := hMod (Fin.last k)
  intro x y _ _
  rw [hlast.2]
  exact ⟨0, map_zero _⟩

/-! ### Part 2: Zero-differential dglas, `posLoopDGLA 𝔤`, and `sl (Fin 2) ℚ` -/

private lemma part2a (L : Type) [AddCommGroup L] [Module ℚ L]
    (σ : L →ₗ[ℚ] L) (br : L →ₗ[ℚ] L →ₗ[ℚ] L)
    (hdgla : IsDGLA (0 : L →ₗ[ℚ] L) σ br) :
    ZigZagAbelian (0 : L →ₗ[ℚ] L) br ↔ br = 0 := by
  constructor
  · intro hzz
    have hab := part1b L 0 σ br hdgla hzz
    ext x y
    rcases hab x y rfl rfl with ⟨u, hu⟩
    exact hu.symm
  · rintro rfl
    refine ⟨0, fun _ => L, fun _ => inferInstance, fun _ => inferInstance,
      fun _ => 0, fun _ => σ, fun _ => 0,
      fun _ => hdgla, ?_, fun t => Fin.elim0 t, ⟨rfl, rfl⟩⟩
    left
    refine ⟨LinearMap.id, ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, ?_⟩⟩
    constructor
    · intro a b h
      rcases Submodule.Quotient.mk_surjective _ a with ⟨x, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ b with ⟨y, rfl⟩
      exact h
    · intro b
      rcases Submodule.Quotient.mk_surjective _ b with ⟨y, rfl⟩
      exact ⟨Submodule.Quotient.mk y, rfl⟩

private lemma posLoop_isDGLA (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    IsDGLA (0 : (ℕ →₀ 𝔤) →ₗ[ℚ] (ℕ →₀ 𝔤)) (posLoopParity 𝔤) (posLoopBracket 𝔤) := by
  refine ⟨fun _ => rfl, ?_, fun _ => by simp, fun _ _ => by simp⟩
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single a v =>
    simp only [posLoopParity, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Finsupp.lsingle_apply, map_smul, smul_smul]
    rw [← mul_pow]
    norm_num

private lemma posLoopBracket_eq_zero_iff (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    posLoopBracket 𝔤 = 0 ↔ ∀ x y : 𝔤, ⁅x, y⁆ = 0 := by
  constructor
  · intro h x y
    have h1 := congrArg (fun f => (f (Finsupp.single 0 x) (Finsupp.single 0 y)) 1) h
    simp [posLoopBracket] at h1
    exact h1
  · intro h
    ext a x b y k
    simp [posLoopBracket, h x y]

private lemma sl2_nonabelian :
    ∃ x y : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ, ⁅x, y⁆ ≠ 0 := by
  let E : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
    ⟨!![0, 1; 0, 0], by show Matrix.trace !![(0 : ℚ), 1; 0, 0] = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩
  let F : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
    ⟨!![0, 0; 1, 0], by show Matrix.trace !![(0 : ℚ), 0; 1, 0] = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩
  refine ⟨E, F, ?_⟩
  intro h
  have h00 := congrArg (fun M : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ => M.1 0 0) h
  change (E.1 * F.1 - F.1 * E.1) 0 0 = 0 at h00
  simp [E, F] at h00

private lemma part2c :
    ¬ ZigZagAbelian (0 : (ℕ →₀ LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) →ₗ[ℚ]
        (ℕ →₀ LieAlgebra.SpecialLinear.sl (Fin 2) ℚ))
      (posLoopBracket (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)) := by
  rw [part2a _ _ _ (posLoop_isDGLA _), posLoopBracket_eq_zero_iff]
  rcases sl2_nonabelian with ⟨x, y, hxy⟩
  intro h
  exact hxy (h x y)

/-! ### Part 3: Cone dgla `C(𝔤)` and Chevalley–Eilenberg dual criterion -/

private lemma cone_isDGLA (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    IsDGLA (coneDiff 𝔤) (coneParity 𝔤) (coneBracket 𝔤) := by
  refine ⟨fun _ => rfl, fun p => by ext <;> simp [coneParity], fun p => by ext <;> simp [coneDiff, coneParity], ?_⟩
  intro p₁ p₂
  ext
  · change ⁅p₁.1, p₂.2⁆ + ⁅p₁.2, p₂.1⁆ = ⁅p₁.2, p₂.1⁆ + ⁅p₁.1, p₂.2⁆
    exact add_comm _ _
  · change (0 : 𝔤) = (⁅p₁.2, p₂.2⁆ + ⁅(0 : 𝔤), p₂.1⁆) + (⁅p₁.1, (0 : 𝔤)⁆ + ⁅-p₁.2, p₂.2⁆)
    simp [neg_lie]
    rw [← lie_skew p₁.2 p₂.2]
    exact (neg_add_cancel ⁅p₂.2, p₁.2⁆).symm

private lemma cone_subsingleton (𝔤 : Type) [AddCommGroup 𝔤] [Module ℚ 𝔤] :
    Subsingleton (Homology (coneDiff 𝔤)) := by
  constructor
  intro a b
  rcases Submodule.Quotient.mk_surjective _ a with ⟨⟨⟨x₁, y₁⟩, h₁⟩, rfl⟩
  rcases Submodule.Quotient.mk_surjective _ b with ⟨⟨⟨x₂, y₂⟩, h₂⟩, rfl⟩
  have hy₁ : y₁ = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp h₁)
  have hy₂ : y₂ = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp h₂)
  rw [Submodule.Quotient.eq]
  refine ⟨(0, x₁ - x₂), ?_⟩
  change (x₁ - x₂, (0 : 𝔤)) = (x₁ - x₂, y₁ - y₂)
  rw [hy₁, hy₂, sub_self]

private lemma cone_zigZagAbelian (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    ZigZagAbelian (coneDiff 𝔤) (coneBracket 𝔤) := by
  refine ⟨0, fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩,
    ?_, fun t => Fin.elim0 t, ⟨rfl, rfl⟩⟩
  left
  refine ⟨0, ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, ?_⟩⟩
  have : Subsingleton (Homology (coneDiff 𝔤)) := cone_subsingleton 𝔤
  have : Subsingleton (Homology (0 : PUnit →ₗ[ℚ] PUnit)) := by
    constructor; intro a b
    rcases Submodule.Quotient.mk_surjective _ a with ⟨x, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ b with ⟨y, rfl⟩
    congr 1; ext
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩

private lemma part3b : coneBracket (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) ≠ 0 := by
  intro h
  rcases sl2_nonabelian with ⟨x, y, hxy⟩
  have h1 := congrArg (fun f => (f (x, 0) (y, 0)).1) h
  exact hxy h1

private lemma part3c (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] :
    (∀ (α : 𝔤 →ₗ[ℚ] ℚ) (x y : 𝔤), - α ⁅x, y⁆ = 0) ↔ ∀ x y : 𝔤, ⁅x, y⁆ = 0 := by
  constructor
  · intro h x y
    by_contra hne
    let f : ℚ →ₗ[ℚ] 𝔤 := LinearMap.toSpanSingleton ℚ 𝔤 ⁅x, y⁆
    have hf_inj : LinearMap.ker f = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      change c • ⁅x, y⁆ = 0 at hc
      rcases smul_eq_zero.mp hc with rfl | h0
      · rfl
      · exact absurd h0 hne
    rcases LinearMap.exists_leftInverse_of_injective f hf_inj with ⟨α, hα⟩
    have h1 : α ⁅x, y⁆ = 1 := by
      have := congrArg (fun g => g (1 : ℚ)) hα
      simpa [f] using this
    have h0 := h α x y
    rw [h1] at h0
    norm_num at h0
  · intro h α x y
    rw [h x y, map_zero, neg_zero]

end OMA.P_mo_347189

theorem OMA.solution : type_of% @OMA.S_mo_347189.main := by
  refine ⟨⟨fun L _ _ d σ br hdgla => ⟨OMA.P_mo_347189.homologyBracket d σ br hdgla,
            OMA.P_mo_347189.homologyBracket_mk d σ br hdgla⟩,
          fun L _ _ d σ br hdgla hzz => OMA.P_mo_347189.part1b L d σ br hdgla hzz⟩,
    ⟨fun L _ _ σ br hdgla => OMA.P_mo_347189.part2a L σ br hdgla,
     fun 𝔤 _ _ => ⟨OMA.P_mo_347189.posLoop_isDGLA 𝔤,
       (OMA.P_mo_347189.part2a _ _ _ (OMA.P_mo_347189.posLoop_isDGLA 𝔤)).trans
         (OMA.P_mo_347189.posLoopBracket_eq_zero_iff 𝔤)⟩,
     OMA.P_mo_347189.part2c⟩,
    ⟨fun 𝔤 _ _ => ⟨OMA.P_mo_347189.cone_isDGLA 𝔤,
       OMA.P_mo_347189.cone_subsingleton 𝔤,
       OMA.P_mo_347189.cone_zigZagAbelian 𝔤⟩,
     OMA.P_mo_347189.part3b,
     fun 𝔤 _ _ => OMA.P_mo_347189.part3c 𝔤⟩⟩
