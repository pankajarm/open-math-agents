import OMAStatements.S_mo_482882
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

open OMA.S_mo_482882

namespace OMA.S_mo_482882.Proof

private lemma isSimpleGroup_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : IsSimpleGroup G) : IsSimpleGroup H := by
  have : Nontrivial G := hG.toNontrivial
  have : Nontrivial H := e.injective.nontrivial
  refine ⟨fun N hN => ?_⟩
  have hcomap : (N.comap e.toMonoidHom).Normal := hN.comap e.toMonoidHom
  rcases hG.eq_bot_or_eq_top_of_normal _ hcomap with hbot | htop
  · left
    ext y
    simp only [Subgroup.mem_bot]
    constructor
    · intro hy
      have : e.symm y ∈ N.comap e.toMonoidHom := by
        simpa [Subgroup.mem_comap] using hy
      rw [hbot, Subgroup.mem_bot] at this
      simpa using congrArg e this
    · rintro rfl
      exact N.one_mem
  · right
    ext y
    simp only [Subgroup.mem_top, iff_true]
    have : e.symm y ∈ N.comap e.toMonoidHom := by rw [htop]; trivial
    simpa [Subgroup.mem_comap] using this

private lemma commutator_eq_top_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (hG : commutator G = ⊤) :
    commutator H = ⊤ := by
  have h1 : (commutator G).map f ≤ commutator H := by
    rw [Subgroup.map_le_iff_le_comap]
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    show f (commutatorElement.bracket x y) ∈ commutator H
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (f x)) (Subgroup.mem_top (f y))
  rw [hG] at h1
  ext y
  simp only [Subgroup.mem_top, iff_true]
  rcases hf y with ⟨x, rfl⟩
  exact h1 ⟨x, Subgroup.mem_top x, rfl⟩

private lemma centerSubgroup_top (G : Type) [Group G] :
    centerSubgroup (⊤ : Subgroup G) = Subgroup.center G := by
  ext x
  simp only [centerSubgroup, Subgroup.mem_map, Subgroup.mem_center_iff]
  constructor
  · rintro ⟨⟨a, _⟩, ha, rfl⟩ g
    have := ha ⟨g, trivial⟩
    exact congrArg Subtype.val this
  · intro hx
    refine ⟨⟨x, trivial⟩, ?_, rfl⟩
    intro ⟨g, _⟩
    exact Subtype.ext (hx g)

private lemma centralizer_top (G : Type) [Group G] :
    Subgroup.centralizer ((⊤ : Subgroup G) : Set G) = Subgroup.center G := by
  ext x
  simp only [Subgroup.mem_centralizer_iff, Subgroup.mem_center_iff, Subgroup.coe_top,
    Set.mem_univ, forall_const]

private lemma part1 (G : Type) [Group G] :
    IsNearlySimple (⊤ : Subgroup G) ↔ IsQuasisimple G := by
  let e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
  have hcenter : (Subgroup.center (⊤ : Subgroup G)).map e.toMonoidHom = Subgroup.center G :=
    centerSubgroup_top G
  let φ : (⊤ : Subgroup G) →* (G ⧸ Subgroup.center G) :=
    (QuotientGroup.mk' (Subgroup.center G)).comp e.toMonoidHom
  have hφ_surj : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective _).comp e.surjective
  have hφ_ker : φ.ker = Subgroup.center (⊤ : Subgroup G) := by
    ext x
    simp only [MonoidHom.mem_ker, φ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, ← hcenter, Subgroup.mem_map]
    exact ⟨fun ⟨a, ha, hax⟩ => e.injective hax ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩
  let eqQ : ((⊤ : Subgroup G) ⧸ Subgroup.center (⊤ : Subgroup G)) ≃*
      (G ⧸ Subgroup.center G) :=
    (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  constructor
  · rintro ⟨_, hperf, _, hsimp⟩
    exact ⟨commutator_eq_top_of_surjective e.toMonoidHom e.surjective hperf,
      isSimpleGroup_of_mulEquiv eqQ hsimp⟩
  · rintro ⟨hperf, hsimp⟩
    refine ⟨Subgroup.normal_top,
      commutator_eq_top_of_surjective e.symm.toMonoidHom e.symm.surjective hperf,
      by rw [centralizer_top, centerSubgroup_top],
      isSimpleGroup_of_mulEquiv eqQ.symm hsimp⟩

private lemma part2 (G : Type) [Group G] (G₀ : Subgroup G)
    (hZ : Subgroup.center G₀ = ⊥) :
    IsNearlySimple G₀ ↔
      G₀.Normal ∧ IsSimpleGroup G₀ ∧ commutator G₀ = ⊤ ∧
      Subgroup.centralizer (G₀ : Set G) = ⊥ := by
  have hcs : centerSubgroup G₀ = ⊥ := by
    simp [centerSubgroup, hZ]
  let eqQ : (G₀ ⧸ Subgroup.center G₀) ≃* G₀ :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  constructor
  · rintro ⟨hN, hperf, hcent, hsimp⟩
    exact ⟨hN, isSimpleGroup_of_mulEquiv eqQ hsimp, hperf, hcent.trans hcs⟩
  · rintro ⟨hN, hsimp, hperf, hcent⟩
    exact ⟨hN, hperf, hcent.trans hcs.symm, isSimpleGroup_of_mulEquiv eqQ.symm hsimp⟩

private lemma part3 (G : Type) [Group G] (G₀ : Subgroup G)
    (hNS : IsNearlySimple G₀) :
    (centerSubgroup G₀).Normal ∧
    Subgroup.center G ≤ centerSubgroup G₀ ∧
    ∀ [hN : (centerSubgroup G₀).Normal],
      IsAlmostSimpleGroup (G ⧸ centerSubgroup G₀) := by
  rcases hNS with ⟨hG₀N, hperf, hcent, hsimp⟩
  have hZN : (centerSubgroup G₀).Normal := by
    rw [← hcent]
    refine ⟨fun c hc g => ?_⟩
    rw [Subgroup.mem_centralizer_iff] at hc ⊢
    intro x hx
    have hgx : g⁻¹ * x * g ∈ G₀ := by
      have := hG₀N.conj_mem x hx g⁻¹
      simpa using this
    have hcomm := hc (g⁻¹ * x * g) hgx
    calc
      x * (g * c * g⁻¹) = g * ((g⁻¹ * x * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * x * g)) * g⁻¹ := by rw [hcomm]
      _ = g * c * g⁻¹ * x := by group
  have hZle : Subgroup.center G ≤ centerSubgroup G₀ := by
    rw [← hcent]
    intro z hz
    rw [Subgroup.mem_centralizer_iff]
    intro x _
    exact Subgroup.mem_center_iff.mp hz x
  refine ⟨hZN, hZle, ?_⟩
  intro hN
  let Z := centerSubgroup G₀
  let π : G →* (G ⧸ Z) := QuotientGroup.mk' Z
  let φ : G₀ →* (G ⧸ Z) := π.comp G₀.subtype
  let S : Subgroup (G ⧸ Z) := φ.range
  have hS_norm : S.Normal := by
    refine ⟨fun s hs q => ?_⟩
    rcases hs with ⟨x, rfl⟩
    rcases QuotientGroup.mk'_surjective Z q with ⟨g, rfl⟩
    refine ⟨⟨g * x.1 * g⁻¹, hG₀N.conj_mem x.1 x.2 g⟩, ?_⟩
    simp [φ, π, map_mul, map_inv]
  have hφ_ker : φ.ker = Subgroup.center G₀ := by
    ext x
    change π x.1 = 1 ↔ x ∈ Subgroup.center G₀
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    change x.1 ∈ (Subgroup.center G₀).map G₀.subtype ↔ x ∈ Subgroup.center G₀
    rw [Subgroup.mem_map]
    exact ⟨fun ⟨a, ha, hax⟩ => Subtype.ext hax ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩
  let eqS : (G₀ ⧸ Subgroup.center G₀) ≃* S :=
    (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivRange φ)
  have hS_simp : IsSimpleGroup S := isSimpleGroup_of_mulEquiv eqS hsimp
  have hS_perf : commutator S = ⊤ :=
    commutator_eq_top_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective hperf
  have hS_cent : Subgroup.centralizer (S : Set (G ⧸ Z)) = ⊥ := by
    ext q
    simp only [Subgroup.mem_bot]
    constructor
    · intro hq
      rcases QuotientGroup.mk'_surjective Z q with ⟨g, rfl⟩
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      have hcommZ : ∀ x : G₀, g * x.1 * g⁻¹ * x.1⁻¹ ∈ Z := by
        intro x
        have h1 : π g * π x.1 = π x.1 * π g := by
          have := Subgroup.mem_centralizer_iff.mp hq (φ x) ⟨x, rfl⟩
          exact this.symm
        have h2 : π (g * x.1 * g⁻¹ * x.1⁻¹) = 1 := by
          simp only [map_mul, map_inv]
          rw [h1]
          group
        exact (QuotientGroup.eq_one_iff _).mp h2
      have hZ_comm : ∀ a b : G, a ∈ Z → b ∈ Z → a * b = b * a := by
        intro a b ha hb
        rcases ha with ⟨a', ha', rfl⟩
        rcases hb with ⟨b', hb', rfl⟩
        exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hb' a')
      let f : G₀ →* G :=
        { toFun := fun x => g * x.1 * g⁻¹ * x.1⁻¹
          map_one' := by simp
          map_mul' := fun x y => by
            have hyZ : g * y.1 * g⁻¹ * y.1⁻¹ ∈ Z := hcommZ y
            have hyC : g * y.1 * g⁻¹ * y.1⁻¹ ∈ Subgroup.centralizer (G₀ : Set G) :=
              hcent.symm ▸ hyZ
            have hxy : x.1 * (g * y.1 * g⁻¹ * y.1⁻¹) = (g * y.1 * g⁻¹ * y.1⁻¹) * x.1 :=
              Subgroup.mem_centralizer_iff.mp hyC x.1 x.2
            calc
              g * (x.1 * y.1) * g⁻¹ * (x.1 * y.1)⁻¹
                  = (g * x.1 * g⁻¹ * x.1⁻¹) * (x.1 * (g * y.1 * g⁻¹ * y.1⁻¹)) * x.1⁻¹ := by group
              _ = (g * x.1 * g⁻¹ * x.1⁻¹) * ((g * y.1 * g⁻¹ * y.1⁻¹) * x.1) * x.1⁻¹ := by
                  rw [hxy]
              _ = (g * x.1 * g⁻¹ * x.1⁻¹) * (g * y.1 * g⁻¹ * y.1⁻¹) := by group }
      have hf_triv : ∀ x : G₀, f x = 1 := by
        have hker : commutator G₀ ≤ f.ker := by
          rw [commutator_def, Subgroup.commutator_le]
          intro x _ y _
          show f (commutatorElement.bracket x y) = 1
          rw [map_commutatorElement, commutatorElement_def]
          have hfx : f x ∈ Z := hcommZ x
          have hfy : f y ∈ Z := hcommZ y
          have hxy : f x * f y = f y * f x := hZ_comm (f x) (f y) hfx hfy
          calc
            f x * f y * (f x)⁻¹ * (f y)⁻¹ = f y * f x * (f x)⁻¹ * (f y)⁻¹ := by rw [hxy]
            _ = 1 := by group
        intro x
        have hx : x ∈ f.ker := hker (by rw [hperf]; trivial)
        exact hx
      change g ∈ centerSubgroup G₀
      rw [← hcent, Subgroup.mem_centralizer_iff]
      intro x hx
      have h1 : g * x * g⁻¹ * x⁻¹ = 1 := hf_triv ⟨x, hx⟩
      calc
        x * g = (g * x * g⁻¹ * x⁻¹)⁻¹ * g * x := by group
        _ = 1⁻¹ * g * x := by rw [h1]
        _ = g * x := by group
    · rintro rfl
      exact (Subgroup.centralizer (S : Set (G ⧸ Z))).one_mem
  exact ⟨S, hS_norm, hS_simp, hS_perf, hS_cent⟩

private lemma part4 (G : Type) [Group G] (hQ : IsQuasisimple G) :
    ¬ (∀ x y : G, x * y = y * x) ∧
    IsAlmostSimpleGroup (G ⧸ Subgroup.center G) := by
  have hNS : IsNearlySimple (⊤ : Subgroup G) := (part1 G).mpr hQ
  constructor
  · intro hab
    have hZtop : Subgroup.center G = ⊤ := by
      ext x
      simp only [Subgroup.mem_center_iff, Subgroup.mem_top, iff_true]
      intro g
      exact hab g x
    have : Nontrivial (G ⧸ Subgroup.center G) := hQ.2.toNontrivial
    obtain ⟨a, b, hab'⟩ := exists_pair_ne (G ⧸ Subgroup.center G)
    rcases QuotientGroup.mk'_surjective _ a with ⟨x, rfl⟩
    rcases QuotientGroup.mk'_surjective _ b with ⟨y, rfl⟩
    apply hab'
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    rw [hZtop]
    trivial
  · have hZN : (centerSubgroup (⊤ : Subgroup G)).Normal := (part3 G ⊤ hNS).1
    have h3 : IsAlmostSimpleGroup (G ⧸ centerSubgroup (⊤ : Subgroup G)) := (part3 G ⊤ hNS).2.2
    have hcs : centerSubgroup (⊤ : Subgroup G) = Subgroup.center G := centerSubgroup_top G
    let e : (G ⧸ centerSubgroup (⊤ : Subgroup G)) ≃* (G ⧸ Subgroup.center G) :=
      QuotientGroup.quotientMulEquivOfEq hcs
    rcases h3 with ⟨S, hSN, hSsimp, hSperf, hScent⟩
    refine ⟨S.map e.toMonoidHom, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun y hy q => ?_⟩
      rcases hy with ⟨s, hs, rfl⟩
      rcases e.surjective q with ⟨p, rfl⟩
      refine ⟨p * s * p⁻¹, hSN.conj_mem s hs p, ?_⟩
      simp [map_mul, map_inv]
    · let eS : S ≃* S.map e.toMonoidHom := e.subgroupMap S
      exact isSimpleGroup_of_mulEquiv eS hSsimp
    · let eS : S ≃* S.map e.toMonoidHom := e.subgroupMap S
      exact commutator_eq_top_of_surjective eS.toMonoidHom eS.surjective hSperf
    · ext q
      simp only [Subgroup.mem_bot]
      constructor
      · intro hq
        rcases e.surjective q with ⟨p, rfl⟩
        have hp : p ∈ Subgroup.centralizer (S : Set (G ⧸ centerSubgroup (⊤ : Subgroup G))) := by
          rw [Subgroup.mem_centralizer_iff]
          intro s hs
          have := Subgroup.mem_centralizer_iff.mp hq (e s) ⟨s, hs, rfl⟩
          exact e.injective (by simpa [map_mul] using this)
        rw [hScent, Subgroup.mem_bot] at hp
        rw [hp, map_one]
      · rintro rfl
        exact Subgroup.one_mem _

end OMA.S_mo_482882.Proof

theorem OMA.solution : type_of% @OMA.S_mo_482882.main :=
  ⟨OMA.S_mo_482882.Proof.part1,
   OMA.S_mo_482882.Proof.part2,
   OMA.S_mo_482882.Proof.part3,
   OMA.S_mo_482882.Proof.part4⟩
