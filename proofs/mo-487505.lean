import OMAStatements.S_mo_487505
import Mathlib
-- Credit: @pankajarm

namespace OMA.X262W2B

open OMA.S_mo_487505

universe u

section generic

variable {G : Type u} [Group G] {k : Type u} [CommRing k] {α β : Type u}
  [TopologicalSpace α] [TopologicalSpace β]
  {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}

theorem rmExt {m1 m2 : RingedMorphism sY sZ} (h : m1.toFun = m2.toFun) : m1 = m2 := by
  cases m1; cases m2; cases h; rfl

theorem stabPre (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ)
    (hInv : IsGInvariant act q) (V : Set β) : IsGStable act (q.toFun ⁻¹' V) :=
  fun g y hy => by
    change q.toFun ((act.actHom g).toFun y) ∈ V
    rw [hInv g y]
    exact hy

theorem ptiInj (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ)
    (hInv : IsGInvariant act q) (hsurj : Function.Surjective q.toFun) (V : Set β) (hV : IsOpen V) :
    Function.Injective (pullbackToInvariants act q hInv V hV) := by
  intro f1 f2 h
  apply Subtype.ext
  funext z
  obtain ⟨y, hy⟩ := hsurj z.1
  have hyV : q.toFun y ∈ V := by rw [hy]; exact z.2
  have := congrArg (fun F => F.1 ⟨y, hyV⟩) h
  have hz : z = ⟨q.toFun y, hyV⟩ := Subtype.ext hy.symm
  rw [hz]
  exact this

theorem ptiSurj (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ)
    (hInv : IsGInvariant act q) (V : Set β) (hV : IsOpen V)
    (h : ∀ F : invariantRegSubring act (q.toFun ⁻¹' V) (hV.preimage q.continuous_toFun)
        (stabPre act q hInv V),
      ∃ φ : V → k, φ ∈ sZ.isReg V hV ∧ ∀ y : q.toFun ⁻¹' V, φ ⟨q.toFun y.1, y.2⟩ = F.1 y) :
    Function.Surjective (pullbackToInvariants act q hInv V hV) := by
  intro F
  obtain ⟨φ, hφ, h⟩ := h F
  exact ⟨⟨φ, hφ⟩, Subtype.ext (funext h)⟩

theorem geoToCat (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ)
    (hq : IsGeometricQuotient act q) : IsCategoricalQuotient act q := by
  refine ⟨hq.invariant, ?_⟩
  intro γ _ sW h hh
  let pre : β → α := fun z => Classical.choose (hq.surjective z)
  have hpre : ∀ z, q.toFun (pre z) = z := fun z => Classical.choose_spec (hq.surjective z)
  let hb : β → γ := fun z => h.toFun (pre z)
  have hbq : ∀ y, hb (q.toFun y) = h.toFun y := by
    intro y
    obtain ⟨g, hg⟩ := (hq.fibers_eq_orbits (pre (q.toFun y)) y).mp (hpre _)
    show h.toFun (pre (q.toFun y)) = h.toFun y
    calc h.toFun (pre (q.toFun y)) = h.toFun ((act.actHom g).toFun (pre (q.toFun y))) :=
          (hh g _).symm
      _ = h.toFun y := by rw [hg]
  have hpreim : ∀ O : Set γ, hb ⁻¹' O = q.toFun '' (h.toFun ⁻¹' O) := by
    intro O; ext z; constructor
    · intro hz; exact ⟨pre z, hz, hpre z⟩
    · rintro ⟨y, hy, rfl⟩; show hb (q.toFun y) ∈ O; rw [hbq]; exact hy
  have hcont : Continuous hb := by
    rw [continuous_def]; intro O hO; rw [hpreim]
    exact hq.isOpenMap _ (hO.preimage h.continuous_toFun)
  have hpb : ∀ (V : Set γ) (hV : IsOpen V) (f : V → k), f ∈ sW.isReg V hV →
      (fun x : hb ⁻¹' V => f ⟨hb x.1, x.2⟩) ∈ sZ.isReg (hb ⁻¹' V) (hV.preimage hcont) := by
    intro V hV f hf
    have hU : IsOpen (hb ⁻¹' V) := hV.preimage hcont
    have hsub : q.toFun ⁻¹' (hb ⁻¹' V) ⊆ h.toFun ⁻¹' V := by
      intro y hy
      show h.toFun y ∈ V
      rw [← hbq]; exact hy
    have hmem := sY.res_mem (hV.preimage h.continuous_toFun) (hU.preimage q.continuous_toFun)
      hsub _ (h.pullback_mem V hV f hf)
    obtain ⟨φ, hφ⟩ := (hq.sheaf_iso _ hU).2
      ⟨fun y => f ⟨h.toFun y.1, hsub y.2⟩, hmem, fun g y =>
        congrArg f (Subtype.ext (hh g y.1))⟩
    have : φ.1 = fun x => f ⟨hb x.1, x.2⟩ := by
      funext x
      have hx : x = ⟨q.toFun (pre x.1), by rw [hpre]; exact x.2⟩ := Subtype.ext (hpre _).symm
      have h2 := congrArg (fun F => F.1 ⟨pre x.1, by show q.toFun (pre x.1) ∈ hb ⁻¹' V; rw [hpre]; exact x.2⟩) hφ
      conv_lhs => rw [hx]
      exact h2
    rw [← this]; exact φ.2
  let hbar : RingedMorphism sZ sW := ⟨hb, hcont, hpb⟩
  refine ⟨hbar, hbq, ?_⟩
  intro hbar' h'
  apply rmExt
  funext z
  obtain ⟨y, rfl⟩ := hq.surjective z
  rw [h' y]
  exact (hbq y).symm

theorem geoOfSection (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ)
    (hInv : IsGInvariant act q)
    (hfib : ∀ y₁ y₂ : α, q.toFun y₁ = q.toFun y₂ ↔ ∃ g : G, (act.actHom g).toFun y₁ = y₂)
    (s : RingedMorphism sZ sY) (hs : ∀ z, q.toFun (s.toFun z) = z) :
    IsGeometricQuotient act q := by
  have hsurj : Function.Surjective q.toFun := fun z => ⟨s.toFun z, hs z⟩
  have hopen : IsOpenMap q.toFun := by
    intro W hW
    have : q.toFun '' W = ⋃ g : G, (fun z => (act.actHom g).toFun (s.toFun z)) ⁻¹' W := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨g, hg⟩ := (hfib (s.toFun (q.toFun w)) w).mp (hs _)
        exact Set.mem_iUnion.mpr ⟨g, by show (act.actHom g).toFun (s.toFun (q.toFun w)) ∈ W; rw [hg]; exact hw⟩
      · intro hz
        obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hz
        refine ⟨_, hg, ?_⟩
        show q.toFun ((act.actHom g).toFun (s.toFun z)) = z
        rw [hInv, hs]
    rw [this]
    exact isOpen_iUnion fun g =>
      hW.preimage ((act.actHom g).continuous_toFun.comp s.continuous_toFun)
  refine ⟨hInv, hsurj, hfib, hopen, hopen.isQuotientMap q.continuous_toFun hsurj, ?_⟩
  intro V hV
  refine ⟨ptiInj act q hInv hsurj V hV, ptiSurj act q hInv V hV ?_⟩
  intro F
  have hsV : V ⊆ s.toFun ⁻¹' (q.toFun ⁻¹' V) := by
    intro z hz; show q.toFun (s.toFun z) ∈ V; rw [hs]; exact hz
  refine ⟨fun z => F.1 ⟨s.toFun z.1, hsV z.2⟩, ?_, ?_⟩
  · exact sZ.res_mem _ hV hsV _
      (s.pullback_mem (q.toFun ⁻¹' V) (hV.preimage q.continuous_toFun) F.1 F.2.1)
  · intro y
    obtain ⟨g, hg⟩ := (hfib (s.toFun (q.toFun y.1)) y.1).mp (hs _)
    have h1 := F.2.2 g ⟨s.toFun (q.toFun y.1), hsV y.2⟩
    have h2 : y = ⟨(act.actHom g).toFun (s.toFun (q.toFun y.1)),
        stabPre act q hInv V g _ (hsV y.2)⟩ := Subtype.ext hg.symm
    show F.1 ⟨s.toFun (q.toFun y.1), _⟩ = F.1 y
    conv_rhs => rw [h2]
    exact h1.symm

end generic

theorem trivGQ {k : Type u} [CommRing k] {G : Type u} [Group G] (T : TrivialAssociatedData k G) :
    @IsGeometricQuotient G _ k _ _ _ T.topXGF T.topXF T.sXGF T.sXF T.diagAct T.phi := by
  letI := T.topXF
  letI := T.topXGF
  letI := T.fiberAct
  have hsm : ∀ (g : G) (f : T.F), T.fiberAct.smul g f = g • f := fun _ _ => rfl
  have hInv : IsGInvariant T.diagAct T.phi := by
    rintro h ⟨⟨x, g⟩, f⟩
    rw [T.diagAct_eq, T.phi_eq, T.phi_eq, hsm, hsm, hsm, ← mul_smul, inv_mul_cancel_right]
  refine geoOfSection T.diagAct T.phi hInv ?_ T.sec ?_
  · rintro ⟨⟨x1, g1⟩, f1⟩ ⟨⟨x2, g2⟩, f2⟩
    rw [T.phi_eq, T.phi_eq, hsm, hsm]
    constructor
    · intro h
      obtain ⟨hx, hf⟩ := Prod.mk.inj h
      refine ⟨g2⁻¹ * g1, ?_⟩
      rw [T.diagAct_eq, hsm, mul_smul, hf, ← mul_smul, inv_mul_cancel, one_smul, hx]
      congr 2
      group
    · rintro ⟨h, hh⟩
      rw [T.diagAct_eq, hsm] at hh
      obtain ⟨hxg, hf⟩ := Prod.mk.inj hh
      obtain ⟨hx, hg⟩ := Prod.mk.inj hxg
      rw [← hx, ← hg, ← hf, mul_smul, inv_smul_smul]
  · rintro ⟨x, f⟩
    rw [T.sec_eq, T.phi_eq, hsm, one_smul]

section loc

variable {G : Type u} [Group G] {k : Type u} [CommRing k] {α β : Type u}
  [TopologicalSpace α] [TopologicalSpace β]
  {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}

theorem locGQ (act : RingedGroupAction G sY) (q : RingedMorphism sY sZ)
    (hInv : IsGInvariant act q) {ι : Type u} (V : ι → Set β) (hV : ∀ i, IsOpen (V i))
    (hcov : (Set.univ : Set β) ⊆ ⋃ i, V i)
    (hG : ∀ i, IsGeometricQuotient
      (act.restrict (q.toFun ⁻¹' V i) ((hV i).preimage q.continuous_toFun)
        (stabPre act q hInv (V i)))
      (q.restrictToOpen (V i) (hV i))) :
    IsGeometricQuotient act q := by
  have hsurj : Function.Surjective q.toFun := by
    intro z
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ z))
    obtain ⟨y, hy⟩ := (hG i).surjective ⟨z, hi⟩
    exact ⟨y.1, congrArg Subtype.val hy⟩
  have hfib : ∀ y₁ y₂ : α, q.toFun y₁ = q.toFun y₂ ↔ ∃ g : G, (act.actHom g).toFun y₁ = y₂ := by
    intro y₁ y₂
    constructor
    · intro h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (q.toFun y₁)))
      have h2 : q.toFun y₂ ∈ V i := h ▸ hi
      obtain ⟨g, hg⟩ := ((hG i).fibers_eq_orbits ⟨y₁, hi⟩ ⟨y₂, h2⟩).mp (Subtype.ext h)
      exact ⟨g, congrArg Subtype.val hg⟩
    · rintro ⟨g, rfl⟩
      exact (hInv g y₁).symm
  have hopen : IsOpenMap q.toFun := by
    intro W hW
    have : q.toFun '' W = ⋃ i, Subtype.val ''
        ((q.restrictToOpen (V i) (hV i)).toFun '' (Subtype.val ⁻¹' W)) := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (q.toFun w)))
        exact Set.mem_iUnion.mpr ⟨i, ⟨⟨q.toFun w, hi⟩, ⟨⟨w, hi⟩, hw, rfl⟩, rfl⟩⟩
      · intro hz
        obtain ⟨i, ⟨z', ⟨y, hy, rfl⟩, rfl⟩⟩ := Set.mem_iUnion.mp hz
        exact ⟨y.1, hy, rfl⟩
    rw [this]
    exact isOpen_iUnion fun i => (hV i).isOpenMap_subtype_val _
      ((hG i).isOpenMap _ (hW.preimage continuous_subtype_val))
  refine ⟨hInv, hsurj, hfib, hopen, hopen.isQuotientMap q.continuous_toFun hsurj, ?_⟩
  intro V' hV'
  refine ⟨ptiInj act q hInv hsurj V' hV', ptiSurj act q hInv V' hV' ?_⟩
  intro F
  let pre : β → α := fun z => Classical.choose (hsurj z)
  have hpre : ∀ z, q.toFun (pre z) = z := fun z => Classical.choose_spec (hsurj z)
  have hpreV : ∀ z : V', pre z.1 ∈ q.toFun ⁻¹' V' := fun z => by
    show q.toFun (pre z.1) ∈ V'; rw [hpre]; exact z.2
  have hFinv : ∀ (y₁ y₂ : q.toFun ⁻¹' V'), q.toFun y₁.1 = q.toFun y₂.1 → F.1 y₁ = F.1 y₂ := by
    intro y₁ y₂ h
    obtain ⟨g, hg⟩ := (hfib y₁.1 y₂.1).mp h
    have h1 := F.2.2 g y₁
    have h2 : y₂ = ⟨(act.actHom g).toFun y₁.1, stabPre act q hInv V' g _ y₁.2⟩ :=
      Subtype.ext hg.symm
    rw [h2]; exact h1.symm
  let φ : V' → k := fun z => F.1 ⟨pre z.1, hpreV z⟩
  refine ⟨φ, ?_, fun y => hFinv _ _ (hpre _)⟩
  let cov : ι → Set β := fun i => Subtype.val '' (Subtype.val ⁻¹' V' : Set (V i))
  have hcovo : ∀ i, IsOpen (cov i) := fun i =>
    (hV i).isOpenMap_subtype_val _ (hV'.preimage continuous_subtype_val)
  have hcovs : ∀ i, cov i ⊆ V' := by
    rintro i _ ⟨z, hz, rfl⟩; exact hz
  refine sZ.sheaf_glue hV' φ cov hcovo hcovs ?_ ?_
  · intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ z))
    exact Set.mem_iUnion.mpr ⟨i, ⟨⟨z, hi⟩, hz, rfl⟩⟩
  · intro i
    let qi := q.restrictToOpen (V i) (hV i)
    let Wi : Set (V i) := Subtype.val ⁻¹' V'
    have hWi : IsOpen Wi := hV'.preimage continuous_subtype_val
    let Gi : (qi.toFun ⁻¹' Wi) → k := fun y => F.1 ⟨y.1.1, y.2⟩
    have hGmem : Gi ∈ (sY.openSubspace (q.toFun ⁻¹' V i) ((hV i).preimage q.continuous_toFun)).isReg
        (qi.toFun ⁻¹' Wi) (hWi.preimage qi.continuous_toFun) := by
      have hsub : Subtype.val '' (qi.toFun ⁻¹' Wi) ⊆ q.toFun ⁻¹' V' := by
        rintro _ ⟨y, hy, rfl⟩; exact hy
      exact sY.res_mem (hV'.preimage q.continuous_toFun) _ hsub F.1 F.2.1
    obtain ⟨ψ, hψ⟩ := ((hG i).sheaf_iso Wi hWi).2 ⟨Gi, hGmem, fun g y => F.2.2 g ⟨y.1.1, y.2⟩⟩
    have hfun : (fun x : cov i => φ ⟨x.1, hcovs i x.2⟩) =
        (fun z' : Subtype.val '' Wi => ψ.1 ⟨⟨z'.1, by
            rcases z'.2 with ⟨x, _, hxeq⟩
            rw [← hxeq]
            exact x.2⟩, (by
            rcases z'.2 with ⟨x, hxW, hxeq⟩
            have : x = ⟨z'.1, by rw [← hxeq]; exact x.2⟩ := Subtype.ext hxeq
            rwa [← this])⟩) := by
      funext x
      rcases x with ⟨_, ⟨⟨z, hzi⟩, hzV, rfl⟩⟩
      have hyi : pre z ∈ q.toFun ⁻¹' V i := by show q.toFun (pre z) ∈ V i; rw [hpre]; exact hzi
      let Y : qi.toFun ⁻¹' Wi := ⟨⟨pre z, hyi⟩, by
        show q.toFun (pre z) ∈ V'; rw [hpre]; exact hzV⟩
      have h2 := congrArg (fun H => H.1 Y) hψ
      simp only at h2
      have h3 : (⟨qi.toFun Y.1, Y.2⟩ : Wi) = ⟨⟨z, hzi⟩, hzV⟩ :=
        Subtype.ext (Subtype.ext (hpre z))
      show F.1 ⟨pre z, _⟩ = ψ.1 ⟨⟨z, _⟩, _⟩
      rw [← h3]
      exact h2.symm
    rw [hfun]
    exact ψ.2

end loc

section trans

variable {G : Type u} [Group G] {k : Type u} [CommRing k] {α β α' β' : Type u}
  [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace α'] [TopologicalSpace β']
  {sY : FunctionRingedSpace k α} {sZ : FunctionRingedSpace k β}
  {sY' : FunctionRingedSpace k α'} {sZ' : FunctionRingedSpace k β'}

theorem isoOpen (A : RingedIso sY sY') : IsOpenMap A.toHom.toFun := by
  intro W hW
  have : A.toHom.toFun '' W = A.invHom.toFun ⁻¹' W := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; show A.invHom.toFun (A.toHom.toFun x) ∈ W; rw [A.left_inv]; exact hx
    · intro hy; exact ⟨_, hy, A.right_inv y⟩
  rw [this]; exact hW.preimage A.invHom.continuous_toFun

def isoSymm (A : RingedIso sY sY') : RingedIso sY' sY :=
  ⟨A.invHom, A.toHom, A.right_inv, A.left_inv⟩

theorem transGQ (act : RingedGroupAction G sY) (act' : RingedGroupAction G sY')
    (q : RingedMorphism sY sZ) (q' : RingedMorphism sY' sZ')
    (A : RingedIso sY sY') (B : RingedIso sZ sZ')
    (hcomm : ∀ y, B.toHom.toFun (q.toFun y) = q'.toFun (A.toHom.toFun y))
    (hequiv : ∀ g y, A.toHom.toFun ((act.actHom g).toFun y) =
      (act'.actHom g).toFun (A.toHom.toFun y))
    (hG' : IsGeometricQuotient act' q') : IsGeometricQuotient act q := by
  have hqf : ∀ y, q.toFun y = B.invHom.toFun (q'.toFun (A.toHom.toFun y)) := by
    intro y; rw [← hcomm, B.left_inv]
  have binj : ∀ z₁ z₂, B.toHom.toFun z₁ = B.toHom.toFun z₂ → z₁ = z₂ := by
    intro z₁ z₂ h; rw [← B.left_inv z₁, h, B.left_inv]
  have ainj : ∀ y₁ y₂, A.toHom.toFun y₁ = A.toHom.toFun y₂ → y₁ = y₂ := by
    intro y₁ y₂ h; rw [← A.left_inv y₁, h, A.left_inv]
  have hInv : IsGInvariant act q := by
    intro g y
    apply binj
    rw [hcomm, hcomm, hequiv, hG'.invariant]
  have hsurj : Function.Surjective q.toFun := by
    intro z
    obtain ⟨y', hy'⟩ := hG'.surjective (B.toHom.toFun z)
    refine ⟨A.invHom.toFun y', binj _ _ ?_⟩
    rw [hcomm, A.right_inv, hy']
  have hfib : ∀ y₁ y₂ : α, q.toFun y₁ = q.toFun y₂ ↔ ∃ g : G, (act.actHom g).toFun y₁ = y₂ := by
    intro y₁ y₂
    constructor
    · intro h
      have h' : q'.toFun (A.toHom.toFun y₁) = q'.toFun (A.toHom.toFun y₂) := by
        rw [← hcomm, ← hcomm, h]
      obtain ⟨g, hg⟩ := (hG'.fibers_eq_orbits _ _).mp h'
      exact ⟨g, ainj _ _ (by rw [hequiv, hg])⟩
    · rintro ⟨g, rfl⟩
      exact (hInv g y₁).symm
  have hopen : IsOpenMap q.toFun := by
    have : q.toFun = B.invHom.toFun ∘ q'.toFun ∘ A.toHom.toFun := funext hqf
    rw [this]
    exact (isoOpen (isoSymm B)).comp (hG'.isOpenMap.comp (isoOpen A))
  refine ⟨hInv, hsurj, hfib, hopen, hopen.isQuotientMap q.continuous_toFun hsurj, ?_⟩
  intro V hV
  refine ⟨ptiInj act q hInv hsurj V hV, ptiSurj act q hInv V hV ?_⟩
  intro F
  let V2 : Set β' := B.invHom.toFun ⁻¹' V
  have hV2 : IsOpen V2 := hV.preimage B.invHom.continuous_toFun
  have hsub1 : q'.toFun ⁻¹' V2 ⊆ A.invHom.toFun ⁻¹' (q.toFun ⁻¹' V) := by
    intro y' hy'
    show q.toFun (A.invHom.toFun y') ∈ V
    rw [hqf, A.right_inv]; exact hy'
  have hmem := sY'.res_mem _ (hV2.preimage q'.continuous_toFun) hsub1 _
    (A.invHom.pullback_mem (q.toFun ⁻¹' V) (hV.preimage q.continuous_toFun) F.1 F.2.1)
  have hai : ∀ g y', A.invHom.toFun ((act'.actHom g).toFun y') =
      (act.actHom g).toFun (A.invHom.toFun y') := by
    intro g y'
    apply ainj
    rw [A.right_inv, hequiv, A.right_inv]
  obtain ⟨ψ, hψ⟩ := (hG'.sheaf_iso V2 hV2).2 ⟨fun y' => F.1 ⟨A.invHom.toFun y'.1, hsub1 y'.2⟩,
    hmem, fun g y' => by
      have h1 := F.2.2 g ⟨A.invHom.toFun y'.1, hsub1 y'.2⟩
      refine Eq.trans ?_ h1
      exact congrArg F.1 (Subtype.ext (hai g y'.1))⟩
  have hsub2 : V ⊆ B.toHom.toFun ⁻¹' V2 := by
    intro z hz; show B.invHom.toFun (B.toHom.toFun z) ∈ V; rw [B.left_inv]; exact hz
  refine ⟨fun z => ψ.1 ⟨B.toHom.toFun z.1, hsub2 z.2⟩, ?_, ?_⟩
  · exact sZ.res_mem _ hV hsub2 _ (B.toHom.pullback_mem V2 hV2 ψ.1 ψ.2)
  · intro y
    have hy2 : A.toHom.toFun y.1 ∈ q'.toFun ⁻¹' V2 := by
      show B.invHom.toFun (q'.toFun (A.toHom.toFun y.1)) ∈ V
      rw [← hqf]; exact y.2
    have h2 := congrArg (fun H => H.1 ⟨A.toHom.toFun y.1, hy2⟩) hψ
    simp only at h2
    have h3 : (⟨B.toHom.toFun (q.toFun y.1), hsub2 y.2⟩ : V2) =
        ⟨q'.toFun (A.toHom.toFun y.1), hy2⟩ := Subtype.ext (hcomm y.1)
    show ψ.1 ⟨B.toHom.toFun (q.toFun y.1), _⟩ = F.1 y
    rw [h3]
    refine h2.trans ?_
    exact congrArg F.1 (Subtype.ext (A.left_inv y.1))

end trans

theorem zarGQ {k : Type u} [CommRing k] {G : Type u} [Group G]
    (B : ZariskiAssociatedBundleData k G) :
    @IsGeometricQuotient G _ k _ _ _ B.topPF B.topE B.sPF B.sE B.actPF B.q := by
  letI := B.topPF
  letI := B.topE
  letI := B.topX
  refine locGQ B.actPF B.q B.q_inv (fun i => B.piE.toFun ⁻¹' B.U i)
    (fun i => (B.hU_open i).preimage B.piE.continuous_toFun) ?_ ?_
  · intro z _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (B.hU_cov (Set.mem_univ (B.piE.toFun z)))
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · intro i
    letI := (B.triv i).topXGF
    letI := (B.triv i).topXF
    exact transGQ _ (B.triv i).diagAct _ (B.triv i).phi (B.isoPF i) (B.isoE i)
      (B.comm i) (B.isoPF_equiv i) (trivGQ (B.triv i))

end OMA.X262W2B

theorem OMA.solution : type_of% @OMA.S_mo_487505.main :=
  ⟨fun act q hq => OMA.X262W2B.geoToCat act q hq,
   fun T => ⟨OMA.X262W2B.trivGQ T, @OMA.X262W2B.geoToCat _ _ _ _ _ _ T.topXGF T.topXF _ _ _ _
     (OMA.X262W2B.trivGQ T)⟩,
   fun act q hInv _ V hV hcov hG => OMA.X262W2B.locGQ act q hInv V hV hcov hG,
   fun B => ⟨OMA.X262W2B.zarGQ B, @OMA.X262W2B.geoToCat _ _ _ _ _ _ B.topPF B.topE _ _ _ _
     (OMA.X262W2B.zarGQ B)⟩⟩
