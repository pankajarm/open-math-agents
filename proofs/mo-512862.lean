import OMAStatements.S_mo_512862

namespace OMA_mo_512862_Proof

open OMA.S_mo_512862
open Classical

/-! ### Part 1: Stalk-to-Fibre Reduction for Condensed Functors -/

theorem colimit_of_iso {C : Cat.{1}} {I : DirectedPoset} {D : DirectedDiagram C I}
    {c d : DirectedCocone D} (hc : IsDirectedColimit c)
    (m : C.Hom c.pt d.pt) (hm_comm : ∀ i, C.comp m (c.leg i) = d.leg i)
    (hm_iso : IsIso C m) : IsDirectedColimit d := by
  rcases hm_iso with ⟨minv, hleft, hright⟩
  intro e
  rcases hc e with ⟨u, hu_comm, hu_uniq⟩
  refine ⟨C.comp u minv, fun i => ?_, fun u' hu' => ?_⟩
  · rw [← hm_comm i, ← C.assoc, C.assoc u minv m, hleft, C.comp_id, hu_comm i]
  · have h1 : C.comp u' m = u := hu_uniq (C.comp u' m) fun i => by
      rw [C.assoc, hm_comm i, hu' i]
    rw [← h1, C.assoc, hright, C.comp_id]

theorem iso_of_colimits {C : Cat.{1}} {I : DirectedPoset} {D : DirectedDiagram C I}
    {c d : DirectedCocone D} (hc : IsDirectedColimit c) (hd : IsDirectedColimit d)
    (m : C.Hom c.pt d.pt) (hm : ∀ i, C.comp m (c.leg i) = d.leg i) : IsIso C m := by
  rcases hd c with ⟨m₂, hm₂, _⟩
  rcases hc c with ⟨id_c, _, hid_c⟩
  rcases hd d with ⟨id_d, _, hid_d⟩
  have hleft : C.comp m₂ m = C.id c.pt :=
    (hid_c (C.comp m₂ m) (fun i => by rw [C.assoc, hm i, hm₂ i])).trans
      (hid_c (C.id c.pt) (fun i => C.id_comp _)).symm
  have hright : C.comp m m₂ = C.id d.pt :=
    (hid_d (C.comp m m₂) (fun i => by rw [C.assoc, hm₂ i, hm i])).trans
      (hid_d (C.id d.pt) (fun i => C.id_comp _)).symm
  exact ⟨m₂, hleft, hright⟩

theorem natIso_inv_nat {C D : Cat.{1}} {F G : Functor C D} (α : NatIso F G)
    {X Y : C.Obj} (f : C.Hom X Y) :
    D.comp (α.inv Y) (G.map f) = D.comp (F.map f) (α.inv X) := by
  have h1 := congrArg (fun h => D.comp (α.inv Y) (D.comp h (α.inv X))) (α.naturality f)
  rw [D.assoc (G.map f) (α.hom X) (α.inv X), α.right_inv, D.comp_id] at h1
  rw [← D.assoc (α.inv Y) (D.comp (α.hom Y) (F.map f)) (α.inv X),
      ← D.assoc (α.inv Y) (α.hom Y) (F.map f), α.left_inv, D.id_comp] at h1
  exact h1

theorem colimit_of_natIso {C D : Cat.{1}} {F G : Functor C D} (α : NatIso F G)
    {I : DirectedPoset} {X : DirectedDiagram C I} {c : DirectedCocone X}
    (hG : IsDirectedColimit (mapDirectedCocone G c)) :
    IsDirectedColimit (mapDirectedCocone F c) := by
  intro d
  let dleg : ∀ i, D.Hom (F.obj (X.obj i)) d.pt := d.leg
  let dG : DirectedCocone (mapDirectedDiagram G X) := {
    pt := d.pt
    leg := fun i => D.comp (dleg i) (α.inv (X.obj i))
    comm := fun {i j} h => by
      change D.comp (D.comp (dleg j) (α.inv (X.obj j))) (G.map (X.map h)) =
             D.comp (dleg i) (α.inv (X.obj i))
      rw [D.assoc, natIso_inv_nat α (X.map h), ← D.assoc]
      have hcomm : D.comp (dleg j) (F.map (X.map h)) = dleg i := d.comm h
      rw [hcomm]
  }
  rcases hG dG with ⟨mG, hmG_comm, hmG_uniq⟩
  let mG' : D.Hom (G.obj c.pt) d.pt := mG
  refine ⟨D.comp mG' (α.hom c.pt), fun i => ?_, fun m' hm' => ?_⟩
  · change D.comp (D.comp mG' (α.hom c.pt)) (F.map (c.leg i)) = dleg i
    rw [D.assoc, ← α.naturality (c.leg i), ← D.assoc]
    have hmi : D.comp mG' (G.map (c.leg i)) = D.comp (dleg i) (α.inv (X.obj i)) := hmG_comm i
    rw [hmi, D.assoc, α.left_inv, D.comp_id]
  · let m'' : D.Hom (F.obj c.pt) d.pt := m'
    have h1 : D.comp m'' (α.inv c.pt) = mG' := hmG_uniq (D.comp m'' (α.inv c.pt)) fun i => by
      change D.comp (D.comp m'' (α.inv c.pt)) (G.map (c.leg i)) = D.comp (dleg i) (α.inv (X.obj i))
      rw [D.assoc, natIso_inv_nat α (c.leg i), ← D.assoc]
      have hmi : D.comp m'' (F.map (c.leg i)) = dleg i := hm' i
      rw [hmi]
    change m'' = D.comp mG' (α.hom c.pt)
    rw [← h1, D.assoc, α.left_inv, D.comp_id]

theorem part1
    (M_S M_pt S_cat Target : Cat.{1}) (P : Type)
    (stalk : P → Functor S_cat Target) (pull : P → Functor M_S M_pt)
    (G_S : Functor M_S S_cat) (G_pt : Functor M_pt Target)
    (hHasCol : HasDirectedColimits S_cat)
    (hCons : JointlyConservative stalk)
    (hStalk : ∀ x : P, PreservesDirectedColimits (stalk x))
    (hPull : ∀ x : P, PreservesDirectedColimits (pull x))
    (hNat : ∀ x : P, Nonempty (NatIso (Functor.comp (stalk x) G_S) (Functor.comp G_pt (pull x))))
    (hGpt : PreservesDirectedColimits G_pt) :
    PreservesDirectedColimits G_S := by
  intro I X c hc
  rcases hHasCol I (mapDirectedDiagram G_S X) with ⟨col, hcol⟩
  rcases hcol (mapDirectedCocone G_S c) with ⟨m, hm_comm, _⟩
  apply colimit_of_iso hcol m hm_comm
  apply hCons m
  intro x
  rcases hNat x with ⟨α⟩
  have h1 : IsDirectedColimit (mapDirectedCocone (stalk x) col) :=
    hStalk x I (mapDirectedDiagram G_S X) col hcol
  have h2 : IsDirectedColimit (mapDirectedCocone (Functor.comp G_pt (pull x)) c) :=
    hGpt I (mapDirectedDiagram (pull x) X) (mapDirectedCocone (pull x) c) (hPull x I X c hc)
  have h3 : IsDirectedColimit (mapDirectedCocone (Functor.comp (stalk x) G_S) c) :=
    colimit_of_natIso α h2
  exact iso_of_colimits h1 h3 ((stalk x).map m) fun i => by
    change Target.comp ((stalk x).map m) ((stalk x).map (col.leg i)) =
           (stalk x).map (G_S.map (c.leg i))
    rw [← (stalk x).map_comp, hm_comm i]
    rfl

/-! ### Part 2: Cofinal Ultrafilters and Lurie's Left Ultrafunctor Theorem -/

/-- A proper filter on `I.Carrier` containing all upper cones `{j | I.le i j}`. -/
def IsCofinalFilter (I : DirectedPoset) (F : Set (Set I.Carrier)) : Prop :=
  (∀ i : I.Carrier, { j : I.Carrier | I.le i j } ∈ F) ∧
  (∅ ∉ F) ∧
  (∀ {A B : Set I.Carrier}, A ∈ F → A ⊆ B → B ∈ F) ∧
  (∀ {A B : Set I.Carrier}, A ∈ F → B ∈ F → A ∩ B ∈ F)

theorem exists_cofinal_ultrafilter (I : DirectedPoset) :
    ∃ μ : MyUltrafilter I.Carrier, CofinalUltrafilter I μ := by
  let S : Set (Set (Set I.Carrier)) := { F | IsCofinalFilter I F }
  let F₀ : Set (Set I.Carrier) := { A | ∃ i : I.Carrier, { j | I.le i j } ⊆ A }
  have hF₀ : F₀ ∈ S := by
    refine ⟨fun i => ⟨i, fun _ h => h⟩, ?_, ?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact hi (I.le_refl i)
    · rintro A B ⟨i, hi⟩ hAB
      exact ⟨i, fun j hj => hAB (hi hj)⟩
    · rintro A B ⟨i, hi⟩ ⟨j, hj⟩
      rcases I.directed i j with ⟨k, hik, hjk⟩
      exact ⟨k, fun l hkl => ⟨hi (I.le_trans hik hkl), hj (I.le_trans hjk hkl)⟩⟩
  have hZorn : ∃ M, Maximal (fun x => x ∈ S) M := by
    apply zorn_subset S
    intro c hcS hChain
    by_cases hne : c.Nonempty
    · refine ⟨⋃₀ c, ?_, fun F hFc => Set.subset_sUnion_of_mem hFc⟩
      rcases hne with ⟨F₁, hF₁c⟩
      have hF₁ := hcS hF₁c
      refine ⟨fun i => Set.mem_sUnion.mpr ⟨F₁, hF₁c, hF₁.1 i⟩, ?_, ?_, ?_⟩
      · intro hEmpty
        rcases Set.mem_sUnion.mp hEmpty with ⟨F, hFc, hEF⟩
        exact (hcS hFc).2.1 hEF
      · intro A B hA hAB
        rcases Set.mem_sUnion.mp hA with ⟨F, hFc, hAF⟩
        exact Set.mem_sUnion.mpr ⟨F, hFc, (hcS hFc).2.2.1 hAF hAB⟩
      · intro A B hA hB
        rcases Set.mem_sUnion.mp hA with ⟨FA, hFAc, hAFA⟩
        rcases Set.mem_sUnion.mp hB with ⟨FB, hFBc, hBFB⟩
        rcases hChain.total hFAc hFBc with (hsub | hsub)
        · exact Set.mem_sUnion.mpr ⟨FB, hFBc, (hcS hFBc).2.2.2 (hsub hAFA) hBFB⟩
        · exact Set.mem_sUnion.mpr ⟨FA, hFAc, (hcS hFAc).2.2.2 hAFA (hsub hBFB)⟩
    · refine ⟨F₀, hF₀, fun F hFc => False.elim (hne ⟨F, hFc⟩)⟩
  rcases hZorn with ⟨M, hMax⟩
  have hMS : M ∈ S := hMax.prop
  have hCompl : ∀ A : Set I.Carrier, A ∈ M ∨ Aᶜ ∈ M := by
    intro A
    by_cases hA : A ∈ M
    · exact Or.inl hA
    · right
      let M' : Set (Set I.Carrier) := { B | ∃ C ∈ M, C ∩ Aᶜ ⊆ B }
      have hM_sub : M ⊆ M' := fun C hC => ⟨C, hC, Set.inter_subset_left⟩
      have hM'S : M' ∈ S := by
        refine ⟨fun i => hM_sub (hMS.1 i), ?_, ?_, ?_⟩
        · rintro ⟨C, hCM, hCE⟩
          apply hA
          apply hMS.2.2.1 hCM
          intro x hxC
          exact Classical.byContradiction fun hnx => hCE ⟨hxC, hnx⟩
        · rintro B₁ B₂ ⟨C, hCM, hsub⟩ h12
          exact ⟨C, hCM, fun x hx => h12 (hsub hx)⟩
        · rintro B₁ B₂ ⟨C₁, hC₁M, h1⟩ ⟨C₂, hC₂M, h2⟩
          exact ⟨C₁ ∩ C₂, hMS.2.2.2 hC₁M hC₂M, fun x ⟨⟨hx1, hx2⟩, hnx⟩ =>
            ⟨h1 ⟨hx1, hnx⟩, h2 ⟨hx2, hnx⟩⟩⟩
      have hEq : M' = M := Set.Subset.antisymm (hMax.le_of_ge hM'S hM_sub) hM_sub
      have hAcM' : Aᶜ ∈ M' := by
        rcases I.nonempty with ⟨i₀⟩
        exact ⟨{ j | I.le i₀ j }, hMS.1 i₀, Set.inter_subset_right⟩
      exact hEq ▸ hAcM'
  let μ : MyUltrafilter I.Carrier := {
    sets := fun P => { x | P x } ∈ M
    univ_mem := by
      rcases I.nonempty with ⟨i₀⟩
      exact hMS.2.2.1 (hMS.1 i₀) (fun _ _ => trivial)
    empty_not_mem := hMS.2.1
    upward := fun hA hAB => hMS.2.2.1 hA hAB
    inter_mem := fun hA hB => hMS.2.2.2 hA hB
    compl_or := fun P => hCompl { x | P x }
  }
  exact ⟨μ, fun i => hMS.1 i⟩

theorem ultra_nonempty {X : Type} (μ : MyUltrafilter X) {P : X → Prop} (hP : μ.sets P) :
    ∃ x : X, P x := by
  apply Classical.byContradiction
  intro hno
  apply μ.empty_not_mem
  exact μ.upward hP fun x hx => hno ⟨x, hx⟩

theorem setCat_colimit_of_surj_inj {I : DirectedPoset} {D : DirectedDiagram setCat I}
    {c : DirectedCocone D}
    (hSurj : ∀ y : c.pt, ∃ i : I.Carrier, ∃ a : D.obj i, c.leg i a = y)
    (hInj : ∀ (i j : I.Carrier) (a : D.obj i) (b : D.obj j),
      c.leg i a = c.leg j b →
      ∃ (k : I.Carrier) (hi : I.le i k) (hj : I.le j k), D.map hi a = D.map hj b) :
    IsDirectedColimit c := by
  intro d
  let m : c.pt → d.pt := fun y =>
    let i := Classical.choose (hSurj y)
    let a := Classical.choose (Classical.choose_spec (hSurj y))
    d.leg i a
  have hm_comm : ∀ i : I.Carrier, setCat.comp m (c.leg i) = d.leg i := by
    intro i
    funext a
    change m (c.leg i a) = d.leg i a
    let y := c.leg i a
    let j := Classical.choose (hSurj y)
    let b := Classical.choose (Classical.choose_spec (hSurj y))
    have hjb : c.leg j b = c.leg i a := Classical.choose_spec (Classical.choose_spec (hSurj y))
    rcases hInj j i b a hjb with ⟨k, hjk, hik, hEq⟩
    have h1 : d.leg j b = d.leg k (D.map hjk b) := (congrFun (d.comm hjk) b).symm
    have h2 : d.leg i a = d.leg k (D.map hik a) := (congrFun (d.comm hik) a).symm
    exact h1.trans ((congrArg (d.leg k) hEq).trans h2.symm)
  refine ⟨m, hm_comm, fun m' hm' => ?_⟩
  funext y
  rcases hSurj y with ⟨i, a, rfl⟩
  exact (congrFun (hm' i) a).trans (congrFun (hm_comm i) a).symm

theorem leftUltrafunctor_preserves_colimits
    (M : Cat.{1}) (UM : LeftUltracategory M) (F : Functor M setCat)
    (hUF : Nonempty (LeftUltrafunctor UM F)) :
    PreservesDirectedColimits F := by
  rcases hUF with ⟨UF⟩
  intro I D c hc
  rcases exists_cofinal_ultrafilter I with ⟨μ, hμ⟩
  let uCocone : DirectedCocone D := {
    pt := UM.uprod μ D.obj
    leg := UM.coconeMap μ hμ D
    comm := fun h => UM.coconeMap_comm μ hμ D h
  }
  rcases hc uCocone with ⟨m, hm_comm, _⟩
  have hUm : M.comp (UM.umap μ c.leg) m = UM.diag μ c.pt := by
    let diagCocone : DirectedCocone D := {
      pt := UM.uprod μ (fun _ => c.pt)
      leg := fun i => M.comp (UM.diag μ c.pt) (c.leg i)
      comm := fun h => by rw [M.assoc, c.comm h]
    }
    rcases hc diagCocone with ⟨_, _, huniq⟩
    have h1 : M.comp (UM.umap μ c.leg) m = _ := huniq (M.comp (UM.umap μ c.leg) m) fun i => by
      rw [M.assoc, hm_comm i, UM.umap_coconeMap μ hμ D c i]
    have h2 : UM.diag μ c.pt = _ := huniq (UM.diag μ c.pt) fun _ => rfl
    exact h1.trans h2.symm
  apply setCat_colimit_of_surj_inj
  · intro y
    rcases Quotient.exists_rep (UF.sigma μ D.obj (F.map m y)) with ⟨g, hg⟩
    have hEq : setUltraMap μ (fun j => F.map (c.leg j)) (Quotient.mk (ultraSetoid μ (fun j => F.obj (D.obj j))) g) =
               setUltraDiag μ y := by
      rw [hg, ← UF.sigma_nat μ c.leg (F.map m y)]
      change UF.sigma μ (fun _ => c.pt) (setCat.comp (F.map (UM.umap μ c.leg)) (F.map m) y) = setUltraDiag μ y
      rw [← F.map_comp, hUm]
      exact UF.sigma_diag μ c.pt y
    have hRel := Quotient.exact hEq
    rcases ultra_nonempty μ hRel with ⟨j, hjg, _, hval⟩
    exact ⟨j, g.val j hjg, hval⟩
  · intro i j a b hab
    have h1 : UF.sigma μ D.obj (F.map m (F.map (c.leg i) a)) =
              UF.sigma μ D.obj (F.map m (F.map (c.leg j) b)) :=
      congrArg (fun z => UF.sigma μ D.obj (F.map m z)) hab
    have hL : UF.sigma μ D.obj (F.map m (F.map (c.leg i) a)) =
              Quotient.mk (ultraSetoid μ (fun k => F.obj (D.obj k))) {
                dom := fun k => I.le i k
                dom_mem := hμ i
                val := fun _ h => F.map (D.map h) a
              } := by
      change UF.sigma μ D.obj (setCat.comp (F.map m) (F.map (c.leg i)) a) = _
      rw [← F.map_comp, hm_comm i]
      exact UF.sigma_coconeMap μ hμ D i a
    have hR : UF.sigma μ D.obj (F.map m (F.map (c.leg j) b)) =
              Quotient.mk (ultraSetoid μ (fun k => F.obj (D.obj k))) {
                dom := fun k => I.le j k
                dom_mem := hμ j
                val := fun _ h => F.map (D.map h) b
              } := by
      change UF.sigma μ D.obj (setCat.comp (F.map m) (F.map (c.leg j)) b) = _
      rw [← F.map_comp, hm_comm j]
      exact UF.sigma_coconeMap μ hμ D j b
    rw [hL, hR] at h1
    have hRel := Quotient.exact h1
    rcases ultra_nonempty μ hRel with ⟨k, hik, hjk, hEq⟩
    exact ⟨k, hik, hjk, hEq⟩

theorem part2 :
    (∀ I : DirectedPoset, ∃ μ : MyUltrafilter I.Carrier, CofinalUltrafilter I μ) ∧
    (∀ (M : Cat.{1}) (UM : LeftUltracategory M) (F : Functor M setCat),
      Nonempty (LeftUltrafunctor UM F) → PreservesDirectedColimits F) :=
  ⟨exists_cofinal_ultrafilter, leftUltrafunctor_preserves_colimits⟩

/-! ### Part 3: Combined Condensed-Ultracategory Preservation -/

theorem part3
    (M_S M_pt S_cat : Cat.{1}) (P : Type)
    (UM : LeftUltracategory M_pt)
    (stalk : P → Functor S_cat setCat) (pull : P → Functor M_S M_pt)
    (G_S : Functor M_S S_cat) (G_pt : Functor M_pt setCat)
    (hHasCol : HasDirectedColimits S_cat)
    (hCons : JointlyConservative stalk)
    (hStalk : ∀ x : P, PreservesDirectedColimits (stalk x))
    (hPull : ∀ x : P, PreservesDirectedColimits (pull x))
    (hNat : ∀ x : P, Nonempty (NatIso (Functor.comp (stalk x) G_S) (Functor.comp G_pt (pull x))))
    (hUF : Nonempty (LeftUltrafunctor UM G_pt)) :
    PreservesDirectedColimits G_S :=
  part1 M_S M_pt S_cat setCat P stalk pull G_S G_pt hHasCol hCons hStalk hPull hNat
    (leftUltrafunctor_preserves_colimits M_pt UM G_pt hUF)

/-! ### Part 4: Concrete Witness (`Id`) and Non-Degenerate Separation (`Nat → -`) -/

def idLeftUltrafunctor : LeftUltrafunctor setUltracategory (Functor.id setCat) where
  sigma _ _ := id
  sigma_nat := by intros; rfl
  sigma_diag := by intros; rfl
  sigma_coconeMap := by intros; rfl

def natPoset : DirectedPoset where
  Carrier := Nat
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  nonempty := ⟨0⟩
  directed := fun i j => ⟨max i j, Nat.le_max_left i j, Nat.le_max_right i j⟩

def finDiagram : DirectedDiagram setCat natPoset where
  obj k := { n : Nat // n < k }
  map h x := ⟨x.1, Nat.lt_of_lt_of_le x.2 h⟩
  map_refl _ := rfl
  map_trans _ _ := rfl

def finCocone : DirectedCocone finDiagram where
  pt := Nat
  leg _ x := x.1
  comm _ := rfl

theorem finCocone_isColimit : IsDirectedColimit finCocone :=
  setCat_colimit_of_surj_inj
    (fun (n : Nat) => ⟨(n + 1 : Nat), ⟨n, Nat.lt_succ_self n⟩, rfl⟩)
    (fun (i j : Nat) _ _ hab => ⟨(max i j : Nat), Nat.le_max_left i j, Nat.le_max_right i j, Subtype.ext hab⟩)

theorem natHomFunctor_not_preserves : ¬ PreservesDirectedColimits natHomFunctor := by
  intro hPres
  have hCol := hPres natPoset finDiagram finCocone finCocone_isColimit
  let boolCocone : DirectedCocone (mapDirectedDiagram natHomFunctor finDiagram) := {
    pt := Bool
    leg := fun _ _ => true
    comm := fun _ => rfl
  }
  rcases hCol boolCocone with ⟨_, _, huniq⟩
  let m₁ : (Nat → Nat) → Bool := fun _ => true
  let m₂ : (Nat → Nat) → Bool := fun f =>
    if ∃ k : Nat, ∀ n : Nat, f n < k then true else false
  have hm₁ : ∀ k : Nat, setCat.comp m₁ ((mapDirectedCocone natHomFunctor finCocone).leg k) = boolCocone.leg k :=
    fun _ => rfl
  have hm₂ : ∀ k : Nat, setCat.comp m₂ ((mapDirectedCocone natHomFunctor finCocone).leg k) = boolCocone.leg k := by
    intro k
    funext s
    change (if ∃ k' : Nat, ∀ n : Nat, (s n).1 < k' then true else false) = true
    have hbdd : ∃ k' : Nat, ∀ n : Nat, (s n).1 < k' := ⟨k, fun n => (s n).2⟩
    simp [hbdd]
  have hEq : m₁ = m₂ := (huniq m₁ hm₁).trans (huniq m₂ hm₂).symm
  have hid := congrFun hEq (fun n => n)
  change true = (if ∃ k : Nat, ∀ n : Nat, n < k then true else false) at hid
  have hnot : ¬ ∃ k : Nat, ∀ n : Nat, n < k := by
    rintro ⟨k, hk⟩
    exact Nat.lt_irrefl k (hk k)
  simp [hnot] at hid

theorem part4 :
    Nonempty (LeftUltrafunctor setUltracategory (Functor.id setCat)) ∧
    ¬ PreservesDirectedColimits natHomFunctor ∧
    ¬ Nonempty (LeftUltrafunctor setUltracategory natHomFunctor) :=
  ⟨⟨idLeftUltrafunctor⟩, natHomFunctor_not_preserves,
   fun hUF => natHomFunctor_not_preserves
     (leftUltrafunctor_preserves_colimits setCat setUltracategory natHomFunctor hUF)⟩

end OMA_mo_512862_Proof

theorem OMA.solution : type_of% @OMA.S_mo_512862.main :=
  ⟨OMA_mo_512862_Proof.part1,
   OMA_mo_512862_Proof.part2,
   OMA_mo_512862_Proof.part3,
   OMA_mo_512862_Proof.part4⟩
