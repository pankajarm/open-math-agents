import OMAStatements.S_mo_320529

namespace OMA.S_mo_320529_Proof

open OMA.S_mo_320529

/-! ### Pillar 1: Simplicial Čech Nerve & Extra Degeneracy -/

private lemma faceIdx_faceIdx {n : Nat} (i j : Fin (n + 2)) (hij : i.val ≤ j.val)
    (k : Fin (n + 1)) :
    faceIdx ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (faceIdx i k) =
      faceIdx ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ (faceIdx j k) := by
  apply Fin.ext
  unfold faceIdx
  dsimp only
  by_cases h1 : k.val < i.val
  · have h2 : k.val < j.val := by omega
    have h3 : k.val < j.val + 1 := by omega
    simp only [h1, h2, h3, ↓reduceIte]
  · by_cases h2 : k.val < j.val
    · have h3 : k.val + 1 < j.val + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
    · have h3 : ¬(k.val + 1 < j.val + 1) := by omega
      have h4 : ¬(k.val + 1 < i.val) := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte]

private def extraDegen {X F : Type} {p : X → F} (s : F → X) (hs : ∀ y : F, p (s y) = y)
    (n : Nat) (v : CechObj p n) : CechObj p (n + 1) :=
  ⟨fun k =>
      if hk : k.val = 0 then s (cechAug v)
      else v.val ⟨k.val - 1, by have := k.isLt; omega⟩,
   fun a b => by
      dsimp only
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;> simp only [ha, hb, ↓reduceDIte]
      · rw [hs, cechAug]
        exact v.property ⟨0, Nat.zero_lt_succ n⟩ ⟨b.val - 1, by have := b.isLt; omega⟩
      · rw [hs, cechAug]
        exact v.property ⟨a.val - 1, by have := a.isLt; omega⟩ ⟨0, Nat.zero_lt_succ n⟩
      · exact v.property _ _⟩

private lemma extraDegen_d0 {X F : Type} {p : X → F} (s : F → X) (hs : ∀ y : F, p (s y) = y)
    (n : Nat) (v : CechObj p n) :
    cechFace ⟨0, Nat.zero_lt_succ (n + 1)⟩ (extraDegen s hs n v) = v := by
  apply Subtype.ext
  funext k
  change (extraDegen s hs n v).val (faceIdx ⟨0, Nat.zero_lt_succ (n + 1)⟩ k) = v.val k
  unfold extraDegen faceIdx
  have hnotlt : ¬(k.val < 0) := Nat.not_lt_zero k.val
  simp only [hnotlt, ↓reduceIte]
  have hne : k.val + 1 ≠ 0 := Nat.succ_ne_zero k.val
  simp only [hne, ↓reduceDIte]
  exact congrArg v.val (Fin.ext (by simp))

private lemma extraDegen_dsucc {X F : Type} {p : X → F} (s : F → X) (hs : ∀ y : F, p (s y) = y)
    (n : Nat) (i : Fin (n + 2)) (v : CechObj p (n + 1)) :
    cechFace ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (extraDegen s hs (n + 1) v) =
      extraDegen s hs n (cechFace i v) := by
  apply Subtype.ext
  funext k
  unfold cechFace extraDegen faceIdx
  dsimp only
  by_cases hk : k.val = 0
  · have hlt : 0 < i.val + 1 := Nat.zero_lt_succ i.val
    simp only [hk, hlt, ↓reduceIte, ↓reduceDIte]
    exact congrArg s (v.property ⟨0, Nat.zero_lt_succ (n + 1)⟩ _)
  · simp only [hk, ↓reduceDIte]
    by_cases hlt : k.val < i.val + 1
    · have hlt' : k.val - 1 < i.val := by omega
      simp only [hlt, hlt', hk, ↓reduceIte, ↓reduceDIte]
    · have hlt' : ¬(k.val - 1 < i.val) := by omega
      have hne : k.val + 1 ≠ 0 := Nat.succ_ne_zero k.val
      simp only [hlt, hlt', hne, ↓reduceIte, ↓reduceDIte]
      exact congrArg v.val (Fin.ext (by dsimp only; omega))

private lemma extraDegen_ssucc {X F : Type} {p : X → F} (s : F → X) (hs : ∀ y : F, p (s y) = y)
    (n : Nat) (i : Fin (n + 1)) (v : CechObj p n) :
    cechDegen ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (extraDegen s hs n v) =
      extraDegen s hs (n + 1) (cechDegen i v) := by
  apply Subtype.ext
  funext k
  unfold cechDegen extraDegen degenIdx
  dsimp only
  by_cases hk : k.val = 0
  · have hle : 0 ≤ i.val + 1 := Nat.zero_le _
    simp only [hk, hle, ↓reduceDIte]
    exact congrArg s (v.property ⟨0, Nat.zero_lt_succ n⟩ _)
  · simp only [hk, ↓reduceDIte]
    by_cases hle : k.val ≤ i.val + 1
    · have hle' : k.val - 1 ≤ i.val := by omega
      simp only [hle, hle', hk, ↓reduceDIte]
    · have hle' : ¬(k.val - 1 ≤ i.val) := by omega
      have hne : k.val - 1 ≠ 0 := by omega
      simp only [hle, hle', hne, ↓reduceDIte]

private lemma extraDegen_d1_zero {X F : Type} {p : X → F} (s : F → X) (hs : ∀ y : F, p (s y) = y)
    (v : CechObj p 0) :
    (cechFace ⟨1, by decide⟩ (extraDegen s hs 0 v)).val ⟨0, by decide⟩ = s (cechAug v) := by
  rfl

/-! ### Pillar 2: Base-Change Reduction to Representables -/

private def toPB {X U F : Type} (p : X → F) (u : U → F) (n : Nat)
    (z : Pullback (cechAug (p := p) (n := n)) u) : CechObj (pullbackProj p u) n :=
  ⟨fun k => ⟨(z.val.1.val k, z.val.2), (z.val.1.property k ⟨0, Nat.zero_lt_succ n⟩).trans z.property⟩,
   fun _ _ => rfl⟩

private def fromPB {X U F : Type} (p : X → F) (u : U → F) (n : Nat)
    (w : CechObj (pullbackProj p u) n) : Pullback (cechAug (p := p) (n := n)) u :=
  ⟨(⟨fun k => (w.val k).val.1,
     fun a b => ((w.val a).property).trans
       ((congrArg u (w.property a b)).trans (w.val b).property.symm)⟩,
    (w.val ⟨0, Nat.zero_lt_succ n⟩).val.2),
   (w.val ⟨0, Nat.zero_lt_succ n⟩).property⟩

private lemma fromPB_toPB {X U F : Type} (p : X → F) (u : U → F) (n : Nat)
    (z : Pullback (cechAug (p := p) (n := n)) u) :
    fromPB p u n (toPB p u n z) = z := by
  cases z with
  | mk zu hzu =>
    cases zu with
    | mk v u0 =>
      cases v with
      | mk vf hvf =>
        rfl

private lemma toPB_fromPB {X U F : Type} (p : X → F) (u : U → F) (n : Nat)
    (w : CechObj (pullbackProj p u) n) :
    toPB p u n (fromPB p u n w) = w := by
  apply Subtype.ext
  funext k
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact w.property ⟨0, Nat.zero_lt_succ n⟩ k

/-! ### Pillar 3: Homotopy Colimit Universal Property in `Grpd` -/

private def reconstruct {X F G : Grpd} {p : GrpdFun X F} (es : EssSurj p)
    (D : DescentData p G) : GrpdFun F G where
  onObj := fun y => D.funX.onObj (es.liftObj y)
  onHom := fun {y1 y2} f =>
    D.glue (es.liftObj y1) (es.liftObj y2)
      (F.comp (F.inv (es.liftIso y2)) (F.comp f (es.liftIso y1)))
  map_id := fun y => by
    rw [F.id_comp, F.inv_comp, D.glue_id]
  map_comp := fun {y1 y2 y3} g f => by
    have hcomp :
        F.comp (F.inv (es.liftIso y3)) (F.comp (F.comp g f) (es.liftIso y1)) =
          F.comp
            (F.comp (F.inv (es.liftIso y3)) (F.comp g (es.liftIso y2)))
            (F.comp (F.inv (es.liftIso y2)) (F.comp f (es.liftIso y1))) := by
      rw [F.comp_assoc (F.inv (es.liftIso y3)) (F.comp g (es.liftIso y2))]
      rw [F.comp_assoc g (es.liftIso y2)]
      rw [← F.comp_assoc (es.liftIso y2) (F.inv (es.liftIso y2))]
      rw [F.comp_inv, F.id_comp, F.comp_assoc]
    rw [hcomp, D.glue_comp]

private def reconstruct_restrict_iso {X F G : Grpd} {p : GrpdFun X F} (es : EssSurj p)
    (Φ : GrpdFun F G) :
    GrpdNatIso (reconstruct es (restrictToDescent p Φ)) Φ where
  app := fun y => Φ.onHom (es.liftIso y)
  nat := fun {y1 y2} f => by
    change G.comp (Φ.onHom f) (Φ.onHom (es.liftIso y1)) =
      G.comp (Φ.onHom (es.liftIso y2))
        (Φ.onHom (F.comp (F.inv (es.liftIso y2)) (F.comp f (es.liftIso y1))))
    rw [← Φ.map_comp, ← Φ.map_comp, ← F.comp_assoc, F.comp_inv, F.id_comp]

private def restrict_reconstruct_iso {X F G : Grpd} {p : GrpdFun X F} (es : EssSurj p)
    (D : DescentData p G) :
    DescentIso (restrictToDescent p (reconstruct es D)) D where
  app := fun x => D.glue (es.liftObj (p.onObj x)) x (es.liftIso (p.onObj x))
  natX := fun {x x'} f => by
    change G.comp (D.funX.onHom f) (D.glue (es.liftObj (p.onObj x)) x (es.liftIso (p.onObj x))) =
      G.comp (D.glue (es.liftObj (p.onObj x')) x' (es.liftIso (p.onObj x')))
        (D.glue (es.liftObj (p.onObj x)) (es.liftObj (p.onObj x'))
          (F.comp (F.inv (es.liftIso (p.onObj x'))) (F.comp (p.onHom f) (es.liftIso (p.onObj x)))))
    rw [← D.glue_comp, ← F.comp_assoc, F.comp_inv, F.id_comp]
    have hnat := D.glue_nat (X.id (es.liftObj (p.onObj x))) f
      (es.liftIso (p.onObj x)) (F.comp (p.onHom f) (es.liftIso (p.onObj x)))
      (by rw [p.map_id, F.comp_id])
    rw [D.funX.map_id, G.comp_id] at hnat
    exact hnat.symm
  compat_glue := fun x0 x1 γ => by
    change G.comp (D.glue x0 x1 γ) (D.glue (es.liftObj (p.onObj x0)) x0 (es.liftIso (p.onObj x0))) =
      G.comp (D.glue (es.liftObj (p.onObj x1)) x1 (es.liftIso (p.onObj x1)))
        (D.glue (es.liftObj (p.onObj x0)) (es.liftObj (p.onObj x1))
          (F.comp (F.inv (es.liftIso (p.onObj x1))) (F.comp γ (es.liftIso (p.onObj x0)))))
    rw [← D.glue_comp, ← D.glue_comp, ← F.comp_assoc, F.comp_inv, F.id_comp]

/-! ### Pillar 4: Concrete Classifying Stack `BG = [pt / G]` -/

private def ptAtlas_essSurj (G : GroupData) : EssSurj (ptAtlas G) where
  liftObj := fun _ => ()
  liftIso := fun _ => G.one

private def bgFun {G : GroupData} {H : Grpd} (D : DescentData (ptAtlas G) H) :
    GrpdFun (deloopGrpd G) H where
  onObj := fun _ => D.funX.onObj ()
  onHom := fun g => D.glue () () g
  map_id := fun _ => D.glue_id ()
  map_comp := fun g f => D.glue_comp () () () f g

private def bgDescentIso {G : GroupData} {H : Grpd} (D : DescentData (ptAtlas G) H) :
    DescentIso (restrictToDescent (ptAtlas G) (bgFun D)) D where
  app := fun _ => H.id (D.funX.onObj ())
  natX := fun {x x'} f => by
    cases x; cases x'; cases f
    change H.comp (D.funX.onHom ()) (H.id (D.funX.onObj ())) =
      H.comp (H.id (D.funX.onObj ())) (D.glue () () G.one)
    rw [H.comp_id, H.id_comp]
    exact (D.funX.map_id ()).trans (D.glue_id ()).symm
  compat_glue := fun x0 x1 γ => by
    cases x0; cases x1
    change H.comp (D.glue () () γ) (H.id (D.funX.onObj ())) =
      H.comp (H.id (D.funX.onObj ())) (D.glue () () γ)
    rw [H.comp_id, H.id_comp]

end OMA.S_mo_320529_Proof

theorem OMA.solution : type_of% @OMA.S_mo_320529.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X F p
    refine ⟨?_, ?_⟩
    · intro n i j hij v
      apply Subtype.ext
      funext k
      exact congrArg v.val (OMA.S_mo_320529_Proof.faceIdx_faceIdx i j hij k)
    · intro s hs
      exact ⟨OMA.S_mo_320529_Proof.extraDegen s hs,
        OMA.S_mo_320529_Proof.extraDegen_d0 s hs,
        OMA.S_mo_320529_Proof.extraDegen_dsucc s hs,
        OMA.S_mo_320529_Proof.extraDegen_ssucc s hs,
        OMA.S_mo_320529_Proof.extraDegen_d1_zero s hs⟩
  · intro X U F p u
    exact ⟨OMA.S_mo_320529_Proof.toPB p u,
      OMA.S_mo_320529_Proof.fromPB p u,
      OMA.S_mo_320529_Proof.fromPB_toPB p u,
      OMA.S_mo_320529_Proof.toPB_fromPB p u,
      fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩
  · intro X F G p es
    exact ⟨OMA.S_mo_320529_Proof.reconstruct es,
      fun Φ => ⟨OMA.S_mo_320529_Proof.reconstruct_restrict_iso es Φ⟩,
      fun D => ⟨OMA.S_mo_320529_Proof.restrict_reconstruct_iso es D⟩⟩
  · intro G H
    refine ⟨⟨OMA.S_mo_320529_Proof.ptAtlas_essSurj G⟩, ?_⟩
    intro D
    refine ⟨D.glue_id (), fun g1 g2 => D.glue_comp () () () g1 g2,
      OMA.S_mo_320529_Proof.bgFun D, rfl, fun _ => rfl,
      ⟨OMA.S_mo_320529_Proof.bgDescentIso D⟩⟩
