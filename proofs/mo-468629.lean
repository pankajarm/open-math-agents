import OMAStatements.S_mo_468629

namespace OMA.S_mo_468629.Proof

open OMA.S_mo_468629

/-! ### Part 1: Left Adjoints Preserve Compactness -/

lemma part1_left_adjoint_compact (C D : SmallCat) (adj : Adjunction C D)
    (hR : PreservesFilteredColimits adj.R) (X : C.Obj) (hX : IsCompact C X) :
    IsCompact D (adj.L.obj X) := by
  intro F c hc
  have hRc := hR F c hc
  rcases hX (mapDirDiag adj.R F) (mapCocone adj.R F c) hRc with ⟨hfac, heq⟩
  refine ⟨?_, ?_⟩
  · intro f
    rcases hfac (adj.toRight f) with ⟨i, g, hg⟩
    refine ⟨i, adj.toLeft g, ?_⟩
    exact (adj.left_inv _).symm.trans
      ((congrArg adj.toLeft
        ((adj.nat_right _ _).trans
          ((congrArg (C.comp (adj.R.map (c.ι i))) (adj.right_inv g)).trans hg))).trans
        (adj.left_inv f))
  · intro i j g1 g2 h12
    have hr : C.comp (adj.R.map (c.ι i)) (adj.toRight g1) =
        C.comp (adj.R.map (c.ι j)) (adj.toRight g2) := by
      rw [← adj.nat_right, ← adj.nat_right, h12]
    rcases heq i j (adj.toRight g1) (adj.toRight g2) hr with ⟨k, hi, hj, hk⟩
    refine ⟨k, hi, hj, ?_⟩
    rw [← adj.left_inv (D.comp (F.map hi) g1), ← adj.left_inv (D.comp (F.map hj) g2),
      adj.nat_right, adj.nat_right]
    exact congrArg adj.toLeft hk

/-! ### Part 2: Closure of Compact Objects Under Finite Colimits and Retracts -/

lemma compact_initial (C : SmallCat) (I : C.Obj) (hI : IsInitial C I) :
    IsCompact C I := by
  intro F c _
  refine ⟨?_, ?_⟩
  · intro f
    rcases hI (F.obj F.I.base) with ⟨g, _⟩
    rcases hI c.apex with ⟨u, hu⟩
    exact ⟨F.I.base, g, (hu _).trans (hu f).symm⟩
  · intro i j g1 g2 _
    rcases F.I.directed i j with ⟨k, hi, hj⟩
    rcases hI (F.obj k) with ⟨u, hu⟩
    exact ⟨k, hi, hj, (hu _).trans (hu _).symm⟩

lemma compact_coprod (C : SmallCat) (A B S : C.Obj)
    (hA : IsCompact C A) (hB : IsCompact C B) (hS : IsBinaryCoproduct C A B S) :
    IsCompact C S := by
  rcases hS with ⟨inl, inr, hup⟩
  intro F c hc
  rcases hA F c hc with ⟨hAfac, hAeq⟩
  rcases hB F c hc with ⟨hBfac, hBeq⟩
  refine ⟨?_, ?_⟩
  · intro f
    rcases hAfac (C.comp f inl) with ⟨i1, g1, hg1⟩
    rcases hBfac (C.comp f inr) with ⟨i2, g2, hg2⟩
    rcases F.I.directed i1 i2 with ⟨k, h1k, h2k⟩
    rcases hup (F.obj k) (C.comp (F.map h1k) g1) (C.comp (F.map h2k) g2) with ⟨h, ⟨hL, hR⟩, _⟩
    refine ⟨k, h, ?_⟩
    rcases hup c.apex (C.comp f inl) (C.comp f inr) with ⟨u, _, hu⟩
    have h1 : C.comp (C.comp (c.ι k) h) inl = C.comp f inl := by
      rw [← C.comp_assoc, hL, C.comp_assoc, c.comm h1k, hg1]
    have h2 : C.comp (C.comp (c.ι k) h) inr = C.comp f inr := by
      rw [← C.comp_assoc, hR, C.comp_assoc, c.comm h2k, hg2]
    exact (hu _ h1 h2).trans (hu f rfl rfl).symm
  · intro i j g1 g2 h12
    have hL : C.comp (c.ι i) (C.comp g1 inl) = C.comp (c.ι j) (C.comp g2 inl) := by
      rw [C.comp_assoc, C.comp_assoc, h12]
    have hR : C.comp (c.ι i) (C.comp g1 inr) = C.comp (c.ι j) (C.comp g2 inr) := by
      rw [C.comp_assoc, C.comp_assoc, h12]
    rcases hAeq i j (C.comp g1 inl) (C.comp g2 inl) hL with ⟨k1, hi1, hj1, hk1⟩
    rcases hBeq i j (C.comp g1 inr) (C.comp g2 inr) hR with ⟨k2, hi2, hj2, hk2⟩
    rcases F.I.directed k1 k2 with ⟨k, h1k, h2k⟩
    have hik : F.I.le i k := F.I.le_trans hi1 h1k
    have hjk : F.I.le j k := F.I.le_trans hj1 h1k
    have hik2 : F.I.le i k := F.I.le_trans hi2 h2k
    have hjk2 : F.I.le j k := F.I.le_trans hj2 h2k
    have hA_k : C.comp (C.comp (F.map hik) g1) inl = C.comp (C.comp (F.map hjk) g2) inl := by
      rw [← C.comp_assoc, ← C.comp_assoc, F.map_comp hi1 h1k, F.map_comp hj1 h1k,
        ← C.comp_assoc, ← C.comp_assoc, hk1]
    have hB_k : C.comp (C.comp (F.map hik) g1) inr = C.comp (C.comp (F.map hjk) g2) inr := by
      have heq_i : F.map hik = F.map hik2 := rfl
      have heq_j : F.map hjk = F.map hjk2 := rfl
      rw [heq_i, heq_j, ← C.comp_assoc, ← C.comp_assoc, F.map_comp hi2 h2k, F.map_comp hj2 h2k,
        ← C.comp_assoc, ← C.comp_assoc, hk2]
    rcases hup (F.obj k) (C.comp (C.comp (F.map hik) g1) inl)
        (C.comp (C.comp (F.map hik) g1) inr) with ⟨u, _, hu⟩
    exact ⟨k, hik, hjk, (hu _ rfl rfl).trans (hu _ hA_k.symm hB_k.symm).symm⟩

lemma compact_coeq (C : SmallCat) (A B Q : C.Obj) (u v : C.Hom A B)
    (hA : IsCompact C A) (hB : IsCompact C B) (hQ : IsCoequalizer C A B Q u v) :
    IsCompact C Q := by
  rcases hQ with ⟨π, hπ, hup⟩
  intro F c hc
  rcases hA F c hc with ⟨_, hAeq⟩
  rcases hB F c hc with ⟨hBfac, hBeq⟩
  refine ⟨?_, ?_⟩
  · intro f
    rcases hBfac (C.comp f π) with ⟨i, h, hh⟩
    have huv : C.comp (c.ι i) (C.comp h u) = C.comp (c.ι i) (C.comp h v) := by
      rw [C.comp_assoc, C.comp_assoc, hh, ← C.comp_assoc, ← C.comp_assoc, hπ]
    rcases hAeq i i (C.comp h u) (C.comp h v) huv with ⟨k, hi1, hi2, hk⟩
    have hk' : C.comp (C.comp (F.map hi1) h) u = C.comp (C.comp (F.map hi1) h) v := by
      rw [← C.comp_assoc, ← C.comp_assoc]
      exact hk
    rcases hup (F.obj k) (C.comp (F.map hi1) h) hk' with ⟨g, hg, _⟩
    refine ⟨k, g, ?_⟩
    have hcomp : C.comp (C.comp (c.ι k) g) π = C.comp f π := by
      rw [← C.comp_assoc, hg, C.comp_assoc, c.comm hi1, hh]
    have hfuv : C.comp (C.comp f π) u = C.comp (C.comp f π) v := by
      rw [← C.comp_assoc, ← C.comp_assoc, hπ]
    rcases hup c.apex (C.comp f π) hfuv with ⟨w, _, hw⟩
    exact (hw _ hcomp).trans (hw f rfl).symm
  · intro i j g1 g2 h12
    have hB12 : C.comp (c.ι i) (C.comp g1 π) = C.comp (c.ι j) (C.comp g2 π) := by
      rw [C.comp_assoc, C.comp_assoc, h12]
    rcases hBeq i j (C.comp g1 π) (C.comp g2 π) hB12 with ⟨k, hi, hj, hk⟩
    have h1 : C.comp (C.comp (F.map hi) g1) π = C.comp (C.comp (F.map hj) g2) π := by
      rw [← C.comp_assoc, ← C.comp_assoc, hk]
    have huv : C.comp (C.comp (C.comp (F.map hi) g1) π) u =
        C.comp (C.comp (C.comp (F.map hi) g1) π) v := by
      rw [← C.comp_assoc, ← C.comp_assoc, hπ, C.comp_assoc, C.comp_assoc]
    rcases hup (F.obj k) (C.comp (C.comp (F.map hi) g1) π) huv with ⟨w, _, hw⟩
    exact ⟨k, hi, hj, (hw _ rfl).trans (hw _ h1.symm).symm⟩

lemma compact_pushout (C : SmallCat) (A B K P : C.Obj) (f : C.Hom K A) (g : C.Hom K B)
    (hA : IsCompact C A) (hB : IsCompact C B) (hK : IsCompact C K)
    (hP : IsPushout C A B K P f g) :
    IsCompact C P := by
  rcases hP with ⟨iA, iB, hsq, hup⟩
  intro F c hc
  rcases hA F c hc with ⟨hAfac, hAeq⟩
  rcases hB F c hc with ⟨hBfac, hBeq⟩
  rcases hK F c hc with ⟨_, hKeq⟩
  refine ⟨?_, ?_⟩
  · intro m
    rcases hAfac (C.comp m iA) with ⟨i1, g1, hg1⟩
    rcases hBfac (C.comp m iB) with ⟨i2, g2, hg2⟩
    rcases F.I.directed i1 i2 with ⟨j, h1j, h2j⟩
    have hK12 : C.comp (c.ι j) (C.comp (C.comp (F.map h1j) g1) f) =
        C.comp (c.ι j) (C.comp (C.comp (F.map h2j) g2) g) := by
      rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc,
        c.comm h1j, c.comm h2j, hg1, hg2, ← C.comp_assoc, ← C.comp_assoc, hsq]
    rcases hKeq j j (C.comp (C.comp (F.map h1j) g1) f)
        (C.comp (C.comp (F.map h2j) g2) g) hK12 with ⟨k, hj1, hj2, hk⟩
    have h1k : F.I.le i1 k := F.I.le_trans h1j hj1
    have h2k : F.I.le i2 k := F.I.le_trans h2j hj1
    have hfg_k : C.comp (C.comp (F.map h1k) g1) f = C.comp (C.comp (F.map h2k) g2) g :=
      calc C.comp (C.comp (F.map h1k) g1) f
          = C.comp (F.map hj1) (C.comp (C.comp (F.map h1j) g1) f) := by
            rw [F.map_comp h1j hj1, ← C.comp_assoc, ← C.comp_assoc, C.comp_assoc (F.map h1j)]
        _ = C.comp (F.map hj2) (C.comp (C.comp (F.map h2j) g2) g) := hk
        _ = C.comp (C.comp (F.map h2k) g2) g := by
            rw [F.map_comp h2j hj1, C.comp_assoc (F.map hj2), C.comp_assoc (F.map hj2)]
    rcases hup (F.obj k) (C.comp (F.map h1k) g1) (C.comp (F.map h2k) g2) hfg_k with
      ⟨h, ⟨hLA, hLB⟩, _⟩
    refine ⟨k, h, ?_⟩
    have hm1 : C.comp (C.comp (c.ι k) h) iA = C.comp m iA := by
      rw [← C.comp_assoc, hLA, C.comp_assoc, c.comm h1k, hg1]
    have hm2 : C.comp (C.comp (c.ι k) h) iB = C.comp m iB := by
      rw [← C.comp_assoc, hLB, C.comp_assoc, c.comm h2k, hg2]
    have hmsq : C.comp (C.comp m iA) f = C.comp (C.comp m iB) g := by
      rw [← C.comp_assoc, ← C.comp_assoc, hsq]
    rcases hup c.apex (C.comp m iA) (C.comp m iB) hmsq with ⟨w, _, hw⟩
    exact (hw _ hm1 hm2).trans (hw m rfl rfl).symm
  · intro i j g1 g2 h12
    have hA12 : C.comp (c.ι i) (C.comp g1 iA) = C.comp (c.ι j) (C.comp g2 iA) := by
      rw [C.comp_assoc, C.comp_assoc, h12]
    have hB12 : C.comp (c.ι i) (C.comp g1 iB) = C.comp (c.ι j) (C.comp g2 iB) := by
      rw [C.comp_assoc, C.comp_assoc, h12]
    rcases hAeq i j (C.comp g1 iA) (C.comp g2 iA) hA12 with ⟨k1, hi1, hj1, hk1⟩
    rcases hBeq i j (C.comp g1 iB) (C.comp g2 iB) hB12 with ⟨k2, hi2, hj2, hk2⟩
    rcases F.I.directed k1 k2 with ⟨k, h1k, h2k⟩
    have hik : F.I.le i k := F.I.le_trans hi1 h1k
    have hjk : F.I.le j k := F.I.le_trans hj1 h1k
    have hA_k : C.comp (C.comp (F.map hik) g1) iA = C.comp (C.comp (F.map hjk) g2) iA := by
      rw [← C.comp_assoc, ← C.comp_assoc, F.map_comp hi1 h1k, F.map_comp hj1 h1k,
        ← C.comp_assoc, ← C.comp_assoc, hk1]
    have hB_k : C.comp (C.comp (F.map hik) g1) iB = C.comp (C.comp (F.map hjk) g2) iB := by
      have heq_i : F.map hik = F.map (F.I.le_trans hi2 h2k) := rfl
      have heq_j : F.map hjk = F.map (F.I.le_trans hj2 h2k) := rfl
      rw [heq_i, heq_j, ← C.comp_assoc, ← C.comp_assoc, F.map_comp hi2 h2k, F.map_comp hj2 h2k,
        ← C.comp_assoc, ← C.comp_assoc, hk2]
    have hsq_k : C.comp (C.comp (C.comp (F.map hik) g1) iA) f =
        C.comp (C.comp (C.comp (F.map hik) g1) iB) g := by
      rw [← C.comp_assoc, ← C.comp_assoc, hsq, C.comp_assoc, C.comp_assoc]
    rcases hup (F.obj k) (C.comp (C.comp (F.map hik) g1) iA)
        (C.comp (C.comp (F.map hik) g1) iB) hsq_k with ⟨w, _, hw⟩
    exact ⟨k, hik, hjk, (hw _ rfl rfl).trans (hw _ hA_k.symm hB_k.symm).symm⟩

lemma compact_retract (C : SmallCat) (X Y : C.Obj)
    (hY : IsCompact C Y) (hret : IsRetract C X Y) :
    IsCompact C X := by
  rcases hret with ⟨s, r, hrs⟩
  intro F c hc
  rcases hY F c hc with ⟨hYfac, hYeq⟩
  refine ⟨?_, ?_⟩
  · intro f
    rcases hYfac (C.comp f r) with ⟨i, g, hg⟩
    refine ⟨i, C.comp g s, ?_⟩
    rw [C.comp_assoc, hg, ← C.comp_assoc, hrs, C.comp_id]
  · intro i j g1 g2 h12
    have h12' : C.comp (c.ι i) (C.comp g1 r) = C.comp (c.ι j) (C.comp g2 r) := by
      rw [C.comp_assoc, C.comp_assoc, h12]
    rcases hYeq i j (C.comp g1 r) (C.comp g2 r) h12' with ⟨k, hi, hj, hk⟩
    refine ⟨k, hi, hj, ?_⟩
    have h := congrArg (fun m => C.comp m s) hk
    rw [← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc, ← C.comp_assoc, hrs, C.comp_id, C.comp_id] at h
    exact h

/-! ### Part 3: Exact Characterization of Compact Objects -/

lemma compact_finColimClosure (D : SmallCat) (P : D.Obj → Prop)
    (hP : ∀ Y, P Y → IsCompact D Y) :
    ∀ Y, FinColimClosure D P Y → IsCompact D Y := by
  intro Y hY
  induction hY with
  | of_gen h => exact hP _ h
  | initial hI => exact compact_initial D _ hI
  | coprod _ _ hS ihA ihB => exact compact_coprod D _ _ _ ihA ihB hS
  | coeq _ _ hQ ihA ihB => exact compact_coeq D _ _ _ _ _ ihA ihB hQ
  | pushout _ _ _ hPo ihA ihB ihK => exact compact_pushout D _ _ _ _ _ _ ihA ihB ihK hPo

lemma part3_characterization (C D : SmallCat) (adj : Adjunction C D) (S : C.Obj → Prop)
    (hR : PreservesFilteredColimits adj.R)
    (hS : ∀ G : C.Obj, S G → IsCompact C G)
    (hgen : GeneratedByFilteredColimits D (FinColimClosure D (ImagePred adj.L S)))
    (X : D.Obj) :
    IsCompact D X ↔ IsRetractOfClass D (FinColimClosure D (ImagePred adj.L S)) X := by
  constructor
  · intro hX
    rcases hgen X with ⟨F, c, hF, hapex, hc⟩
    subst hapex
    rcases (hX F c hc).1 (D.id c.apex) with ⟨i, s, hs⟩
    exact ⟨F.obj i, hF i, s, c.ι i, hs⟩
  · rintro ⟨Y, hY, hret⟩
    have hImg : ∀ Z, ImagePred adj.L S Z → IsCompact D Z := by
      rintro Z ⟨G, hG, rfl⟩
      exact part1_left_adjoint_compact C D adj hR G (hS G hG)
    exact compact_retract D X Y (compact_finColimClosure D _ hImg Y hY) hret

/-! ### Part 4: Concrete Non-Vacuous Realization (`setCat` ⇄ `monCat`) -/

/-- Equivalence relation on `(i : F.I.Idx) × F.obj i` for directed colimits in `setCat`. -/
def SetColimRel (F : DirDiag setCat) (p q : Σ i : F.I.Idx, F.obj i) : Prop :=
  ∃ (k : F.I.Idx) (hi : F.I.le p.1 k) (hj : F.I.le q.1 k),
    F.map hi p.2 = F.map hj q.2

lemma setColimRel_refl (F : DirDiag setCat) (p : Σ i : F.I.Idx, F.obj i) :
    SetColimRel F p p :=
  ⟨p.1, F.I.le_refl p.1, F.I.le_refl p.1, rfl⟩

lemma setColimRel_symm (F : DirDiag setCat) {p q : Σ i : F.I.Idx, F.obj i}
    (h : SetColimRel F p q) : SetColimRel F q p := by
  rcases h with ⟨k, hi, hj, hk⟩
  exact ⟨k, hj, hi, hk.symm⟩

lemma setColimRel_trans (F : DirDiag setCat) {p q r : Σ i : F.I.Idx, F.obj i}
    (h1 : SetColimRel F p q) (h2 : SetColimRel F q r) : SetColimRel F p r := by
  rcases h1 with ⟨k1, hp1, hq1, hk1⟩
  rcases h2 with ⟨k2, hq2, hr2, hk2⟩
  rcases F.I.directed k1 k2 with ⟨k, h1k, h2k⟩
  refine ⟨k, F.I.le_trans hp1 h1k, F.I.le_trans hr2 h2k, ?_⟩
  have hL : F.map (F.I.le_trans hp1 h1k) p.2 = F.map h1k (F.map hp1 p.2) := by
    rw [F.map_comp hp1 h1k]; rfl
  have hM1 : F.map (F.I.le_trans hq1 h1k) q.2 = F.map h1k (F.map hq1 q.2) := by
    rw [F.map_comp hq1 h1k]; rfl
  have hM2 : F.map (F.I.le_trans hq2 h2k) q.2 = F.map h2k (F.map hq2 q.2) := by
    rw [F.map_comp hq2 h2k]; rfl
  have hR : F.map (F.I.le_trans hr2 h2k) r.2 = F.map h2k (F.map hr2 r.2) := by
    rw [F.map_comp hr2 h2k]; rfl
  have hM : F.map (F.I.le_trans hq1 h1k) q.2 = F.map (F.I.le_trans hq2 h2k) q.2 := rfl
  rw [hL, hk1, ← hM1, hM, hM2, hk2, ← hR]

def setColimSetoid (F : DirDiag setCat) : Setoid (Σ i : F.I.Idx, F.obj i) where
  r := SetColimRel F
  iseqv := ⟨setColimRel_refl F, setColimRel_symm F, setColimRel_trans F⟩

def setColimCocone (F : DirDiag setCat) : Cocone setCat F where
  apex := Quotient (setColimSetoid F)
  ι := fun i x => Quotient.mk (setColimSetoid F) ⟨i, x⟩
  comm := fun {i j} h => by
    funext x
    apply Quotient.sound
    refine ⟨j, F.I.le_refl j, h, ?_⟩
    rw [F.map_id j]; rfl

lemma setColimCocone_isColimit (F : DirDiag setCat) :
    IsColimit setCat F (setColimCocone F) := by
  intro d
  let m : Quotient (setColimSetoid F) → d.apex :=
    Quotient.lift (fun p => d.ι p.1 p.2) (fun p q hpq => by
      rcases hpq with ⟨k, hi, hj, hk⟩
      have h1 : d.ι p.1 p.2 = d.ι k (F.map hi p.2) := by
        have := congrFun (d.comm hi) p.2; exact this.symm
      have h2 : d.ι q.1 q.2 = d.ι k (F.map hj q.2) := by
        have := congrFun (d.comm hj) q.2; exact this.symm
      rw [h1, h2]
      exact congrArg (d.ι k) hk)
  refine ⟨m, fun _ => rfl, fun m' hm' => ?_⟩
  funext q
  induction q using Quotient.ind with | _ p =>
  exact congrFun (hm' p.1) p.2

/-- Any two colimits of `F` in `C` are isomorphic. -/
lemma colimit_iso {C : SmallCat} {F : DirDiag C} {c1 c2 : Cocone C F}
    (h1 : IsColimit C F c1) (h2 : IsColimit C F c2) :
    ∃ (f : C.Hom c1.apex c2.apex) (g : C.Hom c2.apex c1.apex),
      C.comp g f = C.id c1.apex ∧ C.comp f g = C.id c2.apex ∧
      (∀ i, C.comp f (c1.ι i) = c2.ι i) ∧
      (∀ i, C.comp g (c2.ι i) = c1.ι i) := by
  rcases h1 c2 with ⟨f, hf, _⟩
  rcases h2 c1 with ⟨g, hg, _⟩
  rcases h1 c1 with ⟨id1, _, hid1⟩
  rcases h2 c2 with ⟨id2, _, hid2⟩
  have hgf : C.comp g f = C.id c1.apex := by
    have h1' : ∀ i, C.comp (C.comp g f) (c1.ι i) = c1.ι i := fun i => by
      rw [← C.comp_assoc, hf i, hg i]
    have h2' : ∀ i, C.comp (C.id c1.apex) (c1.ι i) = c1.ι i := fun i => C.id_comp _
    exact (hid1 _ h1').trans (hid1 _ h2').symm
  have hfg : C.comp f g = C.id c2.apex := by
    have h1' : ∀ i, C.comp (C.comp f g) (c2.ι i) = c2.ι i := fun i => by
      rw [← C.comp_assoc, hg i, hf i]
    have h2' : ∀ i, C.comp (C.id c2.apex) (c2.ι i) = c2.ι i := fun i => C.id_comp _
    exact (hid2 _ h1').trans (hid2 _ h2').symm
  exact ⟨f, g, hgf, hfg, hf, hg⟩

lemma punit_compact_setCat : IsCompact setCat PUnit := by
  intro F c hc
  rcases colimit_iso hc (setColimCocone_isColimit F) with ⟨φ, ψ, hψφ, hφψ, hφι, hψι⟩
  refine ⟨?_, ?_⟩
  · intro f
    let q := φ (f PUnit.unit)
    induction hq : q using Quotient.ind with | _ p =>
    refine ⟨p.1, fun _ => p.2, ?_⟩
    funext u
    cases u
    have h1 : c.ι p.1 p.2 = ψ (Quotient.mk (setColimSetoid F) p) := (congrFun (hψι p.1) p.2).symm
    change c.ι p.1 p.2 = f PUnit.unit
    rw [h1, ← hq]
    exact congrFun hψφ (f PUnit.unit)
  · intro i j g1 g2 h12
    have hq : Quotient.mk (setColimSetoid F) ⟨i, g1 PUnit.unit⟩ =
        Quotient.mk (setColimSetoid F) ⟨j, g2 PUnit.unit⟩ := by
      have hL : Quotient.mk (setColimSetoid F) ⟨i, g1 PUnit.unit⟩ = φ (c.ι i (g1 PUnit.unit)) :=
        (congrFun (hφι i) (g1 PUnit.unit)).symm
      have hR : Quotient.mk (setColimSetoid F) ⟨j, g2 PUnit.unit⟩ = φ (c.ι j (g2 PUnit.unit)) :=
        (congrFun (hφι j) (g2 PUnit.unit)).symm
      exact hL.trans ((congrArg φ (congrFun h12 PUnit.unit)).trans hR.symm)
    rcases Quotient.exact hq with ⟨k, hi, hj, hk⟩
    refine ⟨k, hi, hj, ?_⟩
    funext u; cases u; exact hk

/-- Explicit directed colimit in `monCat` whose underlying set is `setColimCocone`. -/
noncomputable def monColimObj (F : DirDiag monCat) : MonoidData :=
  let RF := mapDirDiag freeMonAdj.R F
  let s := setColimSetoid RF
  { Carrier := Quotient s
    one := Quotient.mk s ⟨F.I.base, (F.obj F.I.base).one⟩
    mul := Quotient.lift₂
      (fun p q =>
        let k := Classical.choose (F.I.directed p.1 q.1)
        let hk := Classical.choose_spec (F.I.directed p.1 q.1)
        Quotient.mk s ⟨k, (F.obj k).mul ((F.map hk.1).toFun p.2) ((F.map hk.2).toFun q.2)⟩)
      (fun p1 q1 p2 q2 hp hq => by
        apply Quotient.sound
        let k1 := Classical.choose (F.I.directed p1.1 q1.1)
        let hk1 := Classical.choose_spec (F.I.directed p1.1 q1.1)
        let k2 := Classical.choose (F.I.directed p2.1 q2.1)
        let hk2 := Classical.choose_spec (F.I.directed p2.1 q2.1)
        rcases hp with ⟨kp, hp1, hp2, hpeq⟩
        rcases hq with ⟨kq, hq1, hq2, hqeq⟩
        rcases F.I.directed k1 k2 with ⟨k12, h1_12, h2_12⟩
        rcases F.I.directed kp kq with ⟨kpq, hp_pq, hq_pq⟩
        rcases F.I.directed k12 kpq with ⟨k, h12_k, hpq_k⟩
        have h1k : F.I.le k1 k := F.I.le_trans h1_12 h12_k
        have h2k : F.I.le k2 k := F.I.le_trans h2_12 h12_k
        have hpk : F.I.le kp k := F.I.le_trans hp_pq hpq_k
        have hqk : F.I.le kq k := F.I.le_trans hq_pq hpq_k
        refine ⟨k, h1k, h2k, ?_⟩
        change (F.map h1k).toFun ((F.obj k1).mul ((F.map hk1.1).toFun p1.2) ((F.map hk1.2).toFun q1.2)) =
          (F.map h2k).toFun ((F.obj k2).mul ((F.map hk2.1).toFun p2.2) ((F.map hk2.2).toFun q2.2))
        rw [(F.map h1k).map_mul, (F.map h2k).map_mul]
        have hcomp : ∀ {a b c : F.I.Idx} (hab : F.I.le a b) (hbc : F.I.le b c) (x : (F.obj a).Carrier),
            (F.map hbc).toFun ((F.map hab).toFun x) = (F.map (F.I.le_trans hab hbc)).toFun x := by
          intro a b c hab hbc x
          exact congrArg (fun f : MonHom _ _ => f.toFun x) (F.map_comp hab hbc).symm
        have hp_eq' : (F.map h1k).toFun ((F.map hk1.1).toFun p1.2) =
            (F.map h2k).toFun ((F.map hk2.1).toFun p2.2) :=
          (hcomp hk1.1 h1k p1.2).trans
            ((hcomp hp1 hpk p1.2).symm.trans
              ((congrArg (F.map hpk).toFun hpeq).trans
                ((hcomp hp2 hpk p2.2).trans (hcomp hk2.1 h2k p2.2).symm)))
        have hq_eq' : (F.map h1k).toFun ((F.map hk1.2).toFun q1.2) =
            (F.map h2k).toFun ((F.map hk2.2).toFun q2.2) :=
          (hcomp hk1.2 h1k q1.2).trans
            ((hcomp hq1 hqk q1.2).symm.trans
              ((congrArg (F.map hqk).toFun hqeq).trans
                ((hcomp hq2 hqk q2.2).trans (hcomp hk2.2 h2k q2.2).symm)))
        exact (congrArg (fun a => (F.obj k).mul a _) hp_eq').trans
          (congrArg (fun b => (F.obj k).mul _ b) hq_eq'))
    one_mul := fun a => by
      induction a using Quotient.ind with | _ p =>
      apply Quotient.sound
      let k := Classical.choose (F.I.directed F.I.base p.1)
      let hk := Classical.choose_spec (F.I.directed F.I.base p.1)
      refine ⟨k, F.I.le_refl k, hk.2, ?_⟩
      change (F.map (F.I.le_refl k)).toFun
          ((F.obj k).mul ((F.map hk.1).toFun (F.obj F.I.base).one) ((F.map hk.2).toFun p.2)) =
        (F.map hk.2).toFun p.2
      rw [F.map_id k, (F.map hk.1).map_one, (F.obj k).one_mul]
      rfl
    mul_one := fun a => by
      induction a using Quotient.ind with | _ p =>
      apply Quotient.sound
      let k := Classical.choose (F.I.directed p.1 F.I.base)
      let hk := Classical.choose_spec (F.I.directed p.1 F.I.base)
      refine ⟨k, F.I.le_refl k, hk.1, ?_⟩
      change (F.map (F.I.le_refl k)).toFun
          ((F.obj k).mul ((F.map hk.1).toFun p.2) ((F.map hk.2).toFun (F.obj F.I.base).one)) =
        (F.map hk.1).toFun p.2
      rw [F.map_id k, (F.map hk.2).map_one, (F.obj k).mul_one]
      rfl
    mul_assoc := fun a b c => by
      induction a using Quotient.ind with | _ p =>
      induction b using Quotient.ind with | _ q =>
      induction c using Quotient.ind with | _ r =>
      apply Quotient.sound
      let k1 := Classical.choose (F.I.directed p.1 q.1)
      let hk1 := Classical.choose_spec (F.I.directed p.1 q.1)
      let kL := Classical.choose (F.I.directed k1 r.1)
      let hkL := Classical.choose_spec (F.I.directed k1 r.1)
      let k2 := Classical.choose (F.I.directed q.1 r.1)
      let hk2 := Classical.choose_spec (F.I.directed q.1 r.1)
      let kR := Classical.choose (F.I.directed p.1 k2)
      let hkR := Classical.choose_spec (F.I.directed p.1 k2)
      rcases F.I.directed kL kR with ⟨k, hLk, hRk⟩
      refine ⟨k, hLk, hRk, ?_⟩
      change (F.map hLk).toFun
          ((F.obj kL).mul ((F.map hkL.1).toFun
            ((F.obj k1).mul ((F.map hk1.1).toFun p.2) ((F.map hk1.2).toFun q.2)))
            ((F.map hkL.2).toFun r.2)) =
        (F.map hRk).toFun
          ((F.obj kR).mul ((F.map hkR.1).toFun p.2)
            ((F.map hkR.2).toFun
              ((F.obj k2).mul ((F.map hk2.1).toFun q.2) ((F.map hk2.2).toFun r.2))))
      rw [(F.map hLk).map_mul, (F.map hkL.1).map_mul, (F.map hLk).map_mul,
        (F.map hRk).map_mul, (F.map hkR.2).map_mul, (F.map hRk).map_mul]
      have hcomp : ∀ {u v w : F.I.Idx} (huv : F.I.le u v) (hvw : F.I.le v w) (x : (F.obj u).Carrier),
          (F.map hvw).toFun ((F.map huv).toFun x) = (F.map (F.I.le_trans huv hvw)).toFun x := by
        intro u v w huv hvw x
        exact congrArg (fun f : MonHom _ _ => f.toFun x) (F.map_comp huv hvw).symm
      have hp : (F.map hLk).toFun ((F.map hkL.1).toFun ((F.map hk1.1).toFun p.2)) =
          (F.map hRk).toFun ((F.map hkR.1).toFun p.2) :=
        (congrArg (F.map hLk).toFun (hcomp hk1.1 hkL.1 p.2)).trans
          ((hcomp (F.I.le_trans hk1.1 hkL.1) hLk p.2).trans (hcomp hkR.1 hRk p.2).symm)
      have hq : (F.map hLk).toFun ((F.map hkL.1).toFun ((F.map hk1.2).toFun q.2)) =
          (F.map hRk).toFun ((F.map hkR.2).toFun ((F.map hk2.1).toFun q.2)) :=
        (congrArg (F.map hLk).toFun (hcomp hk1.2 hkL.1 q.2)).trans
          ((hcomp (F.I.le_trans hk1.2 hkL.1) hLk q.2).trans
            ((hcomp (F.I.le_trans hk2.1 hkR.2) hRk q.2).symm.trans
              (congrArg (F.map hRk).toFun (hcomp hk2.1 hkR.2 q.2).symm)))
      have hr : (F.map hLk).toFun ((F.map hkL.2).toFun r.2) =
          (F.map hRk).toFun ((F.map hkR.2).toFun ((F.map hk2.2).toFun r.2)) :=
        (hcomp hkL.2 hLk r.2).trans
          ((hcomp (F.I.le_trans hk2.2 hkR.2) hRk r.2).symm.trans
            (congrArg (F.map hRk).toFun (hcomp hk2.2 hkR.2 r.2).symm))
      have hpq : (F.obj k).mul ((F.map hLk).toFun ((F.map hkL.1).toFun ((F.map hk1.1).toFun p.2)))
            ((F.map hLk).toFun ((F.map hkL.1).toFun ((F.map hk1.2).toFun q.2))) =
          (F.obj k).mul ((F.map hRk).toFun ((F.map hkR.1).toFun p.2))
            ((F.map hRk).toFun ((F.map hkR.2).toFun ((F.map hk2.1).toFun q.2))) :=
        (congrArg (fun a => (F.obj k).mul a _) hp).trans (congrArg (fun b => (F.obj k).mul _ b) hq)
      exact ((congrArg (fun a => (F.obj k).mul a ((F.map hLk).toFun ((F.map hkL.2).toFun r.2))) hpq).trans
        (congrArg (fun d => (F.obj k).mul ((F.obj k).mul ((F.map hRk).toFun ((F.map hkR.1).toFun p.2))
          ((F.map hRk).toFun ((F.map hkR.2).toFun ((F.map hk2.1).toFun q.2)))) d) hr)).trans
        ((F.obj k).mul_assoc _ _ _) }

lemma MonHom.ext {M N : MonoidData} {f g : MonHom M N} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

noncomputable def monColimCocone (F : DirDiag monCat) : Cocone monCat F :=
  let RF := mapDirDiag freeMonAdj.R F
  let s := setColimSetoid RF
  { apex := monColimObj F
    ι := fun i =>
      { toFun := fun x => Quotient.mk s ⟨i, x⟩
        map_one := by
          apply Quotient.sound
          rcases F.I.directed i F.I.base with ⟨k, hik, hbk⟩
          refine ⟨k, hik, hbk, ?_⟩
          change (F.map hik).toFun (F.obj i).one = (F.map hbk).toFun (F.obj F.I.base).one
          rw [(F.map hik).map_one, (F.map hbk).map_one]
        map_mul := fun a b => by
          apply Quotient.sound
          let k := Classical.choose (F.I.directed i i)
          let hk := Classical.choose_spec (F.I.directed i i)
          refine ⟨k, hk.1, F.I.le_refl k, ?_⟩
          change (F.map hk.1).toFun ((F.obj i).mul a b) =
            (F.map (F.I.le_refl k)).toFun
              ((F.obj k).mul ((F.map hk.1).toFun a) ((F.map hk.2).toFun b))
          rw [(F.map hk.1).map_mul, F.map_id k]
          rfl }
    comm := fun {i j} h => by
      apply MonHom.ext
      funext x
      apply Quotient.sound
      refine ⟨j, F.I.le_refl j, h, ?_⟩
      change (F.map (F.I.le_refl j)).toFun ((F.map h).toFun x) = (F.map h).toFun x
      rw [F.map_id j]; rfl }

lemma monColimCocone_isColimit (F : DirDiag monCat) :
    IsColimit monCat F (monColimCocone F) := by
  let RF := mapDirDiag freeMonAdj.R F
  let s := setColimSetoid RF
  intro d
  let toFun : (monColimObj F).Carrier → d.apex.Carrier :=
    Quotient.lift (fun p => (d.ι p.1).toFun p.2) (fun p q hpq => by
      rcases hpq with ⟨k, hi, hj, hk⟩
      have h1 : (d.ι p.1).toFun p.2 = (d.ι k).toFun ((F.map hi).toFun p.2) := by
        have := congrArg (fun f : MonHom _ _ => f.toFun p.2) (d.comm hi); exact this.symm
      have h2 : (d.ι q.1).toFun q.2 = (d.ι k).toFun ((F.map hj).toFun q.2) := by
        have := congrArg (fun f : MonHom _ _ => f.toFun q.2) (d.comm hj); exact this.symm
      rw [h1, h2]
      exact congrArg (d.ι k).toFun hk)
  let m : MonHom (monColimObj F) d.apex :=
    { toFun := toFun
      map_one := (d.ι F.I.base).map_one
      map_mul := fun a b => by
        induction a using Quotient.ind with | _ p =>
        induction b using Quotient.ind with | _ q =>
        let k := Classical.choose (F.I.directed p.1 q.1)
        let hk := Classical.choose_spec (F.I.directed p.1 q.1)
        change (d.ι k).toFun ((F.obj k).mul ((F.map hk.1).toFun p.2) ((F.map hk.2).toFun q.2)) =
          d.apex.mul ((d.ι p.1).toFun p.2) ((d.ι q.1).toFun q.2)
        rw [(d.ι k).map_mul]
        have h1 : (d.ι k).toFun ((F.map hk.1).toFun p.2) = (d.ι p.1).toFun p.2 :=
          congrArg (fun f : MonHom _ _ => f.toFun p.2) (d.comm hk.1)
        have h2 : (d.ι k).toFun ((F.map hk.2).toFun q.2) = (d.ι q.1).toFun q.2 :=
          congrArg (fun f : MonHom _ _ => f.toFun q.2) (d.comm hk.2)
        rw [h1, h2] }
  refine ⟨m, fun i => MonHom.ext rfl, fun m' hm' => ?_⟩
  cases m' with | mk f' h1' h2' =>
  congr
  funext q
  induction q using Quotient.ind with | _ p =>
  exact congrArg (fun f : MonHom _ _ => f.toFun p.2) (hm' p.1)

lemma forget_preserves_filtered : PreservesFilteredColimits freeMonAdj.R := by
  intro F c hc
  rcases colimit_iso hc (monColimCocone_isColimit F) with ⟨φ, ψ, hψφ, hφψ, hφι, hψι⟩
  intro d
  rcases setColimCocone_isColimit (mapDirDiag freeMonAdj.R F) d with ⟨m0, hm0, hm0_uniq⟩
  refine ⟨fun x => m0 (φ.toFun x), ?_, ?_⟩
  · intro i
    funext x
    have h1 : φ.toFun ((c.ι i).toFun x) = Quotient.mk (setColimSetoid (mapDirDiag freeMonAdj.R F)) ⟨i, x⟩ :=
      congrArg (fun f : MonHom _ _ => f.toFun x) (hφι i)
    change m0 (φ.toFun ((c.ι i).toFun x)) = d.ι i x
    rw [h1]
    exact congrFun (hm0 i) x
  · intro m' hm'
    have hm'_eq : (fun q => m' (ψ.toFun q)) = m0 := by
      apply hm0_uniq
      intro i
      funext x
      have h1 : ψ.toFun (Quotient.mk (setColimSetoid (mapDirDiag freeMonAdj.R F)) ⟨i, x⟩) = (c.ι i).toFun x :=
        congrArg (fun f : MonHom _ _ => f.toFun x) (hψι i)
      change m' (ψ.toFun (Quotient.mk (setColimSetoid (mapDirDiag freeMonAdj.R F)) ⟨i, x⟩)) = d.ι i x
      rw [h1]
      exact congrFun (hm' i) x
    funext x
    have hx : ψ.toFun (φ.toFun x) = x :=
      congrArg (fun f : MonHom _ _ => f.toFun x) hψφ
    exact (congrArg m' hx.symm).trans (congrFun hm'_eq (φ.toFun x))

/-- Directed poset `(ℕ, ≤)`. -/
def natDirectedPoset : DirectedPoset where
  Idx := Nat
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  base := 0
  directed := fun i j => ⟨Nat.max i j, Nat.le_max_left i j, Nat.le_max_right i j⟩

/-- Directed diagram `n ↦ Fin n` in `setCat` with colimit `Nat`. -/
def finNatDirDiag : DirDiag setCat where
  I := natDirectedPoset
  obj := Fin
  map := fun h x => ⟨x.val, Nat.lt_of_lt_of_le x.isLt h⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def finNatCocone : Cocone setCat finNatDirDiag where
  apex := Nat
  ι := fun _ x => x.val
  comm := fun _ => rfl

lemma finNatCocone_isColimit : IsColimit setCat finNatDirDiag finNatCocone := by
  intro d
  refine ⟨fun (n : Nat) => d.ι (n + 1) ⟨n, Nat.lt_succ_self n⟩, ?_, ?_⟩
  · intro i
    funext x
    have hle : x.val + 1 ≤ i := x.isLt
    exact (congrFun (d.comm hle) ⟨x.val, Nat.lt_succ_self x.val⟩).symm
  · intro m' hm'
    funext (n : Nat)
    exact congrFun (hm' (n + 1)) ⟨n, Nat.lt_succ_self n⟩

lemma nat_not_compact_setCat : ¬ IsCompact setCat Nat := by
  intro hNat
  rcases (hNat finNatDirDiag finNatCocone finNatCocone_isColimit).1 (fun n => n) with ⟨i, g, hg⟩
  have hlt : (g i).val < i := (g i).isLt
  have heq : (g i).val = i := congrFun hg i
  omega

/-- Directed diagram `n ↦ List (Fin n)` in `monCat` with colimit `List Nat`. -/
def freeFinNatDirDiag : DirDiag monCat :=
  mapDirDiag freeMonAdj.L finNatDirDiag

def freeFinNatCocone : Cocone monCat freeFinNatDirDiag :=
  mapCocone freeMonAdj.L finNatDirDiag finNatCocone

lemma freeFinNatCocone_isColimit :
    IsColimit monCat freeFinNatDirDiag freeFinNatCocone := by
  intro d
  let g : Nat → d.apex.Carrier := fun n =>
    (d.ι (n + 1)).toFun [⟨n, Nat.lt_succ_self n⟩]
  let m : MonHom (freeMonObj Nat) d.apex := freeMonAdj.toLeft g
  refine ⟨m, ?_, ?_⟩
  · intro i
    apply MonHom.ext
    funext xs
    induction xs with
    | nil => exact (d.ι i).map_one.symm
    | cons x rest ih =>
      have hle : x.val + 1 ≤ i := x.isLt
      have hcomm : (d.ι (x.val + 1)).toFun [⟨x.val, Nat.lt_succ_self x.val⟩] = (d.ι i).toFun [x] :=
        (congrArg (fun f : MonHom _ _ => f.toFun [⟨x.val, Nat.lt_succ_self x.val⟩]) (d.comm hle)).symm
      change d.apex.mul ((d.ι (x.val + 1)).toFun [⟨x.val, Nat.lt_succ_self x.val⟩])
          (listEval g (List.map Fin.val rest)) = (d.ι i).toFun (x :: rest)
      exact (congrArg (fun a => d.apex.mul a _) hcomm).trans
        ((congrArg (fun b => d.apex.mul _ b) ih).trans ((d.ι i).map_mul [x] rest).symm)
  · intro m' hm'
    rw [← freeMonAdj.left_inv m']
    apply congrArg freeMonAdj.toLeft
    funext (n : Nat)
    exact congrArg (fun f : MonHom _ _ => f.toFun [⟨n, Nat.lt_succ_self n⟩]) (hm' (n + 1))

lemma freeNat_not_compact_monCat : ¬ IsCompact monCat (freeMonAdj.L.obj Nat) := by
  intro hNat
  rcases (hNat freeFinNatDirDiag freeFinNatCocone freeFinNatCocone_isColimit).1
      (monCat.id (freeMonObj Nat)) with ⟨i, g, hg⟩
  have heq : List.map Fin.val (g.toFun [i]) = [i] :=
    congrArg (fun f : MonHom (freeMonObj Nat) (freeMonObj Nat) => f.toFun [i]) hg
  cases hgi : g.toFun [i] with
  | nil => rw [hgi] at heq; exact nomatch heq
  | cons x xs =>
    rw [hgi] at heq
    have hx : x.val = i := List.cons.inj heq |>.1
    have hlt : x.val < i := x.isLt
    omega

end OMA.S_mo_468629.Proof

theorem OMA.solution : type_of% @OMA.S_mo_468629.main :=
  ⟨OMA.S_mo_468629.Proof.part1_left_adjoint_compact,
   fun C =>
     ⟨OMA.S_mo_468629.Proof.compact_initial C,
      OMA.S_mo_468629.Proof.compact_coprod C,
      OMA.S_mo_468629.Proof.compact_coeq C,
      OMA.S_mo_468629.Proof.compact_pushout C,
      OMA.S_mo_468629.Proof.compact_retract C⟩,
   OMA.S_mo_468629.Proof.part3_characterization,
   ⟨OMA.S_mo_468629.Proof.forget_preserves_filtered,
    OMA.S_mo_468629.Proof.punit_compact_setCat,
    OMA.S_mo_468629.Proof.part1_left_adjoint_compact OMA.S_mo_468629.setCat
      OMA.S_mo_468629.monCat OMA.S_mo_468629.freeMonAdj
      OMA.S_mo_468629.Proof.forget_preserves_filtered PUnit
      OMA.S_mo_468629.Proof.punit_compact_setCat,
    OMA.S_mo_468629.Proof.nat_not_compact_setCat,
    OMA.S_mo_468629.Proof.freeNat_not_compact_monCat⟩⟩
