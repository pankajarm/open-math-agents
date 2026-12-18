import OMAStatements.S_mo_137055

namespace OMA.S_mo_137055

-- ============================================================================
-- Section 0: Extensionality helpers
-- ============================================================================

private lemma monoMap_ext {m n : Nat} {f g : MonoMap m n}
    (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f; cases g
  congr 1
  funext a
  exact h a

private lemma simpMap_ext {K L : SimpSet} {f g : SimpMap K L}
    (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  cases f; cases g
  congr 1
  funext n x
  exact h n x

private lemma simpNatTrans_ext {J : SmallCat} {A B : SimpDiagram J} {α β : SimpNatTrans A B}
    (h : ∀ j n x, (α.app j).app n x = (β.app j).app n x) : α = β := by
  cases α; cases β
  congr 1
  funext j
  exact simpMap_ext (h j)

private lemma nerveSimplex_ext {C : SmallCat} {n : Nat} {σ₁ σ₂ : NerveSimplex C n}
    (hob : ∀ a, σ₁.ob a = σ₂.ob a)
    (hhom : ∀ a b hab, HEq (σ₁.hom a b hab) (σ₂.hom a b hab)) : σ₁ = σ₂ := by
  cases σ₁ with
  | mk ob₁ h₁ r₁ c₁ =>
    cases σ₂ with
    | mk ob₂ h₂ r₂ c₂ =>
      have hobe : ob₁ = ob₂ := funext hob
      subst hobe
      have hhe : h₁ = h₂ := by
        funext a b hab
        exact eq_of_heq (hhom a b hab)
      subst hhe
      rfl

private lemma commaNerveSimplex_ext {I J : SmallCat} {F : CatFunctor I J} {j : J.Obj} {n : Nat}
    {σ₁ σ₂ : NerveSimplex (CommaCat F j) n}
    (hob : ∀ a, σ₁.ob a = σ₂.ob a)
    (hu : ∀ a b hab, HEq (σ₁.hom a b hab).u (σ₂.hom a b hab).u) : σ₁ = σ₂ := by
  cases σ₁ with
  | mk ob₁ h₁ r₁ c₁ =>
    cases σ₂ with
    | mk ob₂ h₂ r₂ c₂ =>
      have hobe : ob₁ = ob₂ := funext hob
      subst hobe
      have hhe : h₁ = h₂ := by
        funext a b hab
        have hu' := eq_of_heq (hu a b hab)
        dsimp only at hu'
        cases e1 : h₁ a b hab
        cases e2 : h₂ a b hab
        rw [e1, e2] at hu'
        congr 1
      subst hhe
      rfl

-- ============================================================================
-- Section 1: Part 1 — Bousfield-Kan Cofinality Factorization
-- ============================================================================

section Part1

private def lastFin (m : Nat) : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩

private lemma le_lastFin {m : Nat} (a : Fin (m + 1)) : a.val ≤ (lastFin m).val :=
  Nat.le_of_lt_succ a.isLt

/-- Lift an `m`-simplex `σ` in `N(F/j)` to an `m`-simplex in `N(I / i_m)` where
`i_m = (σ.ob last).src`. -/
private def liftToSlice {I J : SmallCat} (F : CatFunctor I J) {j : J.Obj} {m : Nat}
    (σ : NerveSimplex (CommaCat F j) m) :
    NerveSimplex (CommaCat (CatFunctor.id I) (σ.ob (lastFin m)).src) m where
  ob := fun a => {
    src := (σ.ob a).src
    hom := (σ.hom a (lastFin m) (le_lastFin a)).u
  }
  hom := fun a b hab => {
    u := (σ.hom a b hab).u
    comm := by
      dsimp only [CatFunctor.id]
      have hc := σ.hom_comp a b (lastFin m) hab (le_lastFin b)
      exact congrArg CommaHom.u hc
  }
  hom_refl := fun a => by
    have hr := σ.hom_refl a
    dsimp only [CommaCat, CatFunctor.id] at hr ⊢
    congr 1
    exact congrArg CommaHom.u hr
  hom_comp := fun a b c hab hbc => by
    have hc := σ.hom_comp a b c hab hbc
    dsimp only [CommaCat, CatFunctor.id] at hc ⊢
    congr 1
    exact congrArg CommaHom.u hc

/-- Push an `m`-simplex `σ` in `N(I/i)` to `N(F / F(i))`. -/
private def pushSliceToF {I J : SmallCat} (F : CatFunctor I J) {i : I.Obj} {m : Nat}
    (σ : NerveSimplex (CommaCat (CatFunctor.id I) i) m) :
    NerveSimplex (CommaCat F (F.obj i)) m where
  ob := fun a => {
    src := (σ.ob a).src
    hom := F.map (σ.ob a).hom
  }
  hom := fun a b hab => {
    u := (σ.hom a b hab).u
    comm :=
      (F.map_comp (σ.ob b).hom (σ.hom a b hab).u).symm.trans (congrArg F.map (σ.hom a b hab).comm)
  }
  hom_refl := fun a => by
    have hr := σ.hom_refl a
    dsimp only [CommaCat, CatFunctor.id] at hr ⊢
    congr 1
    exact congrArg CommaHom.u hr
  hom_comp := fun a b c hab hbc => by
    have hc := σ.hom_comp a b c hab hbc
    dsimp only [CommaCat, CatFunctor.id] at hc ⊢
    congr 1
    exact congrArg CommaHom.u hc

private lemma liftToSlice_nat {I J : SmallCat} (F : CatFunctor I J) {j : J.Obj} {m n : Nat}
    (α : MonoMap m n) (σ : NerveSimplex (CommaCat F j) n) :
    commaNervePush (CatFunctor.id I)
      (σ.hom (α.toFun (lastFin m)) (lastFin n) (le_lastFin _)).u
      (liftToSlice F ((nerve (CommaCat F j)).map α σ)) =
    (nerve (CommaCat (CatFunctor.id I) (σ.ob (lastFin n)).src)).map α (liftToSlice F σ) := by
  apply commaNerveSimplex_ext
  · intro a
    dsimp only [commaNervePush, liftToSlice, nerve, CatFunctor.id]
    congr 1
    have hc := σ.hom_comp (α.toFun a) (α.toFun (lastFin m)) (lastFin n)
      (α.mono (le_lastFin a)) (le_lastFin _)
    exact congrArg CommaHom.u hc
  · intro _ _ _
    exact HEq.rfl

private def toNatMap {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) :
    SimpMap (holim I (diagramComp X F)) (natSimp (underNerveDiagram F) X) where
  app := fun _ τ => {
    app := fun j => {
      app := fun m p =>
        (X.map (p.1.ob (lastFin m)).hom).app m
          ((τ.app (p.1.ob (lastFin m)).src).app m (liftToSlice F p.1, p.2))
      nat := fun {m n} α p => by
        rcases p with ⟨σ, β⟩
        dsimp only [prodDiagram, simpProd, underNerveDiagram, nerve, stdSimplex] at σ β ⊢
        let u := (σ.hom (α.toFun (lastFin m)) (lastFin n) (le_lastFin _)).u
        have hcomm : J.comp (σ.ob (lastFin n)).hom (F.map u) =
            (σ.ob (α.toFun (lastFin m))).hom :=
          (σ.hom (α.toFun (lastFin m)) (lastFin n) (le_lastFin _)).comm
        have h1 : (X.map ((σ.ob (α.toFun (lastFin m))).hom)).app m
            ((τ.app (σ.ob (α.toFun (lastFin m))).src).app m
              (liftToSlice F ((nerve (CommaCat F j)).map α σ), MonoMap.comp β α)) =
            (X.map (σ.ob (lastFin n)).hom).app m
              ((X.map (F.map u)).app m
                ((τ.app (σ.ob (α.toFun (lastFin m))).src).app m
                  (liftToSlice F ((nerve (CommaCat F j)).map α σ), MonoMap.comp β α))) := by
          rw [← hcomm, X.map_comp]
          rfl
        have hnat := τ.nat u m (liftToSlice F ((nerve (CommaCat F j)).map α σ), MonoMap.comp β α)
        dsimp only [diagramComp, prodDiagram, underNerveDiagram] at hnat
        have hlift := liftToSlice_nat F α σ
        have hτ := (τ.app (σ.ob (lastFin n)).src).nat α (liftToSlice F σ, β)
        dsimp only [prodDiagram, simpProd, underNerveDiagram, stdSimplex] at hτ
        have hX := (X.map (σ.ob (lastFin n)).hom).nat α
          ((τ.app (σ.ob (lastFin n)).src).app n (liftToSlice F σ, β))
        refine h1.trans ?_
        refine (congrArg ((X.map (σ.ob (lastFin n)).hom).app m) hnat.symm).trans ?_
        refine (congrArg (fun s => (X.map (σ.ob (lastFin n)).hom).app m
          ((τ.app (σ.ob (lastFin n)).src).app m (s, MonoMap.comp β α))) hlift).trans ?_
        exact (congrArg ((X.map (σ.ob (lastFin n)).hom).app m) hτ).trans hX
    }
    nat := fun {x y} f m p => by
      dsimp only [prodDiagram, underNerveDiagram]
      have heq : liftToSlice F (commaNervePush F f p.1) = liftToSlice F p.1 := by
        apply commaNerveSimplex_ext
        · intro _; rfl
        · intro _ _ _; exact HEq.rfl
      rw [heq]
      dsimp only [commaNervePush]
      rw [X.map_comp]
      rfl
  }
  nat := fun _ _ => rfl

private def fromNatMap {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) :
    SimpMap (natSimp (underNerveDiagram F) X) (holim I (diagramComp X F)) where
  app := fun _ η => {
    app := fun i => {
      app := fun m p => (η.app (F.obj i)).app m (pushSliceToF F p.1, p.2)
      nat := fun α p => (η.app (F.obj i)).nat α (pushSliceToF F p.1, p.2)
    }
    nat := fun {i₁ i₂} u m p => by
      dsimp only [prodDiagram, diagramComp, underNerveDiagram]
      have hpush : pushSliceToF F (commaNervePush (CatFunctor.id I) u p.1) =
          commaNervePush F (F.map u) (pushSliceToF F p.1) := by
        apply commaNerveSimplex_ext
        · intro a
          dsimp only [pushSliceToF, commaNervePush]
          exact congrArg (CommaObj.mk (p.1.ob a).src) (F.map_comp u (p.1.ob a).hom)
        · intro _ _ _; exact HEq.rfl
      rw [hpush]
      exact η.nat (F.map u) m (pushSliceToF F p.1, p.2)
  }
  nat := fun _ _ => rfl

private lemma fromNat_comp_toNat {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) :
    SimpMap.comp (fromNatMap F X) (toNatMap F X) = SimpMap.id (holim I (diagramComp X F)) := by
  apply simpMap_ext
  intro n τ
  apply simpNatTrans_ext
  intro i m p
  rcases p with ⟨σ, β⟩
  dsimp only [SimpMap.comp, SimpMap.id, fromNatMap, toNatMap, pushSliceToF]
  have hnat := τ.nat (σ.ob (lastFin m)).hom m (liftToSlice F (pushSliceToF F σ), β)
  dsimp only [diagramComp, prodDiagram, underNerveDiagram] at hnat
  have hpush : commaNervePush (CatFunctor.id I) (σ.ob (lastFin m)).hom (liftToSlice F (pushSliceToF F σ)) = σ := by
    apply commaNerveSimplex_ext
    · intro a
      dsimp only [commaNervePush, liftToSlice, pushSliceToF, CatFunctor.id]
      congr 1
      exact (σ.hom a (lastFin m) (le_lastFin a)).comm
    · intro _ _ _; exact HEq.rfl
  exact hnat.symm.trans (congrArg (fun s => (τ.app i).app m (s, β)) hpush)

private lemma toNat_comp_fromNat {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) :
    SimpMap.comp (toNatMap F X) (fromNatMap F X) = SimpMap.id (natSimp (underNerveDiagram F) X) := by
  apply simpMap_ext
  intro n η
  apply simpNatTrans_ext
  intro j m p
  rcases p with ⟨σ, β⟩
  dsimp only [SimpMap.comp, SimpMap.id, fromNatMap, toNatMap]
  have hnat := η.nat (σ.ob (lastFin m)).hom m (pushSliceToF F (liftToSlice F σ), β)
  dsimp only [prodDiagram, underNerveDiagram] at hnat
  have hpush : commaNervePush F (σ.ob (lastFin m)).hom (pushSliceToF F (liftToSlice F σ)) = σ := by
    apply commaNerveSimplex_ext
    · intro a
      dsimp only [commaNervePush, pushSliceToF, liftToSlice]
      congr 1
      exact (σ.hom a (lastFin m) (le_lastFin a)).comm
    · intro _ _ _; exact HEq.rfl
  exact hnat.symm.trans (congrArg (fun s => (η.app j).app m (s, β)) hpush)

private lemma toNat_comp_holimRestr {I J : SmallCat} (F : CatFunctor I J) (X : SimpDiagram J) :
    SimpMap.comp (toNatMap F X) (holimRestr F X) = natSimpPrecomp (commaComparison F) := by
  apply simpMap_ext
  intro n τ
  apply simpNatTrans_ext
  intro j m p
  rcases p with ⟨σ, β⟩
  dsimp only [SimpMap.comp, toNatMap, holimRestr, natSimpPrecomp]
  have hnat := τ.nat (σ.ob (lastFin m)).hom m
    (functorOnSliceNerve F (σ.ob (lastFin m)).src (liftToSlice F σ), β)
  dsimp only [prodDiagram, underNerveDiagram] at hnat
  have hpush : commaNervePush (CatFunctor.id J) (σ.ob (lastFin m)).hom
      (functorOnSliceNerve F (σ.ob (lastFin m)).src (liftToSlice F σ)) =
      ((commaComparison F).app j).app m σ := by
    apply commaNerveSimplex_ext
    · intro a
      dsimp only [commaNervePush, functorOnSliceNerve, liftToSlice, commaComparison]
      congr 1
      exact (σ.hom a (lastFin m) (le_lastFin a)).comm
    · intro _ _ _; exact HEq.rfl
  exact hnat.symm.trans (congrArg (fun s => (τ.app j).app m (s, β)) hpush)

end Part1

-- ============================================================================
-- Section 2: Part 2 — Classical Cofinality Theorem
-- ============================================================================

section Part2

private lemma natSimpPrecomp_id {J : SmallCat} (A X : SimpDiagram J) :
    natSimpPrecomp (X := X) (SimpNatTrans.id A) = SimpMap.id (natSimp A X) := by
  apply simpMap_ext
  intro n τ
  apply simpNatTrans_ext
  intro j m p
  rfl

private lemma natSimpPrecomp_comp {J : SmallCat} {A B C X : SimpDiagram J}
    (β : SimpNatTrans B C) (α : SimpNatTrans A B) :
    natSimpPrecomp (X := X) (SimpNatTrans.comp β α) =
      SimpMap.comp (natSimpPrecomp α) (natSimpPrecomp β) := by
  apply simpMap_ext
  intro n τ
  apply simpNatTrans_ext
  intro j m p
  rfl

private def natSimpPrecompHomotopy {J : SmallCat} {A B X : SimpDiagram J}
    {α β : SimpNatTrans A B} (H : SimpNatHomotopy α β) :
    SimpHomotopy (natSimpPrecomp (X := X) α) (natSimpPrecomp (X := X) β) where
  hom := {
    app := fun n p => {
      app := fun j => {
        app := fun m q =>
          (p.1.app j).app m ((H.hom.app j).app m (q.1, MonoMap.comp p.2 q.2), q.2)
        nat := fun {k m} γ q => by
          have h1 := (H.hom.app j).nat γ (q.1, MonoMap.comp p.2 q.2)
          have h2 := (p.1.app j).nat γ ((H.hom.app j).app m (q.1, MonoMap.comp p.2 q.2), q.2)
          dsimp only [prodDiagram, simpProd, stdSimplex] at h1 h2 ⊢
          rw [← h2]
          congr 1
          rw [← h1]
          rfl
      }
      nat := fun {x y} f m q => by
        have h1 := H.hom.nat f m (q.1, MonoMap.comp p.2 q.2)
        have h2 := p.1.nat f m ((H.hom.app x).app m (q.1, MonoMap.comp p.2 q.2), q.2)
        dsimp only [prodDiagram] at h1 h2 ⊢
        rw [← h2]
        congr 1
        rw [← h1]
    }
    nat := fun _ _ => rfl
  }
  at0 := fun n τ => by
    apply simpNatTrans_ext
    intro j m q
    dsimp only [natSimpPrecomp]
    have hcomp : MonoMap.comp (delta1Const0 n) q.2 = delta1Const0 m := by
      apply monoMap_ext; intro _; rfl
    rw [hcomp, H.at0 j m q.1]
  at1 := fun n τ => by
    apply simpNatTrans_ext
    intro j m q
    dsimp only [natSimpPrecomp]
    have hcomp : MonoMap.comp (delta1Const1 n) q.2 = delta1Const1 m := by
      apply monoMap_ext; intro _; rfl
    rw [hcomp, H.at1 j m q.1]

private def simpHomotopyEquiv_of_iso_comp {K L M : SimpSet}
    {f : SimpMap K L} {g : SimpMap L M} {gInv : SimpMap M L}
    (hg1 : SimpMap.comp gInv g = SimpMap.id L)
    (_hg2 : SimpMap.comp g gInv = SimpMap.id M)
    (he : SimpHomotopyEquiv (SimpMap.comp g f)) :
    SimpHomotopyEquiv f where
  inv := SimpMap.comp he.inv g
  leftHom := {
    hom := he.leftHom.hom
    at0 := fun n x => by
      have h := he.leftHom.at0 n x
      dsimp only [SimpMap.comp] at h ⊢
      exact h
    at1 := he.leftHom.at1
  }
  rightHom := {
    hom := {
      app := fun n p => gInv.app n (he.rightHom.hom.app n (g.app n p.1, p.2))
      nat := fun α p => by
        dsimp only [simpProd]
        rw [g.nat α p.1]
        have h1 := he.rightHom.hom.nat α (g.app _ p.1, p.2)
        dsimp only [simpProd] at h1
        rw [h1, gInv.nat α _]
    }
    at0 := fun n x => by
      have h := he.rightHom.at0 n (g.app n x)
      dsimp only [SimpMap.comp] at h ⊢
      rw [h]
      have h2 := congrArg (fun m => m.app n (f.app n (he.inv.app n (g.app n x)))) hg1
      exact h2
    at1 := fun n x => by
      have h := he.rightHom.at1 n (g.app n x)
      dsimp only [SimpMap.id] at h ⊢
      rw [h]
      exact congrArg (fun m => m.app n x) hg1
  }

private lemma classical_cofinality (I J : SmallCat) (F : CatFunctor I J) (X : SimpDiagram J)
    (he : Nonempty (SimpNatHomotopyEquiv (commaComparison F))) :
    Nonempty (SimpHomotopyEquiv (holimRestr F X)) := by
  rcases he with ⟨e⟩
  have hpre : SimpHomotopyEquiv (natSimpPrecomp (X := X) (commaComparison F)) := {
    inv := natSimpPrecomp e.inv
    leftHom := by
      have h := natSimpPrecompHomotopy (X := X) e.rightHom
      rw [natSimpPrecomp_comp, natSimpPrecomp_id] at h
      exact h
    rightHom := by
      have h := natSimpPrecompHomotopy (X := X) e.leftHom
      rw [natSimpPrecomp_comp, natSimpPrecomp_id] at h
      exact h
  }
  rw [← toNat_comp_holimRestr F X] at hpre
  exact ⟨simpHomotopyEquiv_of_iso_comp (fromNat_comp_toNat F X) (toNat_comp_fromNat F X) hpre⟩

end Part2

-- ============================================================================
-- Section 3: Part 3 — Refined Connectivity Cofinality Theorem
-- ============================================================================

section Part3

/-- Find the largest index `i ≤ m` with `s i ≤ t`, returning `0` if none exists. -/
private def maxIdxLe {m : Nat} (s : Fin (m + 1) → Nat) (t : Nat) : Nat → Fin (m + 1)
  | 0 => ⟨0, Nat.zero_lt_succ m⟩
  | n + 1 =>
    if h1 : n + 1 ≤ m then
      if s ⟨n + 1, Nat.lt_succ_of_le h1⟩ ≤ t then
        ⟨n + 1, Nat.lt_succ_of_le h1⟩
      else
        maxIdxLe s t n
    else
      maxIdxLe s t n

private lemma maxIdxLe_le_k {m : Nat} (s : Fin (m + 1) → Nat) (t : Nat) :
    ∀ k : Nat, (maxIdxLe s t k).val ≤ k
  | 0 => Nat.le_refl 0
  | n + 1 => by
    dsimp only [maxIdxLe]
    split
    · split
      · exact Nat.le_refl _
      · exact Nat.le_trans (maxIdxLe_le_k s t n) (Nat.le_succ n)
    · exact Nat.le_trans (maxIdxLe_le_k s t n) (Nat.le_succ n)

private lemma maxIdxLe_mono_t {m : Nat} (s : Fin (m + 1) → Nat) {t₁ t₂ : Nat} (ht : t₁ ≤ t₂) :
    ∀ k : Nat, (maxIdxLe s t₁ k).val ≤ (maxIdxLe s t₂ k).val
  | 0 => Nat.le_refl 0
  | n + 1 => by
    dsimp only [maxIdxLe]
    split
    · next h1 =>
      split
      · next h2 =>
        rw [if_pos (Nat.le_trans h2 ht)]
        exact Nat.le_refl _
      · split
        · exact Nat.le_trans (maxIdxLe_le_k s t₁ n) (Nat.le_succ n)
        · exact maxIdxLe_mono_t s ht n
    · exact maxIdxLe_mono_t s ht n

private lemma maxIdxLe_spec_le {m : Nat} (s : Fin (m + 1) → Nat)
    (hs : ∀ {a b : Fin (m + 1)}, a.val ≤ b.val → s a ≤ s b)
    (i : Fin (m + 1)) :
    ∀ k : Nat, i.val ≤ k → k ≤ m →
      s (maxIdxLe s (s i) k) = s i ∧ i.val ≤ (maxIdxLe s (s i) k).val
  | 0, hik, _ => by
    have hi0 : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext (Nat.eq_zero_of_le_zero hik)
    subst hi0
    exact ⟨rfl, Nat.le_refl 0⟩
  | n + 1, hik, hkm => by
    dsimp only [maxIdxLe]
    rw [dif_pos hkm]
    by_cases hle : s ⟨n + 1, Nat.lt_succ_of_le hkm⟩ ≤ s i
    · rw [if_pos hle]
      have hge : s i ≤ s ⟨n + 1, Nat.lt_succ_of_le hkm⟩ := hs hik
      exact ⟨Nat.le_antisymm hle hge, hik⟩
    · rw [if_neg hle]
      have hilt : i.val ≤ n := by
        cases Nat.eq_or_lt_of_le hik with
        | inl heq =>
          have : i = ⟨n + 1, Nat.lt_succ_of_le hkm⟩ := Fin.ext heq
          subst this
          exact False.elim (hle (Nat.le_refl _))
        | inr hlt => exact Nat.le_of_lt_succ hlt
      exact maxIdxLe_spec_le s hs i n hilt (Nat.le_of_succ_le hkm)

/-- Product factorization lemma: any pair of monotone maps `α : [m] → [r]` and `β : [m] → [k]`
factors simultaneously through `[r + k]`. -/
private lemma factor_pair {m r k : Nat} (α : MonoMap m r) (β : MonoMap m k) :
    ∃ (φ : MonoMap m (r + k)) (α' : MonoMap (r + k) r) (β' : MonoMap (r + k) k),
      MonoMap.comp α' φ = α ∧ MonoMap.comp β' φ = β := by
  let s : Fin (m + 1) → Nat := fun i => (α.toFun i).val + (β.toFun i).val
  have hs_mono : ∀ {a b : Fin (m + 1)}, a.val ≤ b.val → s a ≤ s b :=
    fun hab => Nat.add_le_add (α.mono hab) (β.mono hab)
  have hs_lt : ∀ i : Fin (m + 1), s i < r + k + 1 := fun i => by
    have h1 := (α.toFun i).isLt
    have h2 := (β.toFun i).isLt
    dsimp only [s]; omega
  let φ : MonoMap m (r + k) := {
    toFun := fun i => ⟨s i, hs_lt i⟩
    mono := fun hab => hs_mono hab
  }
  let α' : MonoMap (r + k) r := {
    toFun := fun t => α.toFun (maxIdxLe s t.val m)
    mono := fun h => α.mono (maxIdxLe_mono_t s h m)
  }
  let β' : MonoMap (r + k) k := {
    toFun := fun t => β.toFun (maxIdxLe s t.val m)
    mono := fun h => β.mono (maxIdxLe_mono_t s h m)
  }
  refine ⟨φ, α', β', ?_, ?_⟩
  · apply monoMap_ext; intro i
    dsimp only [MonoMap.comp, α', φ]
    have hspec := maxIdxLe_spec_le s hs_mono i m (Nat.le_of_lt_succ i.isLt) (Nat.le_refl m)
    have hα_le : (α.toFun i).val ≤ (α.toFun (maxIdxLe s (s i) m)).val := α.mono hspec.2
    have hβ_le : (β.toFun i).val ≤ (β.toFun (maxIdxLe s (s i) m)).val := β.mono hspec.2
    have hsum : (α.toFun (maxIdxLe s (s i) m)).val + (β.toFun (maxIdxLe s (s i) m)).val =
        (α.toFun i).val + (β.toFun i).val := hspec.1
    exact Fin.ext (by omega)
  · apply monoMap_ext; intro i
    dsimp only [MonoMap.comp, β', φ]
    have hspec := maxIdxLe_spec_le s hs_mono i m (Nat.le_of_lt_succ i.isLt) (Nat.le_refl m)
    have hα_le : (α.toFun i).val ≤ (α.toFun (maxIdxLe s (s i) m)).val := α.mono hspec.2
    have hβ_le : (β.toFun i).val ≤ (β.toFun (maxIdxLe s (s i) m)).val := β.mono hspec.2
    have hsum : (α.toFun (maxIdxLe s (s i) m)).val + (β.toFun (maxIdxLe s (s i) m)).val =
        (α.toFun i).val + (β.toFun i).val := hspec.1
    exact Fin.ext (by omega)

private lemma eq_on_factored {K L : SimpSet} {c d k m : Nat}
    (hc : IsStrictlyConnected L c) (hdk : d + k ≤ c)
    (f g : SimpMap (simpProd K (stdSimplex k)) L)
    (x : K.obj m) (β : MonoMap m k)
    (hfac : ∃ (r : Nat) (_ : r ≤ d) (α : MonoMap m r) (y : K.obj r), K.map α y = x) :
    f.app m (x, β) = g.app m (x, β) := by
  rcases hfac with ⟨r, hrd, α, y, rfl⟩
  obtain ⟨φ, α', β', hα', hβ'⟩ := factor_pair α β
  have hq : r + k ≤ c := Nat.le_trans (Nat.add_le_add_right hrd k) hdk
  let z : (simpProd K (stdSimplex k)).obj (r + k) := (K.map α' y, β')
  have h1 : ((K.map α y, β) : (simpProd K (stdSimplex k)).obj m) =
      (simpProd K (stdSimplex k)).map φ z := by
    dsimp only [simpProd, stdSimplex, z]
    rw [← K.map_comp α' φ y, hα', hβ']
  rw [h1, f.nat φ z, g.nat φ z]
  exact congrArg (L.map φ) (hc (r + k) hq _ _)

private lemma refined_injective (I J : SmallCat) (F : CatFunctor I J) (X : SimpDiagram J)
    (c d k : Nat)
    (hconn : ∀ j : J.Obj, IsStrictlyConnected (X.obj j) c)
    (hrel : ∀ j : J.Obj, RelDimLe ((commaComparison F).app j) d)
    (hdk : d + k ≤ c)
    (σ₁ σ₂ : (holim J X).obj k)
    (heq : (holimRestr F X).app k σ₁ = (holimRestr F X).app k σ₂) :
    σ₁ = σ₂ := by
  have hpre : (natSimpPrecomp (X := X) (commaComparison F)).app k σ₁ =
      (natSimpPrecomp (X := X) (commaComparison F)).app k σ₂ := by
    rw [← toNat_comp_holimRestr F X]
    dsimp only [SimpMap.comp]
    exact congrArg ((toNatMap F X).app k) heq
  apply simpNatTrans_ext
  intro j m p
  rcases p with ⟨x, β⟩
  rcases hrel j m x with ⟨a, ha⟩ | hfac
  · rw [← ha]
    have h := congrArg (fun η => (η.app j).app m (a, β)) hpre
    exact h
  · exact eq_on_factored (hconn j) hdk (σ₁.app j) (σ₂.app j) x β hfac

private lemma refined_bijective (I J : SmallCat) (F : CatFunctor I J) (X : SimpDiagram J)
    (c d k : Nat)
    (hpt : Nonempty (PointedDiagram X))
    (hconn : ∀ j : J.Obj, IsStrictlyConnected (X.obj j) c)
    (hdimI : ∀ i : I.Obj, DimLe ((underNerveDiagram (CatFunctor.id I)).obj i) d)
    (hdimJ : ∀ j : J.Obj, DimLe ((underNerveDiagram (CatFunctor.id J)).obj j) d)
    (hdk : d + k ≤ c) :
    (∀ σ₁ σ₂ : (holim J X).obj k,
      (holimRestr F X).app k σ₁ = (holimRestr F X).app k σ₂ → σ₁ = σ₂) ∧
    (∀ τ : (holim I (diagramComp X F)).obj k,
      ∃ σ : (holim J X).obj k, (holimRestr F X).app k σ = τ) := by
  refine ⟨fun σ₁ σ₂ heq =>
    refined_injective I J F X c d k hconn (fun j q x => Or.inr (hdimJ j q x)) hdk σ₁ σ₂ heq,
    fun τ => ?_⟩
  rcases hpt with ⟨P⟩
  let σ₀ : (holim J X).obj k := {
    app := fun j => {
      app := fun m _ => (P.pt j).app m ()
      nat := fun α _ => (P.pt j).nat α ()
    }
    nat := fun f m _ => (P.nat f m).symm
  }
  refine ⟨σ₀, ?_⟩
  apply simpNatTrans_ext
  intro i m p
  exact eq_on_factored (hconn (F.obj i)) hdk
    (((holimRestr F X).app k σ₀).app i) (τ.app i) p.1 p.2 (hdimI i m p.1)

end Part3

-- ============================================================================
-- Section 4: Part 4 — Dotto's Punctured-Cube Baby Example & Sharpness
-- ============================================================================

section Part4

private lemma dimLe_puncCube0 (i : puncCube0.Obj) :
    DimLe ((underNerveDiagram (CatFunctor.id puncCube0)).obj i) 1 := by
  intro q x
  let y : NerveSimplex (CommaCat (CatFunctor.id puncCube0) i) 0 := {
    ob := fun _ => { src := (), hom := () }
    hom := fun _ _ _ => { u := (), comm := rfl }
    hom_refl := fun _ => rfl
    hom_comp := fun _ _ _ _ _ => rfl
  }
  let α : MonoMap q 0 := {
    toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
    mono := fun _ => Nat.le_refl 0
  }
  refine ⟨0, Nat.zero_le 1, α, y, ?_⟩
  apply commaNerveSimplex_ext
  · intro a
    cases x.ob a with
    | mk src hom =>
      cases src; cases hom; rfl
  · intro a b hab
    cases (x.hom a b hab).u
    exact HEq.rfl

private def punc1Simp1 (a : Punc1Obj) : NerveSimplex (CommaCat (CatFunctor.id puncCube1) Punc1Obj.top) 1 where
  ob := fun i =>
    if i.val = 0 then { src := a, hom := ⟨by cases a <;> trivial⟩ }
    else { src := Punc1Obj.top, hom := ⟨trivial⟩ }
  hom := fun i j hij => {
    u := ⟨by
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · simp [hi, hj]; cases a <;> trivial
      · simp [hi, hj]; cases a <;> trivial
      · omega
      · simp [hi, hj]; trivial⟩
    comm := rfl
  }
  hom_refl := fun i => rfl
  hom_comp := fun i j k hij hjk => rfl

private lemma punc1Hom_heq {a₁ b₁ a₂ b₂ : Punc1Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (u : puncCube1.Hom a₁ b₁) (v : puncCube1.Hom a₂ b₂) : HEq u v := by
  subst ha; subst hb
  cases u; cases v; rfl

private lemma dimLe_puncCube1 (j : puncCube1.Obj) :
    DimLe ((underNerveDiagram (CatFunctor.id puncCube1)).obj j) 1 := by
  intro q x
  cases j with
  | s0 =>
    let y : NerveSimplex (CommaCat (CatFunctor.id puncCube1) Punc1Obj.s0) 0 := {
      ob := fun _ => { src := Punc1Obj.s0, hom := ⟨trivial⟩ }
      hom := fun _ _ _ => { u := ⟨trivial⟩, comm := rfl }
      hom_refl := fun _ => rfl
      hom_comp := fun _ _ _ _ _ => rfl
    }
    let α : MonoMap q 0 := {
      toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      mono := fun _ => Nat.le_refl 0
    }
    refine ⟨0, Nat.zero_le 1, α, y, ?_⟩
    apply commaNerveSimplex_ext
    · intro a
      cases h : x.ob a with
      | mk src hom =>
        cases src
        · rfl
        · exact False.elim hom.down
        · exact False.elim hom.down
    · intro a b hab
      have ha : (x.ob a).src = Punc1Obj.s0 := by
        cases h : x.ob a with
        | mk src hom => cases src <;> first | rfl | exact False.elim hom.down
      have hb : (x.ob b).src = Punc1Obj.s0 := by
        cases h : x.ob b with
        | mk src hom => cases src <;> first | rfl | exact False.elim hom.down
      exact punc1Hom_heq ha.symm hb.symm _ _
  | s1 =>
    let y : NerveSimplex (CommaCat (CatFunctor.id puncCube1) Punc1Obj.s1) 0 := {
      ob := fun _ => { src := Punc1Obj.s1, hom := ⟨trivial⟩ }
      hom := fun _ _ _ => { u := ⟨trivial⟩, comm := rfl }
      hom_refl := fun _ => rfl
      hom_comp := fun _ _ _ _ _ => rfl
    }
    let α : MonoMap q 0 := {
      toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      mono := fun _ => Nat.le_refl 0
    }
    refine ⟨0, Nat.zero_le 1, α, y, ?_⟩
    apply commaNerveSimplex_ext
    · intro a
      cases h : x.ob a with
      | mk src hom =>
        cases src
        · exact False.elim hom.down
        · rfl
        · exact False.elim hom.down
    · intro a b hab
      have ha : (x.ob a).src = Punc1Obj.s1 := by
        cases h : x.ob a with
        | mk src hom => cases src <;> first | rfl | exact False.elim hom.down
      have hb : (x.ob b).src = Punc1Obj.s1 := by
        cases h : x.ob b with
        | mk src hom => cases src <;> first | rfl | exact False.elim hom.down
      exact punc1Hom_heq ha.symm hb.symm _ _
  | top =>
    -- Every vertex of x is either (x.ob 0).src or Punc1Obj.top!
    let a0 := (x.ob ⟨0, Nat.zero_lt_succ q⟩).src
    have hall : ∀ i : Fin (q + 1), (x.ob i).src = a0 ∨ (x.ob i).src = Punc1Obj.top := by
      intro i
      have hle := (x.hom ⟨0, Nat.zero_lt_succ q⟩ i (Nat.zero_le i.val)).u.down
      dsimp only [a0]
      cases h1 : (x.ob ⟨0, Nat.zero_lt_succ q⟩).src <;> cases h2 : (x.ob i).src
      all_goals rw [h1, h2] at hle
      all_goals first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim hle
    let α : MonoMap q 1 := {
      toFun := fun i =>
        match (x.ob i).src with
        | Punc1Obj.top => ⟨1, by omega⟩
        | _ => ⟨0, by omega⟩
      mono := fun {i k} hik => by
        have hle := (x.hom i k hik).u.down
        cases h1 : (x.ob i).src <;> cases h2 : (x.ob k).src
        all_goals rw [h1, h2] at hle
        all_goals dsimp only [h1, h2]
        all_goals first | exact Nat.le_refl _ | exact Nat.zero_le _ | exact False.elim hle
    }
    refine ⟨1, Nat.le_refl 1, α, punc1Simp1 a0, ?_⟩
    have hsrc : ∀ i : Fin (q + 1),
        (((nerve (CommaCat (CatFunctor.id puncCube1) Punc1Obj.top)).map α (punc1Simp1 a0)).ob i).src =
        (x.ob i).src := fun i => by
      dsimp only [nerve, punc1Simp1, α]
      rcases hall i with hi | hi
      · rw [hi]; cases a0 <;> rfl
      · rw [hi]; rfl
    apply commaNerveSimplex_ext
    · intro i
      have hi := hsrc i
      cases h1 : ((underNerveDiagram (CatFunctor.id puncCube1)).obj Punc1Obj.top).map α (punc1Simp1 a0) |>.ob i with
      | mk s₁ m₁ =>
        cases h2 : x.ob i with
        | mk s₂ m₂ =>
          dsimp only [underNerveDiagram] at h1
          rw [h1, h2] at hi
          dsimp only at hi
          subst hi
          cases m₁; cases m₂; rfl
    · intro i k hik
      exact punc1Hom_heq (hsrc i) (hsrc k) _ _

private def babySection (b : Bool) : (holim puncCube1 babyDiagram).obj 0 where
  app := fun j =>
    match j with
    | Punc1Obj.s0 => { app := fun _ _ => (), nat := fun _ _ => rfl }
    | Punc1Obj.s1 => { app := fun _ _ => (), nat := fun _ _ => rfl }
    | Punc1Obj.top => {
        app := fun _ p => {
          ob := fun _ => ()
          hom := fun i k hik =>
            match (p.1.ob i).src, (p.1.ob k).src with
            | Punc1Obj.s0, Punc1Obj.top => b
            | _, _ => false
          hom_refl := fun i => by
            cases (p.1.ob i).src <;> rfl
          hom_comp := fun i k l hik hkl => by
            have h1 := (p.1.hom i k hik).u.down
            have h2 := (p.1.hom k l hkl).u.down
            dsimp only [bz2Cat]
            cases hi' : (p.1.ob i).src <;> cases hk' : (p.1.ob k).src <;> cases hl' : (p.1.ob l).src
            all_goals rw [hi', hk'] at h1
            all_goals rw [hk', hl'] at h2
            all_goals first | rfl | exact False.elim h1 | exact False.elim h2 | (cases b <;> rfl)
        }
        nat := fun _ _ => rfl
      }
  nat := fun {x y} f n p => by
    cases x <;> cases y
    · rfl
    · exact False.elim f.down
    · -- s0 -> top: ptToBZ2 vs babySection on commaNervePush
      apply nerveSimplex_ext
      · intro _; rfl
      · intro i k hik
        dsimp only [babyDiagram, ptToBZ2, prodDiagram, underNerveDiagram, commaNervePush]
        have hi : (p.1.ob i).src = Punc1Obj.s0 := by
          cases h : p.1.ob i with
          | mk src hom => cases src <;> first | rfl | exact False.elim hom.down
        have hk : (p.1.ob k).src = Punc1Obj.s0 := by
          cases h : p.1.ob k with
          | mk src hom => cases src <;> first | rfl | exact False.elim hom.down
        rw [hi, hk]
    · exact False.elim f.down
    · rfl
    · -- s1 -> top
      apply nerveSimplex_ext
      · intro _; rfl
      · intro i k hik
        dsimp only [babyDiagram, ptToBZ2, prodDiagram, underNerveDiagram, commaNervePush]
        have hi : (p.1.ob i).src = Punc1Obj.s1 := by
          cases h : p.1.ob i with
          | mk src hom => cases src <;> first | rfl | exact False.elim hom.down
        have hk : (p.1.ob k).src = Punc1Obj.s1 := by
          cases h : p.1.ob k with
          | mk src hom => cases src <;> first | rfl | exact False.elim hom.down
        rw [hi, hk]
    · exact False.elim f.down
    · exact False.elim f.down
    · rfl

private lemma baby_sharpness :
    (∀ j : Punc1Obj, IsStrictlyConnected (babyDiagram.obj j) 0) ∧
    ∃ σ₁ σ₂ : (holim puncCube1 babyDiagram).obj 0,
      σ₁ ≠ σ₂ ∧
      (holimRestr puncCubeIncl babyDiagram).app 0 σ₁ =
        (holimRestr puncCubeIncl babyDiagram).app 0 σ₂ := by
  refine ⟨?_, babySection false, babySection true, ?_, ?_⟩
  · intro j q hq a b
    have hq0 : q = 0 := by omega
    subst hq0
    cases j with
    | s0 => cases a; cases b; rfl
    | s1 => cases a; cases b; rfl
    | top =>
      apply nerveSimplex_ext
      · intro _; rfl
      · intro i k hik
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hi; subst hk
        rw [a.hom_refl, b.hom_refl]
        exact HEq.rfl
  · intro heq
    have h := congrArg
      (fun σ => ((σ.app Punc1Obj.top).app 1
        (punc1Simp1 Punc1Obj.s0, MonoMap.mk (fun _ => ⟨0, Nat.zero_lt_one⟩) (fun _ => Nat.le_refl 0))).hom
        ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
      heq
    exact Bool.false_ne_true h
  · apply simpNatTrans_ext
    intro i m p
    apply nerveSimplex_ext
    · intro _; rfl
    · intro a b hab
      dsimp only [holimRestr, babySection, functorOnSliceNerve, puncCubeIncl]
      exact HEq.rfl

end Part4

end OMA.S_mo_137055

theorem OMA.solution : type_of% @OMA.S_mo_137055.main := by
  open OMA.S_mo_137055 in
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro I J F X
    exact ⟨toNatMap F X, fromNatMap F X,
           fromNat_comp_toNat F X, toNat_comp_fromNat F X, toNat_comp_holimRestr F X⟩
  · exact classical_cofinality
  · exact refined_injective
  · exact refined_bijective
  · intro X hpt hconn
    exact refined_bijective puncCube0 puncCube1 puncCubeIncl X 1 1 0 hpt hconn
      dimLe_puncCube0 dimLe_puncCube1 (Nat.le_refl 1)
  · exact baby_sharpness
