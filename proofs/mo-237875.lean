import OMAStatements.S_mo_237875

namespace OMA.S_mo_237875

/-! ## Helper Lemmas for `CommRingData`, `ModuleData`, and `LinMap` -/

private lemma mod_add_zero {R : CommRingData} (M : ModuleData R) (x : M.carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private lemma mod_add_right_neg {R : CommRingData} (M : ModuleData R) (x : M.carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private lemma mod_add_left_cancel {R : CommRingData} (M : ModuleData R) {a b c : M.carrier}
    (h : M.add a b = M.add a c) : b = c := by
  have h1 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private lemma mod_neg_eq_of_add_eq_zero {R : CommRingData} (M : ModuleData R) {a b : M.carrier}
    (h : M.add a b = M.zero) : b = M.neg a := by
  apply mod_add_left_cancel M (a := a)
  rw [h, mod_add_right_neg]

private lemma mod_neg_zero {R : CommRingData} (M : ModuleData R) : M.neg M.zero = M.zero :=
  (mod_neg_eq_of_add_eq_zero M (M.zero_add M.zero)).symm

private lemma mod_neg_neg {R : CommRingData} (M : ModuleData R) (x : M.carrier) :
    M.neg (M.neg x) = x :=
  (mod_neg_eq_of_add_eq_zero M (M.add_left_neg x)).symm

private lemma mod_neg_add {R : CommRingData} (M : ModuleData R) (x y : M.carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm; apply mod_neg_eq_of_add_eq_zero M
  rw [M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x), M.add_assoc (M.neg x),
      mod_add_right_neg, mod_add_zero, mod_add_right_neg]

private lemma mod_eq_of_sub_eq_zero {R : CommRingData} (M : ModuleData R) {a b : M.carrier}
    (h : M.add a (M.neg b) = M.zero) : a = b := by
  have h1 := congrArg (fun x => M.add x b) h
  rw [M.add_assoc, M.add_left_neg, mod_add_zero, M.zero_add] at h1
  exact h1

private lemma mod_smul_zero {R : CommRingData} (M : ModuleData R) (r : R.carrier) :
    M.smul r M.zero = M.zero := by
  apply mod_add_left_cancel M (a := M.smul r M.zero)
  rw [← M.smul_add, M.zero_add, mod_add_zero]

private lemma mod_zero_smul {R : CommRingData} (M : ModuleData R) (x : M.carrier) :
    M.smul R.zero x = M.zero := by
  apply mod_add_left_cancel M (a := M.smul R.zero x)
  rw [← M.add_smul, R.zero_add, mod_add_zero]

private lemma mod_smul_neg {R : CommRingData} (M : ModuleData R) (r : R.carrier) (x : M.carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply mod_neg_eq_of_add_eq_zero M
  rw [← M.smul_add, mod_add_right_neg, mod_smul_zero]

private lemma linMap_map_zero {R : CommRingData} {M N : ModuleData R} (f : LinMap M N) :
    f.toFun M.zero = N.zero := by
  apply mod_add_left_cancel N (a := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, mod_add_zero]

private lemma linMap_map_neg {R : CommRingData} {M N : ModuleData R} (f : LinMap M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply mod_neg_eq_of_add_eq_zero N
  rw [← f.map_add, mod_add_right_neg, linMap_map_zero]

private lemma linMap_ext {R : CommRingData} {M N : ModuleData R} {f g : LinMap M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; simp only [LinMap.mk.injEq]; funext x; exact h x

/-! ## Conjunct 1: Chain Homotopy Equivalence Implies Quasi-Iso on Grothendieck Trace -/

private lemma che_implies_qis {R : CommRingData} {C D : CochainComplex R}
    {φ : CochainMap C D} (e : ChainHomotopyEquiv C D φ) : IsQuasiIso φ := by
  constructor
  · intro n x hx ⟨z, hz⟩
    have h1 := e.left_inv n x
    unfold IsCocycle at hx
    rw [hx, linMap_map_zero, mod_add_zero, ← hz, ← e.inv.comm n z] at h1
    -- inv(d_D z) - x = d_C (hC n x) ⇒ x = d_C (inv z - hC n x)
    refine ⟨(C.obj n).add ((e.inv.f n).toFun z) ((C.obj n).neg ((e.hC n).toFun x)), ?_⟩
    rw [(C.d n).map_add, linMap_map_neg]
    have h2 := congrArg (fun u => (C.obj (n + 1)).add u ((C.obj (n + 1)).add x ((C.obj (n + 1)).neg ((C.d n).toFun ((e.hC n).toFun x))))) h1
    -- Simpler: from A + (-x) = B, deduce A + (-B) = x
    have hsub : ∀ {M : ModuleData R} {A B X : M.carrier},
        M.add A (M.neg X) = B → M.add A (M.neg B) = X := by
      intro M A B X h
      rw [← h, mod_neg_add, mod_neg_neg, M.add_comm (M.neg A) X, ← M.add_assoc,
          M.add_comm A X, M.add_assoc X, mod_add_right_neg, mod_add_zero]
    exact hsub h1
  · intro n y hy
    refine ⟨(e.inv.f (n + 1)).toFun y, ?_, ?_⟩
    · unfold IsCocycle
      rw [e.inv.comm (n + 1) y, hy, linMap_map_zero]
    · refine ⟨(e.hD n).toFun y, ?_⟩
      have h1 := e.right_inv n y
      unfold IsCocycle at hy
      rw [hy, linMap_map_zero, mod_add_zero] at h1
      exact h1.symm

private def dualHomAux {R : CommRingData} (A : CochainComplex R) (ω : ModuleData R)
    (hA : (n : Int) → LinMap (A.obj (n + 1)) (A.obj n)) {k m : Int} (heq : k + 1 = m) :
    LinMap (homModule R (A.obj k) ω) (homModule R (A.obj m) ω) :=
  heq ▸
  { toFun := fun ψ => compLinMap ψ (hA k)
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl }

private def dual_che_aux {R : CommRingData} {C D : CochainComplex R}
    (ω : ModuleData R) (d : Int) {φ : CochainMap C D} (e : ChainHomotopyEquiv C D φ)
    (dualPhi : CochainMap (dualComplex R D ω d) (dualComplex R C ω d))
    (hdualPhi : ∀ n ψ, (dualPhi.f n).toFun ψ = compLinMap ψ (φ.f (d - n))) :
    ChainHomotopyEquiv (dualComplex R D ω d) (dualComplex R C ω d) dualPhi := by
  let invD : CochainMap (dualComplex R C ω d) (dualComplex R D ω d) :=
    { f := fun n =>
        { toFun := fun ψ => compLinMap ψ (e.inv.f (d - n))
          map_add := fun _ _ => rfl
          map_smul := fun _ _ => rfl }
      comm := fun n ψ => by
        have step : ∀ (k m : Int) (heq : k + 1 = m) (α : LinMap (C.obj m) ω),
            (dualDiffAux D ω heq).toFun (compLinMap α (e.inv.f m)) =
              compLinMap ((dualDiffAux C ω heq).toFun α) (e.inv.f k) := by
          intro k m heq α; subst heq; apply linMap_ext; intro x
          dsimp only [dualDiffAux, compLinMap]; rw [e.inv.comm k x]
        exact step (d - (n + 1)) (d - n) (by omega) ψ }
  let hDual (A : CochainComplex R) (hA : (n : Int) → LinMap (A.obj (n + 1)) (A.obj n))
      (n : Int) : LinMap (homModule R (A.obj (d - (n + 1))) ω) (homModule R (A.obj (d - n)) ω) :=
    dualHomAux A ω hA (show d - (n + 1) + 1 = d - n by omega)
  refine ⟨invD, hDual D e.hD, hDual C e.hC, ?_, ?_⟩
  · intro n ψ
    apply linMap_ext; intro y
    have hstep : ∀ (k m p : Int) (h1 : k + 1 = m) (h2 : m + 1 = p)
        (α : LinMap (D.obj m) ω) (z : (D.obj m).carrier),
        ω.add (α.toFun ((φ.f m).toFun ((e.inv.f m).toFun z))) (ω.neg (α.toFun z)) =
        ω.add (((dualDiffAux D ω h2).toFun ((dualHomAux D ω e.hD h2).toFun α)).toFun z)
              (((dualHomAux D ω e.hD h1).toFun ((dualDiffAux D ω h1).toFun α)).toFun z) := by
      intro k m p h1 h2 α z
      subst h1; subst h2
      dsimp only [dualDiffAux, dualHomAux, compLinMap]
      rw [← linMap_map_neg, ← α.map_add, e.right_inv k z, α.map_add, ω.add_comm]
    change ω.add (((invD.f (n + 1)).toFun ((dualPhi.f (n + 1)).toFun ψ)).toFun y) (ω.neg (ψ.toFun y)) =
      ω.add (((dualDiffAux D ω (show d - (n + 1) + 1 = d - n by omega)).toFun ((dualHomAux D ω e.hD _).toFun ψ)).toFun y)
            (((dualHomAux D ω e.hD (show d - (n + 1 + 1) + 1 = d - (n + 1) by omega)).toFun ((dualDiffAux D ω _).toFun ψ)).toFun y)
    rw [hdualPhi (n + 1) ψ]
    exact hstep (d - (n + 1 + 1)) (d - (n + 1)) (d - n) (by omega) (by omega) ψ y
  · intro n ψ
    apply linMap_ext; intro x
    have hstep : ∀ (k m p : Int) (h1 : k + 1 = m) (h2 : m + 1 = p)
        (α : LinMap (C.obj m) ω) (z : (C.obj m).carrier),
        ω.add (α.toFun ((e.inv.f m).toFun ((φ.f m).toFun z))) (ω.neg (α.toFun z)) =
        ω.add (((dualDiffAux C ω h2).toFun ((dualHomAux C ω e.hC h2).toFun α)).toFun z)
              (((dualHomAux C ω e.hC h1).toFun ((dualDiffAux C ω h1).toFun α)).toFun z) := by
      intro k m p h1 h2 α z
      subst h1; subst h2
      dsimp only [dualDiffAux, dualHomAux, compLinMap]
      rw [← linMap_map_neg, ← α.map_add, e.left_inv k z, α.map_add, ω.add_comm]
    change ω.add (((dualPhi.f (n + 1)).toFun ((invD.f (n + 1)).toFun ψ)).toFun x) (ω.neg (ψ.toFun x)) =
      ω.add (((dualDiffAux C ω (show d - (n + 1) + 1 = d - n by omega)).toFun ((dualHomAux C ω e.hC _).toFun ψ)).toFun x)
            (((dualHomAux C ω e.hC (show d - (n + 1 + 1) + 1 = d - (n + 1) by omega)).toFun ((dualDiffAux C ω _).toFun ψ)).toFun x)
    rw [hdualPhi (n + 1) _]
    exact hstep (d - (n + 1 + 1)) (d - (n + 1)) (d - n) (by omega) (by omega) ψ x

private lemma part1 (R : CommRingData) (C : CochainComplex R) (ω : ModuleData R) (d : Int)
    (pullback : CochainMap (concentratedZero R (regModule R)) C)
    (he : Nonempty (ChainHomotopyEquiv (concentratedZero R (regModule R)) C pullback)) :
    IsQuasiIso (grothendieckTraceMap R C ω d pullback) := by
  rcases he with ⟨e⟩
  exact che_implies_qis (dual_che_aux ω d e (grothendieckTraceMap R C ω d pullback) (fun _ _ => rfl))

/-! ## Conjunct 2: Injectivity & Faithfulness Equivalence -/

/-- Kernel submodule `{ x : M // g x = 0 }`. -/
private def kerModule {R : CommRingData} {M N : ModuleData R} (g : LinMap M N) : ModuleData R where
  carrier := { x : M.carrier // g.toFun x = N.zero }
  zero := ⟨M.zero, linMap_map_zero g⟩
  add := fun x y => ⟨M.add x.1 y.1, by rw [g.map_add, x.2, y.2, N.zero_add]⟩
  neg := fun x => ⟨M.neg x.1, by rw [linMap_map_neg, x.2, mod_neg_zero]⟩
  smul := fun r x => ⟨M.smul r x.1, by rw [g.map_smul, x.2, mod_smul_zero]⟩
  add_assoc := fun _ _ _ => Subtype.ext (M.add_assoc _ _ _)
  zero_add := fun _ => Subtype.ext (M.zero_add _)
  add_comm := fun _ _ => Subtype.ext (M.add_comm _ _)
  add_left_neg := fun _ => Subtype.ext (M.add_left_neg _)
  one_smul := fun _ => Subtype.ext (M.one_smul _)
  mul_smul := fun r s _ => Subtype.ext (M.mul_smul r s _)
  smul_add := fun r _ _ => Subtype.ext (M.smul_add r _ _)
  add_smul := fun r s _ => Subtype.ext (M.add_smul r s _)

private def kerIncl {R : CommRingData} {M N : ModuleData R} (g : LinMap M N) :
    LinMap (kerModule g) M where
  toFun := fun x => x.1
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Helper: `dualDiffAux` in terms of `compLinMap`. -/
private lemma dualDiffAux_eq {R : CommRingData} (C : CochainComplex R) (ω : ModuleData R)
    {k m : Int} (heq : k + 1 = m) (ψ : LinMap (C.obj m) ω) (x : (C.obj k).carrier) :
    ((dualDiffAux C ω heq).toFun ψ).toFun x = ψ.toFun (heq ▸ (C.d k).toFun x) := by
  subst heq; rfl

private lemma part2 (R : CommRingData) (C : CochainComplex R) (ω : ModuleData R) (d : Int)
    (pullback : CochainMap (concentratedZero R (regModule R)) C)
    (hinj : IsInjectiveDualizing R ω)
    (hfaith : IsFaithfulDualizing R ω) :
    IsQuasiIso (grothendieckTraceMap R C ω d pullback) ↔ IsQuasiIso pullback := by
  let D := concentratedZero R (regModule R)
  let tr := grothendieckTraceMap R C ω d pullback
  -- Helper: IsCocycle on dualComplex at (n + 1) ↔ ψ vanishes on im(d_{d - (n + 2)})
  have hcoc_dual : ∀ (A : CochainComplex R) (n : Int) (ψ : ((dualComplex R A ω d).obj (n + 1)).carrier),
      IsCocycle (dualComplex R A ω d) (n + 1) ψ ↔
      ∀ (k : Int) (heq : k + 1 = d - (n + 1)) (z : (A.obj k).carrier),
        ψ.toFun (heq ▸ (A.d k).toFun z) = ω.zero := by
    intro A n ψ
    constructor
    · intro hψ k heq z
      have hk : k = d - (n + 1 + 1) := by omega
      subst hk
      let ψ' : LinMap (A.obj (d - (n + 1))) ω := ψ
      have h1 : ((dualDiffAux A ω (show d - (n + 1 + 1) + 1 = d - (n + 1) by omega)).toFun ψ').toFun z = ω.zero :=
        congrArg (fun f : LinMap (A.obj (d - (n + 1 + 1))) ω => f.toFun z) hψ
      rw [dualDiffAux_eq] at h1
      exact h1
    · intro h
      apply linMap_ext; intro z
      let ψ' : LinMap (A.obj (d - (n + 1))) ω := ψ
      change ((dualDiffAux A ω (show d - (n + 1 + 1) + 1 = d - (n + 1) by omega)).toFun ψ').toFun z = ω.zero
      rw [dualDiffAux_eq]
      exact h (d - (n + 1 + 1)) (by omega) z
  -- Helper: IsCoboundaryAtSucc on dualComplex at n ↔ ∃ η : A_{d - n} → ω, η ∘ d_{d - (n + 1)} = ψ
  have hcob_dual : ∀ (A : CochainComplex R) (n : Int) (ψ : ((dualComplex R A ω d).obj (n + 1)).carrier),
      IsCoboundaryAtSucc (dualComplex R A ω d) n ψ ↔
      ∃ η : LinMap (A.obj (d - (n + 1) + 1)) ω, ∀ y, η.toFun ((A.d (d - (n + 1))).toFun y) = ψ.toFun y := by
    intro A n ψ
    have heq : d - (n + 1) + 1 = d - n := by omega
    constructor
    · rintro ⟨η, hη⟩
      let η' : LinMap (A.obj (d - n)) ω := η
      refine ⟨heq ▸ η', fun y => ?_⟩
      have h1 : ((dualDiffAux A ω heq).toFun η').toFun y = ψ.toFun y :=
        congrArg (fun f : LinMap (A.obj (d - (n + 1))) ω => f.toFun y) hη
      rw [dualDiffAux_eq] at h1
      have h2 : ∀ (m : Int) (h : d - (n + 1) + 1 = m) (α : LinMap (A.obj m) ω),
          (h ▸ α : LinMap (A.obj (d - (n + 1) + 1)) ω).toFun ((A.d (d - (n + 1))).toFun y) =
            α.toFun (h ▸ (A.d (d - (n + 1))).toFun y) := by
        intro m h α; subst h; rfl
      rw [h2 (d - n) heq η']; exact h1
    · rintro ⟨η, hη⟩
      let η' : LinMap (A.obj (d - n)) ω := heq.symm ▸ η
      refine ⟨η', ?_⟩
      apply linMap_ext; intro y
      change ((dualDiffAux A ω heq).toFun η').toFun y = ψ.toFun y
      rw [dualDiffAux_eq]
      have h2 : ∀ (m : Int) (h : d - (n + 1) + 1 = m) (α : LinMap (A.obj (d - (n + 1) + 1)) ω),
          (h.symm ▸ α : LinMap (A.obj m) ω).toFun (h ▸ (A.d (d - (n + 1))).toFun y) =
            α.toFun ((A.d (d - (n + 1))).toFun y) := by
        intro m h α; subst h; rfl
      rw [h2 (d - n) heq η]; exact hη y
  constructor
  · -- tr is QIS → pullback is QIS
    rintro ⟨htr_inj, htr_surj⟩
    constructor
    · -- Injectivity on H^{k+1}(D)
      intro k y hy ⟨z, hz⟩
      -- By contradiction using IsFaithfulDualizing on d_{D, k}
      by_cases hcb : IsCoboundaryAtSucc D k y
      · exact hcb
      · rcases hfaith (D.obj k) (D.obj (k + 1)) (D.d k) y hcb with ⟨θ, hθ0, hθy⟩
        let n : Int := d - (k + 1) - 1
        have hdn : d - (n + 1) = k + 1 := by omega
        let θ' : ((dualComplex R D ω d).obj (n + 1)).carrier := (hdn.symm ▸ θ : LinMap (D.obj (d - (n + 1))) ω)
        have hθ'_coc : IsCocycle (dualComplex R D ω d) (n + 1) θ' := by
          rw [hcoc_dual]; intro m hm w
          have hmk : m = k := by omega
          subst m
          have hstep : ∀ (p : Int) (h : k + 1 = p) (α : LinMap (D.obj (k + 1)) ω),
              (h ▸ α : LinMap (D.obj p) ω).toFun (h ▸ (D.d k).toFun w) = α.toFun ((D.d k).toFun w) := by
            intro p h α; subst h; rfl
          dsimp only [θ']
          have hstep' : (hdn.symm ▸ θ : LinMap (D.obj (d - (n + 1))) ω).toFun (hm ▸ (D.d k).toFun w) =
              θ.toFun ((D.d k).toFun w) := hstep (d - (n + 1)) hdn.symm θ
          rw [hstep']; exact hθ0 w
        rcases htr_surj n θ' hθ'_coc with ⟨ψ', hψ'_coc, hψ'_cob⟩
        rw [hcob_dual] at hψ'_cob
        rcases hψ'_cob with ⟨η', hη'⟩
        -- Transport ψ', η' back to k + 1
        let ψ : LinMap (C.obj (k + 1)) ω := hdn ▸ ψ'
        have hψ_z : ψ.toFun ((C.d k).toFun z) = ω.zero := by
          rw [hcoc_dual] at hψ'_coc
          have h1 := hψ'_coc k hdn.symm z
          have hstep : ∀ (p : Int) (h : p = k + 1) (α : LinMap (C.obj p) ω),
              (h ▸ α : LinMap (C.obj (k + 1)) ω).toFun ((C.d k).toFun z) =
                α.toFun (h.symm ▸ (C.d k).toFun z) := by
            intro p h α; subst h; rfl
          rw [hstep (d - (n + 1)) hdn ψ']; exact h1
        have heval : ω.add (ψ.toFun ((pullback.f (k + 1)).toFun y)) (ω.neg (θ.toFun y)) = ω.zero := by
          have hstep : ∀ (p : Int) (h : p = k + 1)
              (α : LinMap (C.obj p) ω) (β : LinMap (D.obj (p + 1)) ω)
              (hβ : ∀ u, β.toFun ((D.d p).toFun u) = ω.add (α.toFun ((pullback.f p).toFun u)) (ω.neg ((h.symm ▸ θ : LinMap (D.obj p) ω).toFun u))),
              ω.add ((h ▸ α : LinMap (C.obj (k + 1)) ω).toFun ((pullback.f (k + 1)).toFun y)) (ω.neg (θ.toFun y)) = ω.zero := by
            intro p h α β hβ; subst h
            have h1 := hβ y
            rw [hy, linMap_map_zero] at h1
            exact h1.symm
          exact hstep (d - (n + 1)) hdn ψ' η' hη'
        rw [← hz, hψ_z, ω.zero_add] at heval
        have hθy0 : θ.toFun y = ω.zero := by
          have h := congrArg ω.neg heval
          rw [mod_neg_neg, mod_neg_zero] at h; exact h
        exact (hθy hθy0).elim
    · -- Surjectivity on H^{k+1}(D)
      intro k x hx
      -- Consider g : C_k × ker(d_{D, k+1}) → C_{k+1} sending (z, y) ↦ d_{C, k} z + pullback(y)
      let g : LinMap (prodModule (C.obj k) (kerModule (D.d (k + 1)))) (C.obj (k + 1)) :=
        { toFun := fun p => (C.obj (k + 1)).add ((C.d k).toFun p.1) ((pullback.f (k + 1)).toFun p.2.1)
          map_add := fun p q => by
            dsimp only [prodModule, kerModule]
            rw [(C.d k).map_add, (pullback.f (k + 1)).map_add]
            rw [(C.obj (k + 1)).add_assoc, ← (C.obj (k + 1)).add_assoc ((C.d k).toFun q.1),
                (C.obj (k + 1)).add_comm ((C.d k).toFun q.1), (C.obj (k + 1)).add_assoc,
                ← (C.obj (k + 1)).add_assoc]
          map_smul := fun r p => by
            dsimp only [prodModule, kerModule]
            rw [(C.d k).map_smul, (pullback.f (k + 1)).map_smul, (C.obj (k + 1)).smul_add] }
      by_cases him : ∃ p, g.toFun p = x
      · rcases him with ⟨⟨z, ⟨y, hy⟩⟩, hgx⟩
        refine ⟨y, hy, (C.obj k).neg z, ?_⟩
        rw [linMap_map_neg, ← hgx]
        dsimp only [g]
        rw [mod_neg_add, (C.obj (k + 1)).add_comm ((C.obj (k + 1)).neg ((C.d k).toFun z)),
            ← (C.obj (k + 1)).add_assoc, mod_add_right_neg, (C.obj (k + 1)).zero_add]
      · rcases hfaith _ _ g x him with ⟨ψ, hψg, hψx⟩
        let n : Int := d - (k + 1) - 1
        have hdn : d - (n + 1) = k + 1 := by omega
        let ψ' : ((dualComplex R C ω d).obj (n + 1)).carrier := (hdn.symm ▸ ψ : LinMap (C.obj (d - (n + 1))) ω)
        have hψ'_coc : IsCocycle (dualComplex R C ω d) (n + 1) ψ' := by
          rw [hcoc_dual]; intro m hm z
          have hmk : m = k := by omega
          subst m
          have hstep : ∀ (p : Int) (h : k + 1 = p) (α : LinMap (C.obj (k + 1)) ω),
              (h ▸ α : LinMap (C.obj p) ω).toFun (h ▸ (C.d k).toFun z) = α.toFun ((C.d k).toFun z) := by
            intro p h α; subst h; rfl
          dsimp only [ψ']
          have h1 := hψg (z, (kerModule (D.d (k + 1))).zero)
          dsimp only [g, kerModule] at h1
          rw [linMap_map_zero, mod_add_zero] at h1
          rw [hstep (d - (n + 1)) hdn.symm ψ]; exact h1
        have hψ'_pull : IsCoboundaryAtSucc (dualComplex R D ω d) n ((tr.f (n + 1)).toFun ψ') := by
          rw [hcob_dual]
          -- Show (ψ' ∘ pullback) vanishes on ker(D.d (d - (n + 1)))
          have hker : ∀ y : (kerModule (D.d (d - (n + 1)))).carrier,
              ((tr.f (n + 1)).toFun ψ').toFun y.1 = ω.zero := by
            intro ⟨y, hy⟩
            have hstep : ∀ (p : Int) (h : p = k + 1) (u : (D.obj p).carrier) (hu : (D.d p).toFun u = (D.obj (p + 1)).zero),
                (h.symm ▸ ψ : LinMap (C.obj p) ω).toFun ((pullback.f p).toFun u) = ω.zero := by
              intro p h u hu; subst h
              have h1 := hψg ((C.obj k).zero, ⟨u, hu⟩)
              dsimp only [g] at h1
              rw [linMap_map_zero, (C.obj (k + 1)).zero_add] at h1
              exact h1
            exact hstep (d - (n + 1)) hdn y hy
          exact hinj (kerModule (D.d (d - (n + 1)))) (D.obj (d - (n + 1))) (D.obj (d - (n + 1) + 1))
            (kerIncl (D.d (d - (n + 1)))) (D.d (d - (n + 1)))
            (fun y => y.2) (fun y hy => ⟨⟨y, hy⟩, rfl⟩)
            ((tr.f (n + 1)).toFun ψ') hker
        have hψ'_cob : IsCoboundaryAtSucc (dualComplex R C ω d) n ψ' := htr_inj n ψ' hψ'_coc hψ'_pull
        rw [hcob_dual] at hψ'_cob
        rcases hψ'_cob with ⟨α, hα⟩
        have hψx0 : ψ.toFun x = ω.zero := by
          have hstep : ∀ (p : Int) (h : p = k + 1) (β : LinMap (C.obj (p + 1)) ω)
              (hβ : ∀ u, β.toFun ((C.d p).toFun u) = (h.symm ▸ ψ : LinMap (C.obj p) ω).toFun u),
              ψ.toFun x = ω.zero := by
            intro p h β hβ; subst h
            have h1 := hβ x
            rw [hx, linMap_map_zero] at h1
            exact h1.symm
          exact hstep (d - (n + 1)) hdn α hα
        exact (hψx hψx0).elim
  · -- pullback is QIS → tr is QIS
    rintro ⟨hp_inj, hp_surj⟩
    constructor
    · -- Injectivity on H^{n+1}(dual C)
      intro n ψ hψ_coc hψ_cob
      rw [hcoc_dual] at hψ_coc
      rw [hcob_dual] at hψ_cob ⊢
      rcases hψ_cob with ⟨η, hη⟩
      let m := d - (n + 1)
      apply hinj (kerModule (C.d m)) (C.obj m) (C.obj (m + 1)) (kerIncl (C.d m)) (C.d m)
        (fun x => x.2) (fun x hx => ⟨⟨x, hx⟩, rfl⟩) ψ
      intro ⟨x, hx⟩
      have hm : (m - 1) + 1 = m := by omega
      have hx' : IsCocycle C ((m - 1) + 1) (hm.symm ▸ x) := by
        have hstep : ∀ (p : Int) (h : p = m) (u : (C.obj m).carrier),
            (C.d m).toFun u = (C.obj (m + 1)).zero → IsCocycle C p (h.symm ▸ u) := by
          intro p h u hu; subst h; exact hu
        exact hstep ((m - 1) + 1) hm x hx
      rcases hp_surj (m - 1) (hm.symm ▸ x) hx' with ⟨y, hy, z, hz⟩
      -- pullback(y) - x = d_{C, m-1} z ⇒ ψ(x) = ψ(pullback y) - ψ(d z) = η(d_D y) - 0 = 0
      have hstep : ∀ (k m' : Int) (h : k + 1 = m')
          (ψ' : LinMap (C.obj m') ω)
          (hψ' : ∀ z : (C.obj k).carrier, ψ'.toFun (h ▸ (C.d k).toFun z) = ω.zero)
          (η' : LinMap (D.obj (m' + 1)) ω)
          (hη' : ∀ y : (D.obj m').carrier, η'.toFun ((D.d m').toFun y) = ψ'.toFun ((pullback.f m').toFun y))
          (x' : (C.obj m').carrier) (y : (D.obj (k + 1)).carrier)
          (hy : IsCocycle D (k + 1) y) (z : (C.obj k).carrier)
          (hz : (C.d k).toFun z = (C.obj (k + 1)).add ((pullback.f (k + 1)).toFun y) ((C.obj (k + 1)).neg (h.symm ▸ x'))),
          ψ'.toFun x' = ω.zero := by
        intro k m' h ψ' hψ' η' hη' x' y hy z hz; subst h
        have h1 := congrArg ψ'.toFun hz
        have hdz : ψ'.toFun ((C.d k).toFun z) = ω.zero := hψ' z
        rw [hdz, ψ'.map_add, linMap_map_neg] at h1
        have hpy : ψ'.toFun ((pullback.f (k + 1)).toFun y) = ω.zero := by
          have h2 := hη' y
          rw [hy, linMap_map_zero] at h2
          exact h2.symm
        rw [hpy, ω.zero_add] at h1
        have h3 := congrArg ω.neg h1
        rw [mod_neg_zero, mod_neg_neg] at h3
        exact h3.symm
      exact hstep (m - 1) m hm ψ (hψ_coc (m - 1) hm) η hη x y hy z hz
    · -- Surjectivity on H^{n+1}(dual C)
      intro n θ hθ_coc
      rw [hcoc_dual] at hθ_coc
      let m := d - (n + 1)
      have hm : (m - 1) + 1 = m := by omega
      -- g : C_{m-1} × ker(d_{D, m}) → C_m sending (z, y) ↦ (hm ▸ d_{C, m-1} z) + pullback(y)
      let g : LinMap (prodModule (C.obj (m - 1)) (kerModule (D.d m))) (C.obj m) :=
        { toFun := fun p => (C.obj m).add (hm ▸ (C.d (m - 1)).toFun p.1) ((pullback.f m).toFun p.2.1)
          map_add := fun p q => by
            have hstep : ∀ (k m' : Int) (h : k + 1 = m') (z1 z2 : (C.obj k).carrier) (y1 y2 : (D.obj m').carrier),
                (C.obj m').add (h ▸ (C.d k).toFun ((C.obj k).add z1 z2)) ((pullback.f m').toFun ((D.obj m').add y1 y2)) =
                (C.obj m').add ((C.obj m').add (h ▸ (C.d k).toFun z1) ((pullback.f m').toFun y1))
                              ((C.obj m').add (h ▸ (C.d k).toFun z2) ((pullback.f m').toFun y2)) := by
              intro k m' h z1 z2 y1 y2; subst h
              rw [(C.d k).map_add, (pullback.f (k + 1)).map_add,
                  (C.obj (k + 1)).add_assoc, ← (C.obj (k + 1)).add_assoc ((C.d k).toFun z2),
                  (C.obj (k + 1)).add_comm ((C.d k).toFun z2), (C.obj (k + 1)).add_assoc,
                  ← (C.obj (k + 1)).add_assoc]
            exact hstep (m - 1) m hm p.1 q.1 p.2.1 q.2.1
          map_smul := fun r p => by
            have hstep : ∀ (k m' : Int) (h : k + 1 = m') (z : (C.obj k).carrier) (y : (D.obj m').carrier),
                (C.obj m').add (h ▸ (C.d k).toFun ((C.obj k).smul r z)) ((pullback.f m').toFun ((D.obj m').smul r y)) =
                (C.obj m').smul r ((C.obj m').add (h ▸ (C.d k).toFun z) ((pullback.f m').toFun y)) := by
              intro k m' h z y; subst h
              rw [(C.d k).map_smul, (pullback.f (k + 1)).map_smul, (C.obj (k + 1)).smul_add]
            exact hstep (m - 1) m hm p.1 p.2.1 }
      let ψM : LinMap (prodModule (C.obj (m - 1)) (kerModule (D.d m))) ω :=
        { toFun := fun p => θ.toFun p.2.1
          map_add := fun p q => θ.map_add p.2.1 q.2.1
          map_smul := fun r p => θ.map_smul r p.2.1 }
      have hψM_ker : ∀ p : (kerModule g).carrier, ψM.toFun p.1 = ω.zero := by
        rintro ⟨⟨z, ⟨y, hy⟩⟩, hgp⟩
        dsimp only [ψM]
        have hstep' : ∀ (k m' : Int) (h : k + 1 = m')
            (θ' : LinMap (D.obj m') ω)
            (hθ' : ∀ (w : (D.obj k).carrier), θ'.toFun (h ▸ (D.d k).toFun w) = ω.zero)
            (z : (C.obj k).carrier) (y : (D.obj m').carrier)
            (hy : (D.d m').toFun y = (D.obj (m' + 1)).zero)
            (hgp : (C.obj m').add (h ▸ (C.d k).toFun z) ((pullback.f m').toFun y) = (C.obj m').zero),
            θ'.toFun y = ω.zero := by
          intro k m' h θ' hθ' z y hy hgp; subst h
          have hpy : (pullback.f (k + 1)).toFun y = (C.d k).toFun ((C.obj k).neg z) := by
            rw [linMap_map_neg]
            exact mod_neg_eq_of_add_eq_zero (C.obj (k + 1)) hgp
          rcases hp_inj k y hy ⟨(C.obj k).neg z, hpy.symm⟩ with ⟨w, hw⟩
          rw [← hw]
          exact hθ' w
        exact hstep' (m - 1) m hm θ (hθ_coc (m - 1) hm) z y hy hgp
      rcases hinj (kerModule g) _ (C.obj m) (kerIncl g) g
          (fun p => p.2) (fun p hp => ⟨⟨p, hp⟩, rfl⟩) ψM hψM_ker with ⟨ψ, hψ⟩
      let ψ' : ((dualComplex R C ω d).obj (n + 1)).carrier := ψ
      refine ⟨ψ', ?_, ?_⟩
      · rw [hcoc_dual]; intro k hk z
        have hkm : k = m - 1 := by omega
        subst k
        have h1 := hψ (z, (kerModule (D.d m)).zero)
        dsimp only [g, ψM, kerModule] at h1
        rw [linMap_map_zero (pullback.f m), mod_add_zero, linMap_map_zero θ] at h1
        exact h1
      · rw [hcob_dual]
        apply hinj (kerModule (D.d m)) (D.obj m) (D.obj (m + 1)) (kerIncl (D.d m)) (D.d m)
          (fun y => y.2) (fun y hy => ⟨⟨y, hy⟩, rfl⟩)
          ((homModule R (D.obj m) ω).add ((tr.f (n + 1)).toFun ψ') ((homModule R (D.obj m) ω).neg θ))
        intro ⟨y, hy⟩
        have h1 := hψ ((C.obj (m - 1)).zero, ⟨y, hy⟩)
        dsimp only [g, ψM] at h1
        have hz0 : hm ▸ (C.d (m - 1)).toFun (C.obj (m - 1)).zero = (C.obj m).zero := by
          have hstep : ∀ (k m' : Int) (h : k + 1 = m'), h ▸ (C.d k).toFun (C.obj k).zero = (C.obj m').zero := by
            intro k m' h; subst h; exact linMap_map_zero (C.d k)
          exact hstep (m - 1) m hm
        rw [hz0, (C.obj m).zero_add] at h1
        change ω.add (ψ.toFun ((pullback.f m).toFun y)) (ω.neg (θ.toFun y)) = ω.zero
        rw [h1, mod_add_right_neg]

/-! ## Conjunct 3: Triviality over `Z / 1 Z` -/

private lemma zmod1_module_eq_zero (M : ModuleData (zmodRing 1 (Nat.le_refl 1))) (x : M.carrier) :
    x = M.zero := by
  have h10 : (zmodRing 1 (Nat.le_refl 1)).one = (zmodRing 1 (Nat.le_refl 1)).zero := rfl
  rw [← M.one_smul x, h10, mod_zero_smul]

private lemma part3 (C : CochainComplex (zmodRing 1 (Nat.le_refl 1)))
    (ω : ModuleData (zmodRing 1 (Nat.le_refl 1))) (d : Int)
    (pullback : CochainMap (concentratedZero (zmodRing 1 (Nat.le_refl 1))
      (regModule (zmodRing 1 (Nat.le_refl 1)))) C) :
    IsQuasiIso (grothendieckTraceMap (zmodRing 1 (Nat.le_refl 1)) C ω d pullback) := by
  let D1 := dualComplex (zmodRing 1 (Nat.le_refl 1)) C ω d
  let D2 := dualComplex (zmodRing 1 (Nat.le_refl 1))
    (concentratedZero (zmodRing 1 (Nat.le_refl 1)) (regModule (zmodRing 1 (Nat.le_refl 1)))) ω d
  constructor
  · intro n x _ _
    refine ⟨(D1.obj n).zero, ?_⟩
    rw [zmod1_module_eq_zero (D1.obj (n + 1)) x, zmod1_module_eq_zero (D1.obj (n + 1)) ((D1.d n).toFun (D1.obj n).zero)]
  · intro n y _
    refine ⟨(D1.obj (n + 1)).zero, ?_, (D2.obj n).zero, ?_⟩
    · exact zmod1_module_eq_zero (D1.obj (n + 1 + 1)) _
    · rw [zmod1_module_eq_zero (D2.obj (n + 1)) ((D2.d n).toFun (D2.obj n).zero),
          zmod1_module_eq_zero (D2.obj (n + 1)) ((D2.obj (n + 1)).add _ _)]

/-! ## Conjuncts 4 & 5: Cyclic `Z / m Z`-Modules -/

private lemma part4 (m d : Nat) (hm : m ≥ 1) (hd : d ≥ 1) (hdvd : d ∣ m)
    (φ : LinMap (zmodCyclicModule m d hm hd hdvd) (regModule (zmodRing m hm))) :
    ∃ c : (zmodRing m hm).carrier,
      ∀ x : (zmodCyclicModule m d hm hd hdvd).carrier,
        φ.toFun x = ⟨(c.val * ((m / d) * x.val)) % m, Nat.mod_lt _ hm⟩ := by
  rcases hdvd with ⟨k, rfl⟩
  have hmk : d * k / d = k := Nat.mul_div_cancel_left k hd
  have hk_pos : k ≥ 1 := by
    cases k with
    | zero => simp at hm
    | succ k' => exact Nat.succ_le_succ (Nat.zero_le _)
  let e1 : (zmodCyclicModule (d * k) d hm hd (Nat.dvd_mul_right d k)).carrier := ⟨1 % d, Nat.mod_lt 1 hd⟩
  let y := φ.toFun e1
  -- Show k ∣ y.val via d • e1 = 0
  have hd_smul : (zmodCyclicModule (d * k) d hm hd (Nat.dvd_mul_right d k)).smul
      ⟨d % (d * k), Nat.mod_lt _ hm⟩ e1 = ⟨0, hd⟩ := by
    apply Fin.ext
    dsimp only [zmodCyclicModule, e1]
    have h1 : (d % (d * k)) % d = 0 := by
      rw [Nat.mod_mod_of_dvd d (Nat.dvd_mul_right d k), Nat.mod_self]
    rw [Nat.mul_mod, h1, Nat.zero_mul, Nat.zero_mod]
  have hdy : (regModule (zmodRing (d * k) hm)).smul ⟨d % (d * k), Nat.mod_lt _ hm⟩ y = ⟨0, hm⟩ :=
    (φ.map_smul _ _).symm.trans ((congrArg φ.toFun hd_smul).trans (linMap_map_zero φ))
  have hdy_val := congrArg Fin.val hdy
  dsimp only [regModule, zmodRing] at hdy_val
  rw [Nat.mod_mul_mod] at hdy_val
  have hdvd_dy : d * k ∣ d * y.val := Nat.dvd_of_mod_eq_zero hdy_val
  have hky : k ∣ y.val := by
    rcases hdvd_dy with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h1 : d * y.val = d * (k * q) := by rw [hq, Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hd h1
  rcases hky with ⟨q, hq⟩
  refine ⟨⟨q % (d * k), Nat.mod_lt _ hm⟩, fun x => ?_⟩
  have hx_eq : x = (zmodCyclicModule (d * k) d hm hd (Nat.dvd_mul_right d k)).smul
      ⟨x.val % (d * k), Nat.mod_lt _ hm⟩ e1 := by
    apply Fin.ext; dsimp only [zmodCyclicModule, e1]
    have h1 : (x.val % (d * k)) % d = x.val % d := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right d k)
    rw [Nat.mul_mod, h1, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one, Nat.mod_eq_of_lt x.isLt]
  have hφx : φ.toFun x = (regModule (zmodRing (d * k) hm)).smul ⟨x.val % (d * k), Nat.mod_lt _ hm⟩ y :=
    (congrArg φ.toFun hx_eq).trans (φ.map_smul _ _)
  rw [hφx]
  apply Fin.ext
  dsimp only [regModule, zmodRing]
  rw [hmk]
  change ((x.val % (d * k)) * y.val) % (d * k) = ((q % (d * k)) * (k * x.val)) % (d * k)
  rw [Nat.mod_mul_mod, Nat.mod_mul_mod, hq]
  congr 1
  rw [Nat.mul_comm x.val (k * q), Nat.mul_assoc, Nat.mul_comm q x.val, ← Nat.mul_assoc, Nat.mul_comm (k * x.val) q]

private lemma part5 (m d : Nat) (hm : m ≥ 1) (hd : d ≥ 1) (hdvd : d ∣ m)
    (x : (zmodCyclicModule m d hm hd hdvd).carrier)
    (hx : x ≠ (zmodCyclicModule m d hm hd hdvd).zero) :
    ∃ ψ : LinMap (zmodCyclicModule m d hm hd hdvd) (regModule (zmodRing m hm)),
      ψ.toFun x ≠ (zmodRing m hm).zero := by
  rcases hdvd with ⟨k, rfl⟩
  let ψ : LinMap (zmodCyclicModule (d * k) d hm hd (Nat.dvd_mul_right d k)) (regModule (zmodRing (d * k) hm)) :=
    { toFun := fun y => ⟨(k * y.val) % (d * k), Nat.mod_lt _ hm⟩
      map_add := fun a b => by
        apply Fin.ext; dsimp only [zmodCyclicModule, regModule, zmodRing]
        have h1 : k * ((a.val + b.val) % d) % (d * k) = (k * (a.val + b.val)) % (d * k) := by
          have hdiv := Nat.div_add_mod (a.val + b.val) d
          have hmul : k * (a.val + b.val) = (a.val + b.val) / d * (d * k) + k * ((a.val + b.val) % d) := by
            calc k * (a.val + b.val) = k * (d * ((a.val + b.val) / d) + (a.val + b.val) % d) := by rw [Nat.div_add_mod]
              _ = k * (d * ((a.val + b.val) / d)) + k * ((a.val + b.val) % d) := Nat.mul_add _ _ _
              _ = (a.val + b.val) / d * (d * k) + k * ((a.val + b.val) % d) := by
                congr 1; rw [← Nat.mul_assoc, Nat.mul_comm k d, Nat.mul_comm (d * k)]
          rw [hmul, Nat.mul_add_mod_self_right]
        rw [h1, Nat.mul_add, Nat.add_mod]
      map_smul := fun r a => by
        apply Fin.ext; dsimp only [zmodCyclicModule, regModule, zmodRing]
        have h1 : k * ((r.val * a.val) % d) % (d * k) = (k * (r.val * a.val)) % (d * k) := by
          have hmul : k * (r.val * a.val) = (r.val * a.val) / d * (d * k) + k * ((r.val * a.val) % d) := by
            calc k * (r.val * a.val) = k * (d * ((r.val * a.val) / d) + (r.val * a.val) % d) := by rw [Nat.div_add_mod]
              _ = k * (d * ((r.val * a.val) / d)) + k * ((r.val * a.val) % d) := Nat.mul_add _ _ _
              _ = (r.val * a.val) / d * (d * k) + k * ((r.val * a.val) % d) := by
                congr 1; rw [← Nat.mul_assoc, Nat.mul_comm k d, Nat.mul_comm (d * k)]
          rw [hmul, Nat.mul_add_mod_self_right]
        rw [h1, Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_comm k r.val, Nat.mul_assoc] }
  refine ⟨ψ, ?_⟩
  intro h0
  have hval := congrArg Fin.val h0
  dsimp only [ψ, zmodRing] at hval
  have hk_pos : k ≥ 1 := by
    cases k with
    | zero => simp at hm
    | succ k' => exact Nat.succ_le_succ (Nat.zero_le _)
  have hlt : k * x.val < d * k := by
    rw [Nat.mul_comm d k]
    exact Nat.mul_lt_mul_of_pos_left x.isLt hk_pos
  rw [Nat.mod_eq_of_lt hlt] at hval
  have hx0 : x.val = 0 := by
    cases h : x.val with
    | zero => rfl
    | succ x' =>
      rw [h] at hval
      have hpos : 0 < k * (x' + 1) := Nat.mul_pos hk_pos (Nat.succ_pos x')
      omega
  exact hx (Fin.ext hx0)

/-! ## Conjunct 6: Blowup of `A^2_R` Chain Homotopy Equivalence -/

private lemma r_mul_zero (R : CommRingData) (r : R.carrier) : R.mul r R.zero = R.zero :=
  mod_smul_zero (regModule R) r

private lemma r_neg_zero (R : CommRingData) : R.neg R.zero = R.zero :=
  mod_neg_zero (regModule R)

private lemma r_add_zero (R : CommRingData) (a : R.carrier) : R.add a R.zero = a :=
  mod_add_zero (regModule R) a

private lemma r_add_right_neg (R : CommRingData) (a : R.carrier) : R.add a (R.neg a) = R.zero :=
  mod_add_right_neg (regModule R) a

private lemma r_mul_neg (R : CommRingData) (r a : R.carrier) : R.mul r (R.neg a) = R.neg (R.mul r a) :=
  mod_smul_neg (regModule R) r a

private lemma part6 (R : CommRingData) :
    Nonempty (ChainHomotopyEquiv (concentratedZero R (affinePlaneModule R))
      (blowupA2Cech R) (blowupA2Pullback R)) := by
  let inv0 : LinMap (prodModule (blowupU0 R) (blowupU1 R)) (affinePlaneModule R) :=
    { toFun := fun p =>
        ⟨fun a b => if 0 ≤ b ∧ b ≤ (a : Int) then p.1.val a b else R.zero,
         fun a b h => by dsimp only; rw [if_neg h]⟩
      map_add := fun p q => Subtype.ext (funext fun a => funext fun b => by
        dsimp only [prodModule, affinePlaneModule, blowupU0, chartModule]
        by_cases h : 0 ≤ b ∧ b ≤ (a : Int)
        · rw [if_pos h, if_pos h, if_pos h]
        · rw [if_neg h, if_neg h, if_neg h, R.zero_add])
      map_smul := fun r p => Subtype.ext (funext fun a => funext fun b => by
        dsimp only [prodModule, affinePlaneModule, blowupU0, chartModule]
        by_cases h : 0 ≤ b ∧ b ≤ (a : Int)
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h, r_mul_zero]) }
  let inv : CochainMap (blowupA2Cech R) (concentratedZero R (affinePlaneModule R)) :=
    { f := fun n => match n with
        | Int.ofNat 0 => inv0
        | _ => zeroLinMap _ _
      comm := fun n _ => by
        match n with
        | Int.ofNat 0 => rfl
        | Int.ofNat (_ + 1) => rfl
        | Int.negSucc 0 =>
          apply Subtype.ext; funext a; funext b
          change R.zero = if 0 ≤ b ∧ b ≤ (a : Int) then R.zero else R.zero
          by_cases h : 0 ≤ b ∧ b ≤ (a : Int) <;> simp [h]
        | Int.negSucc (_ + 1) => rfl }
  let hD0 : LinMap (blowupU01 R) (prodModule (blowupU0 R) (blowupU1 R)) :=
    { toFun := fun h =>
        (⟨fun a b => if (a : Int) < b then R.neg (h.val a b) else R.zero,
          fun a b hb => by dsimp only; rw [if_neg (by omega)]⟩,
         ⟨fun a b => if b ≤ (a : Int) then h.val a b else R.zero,
          fun a b hb => by dsimp only; rw [if_neg hb]⟩)
      map_add := fun h1 h2 => Prod.ext
        (Subtype.ext (funext fun a => funext fun b => by
          dsimp only [prodModule, blowupU01, blowupU0, blowupU1, chartModule]
          by_cases h : (a : Int) < b
          · rw [if_pos h, if_pos h, if_pos h]; exact mod_neg_add (regModule R) _ _
          · rw [if_neg h, if_neg h, if_neg h, R.zero_add]))
        (Subtype.ext (funext fun a => funext fun b => by
          dsimp only [prodModule, blowupU01, blowupU0, blowupU1, chartModule]
          by_cases h : b ≤ (a : Int)
          · rw [if_pos h, if_pos h, if_pos h]
          · rw [if_neg h, if_neg h, if_neg h, R.zero_add]))
      map_smul := fun r h => Prod.ext
        (Subtype.ext (funext fun a => funext fun b => by
          dsimp only [prodModule, blowupU01, blowupU0, blowupU1, chartModule]
          by_cases hlt : (a : Int) < b
          · rw [if_pos hlt, if_pos hlt]; exact (r_mul_neg R r _).symm
          · rw [if_neg hlt, if_neg hlt, r_mul_zero]))
        (Subtype.ext (funext fun a => funext fun b => by
          dsimp only [prodModule, blowupU01, blowupU0, blowupU1, chartModule]
          by_cases hle : b ≤ (a : Int)
          · rw [if_pos hle, if_pos hle]
          · rw [if_neg hle, if_neg hle, r_mul_zero])) }
  let hD : (n : Int) → LinMap ((blowupA2Cech R).obj (n + 1)) ((blowupA2Cech R).obj n) := fun n =>
    match n with
    | Int.ofNat 0 => hD0
    | _ => zeroLinMap _ _
  refine ⟨⟨inv, fun _ => zeroLinMap _ _, hD, ?_, ?_⟩⟩
  · -- left_inv
    intro n x
    match n with
    | Int.negSucc 0 =>
      apply Subtype.ext; funext a; funext b
      change R.add (if 0 ≤ b ∧ b ≤ (a : Int) then x.val a b else R.zero) (R.neg (x.val a b)) = R.add R.zero R.zero
      by_cases h : 0 ≤ b ∧ b ≤ (a : Int)
      · rw [if_pos h, r_add_right_neg, R.zero_add]
      · rw [if_neg h, x.property a b h, r_neg_zero, R.zero_add]
    | Int.ofNat _ => rfl
    | Int.negSucc (_ + 1) => rfl
  · -- right_inv
    intro n y
    match n with
    | Int.negSucc 0 =>
      apply Prod.ext <;> apply Subtype.ext <;> funext a <;> funext b
      · change R.add (if 0 ≤ b ∧ b ≤ (a : Int) then y.1.val a b else R.zero) (R.neg (y.1.val a b)) =
          R.add R.zero (if (a : Int) < b then R.neg (R.add (y.1.val a b) (R.neg (y.2.val a b))) else R.zero)
        rw [R.zero_add]
        by_cases h1 : 0 ≤ b ∧ b ≤ (a : Int)
        · rw [if_pos h1, if_neg (by omega), r_add_right_neg]
        · rw [if_neg h1, R.zero_add]
          by_cases h2 : (a : Int) < b
          · rw [if_pos h2, y.2.property a b (by omega), r_neg_zero, r_add_zero]
          · rw [if_neg h2, y.1.property a b (by omega), r_neg_zero]
      · change R.add (if 0 ≤ b ∧ b ≤ (a : Int) then y.1.val a b else R.zero) (R.neg (y.2.val a b)) =
          R.add R.zero (if b ≤ (a : Int) then R.add (y.1.val a b) (R.neg (y.2.val a b)) else R.zero)
        rw [R.zero_add]
        by_cases h1 : 0 ≤ b ∧ b ≤ (a : Int)
        · rw [if_pos h1, if_pos h1.2]
        · rw [if_neg h1, R.zero_add]
          by_cases h2 : b ≤ (a : Int)
          · rw [if_pos h2, y.1.property a b (by omega), R.zero_add]
          · rw [if_neg h2, y.2.property a b h2, r_neg_zero]
    | Int.ofNat 0 =>
      apply Subtype.ext; funext a; funext b
      change R.add R.zero (R.neg (y.val a b)) =
        R.add (R.add (if (a : Int) < b then R.neg (y.val a b) else R.zero)
                     (R.neg (if b ≤ (a : Int) then y.val a b else R.zero))) R.zero
      rw [R.zero_add, r_add_zero]
      by_cases h : (a : Int) < b
      · rw [if_pos h, if_neg (by omega), r_neg_zero, r_add_zero]
      · rw [if_neg h, if_pos (by omega), R.zero_add]
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc (_ + 1) => rfl

/-! ## Conjunct 7: `P^2(-3)` Obstruction Counterexample -/

private lemma part7 (R : CommRingData) (d : Int) (hne : R.one ≠ R.zero) :
    ¬ IsQuasiIso (grothendieckTraceMap R (gorensteinObstructionComplex R)
        (regModule R) d (gorensteinObstructionPullback R)) := by
  intro ⟨htr_inj, _⟩
  let n : Int := d - 3
  have hdn : d - (n + 1) = 2 := by omega
  -- ψ : p2C2 R → R evaluating at (-1, -1)
  let ψ2 : LinMap (p2C2 R) (regModule R) :=
    { toFun := fun f => f.val (-1) (-1)
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  let ψ : LinMap ((gorensteinObstructionComplex R).obj (d - (n + 1))) (regModule R) :=
    hdn.symm ▸ ψ2
  -- ψ is a cocycle at n + 1 = d - 2
  have hψ_coc : IsCocycle (dualComplex R (gorensteinObstructionComplex R) (regModule R) d) (n + 1) ψ := by
    apply linMap_ext; intro p
    have hstep : ∀ (k m : Int) (hk : k = 1) (hm : m = 2) (hkm : k + 1 = m)
        (z : ((gorensteinObstructionComplex R).obj k).carrier),
        ((dualDiffAux (gorensteinObstructionComplex R) (regModule R) hkm).toFun (hm.symm ▸ ψ2)).toFun z = R.zero := by
      intro k m hk hm hkm z; subst hk; subst hm
      change R.add (z.1.val (-1) (-1)) (R.add (R.neg (z.2.1.val (-1) (-1))) (z.2.2.val (-1) (-1))) = R.zero
      have hz1 : z.1.val (-1) (-1) = R.zero := z.1.property (-1) (-1) (by omega)
      have hz2 : z.2.1.val (-1) (-1) = R.zero := z.2.1.property (-1) (-1) (by omega)
      have hz3 : z.2.2.val (-1) (-1) = R.zero := z.2.2.property (-1) (-1) (by omega)
      rw [hz1, hz2, hz3, r_neg_zero, R.zero_add, R.zero_add]
    exact hstep (d - (n + 1 + 1)) (d - (n + 1)) (by omega) hdn (by omega) p
  -- tr(ψ) = 0 is a coboundary
  have htr_zero : IsCoboundaryAtSucc
      (dualComplex R (concentratedZero R (regModule R)) (regModule R) d) n
      (((grothendieckTraceMap R (gorensteinObstructionComplex R) (regModule R) d
        (gorensteinObstructionPullback R)).f (n + 1)).toFun ψ) := by
    refine ⟨zeroLinMap _ _, ?_⟩
    apply linMap_ext; intro u
    have hstep : ∀ (m : Int) (hm : m = 2) (u : ((concentratedZero R (regModule R)).obj m).carrier),
        ((dualDiffAux (concentratedZero R (regModule R)) (regModule R) (show m + 1 = m + 1 from rfl)).toFun
          (zeroLinMap _ _)).toFun u =
        (hm.symm ▸ ψ2 : LinMap ((gorensteinObstructionComplex R).obj m) (regModule R)).toFun
          ((gorensteinObstructionPullback R).f m |>.toFun u) := by
      intro m hm u; subst hm
      dsimp only [dualDiffAux, compLinMap, zeroLinMap, gorensteinObstructionPullback, ψ2, p2C2, p2ChartModule]
      rfl
    have heq1 : d - (n + 1) + 1 = d - n := by omega
    have hL : ((dualDiffAux (concentratedZero R (regModule R)) (regModule R) heq1).toFun (zeroLinMap _ _)).toFun u = R.zero := by
      rw [dualDiffAux_eq]
      have h0 : ∀ (k : Int) (x : ((concentratedZero R (regModule R)).obj k).carrier),
          (zeroLinMap ((concentratedZero R (regModule R)).obj k) (regModule R)).toFun x = R.zero := fun _ _ => rfl
      exact h0 _ _
    have hR : (((grothendieckTraceMap R (gorensteinObstructionComplex R) (regModule R) d
        (gorensteinObstructionPullback R)).f (n + 1)).toFun ψ).toFun u = R.zero := by
      have hstep' : ∀ (m : Int) (hm : m = 2) (u : ((concentratedZero R (regModule R)).obj m).carrier),
          (hm.symm ▸ ψ2 : LinMap ((gorensteinObstructionComplex R).obj m) (regModule R)).toFun
            ((gorensteinObstructionPullback R).f m |>.toFun u) = R.zero := by
        intro m hm u; subst hm; rfl
      change (hdn.symm ▸ ψ2 : LinMap ((gorensteinObstructionComplex R).obj (d - (n + 1))) (regModule R)).toFun
        ((gorensteinObstructionPullback R).f (d - (n + 1)) |>.toFun u) = R.zero
      exact hstep' (d - (n + 1)) hdn u
    exact hL.trans hR.symm
  -- Hence ψ is a coboundary, so ψ = 0
  rcases htr_inj n ψ hψ_coc htr_zero with ⟨η, hη⟩
  -- Evaluate at f0 = δ_{(-1, -1)}
  let f0 : (p2C2 R).carrier := ⟨fun a b => if a = -1 ∧ b = -1 then R.one else R.zero, fun _ _ h => (h trivial).elim⟩
  have hstep2 : ∀ (m p : Int) (hm : m = 2) (hp : p = 3) (hmp : m + 1 = p)
      (α : LinMap ((gorensteinObstructionComplex R).obj p) (regModule R)),
      ((dualDiffAux (gorensteinObstructionComplex R) (regModule R) hmp).toFun α).toFun (hm.symm ▸ f0) = R.zero := by
    intro m p hm hp hmp α; subst hm; subst hp
    dsimp only [dualDiffAux, compLinMap, gorensteinObstructionComplex, zeroLinMap]
    exact linMap_map_zero α
  let f0' : ((gorensteinObstructionComplex R).obj (d - (n + 1))).carrier := hdn.symm ▸ f0
  let η' : LinMap ((gorensteinObstructionComplex R).obj (d - n)) (regModule R) := η
  have h1 : ((dualDiffAux (gorensteinObstructionComplex R) (regModule R) (show d - (n + 1) + 1 = d - n by omega)).toFun η').toFun f0' =
      ψ.toFun f0' :=
    congrArg (fun f : LinMap ((gorensteinObstructionComplex R).obj (d - (n + 1))) (regModule R) => f.toFun f0') hη
  have hL := hstep2 (d - (n + 1)) (d - n) hdn (by omega) (by omega) η'
  have hR : ψ.toFun (hdn.symm ▸ f0) = R.one := by
    have h3 : ∀ (m : Int) (hm : m = 2), (hm.symm ▸ ψ2 : LinMap ((gorensteinObstructionComplex R).obj m) (regModule R)).toFun (hm.symm ▸ f0) = R.one := by
      intro m hm; subst hm; rfl
    exact h3 (d - (n + 1)) hdn
  rw [hL, hR] at h1
  exact hne h1.symm

/-! ## Conjunct 8: Nontriviality of `Z` and `Z / m Z` (`m ≥ 2`) -/

private lemma part8 :
    intRing.one ≠ intRing.zero ∧
    ∀ (m : Nat) (hm : m ≥ 2),
      (zmodRing m (Nat.le_trans (by decide : 1 ≤ 2) hm)).one ≠
      (zmodRing m (Nat.le_trans (by decide : 1 ≤ 2) hm)).zero := by
  refine ⟨(fun h => by injection h with h1; cases h1), fun m hm h => ?_⟩
  have hval := congrArg Fin.val h
  dsimp only [zmodRing] at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  omega

end OMA.S_mo_237875

theorem OMA.solution : type_of% @OMA.S_mo_237875.main :=
  ⟨OMA.S_mo_237875.part1, OMA.S_mo_237875.part2, OMA.S_mo_237875.part3,
   OMA.S_mo_237875.part4, OMA.S_mo_237875.part5, OMA.S_mo_237875.part6,
   OMA.S_mo_237875.part7, OMA.S_mo_237875.part8⟩
