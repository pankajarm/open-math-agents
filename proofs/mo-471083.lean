import OMAStatements.S_mo_471083

namespace OMA.S_mo_471083

/-! ## Helper Lemmas on `Grp`, `KField`, `KAlg`, and `finSum` -/

private lemma grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  have h := G.one_mul (G.inv G.one)
  rw [G.mul_inv] at h
  exact h.symm

private lemma grp_inv_inv (G : Grp) (g : G.Carrier) : G.inv (G.inv g) = g := by
  have h1 : G.mul (G.inv (G.inv g)) (G.mul (G.inv g) g) = G.inv (G.inv g) := by
    rw [G.inv_mul, G.mul_one]
  rw [← G.mul_assoc, G.inv_mul, G.one_mul] at h1
  exact h1.symm

private lemma grp_inv_mul (G : Grp) (g h : G.Carrier) :
    G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := by
  have h1 : G.mul (G.inv (G.mul g h)) (G.mul g h) = G.one := G.inv_mul _
  have h2 : G.mul (G.mul (G.inv (G.mul g h)) (G.mul g h)) (G.mul (G.inv h) (G.inv g)) =
      G.mul (G.inv h) (G.inv g) := by
    rw [h1, G.one_mul]
  rw [G.mul_assoc, G.mul_assoc g h, ← G.mul_assoc h (G.inv h), G.mul_inv, G.one_mul,
      G.mul_inv, G.mul_one] at h2
  exact h2

private lemma groupSheaf_map_inv {C : Site} (G : GroupSheaf C) {U V : C.Obj}
    (f : C.Hom U V) (g : (G.obj V).Carrier) :
    G.map f ((G.obj V).inv g) = (G.obj U).inv (G.map f g) := by
  have h1 : (G.obj U).mul (G.map f ((G.obj V).inv g)) (G.map f g) = (G.obj U).one := by
    rw [← G.map_mul, (G.obj V).inv_mul, G.map_one]
  have h2 : (G.obj U).mul ((G.obj U).mul (G.map f ((G.obj V).inv g)) (G.map f g))
      ((G.obj U).inv (G.map f g)) = (G.obj U).inv (G.map f g) := by
    rw [h1, (G.obj U).one_mul]
  rw [(G.obj U).mul_assoc, (G.obj U).mul_inv, (G.obj U).mul_one] at h2
  exact h2

private lemma alg_add_zero {k : KField} (R : KAlg k) (x : R.Carrier) :
    R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private lemma alg_mul_zero {k : KField} (R : KAlg k) (x : R.Carrier) :
    R.mul x R.zero = R.zero := by
  have h1 : R.add (R.mul x R.zero) (R.mul x R.zero) = R.mul x R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 : R.add (R.add (R.mul x R.zero) (R.mul x R.zero)) (R.neg (R.mul x R.zero)) =
      R.add (R.mul x R.zero) (R.neg (R.mul x R.zero)) := congrArg (fun z => R.add z _) h1
  rw [R.add_assoc, R.add_neg, alg_add_zero] at h2
  exact h2

private lemma alg_zero_mul {k : KField} (R : KAlg k) (x : R.Carrier) :
    R.mul R.zero x = R.zero := by
  rw [R.mul_comm, alg_mul_zero]

private lemma alg_mul_one {k : KField} (R : KAlg k) (x : R.Carrier) :
    R.mul x R.one = x := by
  rw [R.mul_comm, R.one_mul]

private lemma alg_right_distrib {k : KField} (R : KAlg k) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma alg_mul_smul_right {k : KField} (R : KAlg k) (a : k.Carrier) (x y : R.Carrier) :
    R.mul x (R.smul a y) = R.smul a (R.mul x y) := by
  rw [R.mul_comm, R.smul_mul_assoc, R.mul_comm]

private lemma field_add_zero (k : KField) (x : k.Carrier) : k.add x k.zero = x := by
  rw [k.add_comm, k.zero_add]

private lemma field_mul_zero (k : KField) (x : k.Carrier) : k.mul x k.zero = k.zero :=
  alg_mul_zero (selfKAlg k) x

private lemma field_zero_mul (k : KField) (x : k.Carrier) : k.mul k.zero x = k.zero :=
  alg_zero_mul (selfKAlg k) x

private lemma vect_add_zero {k : KField} (V : VectSpace k) (x : V.Carrier) :
    V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private lemma vect_zero_smul {k : KField} (V : VectSpace k) (x : V.Carrier) :
    V.smul k.zero x = V.zero := by
  have h1 : V.add (V.smul k.zero x) (V.smul k.zero x) = V.smul k.zero x := by
    rw [← V.add_smul, k.zero_add]
  have h2 := congrArg (fun z => V.add z (V.neg (V.smul k.zero x))) h1
  rw [V.add_assoc, V.add_neg, vect_add_zero] at h2
  exact h2

private lemma vect_smul_zero {k : KField} (V : VectSpace k) (a : k.Carrier) :
    V.smul a V.zero = V.zero := by
  have h1 : V.add (V.smul a V.zero) (V.smul a V.zero) = V.smul a V.zero := by
    rw [← V.smul_add, V.zero_add]
  have h2 := congrArg (fun z => V.add z (V.neg (V.smul a V.zero))) h1
  rw [V.add_assoc, V.add_neg, vect_add_zero] at h2
  exact h2

private lemma finSum_add {k : KField} (R : KAlg k) :
    ∀ {n : Nat} (f g : Fin n → R.Carrier),
      finSum R (fun i => R.add (f i) (g i)) = R.add (finSum R f) (finSum R g)
  | 0, _, _ => (R.zero_add R.zero).symm
  | m + 1, f, g => by
    simp only [finSum]
    rw [finSum_add R (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [R.add_assoc, R.add_assoc]
    congr 1
    rw [← R.add_assoc (finSum R (fun i => g i.castSucc)), R.add_comm (finSum R (fun i => g i.castSucc)),
        R.add_assoc]

private lemma finSum_mul_left {k : KField} (R : KAlg k) (r : R.Carrier) :
    ∀ {n : Nat} (f : Fin n → R.Carrier),
      finSum R (fun i => R.mul r (f i)) = R.mul r (finSum R f)
  | 0, _ => (alg_mul_zero R r).symm
  | m + 1, f => by
    simp only [finSum]
    rw [finSum_mul_left R r (fun i => f i.castSucc), R.left_distrib]

private lemma finSum_mul_right {k : KField} (R : KAlg k) (r : R.Carrier) :
    ∀ {n : Nat} (f : Fin n → R.Carrier),
      finSum R (fun i => R.mul (f i) r) = R.mul (finSum R f) r
  | 0, _ => (alg_zero_mul R r).symm
  | m + 1, f => by
    simp only [finSum]
    rw [finSum_mul_right R r (fun i => f i.castSucc), alg_right_distrib]

private lemma finSum_smul {k : KField} (R : KAlg k) (a : k.Carrier) :
    ∀ {n : Nat} (f : Fin n → R.Carrier),
      finSum R (fun i => R.smul a (f i)) = R.smul a (finSum R f)
  | 0, _ => (vect_smul_zero (algVect k R) a).symm
  | m + 1, f => by
    simp only [finSum]
    rw [finSum_smul R a (fun i => f i.castSucc), R.smul_add]

private lemma finSum_zero {k : KField} (R : KAlg k) :
    ∀ {n : Nat} (f : Fin n → R.Carrier), (∀ i, f i = R.zero) → finSum R f = R.zero
  | 0, _, _ => rfl
  | m + 1, f, hf => by
    simp only [finSum]
    rw [finSum_zero R (fun i => f i.castSucc) (fun i => hf i.castSucc), hf _, R.zero_add]

private lemma finSum_swap {k : KField} (R : KAlg k) :
    ∀ {m n : Nat} (f : Fin m → Fin n → R.Carrier),
      finSum R (fun i => finSum R (fun j => f i j)) =
      finSum R (fun j => finSum R (fun i => f i j))
  | 0, _, _ => (finSum_zero R _ (fun _ => rfl)).symm
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_swap R (fun i j => f i.castSucc j), ← finSum_add]

private lemma finSum_kron_left {k : KField} (R : KAlg k) :
    ∀ {n : Nat} (i : Fin n) (v : Fin n → R.Carrier),
      finSum R (fun r => R.mul (kron R i r) (v r)) = v i
  | 0, i, _ => Fin.elim0 i
  | m + 1, i, v => by
    simp only [finSum]
    by_cases hi : i = ⟨m, Nat.lt_succ_self m⟩
    · subst hi
      have h0 : finSum R (fun r : Fin m => R.mul (kron R ⟨m, Nat.lt_succ_self m⟩ r.castSucc) (v r.castSucc)) = R.zero := by
        apply finSum_zero
        intro r
        have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ r.castSucc := by
          intro heq
          have hval : m = r.val := congrArg Fin.val heq
          have := r.isLt
          omega
        simp only [kron, if_neg hne, alg_zero_mul]
      rw [h0, R.zero_add]
      simp only [kron, ↓reduceIte, R.one_mul]
    · have hilt : i.val < m := by
        have := i.isLt
        have hne : i.val ≠ m := fun h => hi (Fin.ext h)
        omega
      let i' : Fin m := ⟨i.val, hilt⟩
      have hi_eq : i = i'.castSucc := Fin.ext rfl
      rw [hi_eq]
      have hne : i'.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h => hi (hi_eq.trans h)
      simp only [kron, if_neg hne, alg_zero_mul, alg_add_zero]
      have hcongr : (fun r : Fin m => R.mul (if i'.castSucc = r.castSucc then R.one else R.zero) (v r.castSucc)) =
          (fun r : Fin m => R.mul (kron R i' r) (v r.castSucc)) := by
        funext r
        have hiff : i'.castSucc = r.castSucc ↔ i' = r :=
          ⟨fun h => Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) h), fun h => congrArg Fin.castSucc h⟩
        by_cases hr : i' = r
        · simp [kron, hr]
        · simp [kron, hr, mt hiff.mp hr]
      rw [hcongr]
      exact finSum_kron_left R i' (fun r => v r.castSucc)

private lemma algSheaf_map_finSum {k : KField} {C : Site} (O : AlgSheaf k C)
    {U V : C.Obj} (f : C.Hom U V) :
    ∀ {n : Nat} (g : Fin n → (O.obj V).Carrier),
      O.map f (finSum (O.obj V) g) = finSum (O.obj U) (fun i => O.map f (g i))
  | 0, _ => by
    have h1 : O.map f (O.obj V).zero = (O.obj U).zero := by
      have h := O.map_add f (O.obj V).zero (O.obj V).zero
      rw [(O.obj V).zero_add] at h
      have h2 := congrArg (fun z => (O.obj U).add z ((O.obj U).neg (O.map f (O.obj V).zero))) h
      rw [(O.obj U).add_assoc, (O.obj U).add_neg, alg_add_zero] at h2
      exact h2.symm
    exact h1
  | m + 1, g => by
    simp only [finSum]
    rw [O.map_add, algSheaf_map_finSum O f (fun i => g i.castSucc)]

/-! ## Part 1: Equivalence `VectSheaf k (stackSite C G) ≃ EquivSheaf k C G` -/

private def toEquivObj {k : KField} {C : Site} {G : GroupSheaf C}
    (F : VectSheaf k (stackSite C G)) : EquivSheaf k C G where
  base :=
    { obj := F.obj
      map := fun {U _} f x => F.map (f, (G.obj U).one) x
      map_id := fun U x => F.map_id U x
      map_comp := fun {U V _} g f x => by
        have h := F.map_comp (g, (G.obj V).one) (f, (G.obj U).one) x
        change F.map (C.comp g f, (G.obj U).mul (G.map f (G.obj V).one) (G.obj U).one) x = _ at h
        rw [G.map_one, (G.obj U).one_mul] at h
        exact h
      map_add := fun {U _} f x y => F.map_add (f, (G.obj U).one) x y
      map_smul := fun {U _} f a x => F.map_smul (f, (G.obj U).one) a x
      sheaf := fun U c s hmatch => by
        apply F.sheaf U c s
        intro (i : C.CoverIdx c) (j : C.CoverIdx c) (W : C.Obj)
          (g : C.Hom W (C.coverObj c i) × (G.obj W).Carrier)
          (h : C.Hom W (C.coverObj c j) × (G.obj W).Carrier) hcomm
        rcases g with ⟨g1, g2⟩
        rcases h with ⟨h1, h2⟩
        have hcomm1 : C.comp (C.coverMap c i) g1 = C.comp (C.coverMap c j) h1 :=
          congrArg Prod.fst hcomm
        have hcomm2 : g2 = h2 := by
          have h2' : (G.obj W).mul (G.map g1 (G.obj (C.coverObj c i)).one) g2 =
                     (G.obj W).mul (G.map h1 (G.obj (C.coverObj c j)).one) h2 :=
            congrArg Prod.snd hcomm
          rw [G.map_one, G.map_one, (G.obj W).one_mul, (G.obj W).one_mul] at h2'
          exact h2'
        subst hcomm2
        have hsplit1 : (g1, g2) = (stackSite C G).comp (g1, (G.obj W).one) (C.id W, g2) :=
          Prod.ext (C.comp_id g1).symm (by
            change g2 = (G.obj W).mul (G.map (C.id W) (G.obj W).one) g2
            rw [G.map_one, (G.obj W).one_mul])
        have hsplit2 : (h1, g2) = (stackSite C G).comp (h1, (G.obj W).one) (C.id W, g2) :=
          Prod.ext (C.comp_id h1).symm (by
            change g2 = (G.obj W).mul (G.map (C.id W) (G.obj W).one) g2
            rw [G.map_one, (G.obj W).one_mul])
        have hF1 : F.map (g1, g2) (s i) = F.map (C.id W, g2) (F.map (g1, (G.obj W).one) (s i)) :=
          (congrArg (fun p => F.map p (s i)) hsplit1).trans (F.map_comp (g1, (G.obj W).one) (C.id W, g2) (s i))
        have hF2 : F.map (h1, g2) (s j) = F.map (C.id W, g2) (F.map (h1, (G.obj W).one) (s j)) :=
          (congrArg (fun p => F.map p (s j)) hsplit2).trans (F.map_comp (h1, (G.obj W).one) (C.id W, g2) (s j))
        exact hF1.trans ((congrArg (F.map (C.id W, g2)) (hmatch i j W g1 h1 hcomm1)).trans hF2.symm) }
  act := fun U g x => F.map (C.id U, (G.obj U).inv g) x
  act_one := fun U x => by
    rw [grp_inv_one]
    exact F.map_id U x
  act_mul := fun U g h x => by
    rw [grp_inv_mul]
    have hcomp : (C.id U, (G.obj U).mul ((G.obj U).inv h) ((G.obj U).inv g)) =
        (stackSite C G).comp (C.id U, (G.obj U).inv h) (C.id U, (G.obj U).inv g) := by
      change _ = (C.comp (C.id U) (C.id U), (G.obj U).mul (G.map (C.id U) ((G.obj U).inv h)) ((G.obj U).inv g))
      rw [C.id_comp, G.map_id]
    exact (congrArg (fun p => F.map p x) hcomp).trans (F.map_comp (C.id U, (G.obj U).inv h) (C.id U, (G.obj U).inv g) x)
  act_add := fun U g x y => F.map_add (C.id U, (G.obj U).inv g) x y
  act_smul := fun U g a x => F.map_smul (C.id U, (G.obj U).inv g) a x
  act_nat := fun {U V} f g x => by
    have hcomp : (stackSite C G).comp (C.id V, (G.obj V).inv g) (f, (G.obj U).one) =
        (stackSite C G).comp (f, (G.obj U).one) (C.id U, (G.obj U).inv (G.map f g)) := by
      change (C.comp (C.id V) f, (G.obj U).mul (G.map f ((G.obj V).inv g)) (G.obj U).one) =
             (C.comp f (C.id U), (G.obj U).mul (G.map (C.id U) (G.obj U).one) ((G.obj U).inv (G.map f g)))
      rw [C.id_comp, C.comp_id, G.map_one, (G.obj U).mul_one, (G.obj U).one_mul, groupSheaf_map_inv]
    exact (F.map_comp (C.id V, (G.obj V).inv g) (f, (G.obj U).one) x).symm.trans
      ((congrArg (fun p => F.map p x) hcomp).trans
        (F.map_comp (f, (G.obj U).one) (C.id U, (G.obj U).inv (G.map f g)) x))

private def toStackObj {k : KField} {C : Site} {G : GroupSheaf C}
    (E : EquivSheaf k C G) : VectSheaf k (stackSite C G) where
  obj := E.base.obj
  map := fun {U _} p x => E.act U ((G.obj U).inv p.2) (E.base.map p.1 x)
  map_id := fun (U : C.Obj) x => by
    change E.act U ((G.obj U).inv (G.obj U).one) (E.base.map (C.id U) x) = x
    rw [grp_inv_one, E.base.map_id, E.act_one]
  map_comp := fun {U V W : C.Obj} p2 p1 x => by
    rcases p2 with ⟨f2, g2⟩
    rcases p1 with ⟨f1, g1⟩
    change E.act U ((G.obj U).inv ((G.obj U).mul (G.map f1 g2) g1)) (E.base.map (C.comp f2 f1) x) =
           E.act U ((G.obj U).inv g1) (E.base.map f1 (E.act V ((G.obj V).inv g2) (E.base.map f2 x)))
    rw [grp_inv_mul, E.base.map_comp, E.act_mul, E.act_nat, groupSheaf_map_inv]
  map_add := fun {U V : C.Obj} p x y => by
    rw [E.base.map_add, E.act_add]
  map_smul := fun {U V : C.Obj} p a x => by
    rw [E.base.map_smul, E.act_smul]
  sheaf := fun U c s hmatch => by
    have hmatchC : ∀ (i j : C.CoverIdx c) (W : C.Obj)
        (g : C.Hom W (C.coverObj c i)) (h : C.Hom W (C.coverObj c j)),
        C.comp (C.coverMap c i) g = C.comp (C.coverMap c j) h →
        E.base.map g (s i) = E.base.map h (s j) := by
      intro i j W g h hcomm
      have hst := hmatch i j W (g, (G.obj W).one) (h, (G.obj W).one) (by
        change (C.comp (C.coverMap c i) g, (G.obj W).mul (G.map g (G.obj _).one) (G.obj W).one) =
               (C.comp (C.coverMap c j) h, (G.obj W).mul (G.map h (G.obj _).one) (G.obj W).one)
        rw [hcomm, G.map_one, G.map_one])
      change E.act W ((G.obj W).inv (G.obj W).one) (E.base.map g (s i)) =
             E.act W ((G.obj W).inv (G.obj W).one) (E.base.map h (s j)) at hst
      rw [grp_inv_one, E.act_one, E.act_one] at hst
      exact hst
    rcases E.base.sheaf U c s hmatchC with ⟨x, hx, huniq⟩
    refine ⟨x, fun i => ?_, fun y hy => huniq y (fun i => ?_)⟩
    · change E.act _ ((G.obj _).inv (G.obj _).one) (E.base.map (C.coverMap c i) x) = s i
      rw [grp_inv_one, E.act_one]
      exact hx i
    · have hyi := hy i
      change E.act _ ((G.obj _).inv (G.obj _).one) (E.base.map (C.coverMap c i) y) = s i at hyi
      rw [grp_inv_one, E.act_one] at hyi
      exact hyi

private def toEquivHom {k : KField} {C : Site} {G : GroupSheaf C}
    {F1 F2 : VectSheaf k (stackSite C G)} (φ : VectSheafHom F1 F2) :
    EquivSheafHom (toEquivObj F1) (toEquivObj F2) where
  toBase :=
    { app := φ.app
      app_add := φ.app_add
      app_smul := φ.app_smul
      nat := fun {U _} f x => φ.nat (f, (G.obj U).one) x }
  equiv := fun U g x => φ.nat (C.id U, (G.obj U).inv g) x

private def toStackHom {k : KField} {C : Site} {G : GroupSheaf C}
    {E1 E2 : EquivSheaf k C G} (ψ : EquivSheafHom E1 E2) :
    VectSheafHom (toStackObj E1) (toStackObj E2) where
  app := ψ.toBase.app
  app_add := ψ.toBase.app_add
  app_smul := ψ.toBase.app_smul
  nat := fun {U V : C.Obj} p x => by
    rcases p with ⟨f, g⟩
    exact (ψ.equiv U ((G.obj U).inv g) (E1.base.map f x)).trans
      (congrArg (E2.act U ((G.obj U).inv g)) (ψ.toBase.nat f x))

private lemma toStackObj_toEquivObj {k : KField} {C : Site} {G : GroupSheaf C}
    (F : VectSheaf k (stackSite C G)) : toStackObj (toEquivObj F) = F := by
  cases F with
  | mk obj map map_id map_comp map_add map_smul sheaf =>
    dsimp only [toStackObj, toEquivObj]
    congr 1
    funext (U : C.Obj) (V : C.Obj) p x
    rcases p with ⟨f, g⟩
    dsimp only
    rw [grp_inv_inv]
    have hcomp : (stackSite C G).comp (f, (G.obj U).one) (C.id U, g) = (f, g) := by
      change (C.comp f (C.id U), (G.obj U).mul (G.map (C.id U) (G.obj U).one) g) = (f, g)
      rw [C.comp_id, G.map_one, (G.obj U).one_mul]
    exact (map_comp (f, (G.obj U).one) (C.id U, g) x).symm.trans (congrArg (fun p => map p x) hcomp)

private lemma vectSheaf_ext {k : KField} {S : Site} {F1 F2 : VectSheaf k S}
    (ho : F1.obj = F2.obj) (hm : HEq (@VectSheaf.map k S F1) (@VectSheaf.map k S F2)) : F1 = F2 := by
  cases F1; cases F2; dsimp only at ho hm; subst ho; subst hm; rfl

private lemma equivSheaf_ext {k : KField} {C : Site} {G : GroupSheaf C} {E1 E2 : EquivSheaf k C G}
    (hb : E1.base = E2.base) (ha : HEq E1.act E2.act) : E1 = E2 := by
  cases E1; cases E2; dsimp only at hb ha; subst hb; subst ha; rfl

private lemma toEquivObj_toStackObj {k : KField} {C : Site} {G : GroupSheaf C}
    (E : EquivSheaf k C G) : toEquivObj (toStackObj E) = E := by
  apply equivSheaf_ext
  · apply vectSheaf_ext
    · rfl
    · apply heq_of_eq
      funext U V f x
      change E.act U ((G.obj U).inv (G.obj U).one) (E.base.map f x) = E.base.map f x
      rw [grp_inv_one, E.act_one]
  · apply heq_of_eq
    funext U g x
    change E.act U ((G.obj U).inv ((G.obj U).inv g)) (E.base.map (C.id U) x) = E.act U g x
    rw [grp_inv_inv]
    exact congrArg (E.act U g) (E.base.map_id U x)

/-! ## Part 2: Quasi-Coherent Embedding `QCoh(BG) ↪ Sh_Vect(BG)` -/

private def qcohSheaf {k : KField} {C : Site} {O : AlgSheaf k C} {G : GroupSheaf C}
    (n : Nat) (ρ : AlgRep k C O G n) : EquivSheaf k C G where
  base := freeVectSheaf k C O n
  act := fun U g v => matVec (O.obj U) (ρ.mat U g) v
  act_one := fun U v => by
    funext i
    dsimp only [matVec]
    have h : (fun r => (O.obj U).mul (ρ.mat U (G.obj U).one i r) (v r)) =
        (fun r => (O.obj U).mul (kron (O.obj U) i r) (v r)) := by
      funext r; rw [ρ.mat_one]
    rw [h]
    exact finSum_kron_left (O.obj U) i v
  act_mul := fun U g h v => by
    funext i
    dsimp only [matVec, matMul]
    have h1 : (fun r => (O.obj U).mul (ρ.mat U ((G.obj U).mul g h) i r) (v r)) =
        (fun r => (O.obj U).mul (finSum (O.obj U) (fun s => (O.obj U).mul (ρ.mat U g i s) (ρ.mat U h s r))) (v r)) := by
      funext r; rw [ρ.mat_mul]; rfl
    rw [h1]
    have h2 : (fun r => (O.obj U).mul (finSum (O.obj U) (fun s => (O.obj U).mul (ρ.mat U g i s) (ρ.mat U h s r))) (v r)) =
        (fun r => finSum (O.obj U) (fun s => (O.obj U).mul (ρ.mat U g i s) ((O.obj U).mul (ρ.mat U h s r) (v r)))) := by
      funext r
      rw [← finSum_mul_right]
      congr 1; funext s; exact (O.obj U).mul_assoc _ _ _
    rw [h2, finSum_swap]
    congr 1; funext s
    rw [finSum_mul_left]
  act_add := fun U g v w => by
    funext i
    dsimp only [matVec, freeVectSheaf, freeVect]
    rw [← finSum_add]
    congr 1; funext r; exact (O.obj U).left_distrib _ _ _
  act_smul := fun U g a v => by
    funext i
    dsimp only [matVec, freeVectSheaf, freeVect]
    rw [← finSum_smul]
    congr 1; funext r; exact alg_mul_smul_right (O.obj U) a _ _
  act_nat := fun {U V} f g v => by
    funext i
    dsimp only [matVec, freeVectSheaf]
    rw [algSheaf_map_finSum]
    congr 1; funext r
    rw [O.map_mul, ρ.mat_nat]

private lemma qcoh_O_linear {k : KField} {C : Site} {O : AlgSheaf k C} {G : GroupSheaf C}
    {n : Nat} (ρ : AlgRep k C O G n) (U : C.Obj) (g : (G.obj U).Carrier)
    (r : (O.obj U).Carrier) (v : Fin n → (O.obj U).Carrier) (i : Fin n) :
    matVec (O.obj U) (ρ.mat U g) (fun j => (O.obj U).mul r (v j)) i =
    (O.obj U).mul r (matVec (O.obj U) (ρ.mat U g) v i) := by
  dsimp only [matVec]
  rw [← finSum_mul_left]
  congr 1; funext j
  rw [← (O.obj U).mul_assoc, (O.obj U).mul_comm (ρ.mat U g i j) r, (O.obj U).mul_assoc]

private lemma qcoh_hom {k : KField} {C : Site} {O : AlgSheaf k C} {G : GroupSheaf C}
    {m n : Nat} (ρ1 : AlgRep k C O G m) (ρ2 : AlgRep k C O G n)
    (E1 E2 : EquivSheaf k C G)
    (hE1 : IsQCohSheaf k C O G m ρ1 E1) (hE2 : IsQCohSheaf k C O G n ρ2 E2)
    (φ : AlgRepHom ρ1 ρ2) : Nonempty (EquivSheafHom E1 E2) := by
  rcases E1 with ⟨b1, act1, a11, a12, a13, a14, a15⟩
  rcases E2 with ⟨b2, act2, a21, a22, a23, a24, a25⟩
  rcases hE1 with ⟨hb1, hact1⟩
  rcases hE2 with ⟨hb2, hact2⟩
  dsimp only at hb1 hact1 hb2 hact2
  subst hb1; subst hb2; subst hact1; subst hact2
  refine ⟨{
    toBase :=
      { app := fun U v i => finSum (O.obj U) (fun r => (O.obj U).mul (φ.mat U i r) (v r))
        app_add := fun U v w => by
          funext i
          dsimp only [freeVectSheaf, freeVect]
          rw [← finSum_add]
          congr 1; funext r; exact (O.obj U).left_distrib _ _ _
        app_smul := fun U a v => by
          funext i
          dsimp only [freeVectSheaf, freeVect]
          rw [← finSum_smul]
          congr 1; funext r; exact alg_mul_smul_right (O.obj U) a _ _
        nat := fun {U V} f v => by
          funext i
          dsimp only [freeVectSheaf]
          rw [algSheaf_map_finSum]
          congr 1; funext r
          rw [O.map_mul, φ.mat_nat] }
    equiv := fun U g v => by
      funext i
      dsimp only [matVec]
      have hL : finSum (O.obj U) (fun r => (O.obj U).mul (φ.mat U i r)
            (finSum (O.obj U) (fun s => (O.obj U).mul (ρ1.mat U g r s) (v s)))) =
          finSum (O.obj U) (fun s => (O.obj U).mul
            (finSum (O.obj U) (fun r => (O.obj U).mul (φ.mat U i r) (ρ1.mat U g r s))) (v s)) := by
        have h1 : (fun r => (O.obj U).mul (φ.mat U i r)
              (finSum (O.obj U) (fun s => (O.obj U).mul (ρ1.mat U g r s) (v s)))) =
            (fun r => finSum (O.obj U) (fun s => (O.obj U).mul ((O.obj U).mul (φ.mat U i r) (ρ1.mat U g r s)) (v s))) := by
          funext r; rw [← finSum_mul_left]; congr 1; funext s; exact ((O.obj U).mul_assoc _ _ _).symm
        rw [h1, finSum_swap]
        congr 1; funext s; rw [finSum_mul_right]
      have hR : finSum (O.obj U) (fun r => (O.obj U).mul (ρ2.mat U g i r)
            (finSum (O.obj U) (fun s => (O.obj U).mul (φ.mat U r s) (v s)))) =
          finSum (O.obj U) (fun s => (O.obj U).mul
            (finSum (O.obj U) (fun r => (O.obj U).mul (ρ2.mat U g i r) (φ.mat U r s))) (v s)) := by
        have h1 : (fun r => (O.obj U).mul (ρ2.mat U g i r)
              (finSum (O.obj U) (fun s => (O.obj U).mul (φ.mat U r s) (v s)))) =
            (fun r => finSum (O.obj U) (fun s => (O.obj U).mul ((O.obj U).mul (ρ2.mat U g i r) (φ.mat U r s)) (v s))) := by
          funext r; rw [← finSum_mul_left]; congr 1; funext s; exact ((O.obj U).mul_assoc _ _ _).symm
        rw [h1, finSum_swap]
        congr 1; funext s; rw [finSum_mul_right]
      rw [hL, hR]
      congr 1; funext s
      rw [φ.intertwine] }⟩

/-! ## Part 3: Strict Separation `QCoh(BG) ⊊ Sh_Vect(BG)` -/

private def twoSite : Site where
  Obj := Bool
  Hom := fun u v =>
    match u, v with
    | _, false => Unit
    | true, true => Unit
    | false, true => Empty
  id := fun u => match u with | false => () | true => ()
  comp := fun {X Y Z} g f =>
    match X, Y, Z, g, f with
    | _, _, false, _, _ => ()
    | true, true, true, _, _ => ()
    | false, true, true, _, f => Empty.elim f
    | _, false, true, g, _ => Empty.elim g
  id_comp := fun {X Y} f => by
    cases X <;> cases Y <;> cases f <;> rfl
  comp_id := fun {X Y} f => by
    cases X <;> cases Y <;> cases f <;> rfl
  comp_assoc := fun {W X Y Z} h g f => by
    cases W <;> cases X <;> cases Y <;> cases Z <;> cases h <;> cases g <;> cases f <;> rfl
  Cover := fun _ => Empty
  CoverIdx := fun c => Empty.elim c
  coverObj := fun c => Empty.elim c
  coverMap := fun c => Empty.elim c

private def prodKAlg (k : KField) : KAlg k where
  Carrier := k.Carrier × k.Carrier
  zero := (k.zero, k.zero)
  one := (k.one, k.one)
  add := fun p q => (k.add p.1 q.1, k.add p.2 q.2)
  neg := fun p => (k.neg p.1, k.neg p.2)
  mul := fun p q => (k.mul p.1 q.1, k.mul p.2 q.2)
  smul := fun a p => (k.mul a p.1, k.mul a p.2)
  add_assoc := fun x y z => Prod.ext (k.add_assoc _ _ _) (k.add_assoc _ _ _)
  zero_add := fun x => Prod.ext (k.zero_add _) (k.zero_add _)
  add_neg := fun x => Prod.ext (k.add_neg _) (k.add_neg _)
  add_comm := fun x y => Prod.ext (k.add_comm _ _) (k.add_comm _ _)
  mul_assoc := fun x y z => Prod.ext (k.mul_assoc _ _ _) (k.mul_assoc _ _ _)
  one_mul := fun x => Prod.ext (k.one_mul _) (k.one_mul _)
  mul_comm := fun x y => Prod.ext (k.mul_comm _ _) (k.mul_comm _ _)
  left_distrib := fun x y z => Prod.ext (k.left_distrib _ _ _) (k.left_distrib _ _ _)
  one_smul := fun x => Prod.ext (k.one_mul _) (k.one_mul _)
  mul_smul := fun a b x => Prod.ext (k.mul_assoc _ _ _) (k.mul_assoc _ _ _)
  smul_add := fun a x y => Prod.ext (k.left_distrib _ _ _) (k.left_distrib _ _ _)
  add_smul := fun a b x => Prod.ext
    (by dsimp only; rw [k.mul_comm, k.left_distrib, k.mul_comm x.1 a, k.mul_comm x.1 b])
    (by dsimp only; rw [k.mul_comm, k.left_distrib, k.mul_comm x.2 a, k.mul_comm x.2 b])
  smul_mul_assoc := fun a x y => Prod.ext (k.mul_assoc _ _ _) (k.mul_assoc _ _ _)

private def twoAlgSheaf (k : KField) : AlgSheaf k twoSite where
  obj := fun u => match u with | false => selfKAlg k | true => prodKAlg k
  map := fun {U V} f x =>
    match U, V, f with
    | false, false, () => x
    | true, false, () => (x, x)
    | true, true, () => x
    | false, true, f => Empty.elim f
  map_id := fun U x => by cases U <;> rfl
  map_comp := fun {U V W} g f x => by
    cases U <;> cases V <;> cases W <;> cases g <;> cases f <;> rfl
  map_one := fun {U V} f => by cases U <;> cases V <;> cases f <;> rfl
  map_add := fun {U V} f x y => by cases U <;> cases V <;> cases f <;> rfl
  map_mul := fun {U V} f x y => by cases U <;> cases V <;> cases f <;> rfl
  map_smul := fun {U V} f a x => by cases U <;> cases V <;> cases f <;> rfl
  sheaf := fun _ c => Empty.elim c

private def trivialGrp : Grp where
  Carrier := Unit
  one := ()
  mul := fun _ _ => ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  mul_inv := fun _ => rfl
  inv_mul := fun _ => rfl

private def z2Grp : Grp where
  Carrier := Bool
  one := false
  mul := fun a b => xor a b
  inv := fun a => a
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl
  inv_mul := fun a => by cases a <;> rfl

private def twoGroupSheaf : GroupSheaf twoSite where
  obj := fun u => match u with | false => trivialGrp | true => z2Grp
  map := fun {U V} f g =>
    match U, V, f with
    | false, false, () => g
    | true, false, () => false
    | true, true, () => g
    | false, true, f => Empty.elim f
  map_id := fun U g => by cases U <;> rfl
  map_comp := fun {U V W} g f x => by
    cases U <;> cases V <;> cases W <;> cases g <;> cases f <;> rfl
  map_one := fun {U V} f => by cases U <;> cases V <;> cases f <;> rfl
  map_mul := fun {U V} f x y => by cases U <;> cases V <;> cases f <;> rfl
  sheaf := fun _ c => Empty.elim c

private def zeroVect (k : KField) : VectSpace k where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  smul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_neg := fun _ => rfl
  add_comm := fun _ _ => rfl
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

private def skySheaf (k : KField) : EquivSheaf k twoSite twoGroupSheaf where
  base :=
    { obj := fun u => match u with | false => zeroVect k | true => algVect k (selfKAlg k)
      map := fun {U V} f x =>
        match U, V, f with
        | false, false, () => ()
        | true, false, () => k.zero
        | true, true, () => x
        | false, true, f => Empty.elim f
      map_id := fun U x => by cases U <;> rfl
      map_comp := fun {U V W} g f x => by
        cases U <;> cases V <;> cases W <;> cases g <;> cases f <;> rfl
      map_add := fun {U V} f x y => by
        cases U <;> cases V <;> cases f
        · rfl
        · exact (k.zero_add k.zero).symm
        · rfl
      map_smul := fun {U V} f a x => by
        cases U <;> cases V <;> cases f
        · rfl
        · exact (field_mul_zero k a).symm
        · rfl
      sheaf := fun _ c => Empty.elim c }
  act := fun _ _ x => x
  act_one := fun _ _ => rfl
  act_mul := fun _ _ _ _ => rfl
  act_add := fun _ _ _ _ => rfl
  act_smul := fun _ _ _ _ => rfl
  act_nat := fun _ _ _ => rfl

private def swapSheaf (k : KField) : EquivSheaf k twoSite twoGroupSheaf where
  base :=
    { obj := fun u => algVect k ((twoAlgSheaf k).obj u)
      map := fun f x => (twoAlgSheaf k).map f x
      map_id := (twoAlgSheaf k).map_id
      map_comp := (twoAlgSheaf k).map_comp
      map_add := (twoAlgSheaf k).map_add
      map_smul := (twoAlgSheaf k).map_smul
      sheaf := fun _ c => Empty.elim c }
  act := fun U g x =>
    match U, g with
    | false, () => x
    | true, false => x
    | true, true => (x.2, x.1)
  act_one := fun U x => by cases U <;> rfl
  act_mul := fun U g h x => by
    cases U
    · cases g; cases h; rfl
    · cases g <;> cases h <;> rfl
  act_add := fun U g x y => by
    cases U
    · cases g; rfl
    · cases g <;> rfl
  act_smul := fun U g a x => by
    cases U
    · cases g; rfl
    · cases g <;> rfl
  act_nat := fun {U V} f g x => by
    cases U <;> cases V <;> cases f <;> rfl

private lemma sky_not_qcoh (k : KField) (n : Nat) (ρ : AlgRep k twoSite (twoAlgSheaf k) twoGroupSheaf n)
    (E : EquivSheaf k twoSite twoGroupSheaf)
    (hE : IsQCohSheaf k twoSite (twoAlgSheaf k) twoGroupSheaf n ρ E) :
    ¬ Nonempty (EquivSheafIso E (skySheaf k)) := by
  rintro ⟨iso⟩
  rcases E with ⟨b, act, _, _, _, _, _⟩
  rcases hE with ⟨hb, _⟩
  dsimp only at hb
  subst hb
  cases n with
  | zero =>
    have h1 := iso.right_inv true k.one
    have h0 := iso.right_inv true k.zero
    have heq : iso.invHom.toBase.app true k.one = iso.invHom.toBase.app true k.zero :=
      funext fun i => Fin.elim0 i
    rw [heq] at h1
    exact k.one_ne_zero (h1.symm.trans h0)
  | succ m =>
    let v1 : Fin (m + 1) → k.Carrier := fun _ => k.one
    let v0 : Fin (m + 1) → k.Carrier := fun _ => k.zero
    have h1 := iso.left_inv false v1
    have h0 := iso.left_inv false v0
    have heq : iso.toHom.toBase.app false v1 = iso.toHom.toBase.app false v0 := rfl
    rw [heq] at h1
    have hv : v1 = v0 := h1.symm.trans h0
    exact k.one_ne_zero (congrFun hv ⟨0, Nat.zero_lt_succ m⟩)

private lemma swap_not_qcoh (k : KField) (n : Nat) (ρ : AlgRep k twoSite (twoAlgSheaf k) twoGroupSheaf n)
    (E : EquivSheaf k twoSite twoGroupSheaf)
    (hE : IsQCohSheaf k twoSite (twoAlgSheaf k) twoGroupSheaf n ρ E) :
    ¬ Nonempty (EquivSheafIso E (swapSheaf k)) := by
  rintro ⟨iso⟩
  rcases E with ⟨b, act, _, _, _, _, _⟩
  rcases hE with ⟨hb, hact⟩
  dsimp only at hb hact
  subst hb; subst hact
  cases n with
  | zero =>
    have h1 := iso.right_inv false k.one
    have h0 := iso.right_inv false k.zero
    have heq : iso.invHom.toBase.app false k.one = iso.invHom.toBase.app false k.zero :=
      funext fun i => Fin.elim0 i
    rw [heq] at h1
    exact k.one_ne_zero (h1.symm.trans h0)
  | succ m =>
    cases m with
    | zero =>
      -- n = 1: Q(ρ)(true) = Fin 1 → k × k, with ρ.mat true true 0 0 = (u, v)
      let i0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
      let e : Fin 1 → k.Carrier := fun _ => k.one
      have he_ne : e ≠ fun _ => k.zero := fun h => k.one_ne_zero (congrFun h i0)
      let c : k.Carrier := iso.toHom.toBase.app false e
      have hnat : iso.toHom.toBase.app true (fun _ => (k.one, k.one)) = (c, c) :=
        iso.toHom.toBase.nat (U := true) (V := false) () e
      have hfix_tau : (swapSheaf k).act true true (c, c) = (c, c) := rfl
      have heq_act : iso.toHom.toBase.app true
            (matVec (prodKAlg k) (ρ.mat true true) (fun _ => (k.one, k.one))) =
          iso.toHom.toBase.app true (fun _ => (k.one, k.one)) := by
        have h := iso.toHom.equiv true true (fun _ => (k.one, k.one))
        rw [hnat, hfix_tau, ← hnat] at h
        exact h
      have hvec_fix : matVec (prodKAlg k) (ρ.mat true true) (fun _ => (k.one, k.one)) =
          fun _ => (k.one, k.one) :=
        (iso.left_inv true _).symm.trans ((congrArg (iso.invHom.toBase.app true) heq_act).trans (iso.left_inv true _))
      have hmat_eq : ρ.mat true true i0 i0 = (k.one, k.one) := by
        have hv := congrFun hvec_fix i0
        simp only [matVec, finSum, prodKAlg] at hv
        change (k.add k.zero (k.mul (ρ.mat true true i0 i0).1 k.one),
                k.add k.zero (k.mul (ρ.mat true true i0 i0).2 k.one)) = (k.one, k.one) at hv
        rw [k.zero_add, k.zero_add, k.mul_comm _ k.one, k.one_mul, k.mul_comm _ k.one, k.one_mul] at hv
        exact hv
      have hact_id : ∀ v : Fin 1 → k.Carrier × k.Carrier,
          matVec (prodKAlg k) (ρ.mat true true) v = v := by
        intro v; funext i
        have hi : i = i0 := Fin.ext (by omega)
        subst hi
        simp only [matVec, finSum, prodKAlg]
        change (k.add k.zero (k.mul (ρ.mat true true i0 i0).1 (v i0).1),
                k.add k.zero (k.mul (ρ.mat true true i0 i0).2 (v i0).2)) = v i0
        rw [hmat_eq, k.zero_add, k.zero_add, k.one_mul, k.one_mul]
      let p : k.Carrier × k.Carrier := (k.one, k.zero)
      have hswap : iso.toHom.toBase.app true (matVec (prodKAlg k) (ρ.mat true true) (iso.invHom.toBase.app true p)) =
          (swapSheaf k).act true true (iso.toHom.toBase.app true (iso.invHom.toBase.app true p)) :=
        iso.toHom.equiv true true (iso.invHom.toBase.app true p)
      have hri : iso.toHom.toBase.app true (iso.invHom.toBase.app true p) = p := iso.right_inv true p
      have hL : iso.toHom.toBase.app true (matVec (prodKAlg k) (ρ.mat true true) (iso.invHom.toBase.app true p)) = p :=
        (congrArg (iso.toHom.toBase.app true) (hact_id (iso.invHom.toBase.app true p))).trans hri
      have hR : (swapSheaf k).act true true (iso.toHom.toBase.app true (iso.invHom.toBase.app true p)) =
          (swapSheaf k).act true true p :=
        congrArg ((swapSheaf k).act true true) hri
      have hp_eq : p = (swapSheaf k).act true true p := hL.symm.trans (hswap.trans hR)
      have h10 : k.one = k.zero := congrArg Prod.fst hp_eq
      exact k.one_ne_zero h10
    | succ m' =>
      -- n = m' + 2 ≥ 2: k-linear map k^n → k cannot be injective
      let i0 : Fin (m' + 2) := ⟨0, by omega⟩
      let i1 : Fin (m' + 2) := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
      let e0 : Fin (m' + 2) → k.Carrier := fun i => if i = i0 then k.one else k.zero
      let e1 : Fin (m' + 2) → k.Carrier := fun i => if i = i1 then k.one else k.zero
      let c0 : k.Carrier := iso.toHom.toBase.app false e0
      let c1 : k.Carrier := iso.toHom.toBase.app false e1
      let v : Fin (m' + 2) → k.Carrier :=
        fun i => k.add (k.mul c1 (e0 i)) (k.neg (k.mul c0 (e1 i)))
      have hv_map : iso.toHom.toBase.app false v = k.zero := by
        have hv_eq : v = (freeVect k (selfKAlg k) (m' + 2)).add
            ((freeVect k (selfKAlg k) (m' + 2)).smul c1 e0)
            ((freeVect k (selfKAlg k) (m' + 2)).smul (k.neg c0) e1) := by
          funext i
          dsimp only [v, freeVect, selfKAlg]
          have hneg : k.mul (k.neg c0) (e1 i) = k.neg (k.mul c0 (e1 i)) := by
            have h1 : k.add (k.mul c0 (e1 i)) (k.mul (k.neg c0) (e1 i)) = k.zero := by
              rw [k.mul_comm c0, k.mul_comm (k.neg c0), ← k.left_distrib, k.add_neg, field_mul_zero]
            have h2 := congrArg (fun z => k.add (k.neg (k.mul c0 (e1 i))) z) h1
            rw [← k.add_assoc, k.add_comm (k.neg _), k.add_neg, k.zero_add, field_add_zero] at h2
            exact h2
          rw [hneg]
        have hadd := iso.toHom.toBase.app_add false
          ((freeVect k (selfKAlg k) (m' + 2)).smul c1 e0)
          ((freeVect k (selfKAlg k) (m' + 2)).smul (k.neg c0) e1)
        have hsm1 := iso.toHom.toBase.app_smul false c1 e0
        have hsm2 := iso.toHom.toBase.app_smul false (k.neg c0) e1
        rw [hv_eq]
        exact hadd.trans ((congrArg₂ k.add hsm1 hsm2).trans (by
          change k.add (k.mul c1 c0) (k.mul (k.neg c0) c1) = k.zero
          rw [k.mul_comm (k.neg c0) c1, ← k.left_distrib, k.add_neg, field_mul_zero]))
      have hzero_map : iso.toHom.toBase.app false (fun _ => k.zero) = k.zero := by
        have h := iso.toHom.toBase.app_smul false k.zero (fun _ => k.zero)
        have h0 : (fun _ : Fin (m' + 2) => k.mul k.zero k.zero) = fun _ => k.zero := by
          funext _; exact field_zero_mul k k.zero
        change iso.toHom.toBase.app false (fun _ => k.mul k.zero k.zero) =
          k.mul k.zero (iso.toHom.toBase.app false (fun _ => k.zero)) at h
        rw [h0] at h
        exact h.trans (field_zero_mul k _)
      have hv_zero : v = fun _ => k.zero := by
        have h := congrArg (iso.invHom.toBase.app false) (hv_map.trans hzero_map.symm)
        exact (iso.left_inv false v).symm.trans (h.trans (iso.left_inv false (fun _ => k.zero)))
      have hc1 : c1 = k.zero := by
        have hv0 := congrFun hv_zero i0
        dsimp only [v, e0, e1] at hv0
        rw [if_pos rfl, if_neg hi01, field_mul_zero, k.mul_comm c1 k.one, k.one_mul] at hv0
        have hneg0 : k.neg k.zero = k.zero := by
          have h := k.add_neg k.zero; rw [k.zero_add] at h; exact h
        rw [hneg0, field_add_zero] at hv0
        exact hv0
      have he1_zero : e1 = fun _ => k.zero := by
        have h := congrArg (iso.invHom.toBase.app false) (hc1.trans hzero_map.symm)
        exact (iso.left_inv false e1).symm.trans (h.trans (iso.left_inv false (fun _ => k.zero)))
      have h10 : k.one = k.zero := by
        have h := congrFun he1_zero i1
        dsimp only [e1] at h
        rw [if_pos rfl] at h
        exact h
      exact k.one_ne_zero h10

end OMA.S_mo_471083

theorem OMA.solution : type_of% @OMA.S_mo_471083.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1
    intro k C G
    refine ⟨OMA.S_mo_471083.toEquivObj, OMA.S_mo_471083.toStackObj,
      OMA.S_mo_471083.toEquivHom, OMA.S_mo_471083.toStackHom,
      OMA.S_mo_471083.toStackObj_toEquivObj,
      OMA.S_mo_471083.toEquivObj_toStackObj,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro F1 F2 φ1 φ2 h
      cases φ1; cases φ2
      have happ : _ := congrArg (fun x => x.toBase.app) h
      dsimp only [OMA.S_mo_471083.toEquivHom] at happ
      congr
    · intro F1 F2 ψ
      refine ⟨{
        app := ψ.toBase.app
        app_add := ψ.toBase.app_add
        app_smul := ψ.toBase.app_smul
        nat := fun {U V : C.Obj} p x => by
          rcases p with ⟨f, g⟩
          have hsplit : (f, g) = (OMA.S_mo_471083.stackSite C G).comp (f, (G.obj U).one) (C.id U, g) := by
            change (f, g) = (C.comp f (C.id U), (G.obj U).mul (G.map (C.id U) (G.obj U).one) g)
            rw [C.comp_id, G.map_one, (G.obj U).one_mul]
          have hF1 : F1.map (f, g) x = F1.map (C.id U, g) (F1.map (f, (G.obj U).one) x) :=
            (congrArg (fun p => F1.map p x) hsplit).trans (F1.map_comp (f, (G.obj U).one) (C.id U, g) x)
          have hF2 : F2.map (f, g) (ψ.toBase.app V x) =
              F2.map (C.id U, g) (F2.map (f, (G.obj U).one) (ψ.toBase.app V x)) :=
            (congrArg (fun p => F2.map p (ψ.toBase.app V x)) hsplit).trans
              (F2.map_comp (f, (G.obj U).one) (C.id U, g) (ψ.toBase.app V x))
          rw [hF1, hF2]
          have heq := ψ.equiv U ((G.obj U).inv g) (F1.map (f, (G.obj U).one) x)
          dsimp only [OMA.S_mo_471083.toEquivObj] at heq
          rw [OMA.S_mo_471083.grp_inv_inv] at heq
          exact heq.trans (congrArg (F2.map (C.id U, g)) (ψ.toBase.nat f x)) }, rfl⟩
  · -- Part 2
    intro k C O G
    refine ⟨fun n ρ => ⟨OMA.S_mo_471083.qcohSheaf n ρ, ⟨rfl, rfl⟩,
      OMA.S_mo_471083.qcoh_O_linear ρ⟩,
      fun ρ1 ρ2 E1 E2 h1 h2 φ => OMA.S_mo_471083.qcoh_hom ρ1 ρ2 E1 E2 h1 h2 φ⟩
  · -- Part 3
    intro k _
    refine ⟨OMA.S_mo_471083.twoSite, false, OMA.S_mo_471083.twoAlgSheaf k,
      OMA.S_mo_471083.twoGroupSheaf, OMA.S_mo_471083.skySheaf k, OMA.S_mo_471083.swapSheaf k,
      ?_, rfl, ?_, ?_, OMA.S_mo_471083.sky_not_qcoh k,
      fun _ => rfl, fun _ _ => rfl, ?_, OMA.S_mo_471083.swap_not_qcoh k⟩
    · intro U
      refine ⟨(), fun g => by cases U <;> cases g <;> rfl⟩
    · intro x; cases x; rfl
    · exact ⟨true, k.one, k.one_ne_zero⟩
    · refine ⟨true, rfl, true, (k.one, k.zero), (k.one, k.zero), ?_⟩
      change (k.mul k.zero k.zero, k.mul k.one k.one) ≠ (k.mul k.one k.zero, k.mul k.zero k.one)
      intro h
      have h2 : k.mul k.one k.one = k.mul k.zero k.one := congrArg Prod.snd h
      rw [k.one_mul, OMA.S_mo_471083.field_zero_mul] at h2
      exact k.one_ne_zero h2
