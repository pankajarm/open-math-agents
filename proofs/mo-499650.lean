import OMAStatements.S_mo_499650

namespace OMA_mo_499650_Proof

open OMA.S_mo_499650
open Classical

/-! ### Part 1: Lawvere–McLarty Categorical Obstruction -/

theorem part1 (C : Cat) (T : HasTerminal C) (P : HasBinaryProducts C)
    (V B : C.Obj) (s : C.Hom B B)
    (hs : ∀ b : C.Hom T.term B, C.comp b s ≠ b)
    (E : HasExp C P V B) (R : IsRetract C E.exp V) : False := by
  let g : C.Hom V B := C.comp (P.pair R.retr (C.id V)) (C.comp E.ev s)
  let f : C.Hom (P.prod T.term V) B := C.comp (P.snd T.term V) g
  let c : C.Hom T.term E.exp := E.curry f
  let v : C.Hom T.term V := C.comp c R.incl
  let b : C.Hom T.term B := C.comp v g
  have h1 : C.comp (P.pair c v) E.ev = b := by
    have hev := congrArg (fun h => C.comp (P.pair (C.id T.term) v) h) (E.ev_curry f)
    have hpair : C.comp (P.pair (C.id T.term) v) (P.pair (C.comp (P.fst T.term V) c) (P.snd T.term V)) =
                 P.pair c v := by
      apply P.pair_unique
      · rw [C.comp_assoc, P.fst_pair, ← C.comp_assoc, P.fst_pair, C.id_comp]
      · rw [C.comp_assoc, P.snd_pair, P.snd_pair]
    rw [← C.comp_assoc, hpair] at hev
    rw [← C.comp_assoc, P.snd_pair] at hev
    exact hev
  have h2 : C.comp (P.pair c v) (C.comp E.ev s) = b := by
    have hpair : C.comp v (P.pair R.retr (C.id V)) = P.pair c v := by
      apply P.pair_unique
      · rw [C.comp_assoc, P.fst_pair, C.comp_assoc, R.retr_incl, C.comp_id]
      · rw [C.comp_assoc, P.snd_pair, C.comp_id]
    change C.comp (P.pair c v) (C.comp E.ev s) = C.comp v (C.comp (P.pair R.retr (C.id V)) (C.comp E.ev s))
    rw [← C.comp_assoc v, hpair]
  have hfix : C.comp b s = b := by
    calc C.comp b s
      _ = C.comp (C.comp (P.pair c v) E.ev) s := by rw [h1]
      _ = C.comp (P.pair c v) (C.comp E.ev s) := C.comp_assoc _ _ _
      _ = b := h2
  exact hs b hfix

/-! ### Part 2: `SetUniverse` → `ElementaryTopos` and Non-Emptiness -/

noncomputable def setUniverseTopos (U : SetUniverse) : ElementaryTopos (SetCat U) where
  term := {
    term := U.unitObj
    toTerm := fun _ _ => U.pt
    toTerm_unique := fun f => funext fun x => U.unit_uniq (f x)
  }
  prod := {
    prod := U.prodObj
    fst := fun _ _ p => (U.prodTo p).1
    snd := fun _ _ p => (U.prodTo p).2
    pair := fun f g z => U.prodFrom (f z, g z)
    fst_pair := fun {Z X Y} f g => funext fun z => by
      change (U.prodTo (U.prodFrom (f z, g z))).1 = f z
      rw [U.prod_right (A := X) (B := Y)]
    snd_pair := fun {Z X Y} f g => funext fun z => by
      change (U.prodTo (U.prodFrom (f z, g z))).2 = g z
      rw [U.prod_right (A := X) (B := Y)]
    pair_unique := fun {Z X Y} f g h h1 h2 => funext fun z => by
      have hf : (U.prodTo (h z)).1 = f z := congrFun h1 z
      have hg : (U.prodTo (h z)).2 = g z := congrFun h2 z
      have hp : U.prodTo (h z) = (f z, g z) := Prod.ext hf hg
      have := congrArg U.prodFrom hp
      rwa [U.prod_left (A := X) (B := Y)] at this
  }
  eq := {
    eqObj := fun {X _} f g => U.sepObj X (fun x => f x = g x)
    eqHom := fun {X _} f g => U.sepIncl X (fun x => f x = g x)
    eq_cond := fun {X _} f g => funext fun y =>
      (U.sep_mem X (fun x => f x = g x) (U.sepIncl X (fun x => f x = g x) y)).mp ⟨y, rfl⟩
    eqLift := fun {Z X _} f g h hh z =>
      Classical.choose ((U.sep_mem X (fun x => f x = g x) (h z)).mpr (congrFun hh z))
    eqLift_fac := fun {Z X _} f g h hh => funext fun z =>
      Classical.choose_spec ((U.sep_mem X (fun x => f x = g x) (h z)).mpr (congrFun hh z))
    eqLift_unique := fun {Z X _} f g h hh k hk => funext fun z => by
      apply U.sep_inj X (fun x => f x = g x)
      have h1 : U.sepIncl X (fun x => f x = g x) (k z) = h z := congrFun hk z
      have h2 := Classical.choose_spec ((U.sep_mem X (fun x => f x = g x) (h z)).mpr (congrFun hh z))
      exact h1.trans h2.symm
  }
  exp := fun A B => {
    exp := U.funObj A B
    ev := fun p => U.funApp (U.prodTo p).1 (U.prodTo p).2
    curry := fun f z => U.funAbs (fun a => f (U.prodFrom (z, a)))
    ev_curry := fun {Z} f => funext fun p => by
      change U.funApp (U.prodTo (U.prodFrom (U.funAbs (fun a => f (U.prodFrom ((U.prodTo p).1, a))), (U.prodTo p).2))).1
                      (U.prodTo (U.prodFrom (U.funAbs (fun a => f (U.prodFrom ((U.prodTo p).1, a))), (U.prodTo p).2))).2 = f p
      rw [U.prod_right (A := U.funObj A B) (B := A)]
      exact (U.fun_beta (A := A) (B := B) _ _).trans (congrArg f (U.prod_left (A := Z) (B := A) p))
    curry_unique := fun {Z} f g hg => funext fun z => by
      have h1 : U.funApp (g z) = fun a => f (U.prodFrom (z, a)) := by
        funext a
        have h2 := congrFun hg (U.prodFrom (z, a))
        change U.funApp (U.prodTo (U.prodFrom (g (U.prodTo (U.prodFrom (z, a))).1, (U.prodTo (U.prodFrom (z, a))).2))).1
                        (U.prodTo (U.prodFrom (g (U.prodTo (U.prodFrom (z, a))).1, (U.prodTo (U.prodFrom (z, a))).2))).2 =
               f (U.prodFrom (z, a)) at h2
        rw [U.prod_right (A := U.funObj A B) (B := A), U.prod_right (A := Z) (B := A)] at h2
        exact h2
      rw [← U.fun_eta (g z), h1]
  }
  subobj := {
    Ω := U.boolObj
    trueHom := fun _ => U.tt
    char := fun m _ b => if ∃ a, m a = b then U.tt else U.ff
    char_pullback := fun {A B} m hm => by
      have hm_inj : ∀ a₁ a₂ : U.El A, m a₁ = m a₂ → a₁ = a₂ := fun a₁ a₂ heq => by
        have h1 : (fun _ : U.El U.unitObj => a₁) = (fun _ : U.El U.unitObj => a₂) :=
          hm (fun _ => a₁) (fun _ => a₂) (funext fun _ => heq)
        exact congrFun h1 U.pt
      refine ⟨funext fun a => by
        change (if ∃ a', m a' = m a then U.tt else U.ff) = U.tt
        have hex : ∃ a', m a' = m a := ⟨a, rfl⟩
        simp [hex], ?_⟩
      intro Z h1 h2 hsq
      have hmem : ∀ z : U.El Z, ∃ a : U.El A, m a = h1 z := fun z => by
        have hz := congrFun hsq z
        change (if ∃ a, m a = h1 z then U.tt else U.ff) = U.tt at hz
        by_cases hex : ∃ a, m a = h1 z
        · exact hex
        · simp [hex] at hz
          exact False.elim (U.ff_ne_tt hz)
      refine ⟨fun z => Classical.choose (hmem z),
        ⟨funext fun z => Classical.choose_spec (hmem z),
         funext fun z => (U.unit_uniq (h2 z)).symm⟩,
        fun u' hu' _ => funext fun z => hm_inj _ _ ((congrFun hu' z).trans (Classical.choose_spec (hmem z)).symm)⟩
    char_unique := fun {A B} m hm χ hpb => by
      funext b
      by_cases hex : ∃ a : U.El A, m a = b
      · rcases hex with ⟨a, rfl⟩
        have h1 := congrFun hpb.1 a
        have hex' : ∃ a', m a' = m a := ⟨a, rfl⟩
        simp [hex']
        exact h1
      · simp only [hex, ite_false]
        rcases U.bool_elim (χ b) with (hff | htt)
        · exact hff
        · exfalso
          have hsq : (SetCat U).comp (fun _ : U.El U.unitObj => b) χ =
                     (SetCat U).comp (fun _ : U.El U.unitObj => U.pt) (fun _ => U.tt) :=
            funext fun _ => htt
          rcases hpb.2 (fun _ => b) (fun _ => U.pt) hsq with ⟨u, ⟨hum, _⟩, _⟩
          exact hex ⟨u U.pt, congrFun hum U.pt⟩
  }

/-! #### Concrete `Type 0` `SetUniverse` via finite sets `Fin n` -/

def finProdTo {m n : Nat} (p : Fin (m * n)) : Fin m × Fin n :=
  have hn : 0 < n := by
    cases n with
    | zero => rw [Nat.mul_zero] at p; exact Fin.elim0 p
    | succ k => exact Nat.zero_lt_succ k
  (⟨p.1 / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2 (Nat.mul_comm m n))⟩,
   ⟨p.1 % n, Nat.mod_lt p.1 hn⟩)

def finProdFrom {m n : Nat} (p : Fin m × Fin n) : Fin (m * n) :=
  ⟨p.1.1 * n + p.2.1, by
    have h1 : (p.1.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n p.1.2
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

theorem finProd_left {m n : Nat} (p : Fin (m * n)) : finProdFrom (finProdTo p) = p := by
  apply Fin.ext
  change (p.1 / n) * n + p.1 % n = p.1
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem finProd_right {m n : Nat} (p : Fin m × Fin n) : finProdTo (finProdFrom p) = p := by
  rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  apply Prod.ext <;> apply Fin.ext
  · change (a * n + b) / n = a
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero]
  · change (a * n + b) % n = b
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

noncomputable def finSepData : (n : Nat) → (P : Fin n → Prop) →
    Σ k : Nat, { f : Fin k → Fin n // (∀ x y, f x = f y → x = y) ∧ ∀ x, (∃ y, f y = x) ↔ P x }
  | 0, _ => ⟨0, ⟨fun x => Fin.elim0 x, fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩⟩
  | n + 1, P =>
      let prev := finSepData n (fun i => P ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      let k := prev.1
      let f := prev.2.1
      let hf_inj := prev.2.2.1
      let hf_mem := prev.2.2.2
      if hlast : P ⟨n, Nat.lt_succ_self n⟩ then
        ⟨k + 1, ⟨fun i =>
          if hi : i.1 < k then
            let r := f ⟨i.1, hi⟩
            ⟨r.1, Nat.lt_succ_of_lt r.2⟩
          else ⟨n, Nat.lt_succ_self n⟩,
          fun x y hxy => by
            by_cases hx : x.1 < k <;> by_cases hy : y.1 < k
            · simp only [hx, hy, dite_true] at hxy
              have hval : (f ⟨x.1, hx⟩).1 = (f ⟨y.1, hy⟩).1 := congrArg (fun (z : Fin (n + 1)) => z.1) hxy
              have heq := hf_inj ⟨x.1, hx⟩ ⟨y.1, hy⟩ (Fin.ext hval)
              exact Fin.ext (congrArg (fun (z : Fin k) => z.1) heq)
            · simp only [hx, hy, dite_true, dite_false] at hxy
              have h1 : (f ⟨x.1, hx⟩).1 = n := congrArg Fin.val hxy
              have h2 := (f ⟨x.1, hx⟩).2
              omega
            · simp only [hx, hy, dite_true, dite_false] at hxy
              have h1 : n = (f ⟨y.1, hy⟩).1 := congrArg Fin.val hxy
              have h2 := (f ⟨y.1, hy⟩).2
              omega
            · apply Fin.ext; have := x.2; have := y.2; omega,
          fun x => by
            by_cases hxn : x.1 < n
            · constructor
              · rintro ⟨y, hy⟩
                by_cases hyk : y.1 < k
                · simp only [hyk, dite_true] at hy
                  have hval : (f ⟨y.1, hyk⟩).1 = x.1 := congrArg Fin.val hy
                  exact (hf_mem ⟨x.1, hxn⟩).mp ⟨⟨y.1, hyk⟩, Fin.ext hval⟩
                · simp only [hyk, dite_false] at hy
                  have hval : n = x.1 := congrArg Fin.val hy; omega
              · intro hPx
                rcases (hf_mem ⟨x.1, hxn⟩).mpr hPx with ⟨y, hy⟩
                refine ⟨⟨y.1, Nat.lt_succ_of_lt y.2⟩, ?_⟩
                dsimp only
                rw [dif_pos y.2]
                have hval : (f y).1 = x.1 := congrArg (fun (z : Fin n) => z.1) hy
                exact Fin.ext hval
            · have hxeq : x = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := x.2; change x.1 = n; omega)
              subst hxeq
              exact ⟨fun _ => hlast, fun _ => ⟨⟨k, Nat.lt_succ_self k⟩, by simp⟩⟩⟩⟩
      else
        ⟨k, ⟨fun i => let r := f i; ⟨r.1, Nat.lt_succ_of_lt r.2⟩,
          fun x y hxy => hf_inj x y (Fin.ext (congrArg (fun (z : Fin (n + 1)) => z.1) hxy)),
          fun x => by
            by_cases hxn : x.1 < n
            · constructor
              · rintro ⟨y, hy⟩
                have hval : (f y).1 = x.1 := congrArg Fin.val hy
                exact (hf_mem ⟨x.1, hxn⟩).mp ⟨y, Fin.ext hval⟩
              · intro hPx
                rcases (hf_mem ⟨x.1, hxn⟩).mpr hPx with ⟨y, hy⟩
                have hval : (f y).1 = x.1 := congrArg Fin.val hy
                exact ⟨y, Fin.ext hval⟩
            · have hxeq : x = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := x.2; change x.1 = n; omega)
              subst hxeq
              constructor
              · rintro ⟨y, hy⟩
                have h1 : (f y).1 = n := congrArg Fin.val hy
                have h2 := (f y).2
                omega
              · intro h; exact False.elim (hlast h)⟩⟩

def finFunData : (m n : Nat) →
    { p : (Fin (n ^ m) → (Fin m → Fin n)) × ((Fin m → Fin n) → Fin (n ^ m)) //
      (∀ f x, p.1 (p.2 f) x = f x) ∧ (∀ e, p.2 (p.1 e) = e) }
  | 0, _ =>
      ⟨(fun _ x => Fin.elim0 x, fun _ => ⟨0, by simp⟩),
       fun _ x => Fin.elim0 x,
       fun e => Fin.ext (by
         have h : e.1 < 1 := by simpa using e.2
         exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)).symm)⟩
  | m + 1, n =>
      let prev := finFunData m n
      let app0 := prev.1.1
      let abs0 := prev.1.2
      let hbeta0 := prev.2.1
      let heta0 := prev.2.2
      have hpow : n ^ (m + 1) = n ^ m * n := Nat.pow_succ n m
      let app : Fin (n ^ (m + 1)) → (Fin (m + 1) → Fin n) := fun e i =>
        let (q, r) := finProdTo (Fin.cast hpow e)
        if hi : i.1 < m then app0 q ⟨i.1, hi⟩ else r
      let abs : (Fin (m + 1) → Fin n) → Fin (n ^ (m + 1)) := fun f =>
        Fin.cast hpow.symm (finProdFrom (abs0 (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩),
          f ⟨m, Nat.lt_succ_self m⟩))
      ⟨(app, abs),
       fun f i => by
         dsimp only [app, abs]
         have hcast : Fin.cast hpow (Fin.cast hpow.symm
             (finProdFrom (abs0 (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), f ⟨m, Nat.lt_succ_self m⟩))) =
             finProdFrom (abs0 (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), f ⟨m, Nat.lt_succ_self m⟩) :=
           Fin.ext rfl
         rw [hcast, finProd_right]
         by_cases hi : i.1 < m
         · simp only [hi, dite_true]
           exact hbeta0 (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨i.1, hi⟩
         · simp only [hi, dite_false]
           have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.2; change i.1 = m; omega)
           rw [heq],
       fun e => by
         dsimp only [app, abs]
         have hq : abs0 (fun i : Fin m =>
             if hi : i.1 < m then app0 (finProdTo (Fin.cast hpow e)).1 ⟨i.1, hi⟩
             else (finProdTo (Fin.cast hpow e)).2) = (finProdTo (Fin.cast hpow e)).1 := by
           have hf : (fun i : Fin m =>
               if hi : i.1 < m then app0 (finProdTo (Fin.cast hpow e)).1 ⟨i.1, hi⟩
               else (finProdTo (Fin.cast hpow e)).2) = app0 (finProdTo (Fin.cast hpow e)).1 := by
             funext i; simp [i.2]
           rw [hf]
           exact heta0 (finProdTo (Fin.cast hpow e)).1
         have hr : (if hi : m < m then app0 (finProdTo (Fin.cast hpow e)).1 ⟨m, hi⟩
                    else (finProdTo (Fin.cast hpow e)).2) = (finProdTo (Fin.cast hpow e)).2 := by
           simp
         rw [hq, hr, finProd_left]
         exact Fin.ext rfl⟩

noncomputable def finSetUniverse : SetUniverse where
  Obj := Nat
  El := Fin
  unitObj := 1
  pt := ⟨0, Nat.zero_lt_one⟩
  unit_uniq := fun x => Fin.ext (by have := x.2; change x.1 = 0; omega)
  boolObj := 2
  ff := ⟨0, by omega⟩
  tt := ⟨1, by omega⟩
  ff_ne_tt := fun h => by have := congrArg Fin.val h; exact Nat.zero_ne_one this
  bool_elim := fun x => by
    have hx : x.1 < 2 := x.2
    by_cases h0 : x.1 = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by change x.1 = 1; omega))
  prodObj := fun m n => m * n
  prodTo := finProdTo
  prodFrom := finProdFrom
  prod_left := finProd_left
  prod_right := finProd_right
  sepObj := fun n P => (finSepData n P).1
  sepIncl := fun n P => (finSepData n P).2.1
  sep_inj := fun n P => (finSepData n P).2.2.1
  sep_mem := fun n P => (finSepData n P).2.2.2
  funObj := fun m n => n ^ m
  funApp := fun {m n} => (finFunData m n).1.1
  funAbs := fun {m n} => (finFunData m n).1.2
  fun_beta := fun {m n} => (finFunData m n).2.1
  fun_eta := fun {m n} => (finFunData m n).2.2

theorem part2 :
    (∀ U : SetUniverse, Nonempty (ElementaryTopos (SetCat U))) ∧
    Nonempty SetUniverse :=
  ⟨fun U => ⟨setUniverseTopos U⟩, ⟨finSetUniverse⟩⟩

/-! ### Part 3: NBG and MK (`ClassSetModel`) -/

theorem classCat_not_ccc (M : ClassSetModel) : ¬ Nonempty (IsCartesianClosed (ClassCat M)) := by
  rintro ⟨ccc⟩
  let V : (ClassCat M).Obj := ⟨fun _ => True, M.univ_isClass⟩
  let B : (ClassCat M).Obj := ⟨fun x => x = M.v0 ∨ x = M.v1, M.bool_isClass⟩
  let U1 : (ClassCat M).Obj := ⟨fun x => x = M.v0, M.unit_isClass⟩
  let E := ccc.exp V B
  -- E.exp is inhabited (curry constant v0 from U1 × V to B)
  let c0 : (ClassCat M).Hom (ccc.prod.prod U1 V) B :=
    ⟨fun _ => ⟨M.v0, Or.inl rfl⟩, M.const_isClassFunc _ _ ⟨M.v0, Or.inl rfl⟩⟩
  let e0 : Subtype E.exp.pred := (E.curry c0).fn ⟨M.v0, rfl⟩
  -- Retract of V
  rcases M.retr_univ_isClassFunc E.exp.isClass e0 with ⟨r, hrFunc, hrRetr⟩
  let R : IsRetract (ClassCat M) E.exp V := {
    incl := ⟨fun x => ⟨x.1, trivial⟩, M.incl_univ_isClassFunc E.exp.isClass⟩
    retr := ⟨r, hrFunc⟩
    retr_incl := by
      change ClassHom.mk (fun x => r ⟨x.1, trivial⟩) _ = ClassHom.mk (fun x => x) _
      congr
      funext x
      exact hrRetr x
  }
  -- Global-fixed-point-free endomorphism of B
  rcases M.neg_isClassFunc with ⟨neg, hnegFunc, hneg0, hneg1⟩
  let s : (ClassCat M).Hom B B := ⟨neg, hnegFunc⟩
  let t0 : Subtype ccc.term.term.pred := (ccc.term.toTerm U1).fn ⟨M.v0, rfl⟩
  apply part1 (ClassCat M) ccc.term ccc.prod V B s _ E R
  intro b heq
  have hval : neg (b.fn t0) = b.fn t0 := congrFun (congrArg ClassHom.fn heq) t0
  rcases (b.fn t0).2 with (h0 | h1)
  · have hbt : b.fn t0 = ⟨M.v0, Or.inl rfl⟩ := Subtype.ext h0
    rw [hbt, hneg0] at hval
    exact M.v0_ne_v1 (congrArg Subtype.val hval).symm
  · have hbt : b.fn t0 = ⟨M.v1, Or.inr rfl⟩ := Subtype.ext h1
    rw [hbt, hneg1] at hval
    exact M.v0_ne_v1 (congrArg Subtype.val hval)

inductive SimpleVal : Type
  | v0 : SimpleVal
  | v1 : SimpleVal
  | pair : SimpleVal → SimpleVal → SimpleVal

noncomputable def simpleClassSetModel : ClassSetModel where
  sets := finSetUniverse
  SetVal := SimpleVal
  v0 := .v0
  v1 := .v1
  v0_ne_v1 := fun h => by cases h
  opair := .pair
  ofst := fun | .pair a _ => a | x => x
  osnd := fun | .pair _ b => b | x => x
  ofst_opair := fun _ _ => rfl
  osnd_opair := fun _ _ => rfl
  IsClass := fun _ => True
  univ_isClass := trivial
  unit_isClass := trivial
  bool_isClass := trivial
  prod_isClass := fun _ _ => trivial
  IsClassFunc := fun _ _ _ => True
  id_isClassFunc := fun _ => trivial
  comp_isClassFunc := fun _ _ => trivial
  const_isClassFunc := fun _ _ _ => trivial
  incl_univ_isClassFunc := fun _ => trivial
  retr_univ_isClassFunc := fun {A} _ a0 =>
    ⟨fun x => if h : A x.1 then ⟨x.1, h⟩ else a0, trivial, fun x => by simp [x.2]⟩
  neg_isClassFunc :=
    ⟨fun x => if x.1 = .v0 then ⟨.v1, Or.inr rfl⟩ else ⟨.v0, Or.inl rfl⟩,
     trivial, by simp, by simp⟩

theorem part3 :
    (∀ M : ClassSetModel,
      Nonempty (ElementaryTopos (SetCat M.sets)) ∧
      ¬ Nonempty (IsCartesianClosed (ClassCat M)) ∧
      ¬ Nonempty (ElementaryTopos (ClassCat M))) ∧
    Nonempty ClassSetModel :=
  ⟨fun M =>
    ⟨⟨setUniverseTopos M.sets⟩,
     classCat_not_ccc M,
     fun ⟨top⟩ => classCat_not_ccc M ⟨⟨top.term, top.prod, top.exp⟩⟩⟩,
   ⟨simpleClassSetModel⟩⟩

/-! ### Part 4: NF and NFU (`UniversalSetModel`) -/

theorem nfSetCat_no_exp (M : UniversalSetModel) (P : HasBinaryProducts (NFSetCat M)) :
    ¬ Nonempty (HasExp (NFSetCat M) P (nfUniv M) (nfBool M)) := by
  rintro ⟨E⟩
  let U1 : (NFSetCat M).Obj := ⟨fun x => x = M.v0, M.unit_isSet⟩
  let T : HasTerminal (NFSetCat M) := {
    term := U1
    toTerm := fun X => ⟨fun _ => ⟨M.v0, rfl⟩, M.const_isSetFunc X.isSet M.unit_isSet ⟨M.v0, rfl⟩⟩
    toTerm_unique := fun f => by
      cases f with
      | mk fn hfn =>
        congr
        funext x
        exact Subtype.ext (fn x).2
  }
  let c0 : (NFSetCat M).Hom (P.prod U1 (nfUniv M)) (nfBool M) :=
    ⟨fun _ => ⟨M.v0, Or.inl rfl⟩, M.const_isSetFunc _ _ ⟨M.v0, Or.inl rfl⟩⟩
  let e0 : Subtype E.exp.pred := (E.curry c0).fn ⟨M.v0, rfl⟩
  rcases M.retr_univ_isSetFunc E.exp.isSet e0 with ⟨r, hrFunc, hrRetr⟩
  let R : IsRetract (NFSetCat M) E.exp (nfUniv M) := {
    incl := ⟨fun x => ⟨x.1, trivial⟩, M.incl_univ_isSetFunc E.exp.isSet⟩
    retr := ⟨r, hrFunc⟩
    retr_incl := by
      change NFHom.mk (fun x => r ⟨x.1, trivial⟩) _ = NFHom.mk (fun x => x) _
      congr
      funext x
      exact hrRetr x
  }
  rcases M.neg_isSetFunc with ⟨neg, hnegFunc, hneg0, hneg1⟩
  let s : (NFSetCat M).Hom (nfBool M) (nfBool M) := ⟨neg, hnegFunc⟩
  apply part1 (NFSetCat M) T P (nfUniv M) (nfBool M) s _ E R
  intro b heq
  have hval : neg (b.fn ⟨M.v0, rfl⟩) = b.fn ⟨M.v0, rfl⟩ := congrFun (congrArg NFHom.fn heq) ⟨M.v0, rfl⟩
  rcases (b.fn ⟨M.v0, rfl⟩).2 with (h0 | h1)
  · have hbt : b.fn ⟨M.v0, rfl⟩ = ⟨M.v0, Or.inl rfl⟩ := Subtype.ext h0
    rw [hbt] at hval
    exact M.v0_ne_v1 (congrArg Subtype.val (hneg0.symm.trans hval)).symm
  · have hbt : b.fn ⟨M.v0, rfl⟩ = ⟨M.v1, Or.inr rfl⟩ := Subtype.ext h1
    rw [hbt] at hval
    exact M.v0_ne_v1 (congrArg Subtype.val (hneg1.symm.trans hval))

def simpleUniversalSetModel : UniversalSetModel where
  SetVal := Bool
  v0 := false
  v1 := true
  v0_ne_v1 := fun h => by cases h
  IsSet := fun _ => True
  univ_isSet := trivial
  unit_isSet := trivial
  bool_isSet := trivial
  IsSetFunc := fun _ _ _ => True
  id_isSetFunc := fun _ => trivial
  comp_isSetFunc := fun _ _ => trivial
  const_isSetFunc := fun _ _ _ => trivial
  incl_univ_isSetFunc := fun _ => trivial
  retr_univ_isSetFunc := fun {A} _ a0 =>
    ⟨fun x => if h : A x.1 then ⟨x.1, h⟩ else a0, trivial, fun x => by simp [x.2]⟩
  neg_isSetFunc :=
    ⟨fun x => if x.1 = false then ⟨true, Or.inr rfl⟩ else ⟨false, Or.inl rfl⟩,
     trivial, rfl, rfl⟩

theorem part4 :
    (∀ M : UniversalSetModel,
      (∀ (P : HasBinaryProducts (NFSetCat M)),
        ¬ Nonempty (HasExp (NFSetCat M) P (nfUniv M) (nfBool M))) ∧
      ¬ Nonempty (IsCartesianClosed (NFSetCat M)) ∧
      ¬ Nonempty (ElementaryTopos (NFSetCat M))) ∧
    Nonempty UniversalSetModel :=
  ⟨fun M =>
    ⟨nfSetCat_no_exp M,
     fun ⟨ccc⟩ => nfSetCat_no_exp M ccc.prod ⟨ccc.exp (nfUniv M) (nfBool M)⟩,
     fun ⟨top⟩ => nfSetCat_no_exp M top.prod ⟨top.exp (nfUniv M) (nfBool M)⟩⟩,
   ⟨simpleUniversalSetModel⟩⟩

end OMA_mo_499650_Proof

theorem OMA.solution : type_of% @OMA.S_mo_499650.main :=
  ⟨OMA_mo_499650_Proof.part1,
   OMA_mo_499650_Proof.part2,
   OMA_mo_499650_Proof.part3,
   OMA_mo_499650_Proof.part4⟩
