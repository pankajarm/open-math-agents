import OMAStatements.S_mo_480751

namespace OMA.S_mo_480751

/-! ### Section 1: AbGroup and AbHom helpers -/

private lemma ab_add_zero (A : AbGroup) (x : A.carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private lemma ab_add_right_neg (A : AbGroup) (x : A.carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_add_left_cancel (A : AbGroup) {a b c : A.carrier} (h : A.add c a = A.add c b) : a = b := by
  have h1 := congrArg (A.add (A.neg c)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private lemma ab_neg_unique (A : AbGroup) {a b : A.carrier} (h : A.add a b = A.zero) : b = A.neg a := by
  apply ab_add_left_cancel A (c := a)
  rw [h, ab_add_right_neg]

private lemma ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero :=
  (ab_neg_unique A (A.zero_add A.zero)).symm

private lemma ab_eq_of_add_neg_eq_zero (A : AbGroup) {a b : A.carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun x => A.add x b) h
  rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h1
  exact h1

private lemma abHom_map_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h1 := f.map_add A.zero A.zero
  rw [A.zero_add] at h1
  have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h1
  rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h2
  exact h2.symm

private lemma abHom_map_neg {A B : AbGroup} (f : AbHom A B) (x : A.carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply ab_neg_unique B
  rw [← f.map_add, ab_add_right_neg, abHom_map_zero]

private lemma abHom_inj_iff_ker_trivial {A B : AbGroup} (f : AbHom A B) :
    IsInjective f ↔ ∀ x : A.carrier, f.toFun x = B.zero → x = A.zero := by
  constructor
  · intro hinj x hx
    exact hinj x A.zero (hx.trans (abHom_map_zero f).symm)
  · intro hker x y hxy
    apply ab_eq_of_add_neg_eq_zero A
    apply hker
    rw [f.map_add, abHom_map_neg, hxy, ab_add_right_neg]

private def abHomComp {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]

private def abIsoRefl (A : AbGroup) : AbIso A A where
  toHom := ⟨id, fun _ _ => rfl⟩
  invHom := ⟨id, fun _ _ => rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def abIsoOfBij {A B : AbGroup} (f : AbHom A B)
    (hinj : IsInjective f) (hsurj : IsSurjective f) : AbIso A B where
  toHom := f
  invHom :=
    { toFun := fun y => Classical.choose (hsurj y)
      map_add := fun y1 y2 => by
        apply hinj
        rw [f.map_add, Classical.choose_spec (hsurj (B.add y1 y2)),
            Classical.choose_spec (hsurj y1), Classical.choose_spec (hsurj y2)] }
  left_inv := fun x => hinj _ _ (Classical.choose_spec (hsurj (f.toFun x)))
  right_inv := fun y => Classical.choose_spec (hsurj y)

private def zsmulNat (A : AbGroup) : Nat → A.carrier → A.carrier
  | 0, _ => A.zero
  | n + 1, x => A.add (zsmulNat A n x) x

private def zsmul (A : AbGroup) : Int → A.carrier → A.carrier
  | Int.ofNat n, x => zsmulNat A n x
  | Int.negSucc n, x => A.neg (zsmulNat A (n + 1) x)

private def toInt (x : intGroup.carrier) : Int := x

private lemma abHom_int_int (f : AbHom intGroup intGroup) (k : Int) :
    toInt (f.toFun k) = k * toInt (f.toFun (1 : Int)) := by
  let g : Int → Int := fun x => toInt (f.toFun x)
  have hg_add : ∀ x y : Int, g (x + y) = g x + g y := f.map_add
  have hg_zero : g 0 = 0 := abHom_map_zero f
  have hg_neg : ∀ x : Int, g (-x) = -g x := abHom_map_neg f
  have hnat : ∀ n : Nat, g (n : Int) = (n : Int) * g 1 := by
    intro n
    induction n with
    | zero => simpa using hg_zero
    | succ n ih =>
      have h2 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := rfl
      rw [h2, hg_add, ih, Int.add_mul, Int.one_mul]
  change g k = k * g 1
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    have h2 : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
    rw [h2, hg_neg, hnat (n + 1), Int.neg_mul]

private lemma zsmul_add (A : AbGroup) (a b : Int) (x : A.carrier) :
    zsmul A (a + b) x = A.add (zsmul A a x) (zsmul A b x) := by
  have hnat : ∀ m n : Nat, zsmulNat A (m + n) x = A.add (zsmulNat A m x) (zsmulNat A n x) := by
    intro m n
    induction n with
    | zero => simp [zsmulNat, ab_add_zero]
    | succ n ih =>
      have h1 : m + (n + 1) = (m + n) + 1 := Nat.add_assoc m n 1
      rw [h1]
      simp only [zsmulNat, ih, A.add_assoc]
  have hneg_add : ∀ u v : A.carrier, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := by
    intro u v
    symm; apply ab_neg_unique A
    rw [A.add_assoc, ← A.add_assoc v (A.neg u), A.add_comm v (A.neg u),
        A.add_assoc, ab_add_right_neg, ab_add_zero, ab_add_right_neg]
  have hsub : ∀ m n : Nat, zsmul A ((m : Int) - (n : Int)) x = A.add (zsmulNat A m x) (A.neg (zsmulNat A n x)) := by
    intro m n
    by_cases h : n ≤ m
    · have hm : m = (m - n) + n := by omega
      have heq : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
      rw [heq]
      change zsmulNat A (m - n) x = A.add (zsmulNat A m x) (A.neg (zsmulNat A n x))
      symm
      calc A.add (zsmulNat A m x) (A.neg (zsmulNat A n x))
          = A.add (zsmulNat A ((m - n) + n) x) (A.neg (zsmulNat A n x)) := by rw [← hm]
        _ = A.add (A.add (zsmulNat A (m - n) x) (zsmulNat A n x)) (A.neg (zsmulNat A n x)) := by rw [hnat]
        _ = A.add (zsmulNat A (m - n) x) (A.add (zsmulNat A n x) (A.neg (zsmulNat A n x))) := A.add_assoc _ _ _
        _ = zsmulNat A (m - n) x := by rw [ab_add_right_neg, ab_add_zero]
    · have hn : n = (n - m) + m := by omega
      have heq : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by omega
      rw [heq]
      dsimp only [zsmul]
      have hnm : n - m - 1 + 1 = n - m := by omega
      rw [hnm]
      symm
      calc A.add (zsmulNat A m x) (A.neg (zsmulNat A n x))
          = A.add (zsmulNat A m x) (A.neg (zsmulNat A ((n - m) + m) x)) := by rw [← hn]
        _ = A.add (zsmulNat A m x) (A.add (A.neg (zsmulNat A (n - m) x)) (A.neg (zsmulNat A m x))) := by
            rw [hnat, hneg_add]
        _ = A.add (A.add (zsmulNat A m x) (A.neg (zsmulNat A m x))) (A.neg (zsmulNat A (n - m) x)) := by
            rw [A.add_comm (A.neg (zsmulNat A (n - m) x)), ← A.add_assoc]
        _ = A.neg (zsmulNat A (n - m) x) := by rw [ab_add_right_neg, A.zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n =>
      have heq : (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by omega
      change zsmul A ((m : Int) + Int.negSucc n) x = _
      rw [heq]; exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int) := by omega
      change zsmul A (Int.negSucc m + (n : Int)) x = _
      rw [heq, hsub n (m + 1), A.add_comm]; rfl
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [heq]
      dsimp only [zsmul]
      have hmn : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hmn, hnat (m + 1) (n + 1), hneg_add]

/-! ### Section 2: Part 1 — Exact EHP-Freudenthal reduction theorem -/

private lemma hopf_P (D : EHPFreudenthalData) (k : Int) :
    toInt (D.h.toFun (D.P.toFun k)) = 2 * k := by
  have h1 := abHom_int_int (abHomComp D.h D.P) k
  change toInt (D.h.toFun (D.P.toFun k)) = k * toInt (D.h.toFun (D.P.toFun (1 : Int))) at h1
  rw [D.hopf_whitehead] at h1
  change toInt (D.h.toFun (D.P.toFun k)) = k * 2 at h1
  omega

private lemma part1_zero_iff_inj (D : EHPFreudenthalData) :
    IsZeroHom D.E ↔ IsInjective D.h := by
  rw [abHom_inj_iff_ker_trivial]
  constructor
  · intro hE x hx
    rcases (D.ehp_exact x).mp hx with ⟨u, rfl⟩
    exact hE u
  · intro hker u
    apply hker
    exact (D.ehp_exact (D.E.toFun u)).mpr ⟨u, rfl⟩

private def kerToStable (D : EHPFreudenthalData) : AbHom (kerGroup D.h) D.piStable where
  toFun x := D.stab.toFun x.val
  map_add x y := D.stab.map_add x.val y.val

private lemma kerToStable_inj (D : EHPFreudenthalData) : IsInjective (kerToStable D) := by
  rw [abHom_inj_iff_ker_trivial]
  rintro ⟨x, hx⟩ hst
  rcases (D.stab_ker x).mp hst with ⟨k, rfl⟩
  have hp := hopf_P D k
  have hx0 : toInt (D.h.toFun (D.P.toFun k)) = 0 := hx
  rw [hp] at hx0
  have hk0 : k = 0 := by omega
  subst hk0
  exact Subtype.ext (abHom_map_zero D.P)

private lemma part1_hopfTwo (D : EHPFreudenthalData) (h2 : HasHopfInvTwoOnly D) :
    Nonempty (AbIso (kerGroup D.h) D.piStable) ∧
    (IsZeroHom D.E ↔ IsTrivialGroup D.piStable) ∧
    (IsZeroHom D.E → Nonempty (AbIso D.piTarget intGroup)) ∧
    (∀ (d : Nat) (hd : 2 ≤ d) (q : AbHom D.piStable (zModGroup d (by omega))),
      IsSurjective q → ¬ IsZeroHom D.E) := by
  have hsurj : IsSurjective (kerToStable D) := by
    intro y
    rcases D.stab_surj y with ⟨x, hxy⟩
    rcases h2 x with ⟨k, hkx⟩
    refine ⟨⟨D.piTarget.add x (D.piTarget.neg (D.P.toFun k)), ?_⟩, ?_⟩
    · change toInt (D.h.toFun (D.piTarget.add x (D.piTarget.neg (D.P.toFun k)))) = 0
      rw [D.h.map_add, abHom_map_neg]
      change toInt (D.h.toFun x) + -toInt (D.h.toFun (D.P.toFun k)) = 0
      rw [show toInt (D.h.toFun x) = 2 * k from hkx, hopf_P]; omega
    · dsimp only [kerToStable]
      rw [D.stab.map_add, abHom_map_neg, hxy]
      have hPk : D.stab.toFun (D.P.toFun k) = D.piStable.zero := (D.stab_ker _).mpr ⟨k, rfl⟩
      rw [hPk, ab_neg_zero, ab_add_zero]
  let isoKer : AbIso (kerGroup D.h) D.piStable := abIsoOfBij (kerToStable D) (kerToStable_inj D) hsurj
  have hiff : IsZeroHom D.E ↔ IsTrivialGroup D.piStable := by
    rw [part1_zero_iff_inj, abHom_inj_iff_ker_trivial]
    constructor
    · intro hker y
      have h1 := isoKer.right_inv y
      have h2 : isoKer.invHom.toFun y = (kerGroup D.h).zero :=
        Subtype.ext (hker _ (isoKer.invHom.toFun y).property)
      rw [← h1, h2, abHom_map_zero]
    · intro htriv x hx
      have h1 := isoKer.left_inv ⟨x, hx⟩
      have h2 : isoKer.toHom.toFun ⟨x, hx⟩ = D.piStable.zero := htriv _
      rw [h2, abHom_map_zero] at h1
      exact (congrArg Subtype.val h1).symm
  refine ⟨⟨isoKer⟩, hiff, ?_, ?_⟩
  · intro hE
    have hinj : IsInjective D.h := (part1_zero_iff_inj D).mp hE
    refine ⟨{
      toHom := {
        toFun := fun x => toInt (D.h.toFun x) / 2
        map_add := fun x y => by
          rcases h2 x with ⟨kx, hkx⟩
          rcases h2 y with ⟨ky, hky⟩
          change toInt (D.h.toFun (D.piTarget.add x y)) / 2 = toInt (D.h.toFun x) / 2 + toInt (D.h.toFun y) / 2
          rw [D.h.map_add]
          change (toInt (D.h.toFun x) + toInt (D.h.toFun y)) / 2 = toInt (D.h.toFun x) / 2 + toInt (D.h.toFun y) / 2
          change toInt (D.h.toFun x) = 2 * kx at hkx
          change toInt (D.h.toFun y) = 2 * ky at hky
          rw [hkx, hky]; omega }
      invHom := D.P
      left_inv := fun x => by
        apply hinj
        rcases h2 x with ⟨k, hk⟩
        have hp := hopf_P D (toInt (D.h.toFun x) / 2)
        have hkx : toInt (D.h.toFun x) = 2 * k := hk
        exact hp.trans (by rw [hkx, hk]; omega)
      right_inv := fun (k : Int) => by
        change toInt (D.h.toFun (D.P.toFun k)) / 2 = k
        rw [hopf_P]; omega }⟩
  · intro d hd q hq hE
    have htriv : IsTrivialGroup D.piStable := hiff.mp hE
    rcases hq ⟨1, by omega⟩ with ⟨y, hy⟩
    rw [htriv y, abHom_map_zero] at hy
    have h01 : (0 : Nat) = 1 := congrArg Fin.val hy
    omega

private lemma part1_hopfOne (D : EHPFreudenthalData) (h1 : HasHopfInvOne D) :
    (∃ (i : AbHom (kerGroup D.h) D.piStable)
       (p : AbHom D.piStable (zModGroup 2 (by omega))),
      IsShortExact (kerGroup D.h) D.piStable (zModGroup 2 (by omega)) i p) ∧
    (IsZeroHom D.E ↔ Nonempty (AbIso D.piStable (zModGroup 2 (by omega)))) ∧
    (IsZeroHom D.E → Nonempty (AbIso D.piTarget intGroup)) ∧
    (∀ (d : Nat) (hd : 3 ≤ d) (q : AbHom D.piStable (zModGroup d (by omega))),
      IsSurjective q → ¬ IsZeroHom D.E) := by
  rcases h1 with ⟨g, hg⟩
  have hmod_wd : ∀ x1 x2 : D.piTarget.carrier,
      D.stab.toFun x1 = D.stab.toFun x2 →
      (toInt (D.h.toFun x1) % 2).toNat = (toInt (D.h.toFun x2) % 2).toNat := by
    intro x1 x2 hst
    have hker : D.stab.toFun (D.piTarget.add x1 (D.piTarget.neg x2)) = D.piStable.zero := by
      rw [D.stab.map_add, abHom_map_neg, hst, ab_add_right_neg]
    rcases (D.stab_ker _).mp hker with ⟨k, hk⟩
    have hsub : toInt (D.h.toFun x1) - toInt (D.h.toFun x2) = 2 * k := by
      have := congrArg (fun z => toInt (D.h.toFun z)) hk
      rw [hopf_P, D.h.map_add, abHom_map_neg] at this
      change 2 * k = toInt (D.h.toFun x1) + -toInt (D.h.toFun x2) at this
      omega
    omega
  let pFun : D.piStable.carrier → Fin 2 := fun y =>
    ⟨(toInt (D.h.toFun (Classical.choose (D.stab_surj y))) % 2).toNat, by omega⟩
  have hp_eq : ∀ (x : D.piTarget.carrier) (y : D.piStable.carrier),
      D.stab.toFun x = y → pFun y = ⟨(toInt (D.h.toFun x) % 2).toNat, by omega⟩ := by
    intro x y hxy
    apply Fin.ext
    exact hmod_wd _ _ ((Classical.choose_spec (D.stab_surj y)).trans hxy.symm)
  let p : AbHom D.piStable (zModGroup 2 (by omega)) :=
    { toFun := pFun
      map_add := fun y1 y2 => by
        let x1 := Classical.choose (D.stab_surj y1)
        let x2 := Classical.choose (D.stab_surj y2)
        have hx1 : D.stab.toFun x1 = y1 := Classical.choose_spec (D.stab_surj y1)
        have hx2 : D.stab.toFun x2 = y2 := Classical.choose_spec (D.stab_surj y2)
        have hx12 : D.stab.toFun (D.piTarget.add x1 x2) = D.piStable.add y1 y2 := by
          rw [D.stab.map_add, hx1, hx2]
        rw [hp_eq _ _ hx12, hp_eq _ _ hx1, hp_eq _ _ hx2]
        apply Fin.ext
        dsimp only [zModGroup]
        rw [D.h.map_add]
        change ((toInt (D.h.toFun x1) + toInt (D.h.toFun x2)) % 2).toNat =
          ((toInt (D.h.toFun x1) % 2).toNat + (toInt (D.h.toFun x2) % 2).toNat) % 2
        omega }
  have hp_surj : IsSurjective p := by
    intro z
    match z with
    | ⟨0, _⟩ =>
      refine ⟨D.piStable.zero, ?_⟩
      exact abHom_map_zero p
    | ⟨1, _⟩ =>
      refine ⟨D.stab.toFun g, ?_⟩
      rw [show p.toFun (D.stab.toFun g) = pFun (D.stab.toFun g) from rfl, hp_eq g _ rfl]
      apply Fin.ext; change (toInt (D.h.toFun g) % 2).toNat = 1
      rw [show toInt (D.h.toFun g) = 1 from hg]; rfl
  have hexact : ∀ y : D.piStable.carrier,
      p.toFun y = (zModGroup 2 (by omega)).zero ↔ ∃ a : (kerGroup D.h).carrier, (kerToStable D).toFun a = y := by
    intro y
    constructor
    · intro hp0
      rcases D.stab_surj y with ⟨x, hxy⟩
      have hp' := hp_eq x y hxy
      rw [show p.toFun y = pFun y from rfl, hp'] at hp0
      have hmod0 : (toInt (D.h.toFun x) % 2).toNat = 0 := congrArg Fin.val hp0
      let k : Int := toInt (D.h.toFun x) / 2
      have hk : toInt (D.h.toFun x) = 2 * k := by dsimp only [k]; omega
      refine ⟨⟨D.piTarget.add x (D.piTarget.neg (D.P.toFun k)), ?_⟩, ?_⟩
      · change toInt (D.h.toFun (D.piTarget.add x (D.piTarget.neg (D.P.toFun k)))) = 0
        rw [D.h.map_add, abHom_map_neg]
        change toInt (D.h.toFun x) + -toInt (D.h.toFun (D.P.toFun k)) = 0
        rw [hk, hopf_P]; omega
      · dsimp only [kerToStable]
        rw [D.stab.map_add, abHom_map_neg, hxy, (D.stab_ker _).mpr ⟨k, rfl⟩, ab_neg_zero, ab_add_zero]
    · rintro ⟨⟨x, hx⟩, rfl⟩
      rw [show p.toFun ((kerToStable D).toFun ⟨x, hx⟩) = pFun (D.stab.toFun x) from rfl,
          hp_eq x _ rfl]
      apply Fin.ext
      change (toInt (D.h.toFun x) % 2).toNat = 0
      rw [show toInt (D.h.toFun x) = 0 from hx]; rfl
  have hses : IsShortExact (kerGroup D.h) D.piStable (zModGroup 2 (by omega)) (kerToStable D) p :=
    ⟨kerToStable_inj D, hp_surj, hexact⟩
  have hiff : IsZeroHom D.E ↔ Nonempty (AbIso D.piStable (zModGroup 2 (by omega))) := by
    rw [part1_zero_iff_inj, abHom_inj_iff_ker_trivial]
    constructor
    · intro hker
      have hp_inj : IsInjective p := by
        rw [abHom_inj_iff_ker_trivial]
        intro y hy
        rcases (hexact y).mp hy with ⟨⟨x, hx⟩, rfl⟩
        dsimp only [kerToStable]
        rw [hker x hx, abHom_map_zero]
      exact ⟨abIsoOfBij p hp_inj hp_surj⟩
    · rintro ⟨iso⟩ x hx
      -- In piStable ≅ Fin 2, every element y satisfies y = 0 ∨ y = iso.invHom 1.
      -- Since p(stab g) = 1 ≠ 0, stab g ≠ 0, so stab g = iso.invHom 1.
      -- Since p(stab x) = 0 ≠ 1, stab x ≠ stab g, so stab x = 0!
      have hst_g_ne : D.stab.toFun g ≠ D.piStable.zero := by
        intro h0
        have hp1 : p.toFun (D.stab.toFun g) = ⟨1, by omega⟩ := by
          rw [show p.toFun _ = pFun _ from rfl, hp_eq g _ rfl]
          apply Fin.ext; change (toInt (D.h.toFun g) % 2).toNat = 1
          rw [show toInt (D.h.toFun g) = 1 from hg]; rfl
        rw [h0, abHom_map_zero] at hp1
        have : (0 : Nat) = 1 := congrArg Fin.val hp1
        omega
      have hst_x_ne_g : D.stab.toFun x ≠ D.stab.toFun g := by
        intro heq
        have hp0 : p.toFun (D.stab.toFun x) = ⟨0, by omega⟩ := (hexact _).mpr ⟨⟨x, hx⟩, rfl⟩
        have hp1 : p.toFun (D.stab.toFun g) = ⟨1, by omega⟩ := by
          rw [show p.toFun _ = pFun _ from rfl, hp_eq g _ rfl]
          apply Fin.ext; change (toInt (D.h.toFun g) % 2).toNat = 1
          rw [show toInt (D.h.toFun g) = 1 from hg]; rfl
        rw [heq, hp1] at hp0
        have : (1 : Nat) = 0 := congrArg Fin.val hp0
        omega
      have hst_x_zero : D.stab.toFun x = D.piStable.zero := by
        have hfg : iso.toHom.toFun (D.stab.toFun g) = ⟨1, by omega⟩ := by
          match hval : iso.toHom.toFun (D.stab.toFun g) with
          | ⟨0, _⟩ =>
            exfalso; apply hst_g_ne
            rw [← iso.left_inv (D.stab.toFun g), hval]
            exact abHom_map_zero iso.invHom
          | ⟨1, _⟩ => rfl
        match hval : iso.toHom.toFun (D.stab.toFun x) with
        | ⟨0, _⟩ =>
          rw [← iso.left_inv (D.stab.toFun x), hval]
          exact abHom_map_zero iso.invHom
        | ⟨1, _⟩ =>
          exfalso; apply hst_x_ne_g
          rw [← iso.left_inv (D.stab.toFun x), ← iso.left_inv (D.stab.toFun g), hval, hfg]
      have hker0 : (⟨x, hx⟩ : (kerGroup D.h).carrier) = (kerGroup D.h).zero :=
        kerToStable_inj D _ _ (hst_x_zero.trans (abHom_map_zero (kerToStable D)).symm)
      exact congrArg Subtype.val hker0
  refine ⟨⟨kerToStable D, p, hses⟩, hiff, ?_, ?_⟩
  · intro hE
    have hinj : IsInjective D.h := (part1_zero_iff_inj D).mp hE
    let hinv_hom : AbHom intGroup D.piTarget :=
      { toFun := fun k => zsmul D.piTarget k g
        map_add := fun a b => zsmul_add D.piTarget a b g }
    have hcomp : ∀ k : Int, D.h.toFun (hinv_hom.toFun k) = k := by
      intro k
      have h1 := abHom_int_int (abHomComp D.h hinv_hom) k
      dsimp only [abHomComp, hinv_hom] at h1
      have hg1 : zsmul D.piTarget (1 : Int) g = g := D.piTarget.zero_add g
      rw [hg1, show toInt (D.h.toFun g) = 1 from hg, Int.mul_one] at h1
      exact h1
    refine ⟨{
      toHom := D.h
      invHom := hinv_hom
      left_inv := fun x => hinj _ _ (hcomp (D.h.toFun x))
      right_inv := hcomp }⟩
  · intro d hd q hq hE
    rcases hiff.mp hE with ⟨iso⟩
    rcases hq ⟨0, by omega⟩ with ⟨y0, hy0⟩
    rcases hq ⟨1, by omega⟩ with ⟨y1, hy1⟩
    rcases hq ⟨2, by omega⟩ with ⟨y2, hy2⟩
    have hfin2 : ∀ y : D.piStable.carrier, y = iso.invHom.toFun ⟨0, by omega⟩ ∨ y = iso.invHom.toFun ⟨1, by omega⟩ := by
      intro y
      match hval : iso.toHom.toFun y with
      | ⟨0, _⟩ => left; rw [← iso.left_inv y, hval]
      | ⟨1, _⟩ => right; rw [← iso.left_inv y, hval]
    rcases hfin2 y0 with e0 | e0 <;> rcases hfin2 y1 with e1 | e1 <;> rcases hfin2 y2 with e2 | e2
    · rw [e0] at hy0; rw [e1] at hy1; have : (0 : Nat) = 1 := congrArg Fin.val (hy0.symm.trans hy1); omega
    · rw [e0] at hy0; rw [e1] at hy1; have : (0 : Nat) = 1 := congrArg Fin.val (hy0.symm.trans hy1); omega
    · rw [e0] at hy0; rw [e2] at hy2; have : (0 : Nat) = 2 := congrArg Fin.val (hy0.symm.trans hy2); omega
    · rw [e1] at hy1; rw [e2] at hy2; have : (1 : Nat) = 2 := congrArg Fin.val (hy1.symm.trans hy2); omega
    · rw [e1] at hy1; rw [e2] at hy2; have : (1 : Nat) = 2 := congrArg Fin.val (hy1.symm.trans hy2); omega
    · rw [e0] at hy0; rw [e2] at hy2; have : (0 : Nat) = 2 := congrArg Fin.val (hy0.symm.trans hy2); omega
    · rw [e0] at hy0; rw [e1] at hy1; have : (0 : Nat) = 1 := congrArg Fin.val (hy0.symm.trans hy1); omega
    · rw [e0] at hy0; rw [e1] at hy1; have : (0 : Nat) = 1 := congrArg Fin.val (hy0.symm.trans hy1); omega

/-! ### Section 3: Part 3 — Concrete realizations for `m = 2, 4, 6, 8, 14` -/

private def prodGroup (A B : AbGroup) : AbGroup where
  carrier := A.carrier × B.carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc _ _ _ := Prod.ext (A.add_assoc _ _ _) (B.add_assoc _ _ _)
  zero_add _ := Prod.ext (A.zero_add _) (B.zero_add _)
  add_comm _ _ := Prod.ext (A.add_comm _ _) (B.add_comm _ _)
  add_left_neg _ := Prod.ext (A.add_left_neg _) (B.add_left_neg _)

private lemma int_emod_toNat_lt (x : Int) (n : Nat) (hn : 0 < n) :
    (x % (n : Int)).toNat < n := by
  have h1 : 0 ≤ x % (n : Int) := Int.emod_nonneg x (by omega)
  have h2 : x % (n : Int) < (n : Int) := Int.emod_lt_of_pos x (by omega)
  omega

private lemma int_emod_add_toNat (x y : Int) (n : Nat) (hn : 0 < n) :
    ((x + y) % (n : Int)).toNat = ((x % (n : Int)).toNat + (y % (n : Int)).toNat) % n := by
  have hx1 : 0 ≤ x % (n : Int) := Int.emod_nonneg x (by omega)
  have hx2 : x % (n : Int) < (n : Int) := Int.emod_lt_of_pos x (by omega)
  have hy1 : 0 ≤ y % (n : Int) := Int.emod_nonneg y (by omega)
  have hy2 : y % (n : Int) < (n : Int) := Int.emod_lt_of_pos y (by omega)
  have hxy1 : 0 ≤ (x + y) % (n : Int) := Int.emod_nonneg (x + y) (by omega)
  have hxy2 : (x + y) % (n : Int) < (n : Int) := Int.emod_lt_of_pos (x + y) (by omega)
  have hmod : (x + y) % (n : Int) = (x % (n : Int) + y % (n : Int)) % (n : Int) := Int.add_emod x y (n : Int)
  have hcast : (((x % (n : Int)).toNat + (y % (n : Int)).toNat) % n : Nat) =
      ((x % (n : Int) + y % (n : Int)) % (n : Int)).toNat := by
    have hsum : (((x % (n : Int)).toNat + (y % (n : Int)).toNat : Nat) : Int) =
        x % (n : Int) + y % (n : Int) := by omega
    have hlt : 0 ≤ (x % (n : Int) + y % (n : Int)) % (n : Int) := Int.emod_nonneg _ (by omega)
    rw [← hsum]
    have hnat : ((x % (n : Int)).toNat + (y % (n : Int)).toNat : Nat) % n =
        ((((x % (n : Int)).toNat + (y % (n : Int)).toNat : Nat) : Int) % (n : Int)).toNat := by
      rw [← Int.natCast_emod]; rfl
    exact hnat
  rw [hcast, ← hmod]

private def dataD2 : EHPFreudenthalData where
  piUnstable := zModGroup 1 (by decide)
  piTarget := intGroup
  piStable := zModGroup 2 (by decide)
  E := ⟨fun _ => (0 : Int), fun _ _ => rfl⟩
  h := ⟨id, fun _ _ => rfl⟩
  P := ⟨fun (k : Int) => (2 : Int) * k, fun (x y : Int) => Int.mul_add 2 x y⟩
  stab := ⟨fun (x : Int) => ⟨(x % 2).toNat, by omega⟩, fun (x y : Int) => by
    apply Fin.ext; dsimp only [intGroup, zModGroup]; omega⟩
  ehp_exact (x : Int) := ⟨fun hx => ⟨⟨0, by decide⟩, hx.symm⟩, fun ⟨_, hu⟩ => hu.symm⟩
  stab_surj y := ⟨(y.val : Int), by apply Fin.ext; dsimp only; have := y.isLt; omega⟩
  stab_ker (x : Int) := ⟨fun hx => ⟨x / 2, by have : (x % 2).toNat = 0 := congrArg Fin.val hx; change 2 * (x / 2) = x; omega⟩,
    fun ⟨(k : Int), hk⟩ => by subst hk; apply Fin.ext; dsimp only [zModGroup]; omega⟩
  hopf_whitehead := rfl

private def dataD6 : EHPFreudenthalData where
  piUnstable := zModGroup 1 (by decide)
  piTarget := intGroup
  piStable := zModGroup 1 (by decide)
  E := ⟨fun _ => (0 : Int), fun _ _ => rfl⟩
  h := ⟨fun (x : Int) => (2 : Int) * x, fun (x y : Int) => Int.mul_add 2 x y⟩
  P := ⟨id, fun _ _ => rfl⟩
  stab := ⟨fun _ => ⟨0, by decide⟩, fun _ _ => rfl⟩
  ehp_exact (x : Int) := ⟨fun hx => ⟨⟨0, by decide⟩, by change 2 * x = 0 at hx; change (0 : Int) = x; omega⟩,
    fun ⟨_, hu⟩ => by rw [← hu]; rfl⟩
  stab_surj y := ⟨(0 : Int), Fin.ext (by have := y.isLt; omega)⟩
  stab_ker (x : Int) := ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  hopf_whitehead := rfl

private def dataHopfOne (n : Nat) (hn : 0 < n) : EHPFreudenthalData where
  piUnstable := zModGroup n hn
  piTarget := prodGroup intGroup (zModGroup n hn)
  piStable := zModGroup (2 * n) (by omega)
  E := ⟨fun y => ((0 : Int), y), fun _ _ => rfl⟩
  h := ⟨fun (p : Int × Fin n) => p.1, fun _ _ => rfl⟩
  P := ⟨fun (k : Int) => ((2 : Int) * k, ⟨(k % (n : Int)).toNat, int_emod_toNat_lt k n hn⟩),
    fun (x y : Int) => by
      apply Prod.ext
      · exact Int.mul_add 2 x y
      · apply Fin.ext; dsimp only [zModGroup, intGroup]
        exact int_emod_add_toNat x y n hn⟩
  stab := ⟨fun (p : Int × Fin n) =>
      ⟨((p.1 - 2 * (p.2.val : Int)) % ((2 * n : Nat) : Int)).toNat, int_emod_toNat_lt _ (2 * n) (by omega)⟩,
    fun (p q : Int × Fin n) => by
      apply Fin.ext
      dsimp only [prodGroup, intGroup, zModGroup]
      have hdiv_nat : (p.2.val + q.2.val) % n + n * ((p.2.val + q.2.val) / n) = p.2.val + q.2.val := by
        rw [Nat.add_comm]; exact Nat.div_add_mod (p.2.val + q.2.val) n
      have hmod : (((p.2.val + q.2.val) % n : Nat) : Int) =
          (p.2.val : Int) + (q.2.val : Int) - (n : Int) * (((p.2.val + q.2.val) / n : Nat) : Int) := by
        have hcast := congrArg (fun k : Nat => (k : Int)) hdiv_nat
        simp only [Int.natCast_add, Int.natCast_mul] at hcast
        omega
      have h1 : (p.1 + q.1 - 2 * (((p.2.val + q.2.val) % n : Nat) : Int)) % ((2 * n : Nat) : Int) =
          ((p.1 - 2 * (p.2.val : Int)) + (q.1 - 2 * (q.2.val : Int))) % ((2 * n : Nat) : Int) := by
        rw [hmod]
        have h2 : p.1 + q.1 - 2 * ((p.2.val : Int) + (q.2.val : Int) - (n : Int) * (((p.2.val + q.2.val) / n : Nat) : Int)) =
            ((p.1 - 2 * (p.2.val : Int)) + (q.1 - 2 * (q.2.val : Int))) + ((2 * n : Nat) : Int) * (((p.2.val + q.2.val) / n : Nat) : Int) := by
          rw [Int.natCast_mul, Int.mul_assoc]; omega
        rw [h2, Int.add_mul_emod_self_left]
      rw [h1]
      exact int_emod_add_toNat (p.1 - 2 * (p.2.val : Int)) (q.1 - 2 * (q.2.val : Int)) (2 * n) (by omega)⟩
  ehp_exact (p : Int × Fin n) := ⟨fun hp => ⟨p.2, Prod.ext hp.symm rfl⟩, fun ⟨u, hu⟩ => by rw [← hu]⟩
  stab_surj y := ⟨((y.val : Int), ⟨0, hn⟩), by
    apply Fin.ext; dsimp only
    have hy := y.isLt
    have h1 : (y.val : Int) - 2 * ((0 : Nat) : Int) = (y.val : Int) := by omega
    rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]; rfl⟩
  stab_ker (p : Int × Fin n) := by
    constructor
    · intro hp
      have h0 : ((p.1 - 2 * (p.2.val : Int)) % ((2 * n : Nat) : Int)).toNat = 0 := congrArg Fin.val hp
      have hnn : 0 ≤ (p.1 - 2 * (p.2.val : Int)) % ((2 * n : Nat) : Int) := Int.emod_nonneg _ (by omega)
      have hdiv : (p.1 - 2 * (p.2.val : Int)) % ((2 * n : Nat) : Int) = 0 := by omega
      let q : Int := (p.1 - 2 * (p.2.val : Int)) / ((2 * n : Nat) : Int)
      have hq : p.1 - 2 * (p.2.val : Int) = ((2 * n : Nat) : Int) * q := by
        have hdm := Int.mul_ediv_add_emod (p.1 - 2 * (p.2.val : Int)) ((2 * n : Nat) : Int)
        rw [hdiv, Int.add_zero] at hdm
        exact hdm.symm
      refine ⟨(p.2.val : Int) + (n : Int) * q, ?_⟩
      apply Prod.ext
      · change 2 * ((p.2.val : Int) + (n : Int) * q) = p.1
        rw [Int.natCast_mul, Int.mul_assoc] at hq
        rw [Int.mul_add]
        omega
      · apply Fin.ext; dsimp only
        have hp2 := p.2.isLt
        rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; rfl
    · rintro ⟨(k : Int), rfl⟩
      apply Fin.ext; dsimp only [zModGroup]
      have hk1 : 0 ≤ k % (n : Int) := Int.emod_nonneg k (by omega)
      have hk : ((k % (n : Int)).toNat : Int) = k % (n : Int) := by omega
      rw [hk]
      have hdiv : 2 * k - 2 * (k % (n : Int)) = ((2 * n : Nat) : Int) * (k / (n : Int)) := by
        have hdm := Int.mul_ediv_add_emod k (n : Int)
        rw [Int.natCast_mul, Int.mul_assoc]
        omega
      rw [hdiv, Int.mul_emod_right]; rfl
  hopf_whitehead := rfl

private def dataD14 : EHPFreudenthalData where
  piUnstable := zModGroup 3 (by decide)
  piTarget := prodGroup intGroup (zModGroup 3 (by decide))
  piStable := zModGroup 3 (by decide)
  E := ⟨fun y => ((0 : Int), y), fun _ _ => rfl⟩
  h := ⟨fun (p : Int × Fin 3) => (2 : Int) * p.1, fun (p q : Int × Fin 3) => Int.mul_add 2 p.1 q.1⟩
  P := ⟨fun (k : Int) => (k, ⟨0, by decide⟩), fun _ _ => Prod.ext rfl rfl⟩
  stab := ⟨fun (p : Int × Fin 3) => p.2, fun _ _ => rfl⟩
  ehp_exact (p : Int × Fin 3) := ⟨fun hp => ⟨p.2, Prod.ext (by change 2 * p.1 = 0 at hp; change (0 : Int) = p.1; omega) rfl⟩,
    fun ⟨u, hu⟩ => by rw [← hu]; rfl⟩
  stab_surj y := ⟨((0 : Int), y), rfl⟩
  stab_ker (p : Int × Fin 3) := ⟨fun hp => ⟨p.1, Prod.ext rfl hp.symm⟩, fun ⟨(k : Int), hk⟩ => by rw [← hk]; rfl⟩
  hopf_whitehead := rfl

end OMA.S_mo_480751

open OMA.S_mo_480751 in
theorem OMA.solution : type_of% @OMA.S_mo_480751.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro D
    exact ⟨part1_zero_iff_inj D, part1_hopfTwo D, part1_hopfOne D⟩
  · intro m hm hev
    omega
  · refine ⟨dataD2, dataHopfOne 12 (by decide), dataD6, dataHopfOne 120 (by decide), dataD14, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨⟨(1 : Int), rfl⟩, ⟨abIsoRefl _⟩, fun _ => rfl⟩
    · refine ⟨⟨((1 : Int), (⟨0, by decide⟩ : Fin 12)), rfl⟩, ⟨abIsoRefl (zModGroup 24 (by decide))⟩, fun hE => ?_⟩
      have h := congrArg (fun (p : Int × Fin 12) => p.2.val) (hE ⟨1, by decide⟩)
      exact absurd h (by decide)
    · exact ⟨fun (x : Int) => ⟨x, rfl⟩, fun y => Fin.ext (by have := y.isLt; omega), fun _ => rfl⟩
    · refine ⟨⟨((1 : Int), (⟨0, by decide⟩ : Fin 120)), rfl⟩, ⟨abIsoRefl (zModGroup 240 (by decide))⟩, fun hE => ?_⟩
      have h := congrArg (fun (p : Int × Fin 120) => p.2.val) (hE ⟨1, by decide⟩)
      exact absurd h (by decide)
    · refine ⟨fun (p : Int × Fin 3) => ⟨p.1, rfl⟩, ⟨abIsoRefl (zModGroup 3 (by decide))⟩, fun hE => ?_⟩
      have h := congrArg (fun (p : Int × Fin 3) => p.2.val) (hE ⟨1, by decide⟩)
      exact absurd h (by decide)
