import OMAStatements.S_mo_281090

open OMA.S_mo_281090

section DVFieldLemmas

variable (F : DVField)

private lemma f_add_zero (a : F.K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private lemma f_add_right_neg (a : F.K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private lemma f_mul_one (a : F.K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private lemma f_right_distrib (a b c : F.K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private lemma f_mul_zero (a : F.K) : F.mul a F.zero = F.zero := by
  have hd := F.left_distrib a F.zero F.zero
  rw [F.zero_add] at hd
  have h1 := congrArg (F.add (F.neg (F.mul a F.zero))) hd
  rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h1
  exact h1.symm

private lemma f_zero_mul (a : F.K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private lemma f_mul_neg (a b : F.K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have hd := F.left_distrib a (F.neg b) b
  rw [F.add_left_neg, f_mul_zero] at hd
  have h1 := congrArg (F.add (F.neg (F.mul a b))) hd
  rw [f_add_zero, F.add_comm (F.neg (F.mul a b)), F.add_assoc,
      f_add_right_neg, f_add_zero] at h1
  exact h1.symm

private lemma f_neg_mul (a b : F.K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private lemma f_neg_neg (a : F.K) : F.neg (F.neg a) = a := by
  have h1 := F.add_left_neg (F.neg a)
  have h2 := congrArg (fun z => F.add z a) h1
  rw [F.zero_add, F.add_assoc, F.add_left_neg, f_add_zero] at h2
  exact h2

private lemma f_neg_add (a b : F.K) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have h : F.add (F.add a b) (F.add (F.neg a) (F.neg b)) = F.zero := by
    rw [F.add_assoc, ← F.add_assoc b (F.neg a), F.add_comm b (F.neg a),
        F.add_assoc (F.neg a) b (F.neg b), f_add_right_neg, f_add_zero, f_add_right_neg]
  have h2 := congrArg (F.add (F.neg (F.add a b))) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add, f_add_zero] at h2
  exact h2.symm

private lemma f_neg_zero : F.neg F.zero = F.zero := by
  have h := F.add_left_neg F.zero
  rw [f_add_zero] at h
  exact h

private lemma f_sub_self (a : F.K) : fSub F a a = F.zero := f_add_right_neg F a

private lemma f_sub_zero (a : F.K) : fSub F a F.zero = a := by
  unfold fSub; rw [f_neg_zero, f_add_zero]

private lemma f_zero_sub (a : F.K) : fSub F F.zero a = F.neg a := by
  unfold fSub; rw [F.zero_add]

private lemma f_neg_sub (a b : F.K) : F.neg (fSub F a b) = fSub F b a := by
  unfold fSub; rw [f_neg_add, f_neg_neg, F.add_comm]

private lemma f_sub_eq_zero_iff (a b : F.K) : fSub F a b = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun z => F.add z b) h
    unfold fSub at h1
    rw [F.zero_add, F.add_assoc, F.add_left_neg, f_add_zero] at h1
    exact h1
  · intro h; subst h; exact f_sub_self F a

private lemma f_mul_sub (a b c : F.K) :
    F.mul a (fSub F b c) = fSub F (F.mul a b) (F.mul a c) := by
  unfold fSub; rw [F.left_distrib, f_mul_neg]

private lemma f_sub_mul (a b c : F.K) :
    F.mul (fSub F a b) c = fSub F (F.mul a c) (F.mul b c) := by
  unfold fSub; rw [f_right_distrib, f_neg_mul]

private lemma f_inv_mul_cancel (a : F.K) (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private lemma f_ne_zero_of_val_some {a : F.K} {k : Int} (h : F.val a = some k) : a ≠ F.zero := by
  intro h0; subst h0; rw [F.val_zero] at h; cases h

private lemma f_val_eq_none_iff {a : F.K} : F.val a = none ↔ a = F.zero := by
  constructor
  · intro h
    by_cases ha : a = F.zero
    · exact ha
    · rcases F.val_ne_zero a ha with ⟨k, hk⟩
      rw [h] at hk; cases hk
  · intro h; subst h; exact F.val_zero

private lemma f_val_one : F.val F.one = some 0 := by
  rcases F.val_ne_zero F.one F.one_ne_zero with ⟨k, hk⟩
  have h := F.val_mul F.one F.one k k hk hk
  rw [F.one_mul, hk] at h
  injection h with h'
  have : k = 0 := by omega
  subst this; exact hk

private lemma f_val_inv {a : F.K} {k : Int} (h : F.val a = some k) :
    F.val (F.inv a) = some (-k) := by
  have ha : a ≠ F.zero := f_ne_zero_of_val_some F h
  have hinv : F.inv a ≠ F.zero := by
    intro h0
    have h1 := F.mul_inv_cancel a ha
    rw [h0, f_mul_zero] at h1
    exact F.one_ne_zero h1.symm
  rcases F.val_ne_zero (F.inv a) hinv with ⟨m, hm⟩
  have hmul := F.val_mul a (F.inv a) k m h hm
  rw [F.mul_inv_cancel a ha, f_val_one] at hmul
  injection hmul with h'
  have : m = -k := by omega
  subst this; exact hm

private lemma f_val_pow_pi (m : Nat) : F.val (fPow F F.pi m) = some (m : Int) := by
  induction m with
  | zero => exact f_val_one F
  | succ m ih =>
    simp only [fPow]
    have h := F.val_mul (fPow F F.pi m) F.pi (m : Int) 1 ih F.val_pi
    rw [h]
    congr 1

private lemma vGe_zero (k : Int) : vGe F k F.zero := by
  intro m hm; rw [F.val_zero] at hm; cases hm

private lemma vGe_mono {k1 k2 : Int} {a : F.K} (hle : k1 ≤ k2) (h : vGe F k2 a) : vGe F k1 a :=
  fun m hm => Int.le_trans hle (h m hm)

private lemma vGe_of_val {k m : Int} {a : F.K} (h : F.val a = some m) (hle : k ≤ m) : vGe F k a := by
  intro m' hm'; rw [h] at hm'; injection hm' with heq; omega

private lemma vGe_add {k : Int} {a b : F.K} (ha : vGe F k a) (hb : vGe F k b) :
    vGe F k (F.add a b) :=
  F.val_add_ge a b k ha hb

private lemma vGe_neg {k : Int} {a : F.K} (ha : vGe F k a) : vGe F k (F.neg a) := by
  intro m hm; rw [F.val_neg] at hm; exact ha m hm

private lemma vGe_sub {k : Int} {a b : F.K} (ha : vGe F k a) (hb : vGe F k b) :
    vGe F k (fSub F a b) :=
  vGe_add F ha (vGe_neg F hb)

private lemma vGe_mul {k1 k2 : Int} {a b : F.K} (ha : vGe F k1 a) (hb : vGe F k2 b) :
    vGe F (k1 + k2) (F.mul a b) := by
  intro m hm
  by_cases ha0 : a = F.zero
  · subst ha0; rw [f_zero_mul, F.val_zero] at hm; cases hm
  · by_cases hb0 : b = F.zero
    · subst hb0; rw [f_mul_zero, F.val_zero] at hm; cases hm
    · rcases F.val_ne_zero a ha0 with ⟨ka, hka⟩
      rcases F.val_ne_zero b hb0 with ⟨kb, hkb⟩
      have hmul := F.val_mul a b ka kb hka hkb
      rw [hmul] at hm; injection hm with heq
      have := ha ka hka
      have := hb kb hkb
      omega

private lemma f_val_add_of_lt {a b : F.K} {ka : Int}
    (ha : F.val a = some ka) (hb : vGe F (ka + 1) b) :
    F.val (F.add a b) = some ka := by
  have hge : vGe F ka (F.add a b) := vGe_add F (vGe_of_val F ha (Int.le_refl _)) (vGe_mono F (by omega) hb)
  by_cases hab : F.add a b = F.zero
  · exfalso
    have heq : a = F.neg b := by
      have h1 := congrArg (fun z => F.add z (F.neg b)) hab
      rw [F.add_assoc, f_add_right_neg, f_add_zero, F.zero_add] at h1
      exact h1
    rw [heq, F.val_neg] at ha
    have := hb ka ha
    omega
  · rcases F.val_ne_zero (F.add a b) hab with ⟨kc, hkc⟩
    have hle : ka ≤ kc := hge kc hkc
    by_cases hlt : ka < kc
    · exfalso
      have heq : a = F.add (F.add a b) (F.neg b) := by
        rw [F.add_assoc, f_add_right_neg, f_add_zero]
      have hge1 : vGe F (ka + 1) a := by
        rw [heq]
        exact vGe_add F (vGe_of_val F hkc (by omega)) (vGe_neg F hb)
      have := hge1 ka ha
      omega
    · have : kc = ka := by omega
      subst this; exact hkc

private lemma f_val_add_of_gt {a b : F.K} {kb : Int}
    (ha : vGe F (kb + 1) a) (hb : F.val b = some kb) :
    F.val (F.add a b) = some kb := by
  rw [F.add_comm]
  exact f_val_add_of_lt F hb ha

private lemma f_val_sub_of_lt {a b : F.K} {ka : Int}
    (ha : F.val a = some ka) (hb : vGe F (ka + 1) b) :
    F.val (fSub F a b) = some ka :=
  f_val_add_of_lt F ha (vGe_neg F hb)

private lemma f_val_sub_of_gt {a b : F.K} {kb : Int}
    (ha : vGe F (kb + 1) a) (hb : F.val b = some kb) :
    F.val (fSub F a b) = some kb := by
  have hb' : F.val (F.neg b) = some kb := by rw [F.val_neg]; exact hb
  exact f_val_add_of_gt F ha hb'

private lemma vGe_of_sq_vGe {k : Int} {y : F.K} (h : vGe F (2 * k - 1) (F.mul y y)) :
    vGe F k y := by
  intro m hm
  have hsq := F.val_mul y y m m hm hm
  have := h (m + m) hsq
  omega

private lemma not_val_sq_odd {y : F.K} {k : Int} (h : F.val (F.mul y y) = some (2 * k + 1)) : False := by
  by_cases hy : y = F.zero
  · subst hy; rw [f_mul_zero, F.val_zero] at h; cases h
  · rcases F.val_ne_zero y hy with ⟨m, hm⟩
    have hsq := F.val_mul y y m m hm hm
    rw [h] at hsq; injection hsq with heq
    omega

end DVFieldLemmas

section Parts1234

private lemma val_coeffA2 {F : DVField} (C : I2nStarCurve F) :
    F.val (coeffA2 C) = some 1 := by
  unfold coeffA2
  exact F.val_mul F.pi C.alpha 1 0 F.val_pi C.val_alpha

private lemma vGe_coeffA4 {F : DVField} (C : I2nStarCurve F) :
    vGe F ((C.n : Int) + 2) (coeffA4 C) := by
  unfold coeffA4
  have h1 : vGe F ((C.n + 2 : Nat) : Int) (fPow F F.pi (C.n + 2)) :=
    vGe_of_val F (f_val_pow_pi F (C.n + 2)) (Int.le_refl _)
  have h2 := vGe_mul F h1 C.beta_int
  exact vGe_mono F (by omega) h2

private lemma vGe_coeffA6 {F : DVField} (C : I2nStarCurve F) :
    vGe F (2 * (C.n : Int) + 3) (coeffA6 C) := by
  unfold coeffA6
  have h1 : vGe F ((2 * C.n + 3 : Nat) : Int) (fPow F F.pi (2 * C.n + 3)) :=
    vGe_of_val F (f_val_pow_pi F (2 * C.n + 3)) (Int.le_refl _)
  have h2 := vGe_mul F h1 C.gamma_int
  exact vGe_mono F (by omega) h2

private lemma part1 {F : DVField} (C : I2nStarCurve F) (x y : F.K) (k : Int)
    (hon : F.mul y y = weierRHS C x) (hx : F.val x = some k) :
    ¬ (2 ≤ k ∧ k ≤ (C.n : Int)) := by
  rintro ⟨hk2, hkn⟩
  have hx2 : F.val (F.mul x x) = some (k + k) := F.val_mul x x k k hx hx
  have hx3 : F.val (F.mul (F.mul x x) x) = some (k + k + k) := F.val_mul _ x _ k hx2 hx
  have ha2x2 : F.val (F.mul (coeffA2 C) (F.mul x x)) = some (1 + (k + k)) :=
    F.val_mul _ _ 1 (k + k) (val_coeffA2 C) hx2
  have h12 : F.val (F.add (F.mul (F.mul x x) x) (F.mul (coeffA2 C) (F.mul x x))) = some (1 + (k + k)) :=
    f_val_add_of_gt F (vGe_of_val F hx3 (by omega)) ha2x2
  have ha4x : vGe F ((C.n : Int) + 2 + k) (F.mul (coeffA4 C) x) :=
    vGe_mul F (vGe_coeffA4 C) (vGe_of_val F hx (Int.le_refl _))
  have h123 : F.val (F.add (F.add (F.mul (F.mul x x) x) (F.mul (coeffA2 C) (F.mul x x))) (F.mul (coeffA4 C) x)) =
      some (1 + (k + k)) :=
    f_val_add_of_lt F h12 (vGe_mono F (by omega) ha4x)
  have hrhs : F.val (weierRHS C x) = some (2 * k + 1) := by
    have h := f_val_add_of_lt F h123 (vGe_mono F (by omega) (vGe_coeffA6 C))
    have heq : 1 + (k + k) = 2 * k + 1 := by omega
    rw [heq] at h
    exact h
  rw [← hon] at hrhs
  exact not_val_sq_odd F hrhs

private lemma part2 {F : DVField} (C : I2nStarCurve F) (x y : F.K)
    (hon : F.mul y y = weierRHS C x) (hx : F.val x = some 1) :
    vGe F 2 (F.add x (coeffA2 C)) ∧ vGe F 2 y := by
  have hn := C.n_pos
  have hx2 : F.val (F.mul x x) = some 2 := F.val_mul x x 1 1 hx hx
  have hfact : F.add (F.mul (F.mul x x) x) (F.mul (coeffA2 C) (F.mul x x)) =
      F.mul (F.mul x x) (F.add x (coeffA2 C)) := by
    rw [F.left_distrib, F.mul_comm (F.mul x x) (coeffA2 C)]
  have ha4x : vGe F 4 (F.mul (coeffA4 C) x) :=
    vGe_mono F (by omega) (vGe_mul F (vGe_coeffA4 C) (vGe_of_val F hx (Int.le_refl _)))
  have ha6 : vGe F 4 (coeffA6 C) := vGe_mono F (by omega) (vGe_coeffA6 C)
  have hge1 : vGe F 1 (F.add x (coeffA2 C)) :=
    vGe_add F (vGe_of_val F hx (Int.le_refl _)) (vGe_of_val F (val_coeffA2 C) (Int.le_refl _))
  have hge2 : vGe F 2 (F.add x (coeffA2 C)) := by
    intro m hm
    have hm1 : 1 ≤ m := hge1 m hm
    by_cases hm2 : 2 ≤ m
    · exact hm2
    · exfalso
      have hm_eq : m = 1 := by omega
      subst hm_eq
      have hterm : F.val (F.add (F.mul (F.mul x x) x) (F.mul (coeffA2 C) (F.mul x x))) = some 3 := by
        rw [hfact]
        exact F.val_mul _ _ 2 1 hx2 hm
      have h123 := f_val_add_of_lt F hterm ha4x
      have hrhs := f_val_add_of_lt F h123 ha6
      change F.val (weierRHS C x) = some 3 at hrhs
      rw [← hon] at hrhs
      exact not_val_sq_odd F (show F.val (F.mul y y) = some (2 * 1 + 1) from hrhs)
  refine ⟨hge2, ?_⟩
  apply vGe_of_sq_vGe F
  rw [hon]
  unfold weierRHS
  rw [hfact]
  have h1 : vGe F 4 (F.mul (F.mul x x) (F.add x (coeffA2 C))) :=
    vGe_mul F (vGe_of_val F hx2 (Int.le_refl _)) hge2
  exact vGe_mono F (by omega) (vGe_add F (vGe_add F h1 ha4x) ha6)

private lemma part3 {F : DVField} (C : I2nStarCurve F) (x y : F.K)
    (hon : F.mul y y = weierRHS C x) (hx : vGe F ((C.n : Int) + 1) x) :
    vGe F ((C.n : Int) + 2) y ∧
    (vGe F ((C.n : Int) + 2) (fSub F x (F.mul (fPow F F.pi (C.n + 1)) C.r1)) ∨
     vGe F ((C.n : Int) + 2) (fSub F x (F.mul (fPow F F.pi (C.n + 1)) C.r2))) := by
  have hn := C.n_pos
  have hx2 : vGe F (2 * (C.n : Int) + 2) (F.mul x x) :=
    vGe_mono F (by omega) (vGe_mul F hx hx)
  have hx3 : vGe F (2 * (C.n : Int) + 4) (F.mul (F.mul x x) x) :=
    vGe_mono F (by omega) (vGe_mul F hx2 hx)
  have ha2x2 : vGe F (2 * (C.n : Int) + 3) (F.mul (coeffA2 C) (F.mul x x)) :=
    vGe_mono F (by omega) (vGe_mul F (vGe_of_val F (val_coeffA2 C) (Int.le_refl _)) hx2)
  have ha4x : vGe F (2 * (C.n : Int) + 3) (F.mul (coeffA4 C) x) :=
    vGe_mono F (by omega) (vGe_mul F (vGe_coeffA4 C) hx)
  have ha6 : vGe F (2 * (C.n : Int) + 3) (coeffA6 C) := vGe_coeffA6 C
  have hy2 : vGe F (2 * (C.n : Int) + 3) (F.mul y y) := by
    rw [hon]; unfold weierRHS
    exact vGe_add F (vGe_add F (vGe_add F (vGe_mono F (by omega) hx3) ha2x2) ha4x) ha6
  have hy : vGe F ((C.n : Int) + 2) y := vGe_of_sq_vGe F (vGe_mono F (by omega) hy2)
  refine ⟨hy, ?_⟩
  have hy2_even : vGe F (2 * (C.n : Int) + 4) (F.mul y y) :=
    vGe_mono F (by omega) (vGe_mul F hy hy)
  -- Express x = pi^(n+1) * u
  let pn1 := fPow F F.pi (C.n + 1)
  have hpn1_val : F.val pn1 = some ((C.n : Int) + 1) := by
    have := f_val_pow_pi F (C.n + 1)
    have heq : ((C.n + 1 : Nat) : Int) = (C.n : Int) + 1 := by omega
    rwa [heq] at this
  have hpn1_ne : pn1 ≠ F.zero := f_ne_zero_of_val_some F hpn1_val
  let u := F.mul x (F.inv pn1)
  have hu : vGe F 0 u := by
    have := vGe_mul F hx (vGe_of_val F (f_val_inv F hpn1_val) (Int.le_refl _))
    exact vGe_mono F (by omega) this
  have hxu : x = F.mul pn1 u := by
    unfold u
    rw [F.mul_comm x (F.inv pn1), ← F.mul_assoc, F.mul_inv_cancel pn1 hpn1_ne, F.one_mul]
  -- Show fPow pi (n + 2) = pi * pn1 and fPow pi (2n + 3) = pi * (pn1 * pn1)
  have hpow_mul : ∀ a b : Nat, fPow F F.pi (a + b) = F.mul (fPow F F.pi a) (fPow F F.pi b) := by
    intro a b
    induction b with
    | zero => simp [fPow, f_mul_one]
    | succ b ih =>
      rw [Nat.add_succ]; dsimp [fPow]; rw [ih, F.mul_assoc]
  have hpn2 : fPow F F.pi (C.n + 2) = F.mul F.pi pn1 := by
    have : C.n + 2 = 1 + (C.n + 1) := by omega
    rw [this, hpow_mul 1 (C.n + 1)]
    dsimp [pn1]
    simp [fPow, F.one_mul]
  have hpn23 : fPow F F.pi (2 * C.n + 3) = F.mul F.pi (F.mul pn1 pn1) := by
    have : 2 * C.n + 3 = 1 + ((C.n + 1) + (C.n + 1)) := by omega
    rw [this, hpow_mul 1 _, hpow_mul (C.n + 1) (C.n + 1)]
    dsimp [pn1]
    simp [fPow, F.one_mul]
  let P := F.mul F.pi (F.mul pn1 pn1)
  have hP_val : F.val P = some (2 * (C.n : Int) + 3) := by
    have h1 := F.val_mul pn1 pn1 _ _ hpn1_val hpn1_val
    have h2 := F.val_mul F.pi (F.mul pn1 pn1) 1 _ F.val_pi h1
    have heq : 1 + (((C.n : Int) + 1) + ((C.n : Int) + 1)) = 2 * (C.n : Int) + 3 := by omega
    rwa [heq] at h2
  -- Q = alpha * u^2 + beta * u + gamma
  let Q := F.add (F.add (F.mul C.alpha (F.mul u u)) (F.mul C.beta u)) C.gamma
  have htail : F.add (F.add (F.mul (coeffA2 C) (F.mul x x)) (F.mul (coeffA4 C) x)) (coeffA6 C) =
      F.mul P Q := by
    unfold coeffA2 coeffA4 coeffA6 P Q
    rw [hxu, hpn2, hpn23, F.left_distrib, F.left_distrib]
    congr 1
    · congr 1
      · -- (pi * alpha) * ((pn1 * u) * (pn1 * u)) = (pi * (pn1 * pn1)) * (alpha * (u * u))
        have h1 : F.mul (F.mul pn1 u) (F.mul pn1 u) = F.mul (F.mul pn1 pn1) (F.mul u u) := by
          rw [F.mul_assoc, ← F.mul_assoc u pn1 u, F.mul_comm u pn1, F.mul_assoc pn1 u u, ← F.mul_assoc]
        rw [h1, F.mul_assoc F.pi C.alpha, ← F.mul_assoc C.alpha (F.mul pn1 pn1),
            F.mul_comm C.alpha (F.mul pn1 pn1), F.mul_assoc (F.mul pn1 pn1) C.alpha, ← F.mul_assoc]
      · -- ((pi * pn1) * beta) * (pn1 * u) = (pi * (pn1 * pn1)) * (beta * u)
        rw [F.mul_assoc (F.mul F.pi pn1) C.beta, ← F.mul_assoc C.beta pn1 u,
            F.mul_comm C.beta pn1, F.mul_assoc pn1 C.beta u, ← F.mul_assoc (F.mul F.pi pn1) pn1,
            F.mul_assoc F.pi pn1 pn1]
  -- From y^2 = x^3 + P * Q, we get P * Q = y^2 - x^3 has v >= 2n + 4
  have hPQ : vGe F (2 * (C.n : Int) + 4) (F.mul P Q) := by
    have heq : F.mul P Q = fSub F (F.mul y y) (F.mul (F.mul x x) x) := by
      rw [hon]; unfold weierRHS
      rw [F.add_assoc (F.mul (F.mul x x) x), F.add_assoc (F.mul (F.mul x x) x), htail]
      unfold fSub
      rw [F.add_comm (F.mul (F.mul x x) x), F.add_assoc, f_add_right_neg, f_add_zero]
    rw [heq]
    exact vGe_sub F hy2_even hx3
  have hQ : vGe F 1 Q := by
    intro m hm
    have hmul := F.val_mul P Q (2 * (C.n : Int) + 3) m hP_val hm
    have := hPQ (2 * (C.n : Int) + 3 + m) hmul
    omega
  -- Q = alpha * (u - r1) * (u - r2) + (beta + alpha*(r1+r2)) * u + (gamma - alpha*r1*r2)
  have hQ_decomp : F.mul (F.mul C.alpha (fSub F u C.r1)) (fSub F u C.r2) =
      fSub F (fSub F Q (F.mul (F.add C.beta (F.mul C.alpha (F.add C.r1 C.r2))) u))
        (fSub F C.gamma (F.mul (F.mul C.alpha C.r1) C.r2)) := by
    -- Direct expansion
    have expand_lhs : F.mul (F.mul C.alpha (fSub F u C.r1)) (fSub F u C.r2) =
        F.add (F.add (F.mul C.alpha (F.mul u u))
          (F.neg (F.mul (F.mul C.alpha (F.add C.r1 C.r2)) u)))
          (F.mul (F.mul C.alpha C.r1) C.r2) := by
      rw [f_mul_sub, f_mul_sub, f_sub_mul, f_sub_mul]
      unfold fSub
      rw [f_neg_add, f_neg_neg, F.left_distrib C.alpha C.r1 C.r2, f_right_distrib, f_neg_add]
      rw [F.mul_assoc C.alpha u u, F.mul_assoc C.alpha u C.r2, F.mul_comm u C.r2, ← F.mul_assoc C.alpha C.r2 u]
      rw [F.mul_assoc C.alpha C.r1 u, F.mul_assoc C.alpha C.r1 C.r2]
      -- Rearrange 4-term sum
      rw [F.add_assoc (F.mul C.alpha (F.mul u u)), F.add_assoc (F.mul C.alpha (F.mul u u))]
      rw [← F.add_assoc (F.neg (F.mul C.alpha (F.mul C.r1 u)))]
    rw [expand_lhs]
    unfold Q fSub
    rw [f_right_distrib, f_neg_add, f_neg_add, f_neg_neg]
    -- Cancel beta*u and gamma
    have hcancel1 : F.add (F.add (F.add (F.mul C.alpha (F.mul u u)) (F.mul C.beta u)) C.gamma)
        (F.add (F.neg (F.mul C.beta u)) (F.neg (F.mul (F.mul C.alpha (F.add C.r1 C.r2)) u))) =
        F.add (F.add (F.mul C.alpha (F.mul u u)) (F.neg (F.mul (F.mul C.alpha (F.add C.r1 C.r2)) u))) C.gamma := by
      rw [F.add_assoc (F.add (F.mul C.alpha (F.mul u u)) (F.mul C.beta u)) C.gamma]
      rw [F.add_comm C.gamma]
      rw [← F.add_assoc (F.add (F.mul C.alpha (F.mul u u)) (F.mul C.beta u))]
      rw [F.add_assoc (F.mul C.alpha (F.mul u u)) (F.mul C.beta u)]
      rw [← F.add_assoc (F.mul C.beta u) (F.neg (F.mul C.beta u)), f_add_right_neg, F.zero_add]
    rw [hcancel1]
    rw [F.add_assoc _ C.gamma, ← F.add_assoc C.gamma (F.neg C.gamma), f_add_right_neg, F.zero_add]
  have hprod : vGe F 1 (F.mul (F.mul C.alpha (fSub F u C.r1)) (fSub F u C.r2)) := by
    rw [hQ_decomp]
    exact vGe_sub F (vGe_sub F hQ (vGe_mono F (by omega) (vGe_mul F C.quad_sum hu))) C.quad_prod
  -- Therefore v(u - r1) >= 1 or v(u - r2) >= 1
  have hor : vGe F 1 (fSub F u C.r1) ∨ vGe F 1 (fSub F u C.r2) := by
    by_cases h1 : vGe F 1 (fSub F u C.r1)
    · exact Or.inl h1
    · right
      intro m2 hm2
      have h1_int : vGe F 0 (fSub F u C.r1) := vGe_sub F hu C.r1_int
      have h1_val : F.val (fSub F u C.r1) = some 0 := by
        by_cases hz : fSub F u C.r1 = F.zero
        · exact absurd (hz ▸ vGe_zero F 1) h1
        · rcases F.val_ne_zero _ hz with ⟨m1, hm1⟩
          have hm1_ge : 0 ≤ m1 := h1_int m1 hm1
          by_cases hm1_ge1 : 1 ≤ m1
          · exact absurd (vGe_of_val F hm1 hm1_ge1) h1
          · have : m1 = 0 := by omega
            subst this; exact hm1
      have hmul1 := F.val_mul C.alpha (fSub F u C.r1) 0 0 C.val_alpha h1_val
      have hmul2 := F.val_mul _ (fSub F u C.r2) (0 + 0) m2 hmul1 hm2
      have := hprod (0 + 0 + m2) hmul2
      omega
  rcases hor with h1 | h2
  · left
    have heq : fSub F x (F.mul pn1 C.r1) = F.mul pn1 (fSub F u C.r1) := by
      rw [hxu, f_mul_sub]
    rw [heq]
    exact vGe_mono F (by omega) (vGe_mul F (vGe_of_val F hpn1_val (Int.le_refl _)) h1)
  · right
    have heq : fSub F x (F.mul pn1 C.r2) = F.mul pn1 (fSub F u C.r2) := by
      rw [hxu, f_mul_sub]
    rw [heq]
    exact vGe_mono F (by omega) (vGe_mul F (vGe_of_val F hpn1_val (Int.le_refl _)) h2)

private lemma vGe_of_far {F : DVField} (C : I2nStarCurve F) {x r : F.K}
    (hr : vGe F 0 r) (h : vGe F ((C.n : Int) + 2) (fSub F x (F.mul (fPow F F.pi (C.n + 1)) r))) :
    vGe F ((C.n : Int) + 1) x := by
  have heq : x = F.add (fSub F x (F.mul (fPow F F.pi (C.n + 1)) r)) (F.mul (fPow F F.pi (C.n + 1)) r) := by
    unfold fSub; rw [F.add_assoc, F.add_left_neg, f_add_zero]
  rw [heq]
  have hpr : vGe F ((C.n : Int) + 1) (F.mul (fPow F F.pi (C.n + 1)) r) := by
    have h1 := vGe_of_val F (f_val_pow_pi F (C.n + 1)) (Int.le_refl _)
    exact vGe_mono F (by omega) (vGe_mul F h1 hr)
  exact vGe_add F (vGe_mono F (by omega) h) hpr

private lemma part4 {F : DVField} (C : I2nStarCurve F) (P : Point C) :
    (∃ c : Comp, InComp C P c) ∧
    (∀ c1 c2 : Comp, InComp C P c1 → InComp C P c2 → c1 = c2) := by
  have hn := C.n_pos
  cases P with
  | O =>
    refine ⟨⟨(false, false), trivial⟩, ?_⟩
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h1 h2
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> simp [InComp] at h1 h2 ⊢
  | affine x y hon =>
    refine ⟨?_, ?_⟩
    · by_cases h1 : vGe F 1 x
      · by_cases hx1 : F.val x = some 1
        · exact ⟨(false, true), hx1⟩
        · have hge_n1 : vGe F ((C.n : Int) + 1) x := by
            intro k hk
            have hk1 : 1 ≤ k := h1 k hk
            have hkne1 : k ≠ 1 := fun heq => hx1 (heq ▸ hk)
            have hgap := part1 C x y k hon hk
            omega
          rcases (part3 C x y hon hge_n1).2 with hf1 | hf2
          · exact ⟨(true, false), hf1⟩
          · exact ⟨(true, true), hf2⟩
      · exact ⟨(false, false), h1⟩
    · rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h1 h2
      cases a1 <;> cases b1 <;> cases a2 <;> cases b2
      · rfl
      · exfalso; exact h1 (vGe_of_val F h2 (Int.le_refl _))
      · exfalso; exact h1 (vGe_mono F (by omega) (vGe_of_far C C.r1_int h2))
      · exfalso; exact h1 (vGe_mono F (by omega) (vGe_of_far C C.r2_int h2))
      · exfalso; exact h2 (vGe_of_val F h1 (Int.le_refl _))
      · rfl
      · exfalso
        have := vGe_of_far C C.r1_int h2 1 h1
        omega
      · exfalso
        have := vGe_of_far C C.r2_int h2 1 h1
        omega
      · exfalso; exact h2 (vGe_mono F (by omega) (vGe_of_far C C.r1_int h1))
      · exfalso
        have := vGe_of_far C C.r1_int h1 1 h2
        omega
      · rfl
      · exfalso
        have hdiff : fSub F (F.mul (fPow F F.pi (C.n + 1)) C.r1) (F.mul (fPow F F.pi (C.n + 1)) C.r2) =
            fSub F (fSub F x (F.mul (fPow F F.pi (C.n + 1)) C.r2)) (fSub F x (F.mul (fPow F F.pi (C.n + 1)) C.r1)) := by
          unfold fSub
          rw [f_neg_add, f_neg_neg, F.add_assoc x, ← F.add_assoc (F.neg (F.mul _ C.r2)) (F.neg x),
              F.add_comm (F.neg (F.mul _ C.r2)) (F.neg x), F.add_assoc (F.neg x),
              ← F.add_assoc x (F.neg x), f_add_right_neg, F.zero_add, F.add_comm]
        have hge : vGe F ((C.n : Int) + 2) (F.mul (fPow F F.pi (C.n + 1)) (fSub F C.r1 C.r2)) := by
          rw [f_mul_sub, hdiff]
          exact vGe_sub F h2 h1
        have hval := F.val_mul (fPow F F.pi (C.n + 1)) (fSub F C.r1 C.r2) ((C.n + 1 : Nat) : Int) 0
          (f_val_pow_pi F (C.n + 1)) C.r1_ne_r2
        have := hge (((C.n + 1 : Nat) : Int) + 0) hval
        omega
      · exfalso; exact h2 (vGe_mono F (by omega) (vGe_of_far C C.r2_int h1))
      · exfalso
        have := vGe_of_far C C.r2_int h1 1 h2
        omega
      · exfalso
        have hdiff : fSub F (F.mul (fPow F F.pi (C.n + 1)) C.r1) (F.mul (fPow F F.pi (C.n + 1)) C.r2) =
            fSub F (fSub F x (F.mul (fPow F F.pi (C.n + 1)) C.r2)) (fSub F x (F.mul (fPow F F.pi (C.n + 1)) C.r1)) := by
          unfold fSub
          rw [f_neg_add, f_neg_neg, F.add_assoc x, ← F.add_assoc (F.neg (F.mul _ C.r2)) (F.neg x),
              F.add_comm (F.neg (F.mul _ C.r2)) (F.neg x), F.add_assoc (F.neg x),
              ← F.add_assoc x (F.neg x), f_add_right_neg, F.zero_add, F.add_comm]
        have hge : vGe F ((C.n : Int) + 2) (F.mul (fPow F F.pi (C.n + 1)) (fSub F C.r1 C.r2)) := by
          rw [f_mul_sub, hdiff]
          exact vGe_sub F h1 h2
        have hval := F.val_mul (fPow F F.pi (C.n + 1)) (fSub F C.r1 C.r2) ((C.n + 1 : Nat) : Int) 0
          (f_val_pow_pi F (C.n + 1)) C.r1_ne_r2
        have := hge (((C.n + 1 : Nat) : Int) + 0) hval
        omega
      · rfl

end Parts1234

section Part5Hom

private lemma isSum_symm {F : DVField} (C : I2nStarCurve F) (P1 P2 P3 : Point C)
    (h : IsSum C P1 P2 P3) : IsSum C P2 P1 P3 := by
  cases P1 with
  | O =>
    cases P2 with
    | O => exact h
    | affine x2 y2 h2 => exact h
  | affine x1 y1 h1 =>
    cases P2 with
    | O => exact h
    | affine x2 y2 h2 =>
      cases P3 with
      | O =>
        exact ⟨h.1.symm, by rw [F.add_comm]; exact h.2⟩
      | affine x3 y3 h3 =>
        rcases h with ⟨hne, hx3, hy3⟩ | ⟨heq1, heq2, hne0, hx3, hy3⟩
        · left
          refine ⟨hne.symm, ?_, ?_⟩
          · have hlam : F.mul (fSub F y1 y2) (F.inv (fSub F x1 x2)) =
                F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1)) := by
              have hne1 : fSub F x1 x2 ≠ F.zero := fun h0 => hne ((f_sub_eq_zero_iff F x1 x2).mp h0)
              have hne2 : fSub F x2 x1 ≠ F.zero := fun h0 => hne.symm ((f_sub_eq_zero_iff F x2 x1).mp h0)
              have hinv_neg : F.inv (fSub F x1 x2) = F.neg (F.inv (fSub F x2 x1)) := by
                have hprod : F.mul (fSub F x1 x2) (F.neg (F.inv (fSub F x2 x1))) = F.one := by
                  rw [f_mul_neg, ← f_neg_mul, f_neg_sub, F.mul_inv_cancel _ hne2]
                have h2' := congrArg (F.mul (F.inv (fSub F x1 x2))) hprod
                rw [← F.mul_assoc, f_inv_mul_cancel F _ hne1, F.one_mul, f_mul_one] at h2'
                exact h2'.symm
              rw [hinv_neg, f_mul_neg, ← f_neg_mul, f_neg_sub]
            rw [hlam, hx3]
            unfold fSub
            rw [F.add_assoc _ (F.neg x2) (F.neg x1), F.add_comm (F.neg x2) (F.neg x1), ← F.add_assoc]
          · have hlam : F.mul (fSub F y1 y2) (F.inv (fSub F x1 x2)) =
                F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1)) := by
              have hne1 : fSub F x1 x2 ≠ F.zero := fun h0 => hne ((f_sub_eq_zero_iff F x1 x2).mp h0)
              have hne2 : fSub F x2 x1 ≠ F.zero := fun h0 => hne.symm ((f_sub_eq_zero_iff F x2 x1).mp h0)
              have hinv_neg : F.inv (fSub F x1 x2) = F.neg (F.inv (fSub F x2 x1)) := by
                have hprod : F.mul (fSub F x1 x2) (F.neg (F.inv (fSub F x2 x1))) = F.one := by
                  rw [f_mul_neg, ← f_neg_mul, f_neg_sub, F.mul_inv_cancel _ hne2]
                have h2' := congrArg (F.mul (F.inv (fSub F x1 x2))) hprod
                rw [← F.mul_assoc, f_inv_mul_cancel F _ hne1, F.one_mul, f_mul_one] at h2'
                exact h2'.symm
              rw [hinv_neg, f_mul_neg, ← f_neg_mul, f_neg_sub]
            rw [hlam, hy3]
            let lam := F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))
            have hne2 : fSub F x2 x1 ≠ F.zero := fun h0 => hne.symm ((f_sub_eq_zero_iff F x2 x1).mp h0)
            have hlam_eq : F.mul lam (fSub F x2 x1) = fSub F y2 y1 := by
              unfold lam
              rw [F.mul_assoc, f_inv_mul_cancel F _ hne2, f_mul_one]
            -- Need: lam * (x2 - x3) - y2 = lam * (x1 - x3) - y1
            have hdiff : fSub F x2 x3 = F.add (fSub F x2 x1) (fSub F x1 x3) := by
              unfold fSub; rw [F.add_assoc, ← F.add_assoc (F.neg x1) x1, F.add_left_neg, F.zero_add]
            rw [hdiff, F.left_distrib, hlam_eq]
            unfold fSub
            rw [F.add_comm (F.add y2 (F.neg y1)), F.add_assoc,
                F.add_comm y2 (F.neg y1), F.add_assoc (F.neg y1) y2 (F.neg y2), f_add_right_neg, f_add_zero]
        · right
          subst heq1; subst heq2
          exact ⟨rfl, rfl, hne0, hx3, hy3⟩

/-- For any affine sum `P1 + P2 = P3`, extract `lam` and `nu` satisfying the 3 Vieta equations. -/
private lemma affine_sum_vieta {F : DVField} (C : I2nStarCurve F)
    {x1 y1 x2 y2 x3 y3 : F.K}
    (h1 : F.mul y1 y1 = weierRHS C x1)
    (h2 : F.mul y2 y2 = weierRHS C x2)
    (h3 : F.mul y3 y3 = weierRHS C x3)
    (hsum : IsSum C (Point.affine x1 y1 h1) (Point.affine x2 y2 h2) (Point.affine x3 y3 h3)) :
    ∃ (lam nu : F.K),
      y1 = F.add (F.mul lam x1) nu ∧
      y2 = F.add (F.mul lam x2) nu ∧
      F.neg y3 = F.add (F.mul lam x3) nu ∧
      F.add (F.add x1 x2) x3 = fSub F (F.mul lam lam) (coeffA2 C) ∧
      F.add (F.add (F.mul x1 x2) (F.mul x1 x3)) (F.mul x2 x3) =
        fSub F (coeffA4 C) (F.mul (F.mul (F.add F.one F.one) lam) nu) ∧
      F.mul (F.mul x1 x2) x3 = fSub F (F.mul nu nu) (coeffA6 C) := by
  -- Helper: given lam, nu with y1 = lam*x1 + nu, y2 = lam*x2 + nu, x3 = lam^2 - a2 - x1 - x2,
  -- and either x1 != x2 or (x1 = x2 and 2*y1*lam = weierDeriv C x1), derive Vieta 2 and 3.
  have hvieta23 : ∀ (lam : F.K),
      let nu := fSub F y1 (F.mul lam x1)
      y2 = F.add (F.mul lam x2) nu →
      x3 = fSub F (fSub F (fSub F (F.mul lam lam) (coeffA2 C)) x1) x2 →
      y3 = fSub F (F.mul lam (fSub F x1 x3)) y1 →
      (x1 ≠ x2 ∨ (x1 = x2 ∧ F.mul (F.mul (F.add F.one F.one) y1) lam = weierDeriv C x1)) →
      y1 = F.add (F.mul lam x1) nu ∧
      y2 = F.add (F.mul lam x2) nu ∧
      F.neg y3 = F.add (F.mul lam x3) nu ∧
      F.add (F.add x1 x2) x3 = fSub F (F.mul lam lam) (coeffA2 C) ∧
      F.add (F.add (F.mul x1 x2) (F.mul x1 x3)) (F.mul x2 x3) =
        fSub F (coeffA4 C) (F.mul (F.mul (F.add F.one F.one) lam) nu) ∧
      F.mul (F.mul x1 x2) x3 = fSub F (F.mul nu nu) (coeffA6 C) := by
    intro lam nu hy2 hx3 hy3 hcond
    have hy1 : y1 = F.add (F.mul lam x1) nu := by
      unfold nu fSub
      rw [F.add_comm (F.mul lam x1), F.add_assoc, F.add_left_neg, f_add_zero]
    have hny3 : F.neg y3 = F.add (F.mul lam x3) nu := by
      rw [hy3, f_mul_sub]
      unfold nu fSub
      rw [f_neg_add, f_neg_neg, f_neg_add, f_neg_neg, F.add_comm (F.neg (F.mul lam x1)),
          F.add_assoc (F.mul lam x3), F.add_comm (F.neg (F.mul lam x1)) y1]
    have hv1 : F.add (F.add x1 x2) x3 = fSub F (F.mul lam lam) (coeffA2 C) := by
      rw [hx3]
      unfold fSub
      rw [F.add_comm (F.add x1 x2), F.add_assoc _ (F.neg x2), ← F.add_assoc (F.neg x2) x1 x2,
          F.add_comm (F.neg x2) x1, F.add_assoc x1 (F.neg x2) x2, F.add_left_neg, f_add_zero,
          F.add_assoc, F.add_left_neg, f_add_zero]
    -- Let g(x) = weierRHS C x - (lam*x + nu)^2
    -- = x^3 + (a2 - lam^2) x^2 + (a4 - 2*lam*nu) x + (a6 - nu^2)
    -- = x^3 - (x1 + x2 + x3) x^2 + B x + D
    -- We have g(x1) = 0 and g(x2) = 0.
    -- In chord case (x1 != x2): (g(x2) - g(x1)) / (x2 - x1) = 0 gives
    -- (x2^2 + x1*x2 + x1^2) - (x1 + x2 + x3)*(x1 + x2) + B = 0, i.e., B = x1*x2 + x1*x3 + x2*x3!
    -- In tangent case (x1 = x2): g'(x1) = 0 gives
    -- 3*x1^2 - 2*(2*x1 + x3)*x1 + B = 0, i.e., B = x1^2 + 2*x1*x3 = x1*x2 + x1*x3 + x2*x3!
    -- Then g(x1) = 0 gives D = -x1^3 + (x1+x2+x3)*x1^2 - (x1*x2+x1*x3+x2*x3)*x1 = -x1*x2*x3!
    let B := fSub F (coeffA4 C) (F.mul (F.mul (F.add F.one F.one) lam) nu)
    let D := fSub F (coeffA6 C) (F.mul nu nu)
    have hg : ∀ (x y : F.K), F.mul y y = weierRHS C x → y = F.add (F.mul lam x) nu →
        F.add (F.add (F.add (F.mul (F.mul x x) x)
          (F.neg (F.mul (F.add (F.add x1 x2) x3) (F.mul x x))))
          (F.mul B x)) D = F.zero := by
      intro x y hy_on hy_lin
      have hsq : F.mul y y = F.add (F.add (F.mul (F.mul lam lam) (F.mul x x))
          (F.mul (F.mul (F.mul (F.add F.one F.one) lam) nu) x)) (F.mul nu nu) := by
        rw [hy_lin, F.left_distrib, f_right_distrib, f_right_distrib]
        have hll : F.mul (F.mul lam x) (F.mul lam x) = F.mul (F.mul lam lam) (F.mul x x) := by
          rw [F.mul_assoc, ← F.mul_assoc x lam x, F.mul_comm x lam, F.mul_assoc lam x x, ← F.mul_assoc]
        have h2ln : F.add (F.mul (F.mul lam x) nu) (F.mul nu (F.mul lam x)) =
            F.mul (F.mul (F.mul (F.add F.one F.one) lam) nu) x := by
          rw [F.mul_comm nu (F.mul lam x), f_right_distrib F F.one F.one lam, F.one_mul,
              f_right_distrib, f_right_distrib, F.mul_assoc lam nu x, F.mul_comm nu x, ← F.mul_assoc lam x nu]
        rw [hll, F.add_assoc (F.mul (F.mul lam lam) (F.mul x x)),
            ← F.add_assoc (F.mul nu (F.mul lam x)) (F.mul (F.mul lam x) nu),
            F.add_comm (F.mul nu (F.mul lam x)) (F.mul (F.mul lam x) nu), h2ln, ← F.add_assoc]
      have hdiff : fSub F (weierRHS C x) (F.mul y y) = F.zero := by
        rw [hy_on, f_sub_self]
      rw [← hdiff]
      unfold weierRHS B D
      rw [hsq, hv1]
      -- Both sides equal x^3 + (a2 - lam^2)*x^2 + (a4 - 2*lam*nu)*x + (a6 - nu^2)
      rw [← f_neg_mul, f_neg_sub, f_sub_mul, f_sub_mul]
      unfold fSub
      rw [f_neg_add, f_neg_add]
      -- Simplify using associativity and commutativity of F.add
      have hrearr : ∀ (p1 p2 p3 p4 q2 q3 q4 : F.K),
          F.add (F.add (F.add p1 (F.add p2 q2)) (F.add p3 q3)) (F.add p4 q4) =
          F.add (F.add (F.add (F.add p1 p2) p3) p4) (F.add (F.add q2 q3) q4) := by
        intro p1 p2 p3 p4 q2 q3 q4
        rw [← F.add_assoc p1 p2 q2]
        -- move q2, q3, q4 to the right
        have step1 : F.add (F.add (F.add p1 p2) q2) (F.add p3 q3) =
            F.add (F.add (F.add p1 p2) p3) (F.add q2 q3) := by
          rw [F.add_assoc (F.add p1 p2) q2, ← F.add_assoc q2 p3 q3, F.add_comm q2 p3,
              F.add_assoc p3 q2 q3, ← F.add_assoc (F.add p1 p2) p3]
        rw [step1]
        have step2 : F.add (F.add (F.add (F.add p1 p2) p3) (F.add q2 q3)) (F.add p4 q4) =
            F.add (F.add (F.add (F.add p1 p2) p3) p4) (F.add (F.add q2 q3) q4) := by
          rw [F.add_assoc (F.add (F.add p1 p2) p3) (F.add q2 q3),
              ← F.add_assoc (F.add q2 q3) p4 q4, F.add_comm (F.add q2 q3) p4,
              F.add_assoc p4 (F.add q2 q3) q4, ← F.add_assoc (F.add (F.add p1 p2) p3) p4]
        exact step2
      exact hrearr _ _ _ _ _ _ _
    have hg1 := hg x1 y1 h1 hy1
    have hg2 := hg x2 y2 h2 hy2
    have hv2 : F.add (F.add (F.mul x1 x2) (F.mul x1 x3)) (F.mul x2 x3) = B := by
      rcases hcond with hne | htgt
      · -- Subtract hg1 from hg2 and cancel (x2 - x1)
        have hsub : fSub F (F.add (F.add (F.add (F.mul (F.mul x2 x2) x2)
            (F.neg (F.mul (F.add (F.add x1 x2) x3) (F.mul x2 x2)))) (F.mul B x2)) D)
          (F.add (F.add (F.add (F.mul (F.mul x1 x1) x1)
            (F.neg (F.mul (F.add (F.add x1 x2) x3) (F.mul x1 x1)))) (F.mul B x1)) D) = F.zero := by
          rw [hg2, hg1, f_sub_self]
        -- Factor out (x2 - x1):
        have hfac : F.mul (fSub F x2 x1) (fSub F B (F.add (F.add (F.mul x1 x2) (F.mul x1 x3)) (F.mul x2 x3))) =
            fSub F (F.add (F.add (F.add (F.mul (F.mul x2 x2) x2)
              (F.neg (F.mul (F.add (F.add x1 x2) x3) (F.mul x2 x2)))) (F.mul B x2)) D)
            (F.add (F.add (F.add (F.mul (F.mul x1 x1) x1)
              (F.neg (F.mul (F.add (F.add x1 x2) x3) (F.mul x1 x1)))) (F.mul B x1)) D) := by
          -- First simplify RHS by cancelling D
          have hD : ∀ (u v : F.K), fSub F (F.add u D) (F.add v D) = fSub F u v := by
            intro u v; unfold fSub
            rw [f_neg_add, F.add_assoc u D, ← F.add_assoc D (F.neg v), F.add_comm D (F.neg v),
                F.add_assoc (F.neg v) D (F.neg D), f_add_right_neg, f_add_zero]
          rw [hD]
          -- Show (x2 - x1) * (B - (x1*x2 + x1*x3 + x2*x3))
          -- = (x2^3 - x1^3) - (x1+x2+x3)*(x2^2 - x1^2) + B*(x2 - x1)
          have hcub : fSub F (F.mul (F.mul x2 x2) x2) (F.mul (F.mul x1 x1) x1) =
              F.mul (fSub F x2 x1) (F.add (F.add (F.mul x2 x2) (F.mul x1 x2)) (F.mul x1 x1)) := by
            rw [f_sub_mul, F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib]
            unfold fSub
            rw [f_neg_add, f_neg_add]
            rw [F.mul_comm x2 (F.mul x2 x2), F.mul_comm x1 (F.mul x1 x1)]
            rw [F.mul_comm x2 (F.mul x1 x2), F.mul_assoc x1 x2 x2, F.mul_comm x1 (F.mul x2 x2)]
            rw [F.mul_comm x1 (F.mul x1 x2), ← F.mul_assoc x2 x1 x1, F.mul_comm x2 x1, F.mul_assoc x1 x2 x1, F.mul_comm x2 x1]
            rw [F.add_assoc (F.mul (F.mul x2 x2) x2), F.add_assoc (F.mul (F.mul x2 x2) x2)]
            congr 1
            have hcan : ∀ (u v w : F.K),
                F.add (F.add u v) (F.add (F.add (F.neg u) (F.neg v)) w) = w := by
              intro u v w
              rw [← F.add_assoc (F.add u v) (F.add (F.neg u) (F.neg v)) w]
              have h0 : F.add (F.add u v) (F.add (F.neg u) (F.neg v)) = F.zero := by
                rw [F.add_assoc u v, ← F.add_assoc v (F.neg u), F.add_comm v (F.neg u),
                    F.add_assoc (F.neg u) v (F.neg v), f_add_right_neg, f_add_zero, f_add_right_neg]
              rw [h0, F.zero_add]
            exact (hcan (F.mul (F.mul x2 x2) x1) (F.mul x1 (F.mul x1 x2)) (F.neg (F.mul (F.mul x1 x1) x1))).symm
          have hsqd : fSub F (F.mul x2 x2) (F.mul x1 x1) = F.mul (fSub F x2 x1) (F.add x2 x1) := by
            rw [f_sub_mul, F.left_distrib, F.left_distrib]
            unfold fSub
            rw [f_neg_add, F.mul_comm x1 x2, F.add_assoc (F.mul x2 x2),
                ← F.add_assoc (F.mul x2 x1) (F.neg (F.mul x2 x1)), f_add_right_neg, F.zero_add]
          -- Combine on RHS
          have hrhs_eq :
              fSub F (F.add (F.add (F.mul (F.mul x2 x2) x2)
                (F.neg (F.mul (F.add (F.add x1 x2) x3) (F.mul x2 x2)))) (F.mul B x2))
              (F.add (F.add (F.mul (F.mul x1 x1) x1)
                (F.neg (F.mul (F.add (F.add x1 x2) x3) (F.mul x1 x1)))) (F.mul B x1)) =
              F.add (F.add (fSub F (F.mul (F.mul x2 x2) x2) (F.mul (F.mul x1 x1) x1))
                (F.neg (F.mul (F.add (F.add x1 x2) x3) (fSub F (F.mul x2 x2) (F.mul x1 x1)))))
                (F.mul B (fSub F x2 x1)) := by
            rw [f_mul_sub, f_mul_sub]
            unfold fSub
            rw [f_neg_add, f_neg_add, f_neg_neg, f_neg_add, f_neg_neg]
            -- 6-term rearrangement
            have h6 : ∀ (a1 a2 a3 b1 b2 b3 : F.K),
                F.add (F.add (F.add a1 a2) a3) (F.add (F.add b1 b2) b3) =
                F.add (F.add (F.add a1 b1) (F.add a2 b2)) (F.add a3 b3) := by
              intro a1 a2 a3 b1 b2 b3
              have h4 : F.add (F.add a1 a2) (F.add b1 b2) = F.add (F.add a1 b1) (F.add a2 b2) := by
                rw [F.add_assoc a1 a2, ← F.add_assoc a2 b1 b2, F.add_comm a2 b1,
                    F.add_assoc b1 a2 b2, ← F.add_assoc a1 b1]
              rw [F.add_assoc (F.add a1 a2) a3, ← F.add_assoc a3 (F.add b1 b2) b3,
                  F.add_comm a3 (F.add b1 b2), F.add_assoc (F.add b1 b2) a3 b3,
                  ← F.add_assoc (F.add a1 a2) (F.add b1 b2), h4]
            exact h6 _ _ _ _ _ _
          rw [hrhs_eq, hcub, hsqd, ← F.mul_assoc, F.mul_comm (F.add (F.add x1 x2) x3) (fSub F x2 x1),
              F.mul_assoc (fSub F x2 x1), ← f_mul_neg, F.mul_comm B (fSub F x2 x1),
              ← F.left_distrib (fSub F x2 x1), ← F.left_distrib (fSub F x2 x1)]
          congr 1
          -- Need: B - (x1*x2 + x1*x3 + x2*x3) = ((x2^2 + x1*x2 + x1^2) - (x1+x2+x3)*(x2+x1)) + B
          have hmid : F.add (F.add (F.add (F.mul x2 x2) (F.mul x1 x2)) (F.mul x1 x1))
              (F.neg (F.mul (F.add (F.add x1 x2) x3) (F.add x2 x1))) =
              F.neg (F.add (F.add (F.mul x1 x2) (F.mul x1 x3)) (F.mul x2 x3)) := by
            rw [f_right_distrib, f_right_distrib, F.left_distrib, F.left_distrib, F.left_distrib]
            rw [f_neg_add, f_neg_add, f_neg_add, f_neg_add, f_neg_add]
            rw [F.mul_comm x3 x2, F.mul_comm x3 x1, F.mul_comm x2 x1]
            -- Cancel x2^2, x1^2, and one x1*x2
            have hcan : ∀ (u v w r : F.K),
                F.add (F.add (F.add u v) w) (F.add (F.add (F.add (F.neg v) (F.neg w)) (F.add (F.neg u) (F.neg v))) r) =
                F.add (F.neg v) r := by
              intro u v w r
              rw [← F.add_assoc (F.add (F.add u v) w)]
              congr 1
              rw [F.add_assoc u v w, F.add_assoc u (F.add v w)]
              rw [← F.add_assoc (F.add v w) (F.add (F.neg v) (F.neg w))]
              have hvw : F.add (F.add v w) (F.add (F.neg v) (F.neg w)) = F.zero := by
                rw [F.add_assoc v w, ← F.add_assoc w (F.neg v), F.add_comm w (F.neg v),
                    F.add_assoc (F.neg v) w (F.neg w), f_add_right_neg, f_add_zero, f_add_right_neg]
              rw [hvw, F.zero_add, ← F.add_assoc u (F.neg u), f_add_right_neg, F.zero_add]
            rw [hcan (F.mul x2 x2) (F.mul x1 x2) (F.mul x1 x1)]
            rw [f_neg_add, f_neg_add, F.add_comm (F.neg (F.mul x2 x3)) (F.neg (F.mul x1 x3)), ← F.add_assoc]
          rw [hmid]
          unfold fSub; exact F.add_comm B _
        rw [hsub] at hfac
        have hne21 : fSub F x2 x1 ≠ F.zero := fun h0 => hne.symm ((f_sub_eq_zero_iff F x2 x1).mp h0)
        have h0 := congrArg (F.mul (F.inv (fSub F x2 x1))) hfac
        rw [← F.mul_assoc, f_inv_mul_cancel F _ hne21, F.one_mul, f_mul_zero] at h0
        exact ((f_sub_eq_zero_iff F _ _).mp h0).symm
      · -- Tangent case: x1 = x2, 2*y1*lam = weierDeriv C x1
        rcases htgt with ⟨heq1, htgt⟩
        subst heq1
        unfold weierDeriv at htgt
        dsimp only at htgt
        have h2a2 : coeffA2 C = fSub F (F.mul lam lam) (F.add (F.add x1 x1) x3) := by
          have h1' := congrArg (fun z => fSub F z (F.add (F.add x1 x1) x3)) hv1
          rw [f_sub_self] at h1'
          unfold fSub at h1' ⊢
          have h3' : F.add (coeffA2 C) F.zero = F.add (coeffA2 C) (F.add (F.add (F.mul lam lam) (F.neg (coeffA2 C))) (F.neg (F.add (F.add x1 x1) x3))) :=
            congrArg (F.add (coeffA2 C)) h1'
          rw [f_add_zero, ← F.add_assoc (coeffA2 C), F.add_comm (coeffA2 C) (F.add (F.mul lam lam) (F.neg (coeffA2 C))),
              F.add_assoc (F.mul lam lam), F.add_left_neg, f_add_zero] at h3'
          exact h3'
        rw [h2a2, f_mul_sub, f_sub_mul] at htgt
        rw [hy1, F.left_distrib (F.add F.one F.one), f_right_distrib] at htgt
        have h3 : F.mul (F.add (F.add F.one F.one) F.one) (F.mul x1 x1) =
            F.add (F.add (F.mul x1 x1) (F.mul x1 x1)) (F.mul x1 x1) := by
          rw [f_right_distrib, f_right_distrib, F.one_mul]
        have h2x : F.mul (F.mul (F.add F.one F.one) (F.add (F.add x1 x1) x3)) x1 =
            F.add (F.add (F.add (F.mul x1 x1) (F.mul x1 x1)) (F.add (F.mul x1 x1) (F.mul x1 x1)))
              (F.add (F.mul x1 x3) (F.mul x1 x3)) := by
          rw [f_right_distrib F F.one F.one, F.one_mul, f_right_distrib, f_right_distrib, f_right_distrib,
              F.mul_comm x3 x1]
          rw [F.add_assoc (F.add (F.mul x1 x1) (F.mul x1 x1)) (F.mul x1 x3)]
          rw [← F.add_assoc (F.mul x1 x3) (F.add (F.mul x1 x1) (F.mul x1 x1)),
              F.add_comm (F.mul x1 x3) (F.add (F.mul x1 x1) (F.mul x1 x1)),
              F.add_assoc (F.add (F.mul x1 x1) (F.mul x1 x1)) (F.mul x1 x3) (F.mul x1 x3),
              ← F.add_assoc (F.add (F.mul x1 x1) (F.mul x1 x1))]
        have h2lam : F.mul (F.mul (F.add F.one F.one) (F.mul lam x1)) lam =
            F.mul (F.mul (F.add F.one F.one) (F.mul lam lam)) x1 := by
          rw [F.mul_assoc (F.add F.one F.one) (F.mul lam x1) lam,
              F.mul_assoc lam x1 lam, F.mul_comm x1 lam, ← F.mul_assoc lam lam x1,
              ← F.mul_assoc (F.add F.one F.one) (F.mul lam lam) x1]
        have h2nu : F.mul (F.mul (F.add F.one F.one) nu) lam =
            F.mul (F.mul (F.add F.one F.one) lam) nu := by
          rw [F.mul_assoc (F.add F.one F.one) nu lam, F.mul_comm nu lam, ← F.mul_assoc]
        rw [h3, h2x, h2lam, h2nu] at htgt
        let L2 := F.mul (F.mul (F.add F.one F.one) (F.mul lam lam)) x1
        let X2 := F.mul x1 x1
        let X3 := F.mul x1 x3
        let N2 := F.mul (F.mul (F.add F.one F.one) lam) nu
        change F.add L2 N2 =
          F.add (F.add (F.add (F.add X2 X2) X2)
            (fSub F L2 (F.add (F.add (F.add X2 X2) (F.add X2 X2)) (F.add X3 X3)))) (coeffA4 C) at htgt
        unfold fSub at htgt
        have hcancelL2 := congrArg (F.add (F.neg L2)) htgt
        rw [← F.add_assoc (F.neg L2) L2 N2, F.add_left_neg, F.zero_add] at hcancelL2
        have hrhs_s : F.add (F.neg L2) (F.add (F.add (F.add (F.add X2 X2) X2)
            (F.add L2 (F.neg (F.add (F.add (F.add X2 X2) (F.add X2 X2)) (F.add X3 X3))))) (coeffA4 C)) =
            F.add (F.neg (F.add (F.add X2 X3) X3)) (coeffA4 C) := by
          rw [← F.add_assoc (F.neg L2)]
          congr 1
          rw [F.add_comm (F.add (F.add X2 X2) X2) (F.add L2 _),
              F.add_assoc L2 _ (F.add (F.add X2 X2) X2),
              ← F.add_assoc (F.neg L2) L2, F.add_left_neg, F.zero_add]
          rw [f_neg_add, f_neg_add, f_neg_add, f_neg_add, f_neg_add]
          rw [F.add_comm _ (F.add (F.add X2 X2) X2)]
          rw [← F.add_assoc (F.add (F.add X2 X2) X2)]
          have hX2 : F.add (F.add (F.add X2 X2) X2)
              (F.add (F.add (F.neg X2) (F.neg X2)) (F.add (F.neg X2) (F.neg X2))) = F.neg X2 := by
            rw [F.add_assoc (F.add X2 X2) X2, ← F.add_assoc X2 (F.add (F.neg X2) (F.neg X2)),
                ← F.add_assoc X2 (F.neg X2) (F.neg X2), f_add_right_neg, F.zero_add,
                F.add_assoc X2 X2, ← F.add_assoc X2 (F.neg X2), f_add_right_neg, F.zero_add,
                ← F.add_assoc X2 (F.neg X2) (F.neg X2), f_add_right_neg, F.zero_add]
          rw [hX2, f_neg_add, ← F.add_assoc]
        rw [hrhs_s] at hcancelL2
        unfold B fSub
        have hfin := congrArg (fun z => F.add (F.add (F.add X2 X3) X3) (F.add z (F.neg N2))) hcancelL2
        rw [f_add_right_neg, f_add_zero, F.add_assoc (F.neg (F.add (F.add X2 X3) X3)) (coeffA4 C),
            ← F.add_assoc (F.add (F.add X2 X3) X3) (F.neg (F.add (F.add X2 X3) X3)),
            f_add_right_neg, F.zero_add] at hfin
        exact hfin
    -- Finally Vieta 3 from hg1 and hv2:
    have hv3 : F.mul (F.mul x1 x2) x3 = fSub F (F.mul nu nu) (coeffA6 C) := by
      rw [← hv2] at hg1
      -- Expand hg1: x1^3 - (x1+x2+x3)*x1^2 + (x1*x2+x1*x3+x2*x3)*x1 + D = 0
      -- Simplify to (x2*x3)*x1 + D = 0, so x1*x2*x3 = -D = nu^2 - a6!
      have hexp : F.add (F.add (F.mul (F.mul x1 x1) x1)
          (F.neg (F.mul (F.add (F.add x1 x2) x3) (F.mul x1 x1))))
          (F.mul (F.add (F.add (F.mul x1 x2) (F.mul x1 x3)) (F.mul x2 x3)) x1) =
          F.mul (F.mul x1 x2) x3 := by
        rw [f_right_distrib, f_right_distrib, f_neg_add, f_neg_add,
            f_right_distrib, f_right_distrib]
        rw [← F.mul_assoc x1 x1 x1, F.mul_comm x2 (F.mul x1 x1), F.mul_comm x3 (F.mul x1 x1)]
        rw [F.mul_assoc x1 x2 x1, F.mul_comm x2 x1, ← F.mul_assoc x1 x1 x2]
        rw [F.mul_assoc x1 x3 x1, F.mul_comm x3 x1, ← F.mul_assoc x1 x1 x3]
        rw [F.mul_comm (F.mul x2 x3) x1, ← F.mul_assoc x1 x2 x3]
        -- Cancel x1^3, x1^2*x2, x1^2*x3
        rw [F.add_assoc (F.neg (F.mul (F.mul x1 x1) x1)),
            ← F.add_assoc (F.mul (F.mul x1 x1) x1) (F.neg (F.mul (F.mul x1 x1) x1)),
            f_add_right_neg, F.zero_add]
        have hcan2 : F.add (F.add (F.neg (F.mul (F.mul x1 x1) x2)) (F.neg (F.mul (F.mul x1 x1) x3)))
            (F.add (F.mul (F.mul x1 x1) x2) (F.mul (F.mul x1 x1) x3)) = F.zero := by
          rw [F.add_assoc (F.neg (F.mul (F.mul x1 x1) x2)),
              ← F.add_assoc (F.neg (F.mul (F.mul x1 x1) x3)) (F.mul (F.mul x1 x1) x2),
              F.add_comm (F.neg (F.mul (F.mul x1 x1) x3)) (F.mul (F.mul x1 x1) x2),
              F.add_assoc (F.mul (F.mul x1 x1) x2) (F.neg (F.mul (F.mul x1 x1) x3)) (F.mul (F.mul x1 x1) x3),
              F.add_left_neg, f_add_zero, F.add_left_neg]
        rw [← F.add_assoc _ (F.add (F.mul (F.mul x1 x1) x2) (F.mul (F.mul x1 x1) x3)), hcan2, F.zero_add]
      rw [hexp] at hg1
      have hfin := congrArg (fun z => F.add z (F.neg D)) hg1
      rw [F.add_assoc, f_add_right_neg, f_add_zero, F.zero_add] at hfin
      rw [hfin]
      unfold D; exact f_neg_sub F (coeffA6 C) (F.mul nu nu)
    exact ⟨hy1, hy2, hny3, hv1, hv2, hv3⟩
  rcases hsum with ⟨hne, hx3, hy3⟩ | ⟨heq1, heq2, hne0, hx3, hy3⟩
  · let lam := F.mul (fSub F y2 y1) (F.inv (fSub F x2 x1))
    have hne21 : fSub F x2 x1 ≠ F.zero := fun h0 => hne.symm ((f_sub_eq_zero_iff F x2 x1).mp h0)
    have hy2 : y2 = F.add (F.mul lam x2) (fSub F y1 (F.mul lam x1)) := by
      have hlam : F.mul lam (fSub F x2 x1) = fSub F y2 y1 := by
        unfold lam; rw [F.mul_assoc, f_inv_mul_cancel F _ hne21, f_mul_one]
      rw [f_mul_sub] at hlam
      unfold fSub at hlam ⊢
      have h1' := congrArg (F.add y1) hlam
      rw [F.add_comm y1 (F.add y2 (F.neg y1)), F.add_assoc y2 (F.neg y1) y1, F.add_left_neg, f_add_zero] at h1'
      rw [← h1', F.add_comm y1, F.add_assoc (F.mul lam x2), F.add_comm (F.neg (F.mul lam x1)) y1]
    exact ⟨lam, fSub F y1 (F.mul lam x1), hvieta23 lam hy2 hx3 hy3 (Or.inl hne)⟩
  · let lam := F.mul (weierDeriv C x1) (F.inv (F.mul (F.add F.one F.one) y1))
    have h2y_ne : F.mul (F.add F.one F.one) y1 ≠ F.zero := by
      intro h0
      rcases F.val_ne_zero y1 hne0 with ⟨ky, hky⟩
      have h := F.val_mul (F.add F.one F.one) y1 0 ky F.val_two hky
      rw [h0, F.val_zero] at h; cases h
    have htgt : F.mul (F.mul (F.add F.one F.one) y1) lam = weierDeriv C x1 := by
      unfold lam
      rw [F.mul_comm (weierDeriv C x1), ← F.mul_assoc, F.mul_inv_cancel _ h2y_ne, F.one_mul]
    have hy2 : y2 = F.add (F.mul lam x2) (fSub F y1 (F.mul lam x1)) := by
      rw [← heq1, ← heq2]
      unfold fSub; rw [F.add_comm (F.mul lam x1), F.add_assoc, F.add_left_neg, f_add_zero]
    exact ⟨lam, fSub F y1 (F.mul lam x1), hvieta23 lam hy2 (by rw [← heq1]; exact hx3) hy3 (Or.inr ⟨heq1, htgt⟩)⟩

/-- On the identity component (`¬ vGe F 1 x`), `v(x) = 2 * m ≤ 0` and `v(y) = 3 * m ≤ 0`. -/
private lemma identity_comp_vals {F : DVField} (C : I2nStarCurve F) {x y : F.K}
    (hon : F.mul y y = weierRHS C x) (hx : ¬ vGe F 1 x) :
    ∃ m : Int, m ≤ 0 ∧ F.val x = some (2 * m) ∧ F.val y = some (3 * m) := by
  have hxne : x ≠ F.zero := fun h0 => hx (h0 ▸ vGe_zero F 1)
  rcases F.val_ne_zero x hxne with ⟨kx, hkx⟩
  have hkx_le : kx ≤ 0 := by
    by_cases h1 : 1 ≤ kx
    · exact absurd (vGe_of_val F hkx h1) hx
    · omega
  have hx2 : F.val (F.mul x x) = some (kx + kx) := F.val_mul x x kx kx hkx hkx
  have hx3 : F.val (F.mul (F.mul x x) x) = some (kx + kx + kx) := F.val_mul _ x _ kx hx2 hkx
  have ha2x2 : vGe F (kx + kx + kx + 1) (F.mul (coeffA2 C) (F.mul x x)) :=
    vGe_mono F (by omega) (vGe_mul F (vGe_of_val F (val_coeffA2 C) (Int.le_refl _)) (vGe_of_val F hx2 (Int.le_refl _)))
  have ha4x : vGe F (kx + kx + kx + 1) (F.mul (coeffA4 C) x) :=
    vGe_mono F (by have := C.n_pos; omega) (vGe_mul F (vGe_coeffA4 C) (vGe_of_val F hkx (Int.le_refl _)))
  have ha6 : vGe F (kx + kx + kx + 1) (coeffA6 C) :=
    vGe_mono F (by have := C.n_pos; omega) (vGe_coeffA6 C)
  have hrhs : F.val (weierRHS C x) = some (kx + kx + kx) := by
    unfold weierRHS
    exact f_val_add_of_lt F (f_val_add_of_lt F (f_val_add_of_lt F hx3 ha2x2) ha4x) ha6
  rw [← hon] at hrhs
  have hyne : y ≠ F.zero := by
    intro h0; subst h0; rw [f_mul_zero, F.val_zero] at hrhs; cases hrhs
  rcases F.val_ne_zero y hyne with ⟨ky, hky⟩
  have hysq := F.val_mul y y ky ky hky hky
  rw [hrhs] at hysq; injection hysq with heq
  refine ⟨ky - kx, by omega, ?_, ?_⟩
  · have : 2 * (ky - kx) = kx := by omega
    rw [this]; exact hkx
  · have : 3 * (ky - kx) = ky := by omega
    rw [this]; exact hky

/-- Key Vieta-2 relation when `v(x1) = 1` and `v(x2), v(x3) >= n + 1`:
    `v((x2 + x3) - pi^(n+1)*(r1 + r2)) >= n + 2`. -/
private lemma near_far_sum_mod {F : DVField} (C : I2nStarCurve F)
    {x1 x2 x3 lam nu : F.K}
    (_hx1 : F.val x1 = some 1) (hx1_a2 : vGe F 2 (F.add x1 (coeffA2 C)))
    (hx2 : vGe F ((C.n : Int) + 1) x2) (hx3 : vGe F ((C.n : Int) + 1) x3)
    (hlam : vGe F 1 lam) (hnu : vGe F ((C.n : Int) + 2) nu)
    (hv2 : F.add (F.add (F.mul x1 x2) (F.mul x1 x3)) (F.mul x2 x3) =
      fSub F (coeffA4 C) (F.mul (F.mul (F.add F.one F.one) lam) nu)) :
    vGe F ((C.n : Int) + 2)
      (fSub F (F.add x2 x3) (F.mul (fPow F F.pi (C.n + 1)) (F.add C.r1 C.r2))) := by
  have hn := C.n_pos
  -- x1 * (x2 + x3) = a4 - 2*lam*nu - x2*x3
  have hx1_sum : F.mul x1 (F.add x2 x3) =
      fSub F (fSub F (coeffA4 C) (F.mul (F.mul (F.add F.one F.one) lam) nu)) (F.mul x2 x3) := by
    rw [F.left_distrib, ← hv2]
    unfold fSub; rw [F.add_assoc, f_add_right_neg, f_add_zero]
  have h2ln : vGe F ((C.n : Int) + 3) (F.mul (F.mul (F.add F.one F.one) lam) nu) :=
    vGe_mono F (by omega) (vGe_mul F (vGe_mul F (vGe_of_val F F.val_two (Int.le_refl _)) hlam) hnu)
  have hx23 : vGe F ((C.n : Int) + 3) (F.mul x2 x3) :=
    vGe_mono F (by omega) (vGe_mul F hx2 hx3)
  -- Express a4 = pi^(n+2) * beta = -pi*alpha * pi^(n+1)*(r1+r2) + pi^(n+2)*(beta + alpha*(r1+r2))
  have hpow_mul : ∀ a b : Nat, fPow F F.pi (a + b) = F.mul (fPow F F.pi a) (fPow F F.pi b) := by
    intro a b
    induction b with
    | zero => simp [fPow, f_mul_one]
    | succ b ih =>
      change F.mul (fPow F F.pi (a + b)) F.pi = F.mul (fPow F F.pi a) (F.mul (fPow F F.pi b) F.pi)
      rw [ih, F.mul_assoc]
  have hpn2 : fPow F F.pi (C.n + 2) = F.mul F.pi (fPow F F.pi (C.n + 1)) := by
    have : C.n + 2 = 1 + (C.n + 1) := by omega
    rw [this, hpow_mul 1 (C.n + 1)]; simp [fPow, F.one_mul]
  let S := fSub F (F.add x2 x3) (F.mul (fPow F F.pi (C.n + 1)) (F.add C.r1 C.r2))
  -- Compute -a2 * S = (x1 - (x1 + a2)) * S = x1 * (x2 + x3) - (x1 + a2)*(x2 + x3) + a2 * pi^(n+1)*(r1+r2)
  -- = (a4 + a2 * pi^(n+1)*(r1+r2)) - 2*lam*nu - x2*x3 - (x1 + a2)*(x2 + x3)
  have hkey : F.mul (F.neg (coeffA2 C)) S =
      fSub F (fSub F (fSub F (F.mul (fPow F F.pi (C.n + 2)) (F.add C.beta (F.mul C.alpha (F.add C.r1 C.r2))))
        (F.mul (F.mul (F.add F.one F.one) lam) nu)) (F.mul x2 x3))
        (F.mul (F.add x1 (coeffA2 C)) (F.add x2 x3)) := by
    unfold S
    rw [f_mul_sub, f_neg_mul, f_neg_mul]
    have hx1_eq : F.neg (coeffA2 C) = fSub F x1 (F.add x1 (coeffA2 C)) := by
      unfold fSub; rw [f_neg_add, ← F.add_assoc, f_add_right_neg, F.zero_add]
    rw [← f_neg_mul, hx1_eq, f_sub_mul, hx1_sum]
    have ha4_term : F.add (coeffA4 C) (F.mul (coeffA2 C) (F.mul (fPow F F.pi (C.n + 1)) (F.add C.r1 C.r2))) =
        F.mul (fPow F F.pi (C.n + 2)) (F.add C.beta (F.mul C.alpha (F.add C.r1 C.r2))) := by
      unfold coeffA4 coeffA2
      rw [hpn2, F.left_distrib (F.mul F.pi (fPow F F.pi (C.n + 1)))]
      congr 1
      rw [F.mul_assoc F.pi C.alpha, ← F.mul_assoc C.alpha (fPow F F.pi (C.n + 1)),
          F.mul_comm C.alpha (fPow F F.pi (C.n + 1)), F.mul_assoc (fPow F F.pi (C.n + 1)) C.alpha,
          ← F.mul_assoc F.pi (fPow F F.pi (C.n + 1))]
    rw [← ha4_term]
    unfold fSub
    rw [f_neg_neg]
    rw [F.add_assoc (F.add (F.add (coeffA4 C) _) _),
        F.add_comm (F.neg (F.mul (F.add x1 (coeffA2 C)) (F.add x2 x3))),
        ← F.add_assoc (F.add (F.add (coeffA4 C) _) _)]
    congr 1
    rw [F.add_assoc (F.add (coeffA4 C) _), F.add_comm (F.neg (F.mul x2 x3)),
        ← F.add_assoc (F.add (coeffA4 C) _), F.add_assoc (coeffA4 C),
        F.add_comm (F.neg (F.mul (F.mul (F.add F.one F.one) lam) nu)), ← F.add_assoc (coeffA4 C)]
  have hge_lhs : vGe F ((C.n : Int) + 3) (F.mul (F.neg (coeffA2 C)) S) := by
    rw [hkey]
    have hq : vGe F ((C.n : Int) + 3) (F.mul (fPow F F.pi (C.n + 2)) (F.add C.beta (F.mul C.alpha (F.add C.r1 C.r2)))) :=
      vGe_mono F (by omega) (vGe_mul F (vGe_of_val F (f_val_pow_pi F (C.n + 2)) (Int.le_refl _)) C.quad_sum)
    have hxa : vGe F ((C.n : Int) + 3) (F.mul (F.add x1 (coeffA2 C)) (F.add x2 x3)) :=
      vGe_mono F (by omega) (vGe_mul F hx1_a2 (vGe_add F hx2 hx3))
    exact vGe_sub F (vGe_sub F (vGe_sub F hq h2ln) hx23) hxa
  intro m hm
  have hna2 : F.val (F.neg (coeffA2 C)) = some 1 := by rw [F.val_neg]; exact val_coeffA2 C
  have hmul := F.val_mul (F.neg (coeffA2 C)) S 1 m hna2 hm
  have := hge_lhs (1 + m) hmul
  omega

private lemma part5 {F : DVField} (C : I2nStarCurve F) :
    InComp C Point.O (false, false) ∧
    (∀ (P : Point C) (c : Comp), InComp C P c → InComp C (negPt C P) c) ∧
    (∀ (P1 P2 P3 : Point C) (c1 c2 : Comp),
      IsSum C P1 P2 P3 → InComp C P1 c1 → InComp C P2 c2 →
      InComp C P3 (compAdd c1 c2)) := by
  have hn := C.n_pos
  refine ⟨trivial, ?_, ?_⟩
  · -- Negation preserves InComp
    intro P c hc
    cases P with
    | O => exact hc
    | affine x y hon =>
      rcases c with ⟨a, b⟩
      cases a <;> cases b <;> exact hc
  · -- Addition homomorphism
    intro P1 P2 P3 c1 c2 hsum hc1 hc2
    cases P1 with
    | O =>
      have h3 : P3 = P2 := hsum
      subst h3
      have h1 : c1 = (false, false) := (part4 C Point.O).2 c1 (false, false) hc1 trivial
      subst h1
      rcases c2 with ⟨a2, b2⟩
      cases a2 <;> cases b2 <;> exact hc2
    | affine x1 y1 h1 =>
      cases P2 with
      | O =>
        have h3 : P3 = Point.affine x1 y1 h1 := hsum
        subst h3
        have h2 : c2 = (false, false) := (part4 C Point.O).2 c2 (false, false) hc2 trivial
        subst h2
        rcases c1 with ⟨a1, b1⟩
        cases a1 <;> cases b1 <;> exact hc1
      | affine x2 y2 h2 =>
        cases P3 with
        | O =>
          have hxeq : x1 = x2 := hsum.1
          have hc12 : c1 = c2 := by
            have h1' : InComp C (Point.affine x1 y1 h1) c2 := by
              rcases c2 with ⟨a2, b2⟩
              cases a2 <;> cases b2 <;> simp only [InComp] at hc2 ⊢ <;> rwa [hxeq]
            exact (part4 C (Point.affine x1 y1 h1)).2 c1 c2 hc1 h1'
          subst hc12
          rcases c1 with ⟨a1, b1⟩
          cases a1 <;> cases b1 <;> exact trivial
        | affine x3 y3 h3 =>
          -- Helper for (false, false) + (false, false) -> (false, false)
          have h_id_id : ¬ vGe F 1 x1 → ¬ vGe F 1 x2 → ¬ vGe F 1 x3 := by
            intro hnid1 hnid2 hv3
            rcases affine_sum_vieta C h1 h2 h3 hsum with ⟨lam, nu, hy1_l, hy2_l, hny3_l, hv1, _, _⟩
            rcases identity_comp_vals C h1 hnid1 with ⟨m1, hm1_le, hx1_v, hy1_v⟩
            rcases identity_comp_vals C h2 hnid2 with ⟨m2, hm2_le, hx2_v, hy2_v⟩
            have hy3_ge : vGe F 2 y3 := by
              by_cases hx3_1 : F.val x3 = some 1
              · exact (part2 C x3 y3 h3 hx3_1).2
              · have hx3_n1 : vGe F ((C.n : Int) + 1) x3 := by
                  intro k hk
                  have hk1 := hv3 k hk
                  have hkne : k ≠ 1 := fun heq => hx3_1 (heq ▸ hk)
                  have hgap := part1 C x3 y3 k h3 hk
                  omega
                exact vGe_mono F (by omega) (part3 C x3 y3 h3 hx3_n1).1
            -- lam * (x1 - x3) = y1 + y3
            have hlam_eq1 : F.mul lam (fSub F x1 x3) = F.add y1 y3 := by
              rw [f_mul_sub, hy1_l]
              have hy3_eq : y3 = F.neg (F.add (F.mul lam x3) nu) := by rw [← hny3_l, f_neg_neg]
              rw [hy3_eq, f_neg_add]
              unfold fSub
              rw [F.add_assoc (F.mul lam x1), F.add_comm nu, F.add_assoc (F.neg (F.mul lam x3)),
                  F.add_left_neg, f_add_zero]
            have hx13_v : F.val (fSub F x1 x3) = some (2 * m1) :=
              f_val_sub_of_lt F hx1_v (vGe_mono F (by omega) hv3)
            have hy13_v : F.val (F.add y1 y3) = some (3 * m1) :=
              f_val_add_of_lt F hy1_v (vGe_mono F (by omega) hy3_ge)
            have hlam_v : F.val lam = some m1 := by
              have hne : lam ≠ F.zero := by
                intro h0; rw [h0, f_zero_mul] at hlam_eq1
                rw [← hlam_eq1, F.val_zero] at hy13_v; cases hy13_v
              rcases F.val_ne_zero lam hne with ⟨kl, hkl⟩
              have hmul := F.val_mul lam (fSub F x1 x3) kl (2 * m1) hkl hx13_v
              rw [hlam_eq1, hy13_v] at hmul; injection hmul with heq
              have : kl = m1 := by omega
              subst this; exact hkl
            -- Symmetrically for x2:
            have hlam_eq2 : F.mul lam (fSub F x2 x3) = F.add y2 y3 := by
              rw [f_mul_sub, hy2_l]
              have hy3_eq : y3 = F.neg (F.add (F.mul lam x3) nu) := by rw [← hny3_l, f_neg_neg]
              rw [hy3_eq, f_neg_add]
              unfold fSub
              rw [F.add_assoc (F.mul lam x2), F.add_comm nu, F.add_assoc (F.neg (F.mul lam x3)),
                  F.add_left_neg, f_add_zero]
            have hx23_v : F.val (fSub F x2 x3) = some (2 * m2) :=
              f_val_sub_of_lt F hx2_v (vGe_mono F (by omega) hv3)
            have hy23_v : F.val (F.add y2 y3) = some (3 * m2) :=
              f_val_add_of_lt F hy2_v (vGe_mono F (by omega) hy3_ge)
            have hm12 : m1 = m2 := by
              have hmul := F.val_mul lam (fSub F x2 x3) m1 (2 * m2) hlam_v hx23_v
              rw [hlam_eq2, hy23_v] at hmul; injection hmul with heq
              omega
            subst hm12
            -- nu = -y3 - lam * x3 has v(nu) >= m1 + 1
            have hnu_ge : vGe F (m1 + 1) nu := by
              have heq : nu = fSub F (F.neg y3) (F.mul lam x3) := by
                rw [hny3_l]; unfold fSub; rw [F.add_comm (F.mul lam x3), F.add_assoc, f_add_right_neg, f_add_zero]
              rw [heq]
              exact vGe_sub F (vGe_neg F (vGe_mono F (by omega) hy3_ge))
                (vGe_mono F (by omega) (vGe_mul F (vGe_of_val F hlam_v (Int.le_refl _)) hv3))
            -- Show v(x_i - lam^2) >= 2*m1 + 1 for i = 1, 2
            have hdiff_lam2 : ∀ (xi yi : F.K), F.mul yi yi = weierRHS C xi →
                F.val xi = some (2 * m1) → yi = F.add (F.mul lam xi) nu →
                vGe F (2 * m1 + 1) (fSub F xi (F.mul lam lam)) := by
              intro xi yi hion hxiv hyil
              -- xi^2 * (xi - lam^2) = (2*lam*xi*nu + nu^2) - (a2*xi^2 + a4*xi + a6)
              have heq : F.mul (F.mul xi xi) (fSub F xi (F.mul lam lam)) =
                  fSub F (F.add (F.mul (F.mul (F.add F.one F.one) (F.mul lam xi)) nu) (F.mul nu nu))
                    (F.add (F.add (F.mul (coeffA2 C) (F.mul xi xi)) (F.mul (coeffA4 C) xi)) (coeffA6 C)) := by
                have hysq : F.mul yi yi = F.add (F.add (F.mul (F.mul xi xi) (F.mul lam lam))
                    (F.mul (F.mul (F.add F.one F.one) (F.mul lam xi)) nu)) (F.mul nu nu) := by
                  rw [hyil, F.left_distrib, f_right_distrib, f_right_distrib]
                  have hll : F.mul (F.mul lam xi) (F.mul lam xi) = F.mul (F.mul xi xi) (F.mul lam lam) := by
                    rw [F.mul_assoc, ← F.mul_assoc xi lam xi, F.mul_comm xi lam, F.mul_assoc lam xi xi,
                        ← F.mul_assoc, F.mul_comm (F.mul lam lam)]
                  have h2ln : F.add (F.mul (F.mul lam xi) nu) (F.mul nu (F.mul lam xi)) =
                      F.mul (F.mul (F.add F.one F.one) (F.mul lam xi)) nu := by
                    rw [F.mul_comm nu (F.mul lam xi), f_right_distrib F F.one F.one, F.one_mul, f_right_distrib]
                  rw [hll, F.add_assoc (F.mul (F.mul xi xi) (F.mul lam lam)),
                      ← F.add_assoc (F.mul nu (F.mul lam xi)) (F.mul (F.mul lam xi) nu),
                      F.add_comm (F.mul nu (F.mul lam xi)), h2ln, ← F.add_assoc]
                have hdiff := congrArg (fun z => fSub F z (F.mul (F.mul xi xi) (F.mul lam lam))) hion
                rw [hysq] at hdiff
                unfold weierRHS at hdiff
                rw [f_mul_sub]
                -- From hdiff: (2*lam*xi*nu + nu^2) = (xi^3 - xi^2*lam^2) + (a2*xi^2 + a4*xi + a6)
                have hL : fSub F (F.add (F.add (F.mul (F.mul xi xi) (F.mul lam lam))
                    (F.mul (F.mul (F.add F.one F.one) (F.mul lam xi)) nu)) (F.mul nu nu))
                    (F.mul (F.mul xi xi) (F.mul lam lam)) =
                    F.add (F.mul (F.mul (F.add F.one F.one) (F.mul lam xi)) nu) (F.mul nu nu) := by
                  unfold fSub
                  rw [F.add_assoc (F.mul (F.mul xi xi) (F.mul lam lam)),
                      F.add_comm (F.mul (F.mul xi xi) (F.mul lam lam)),
                      F.add_assoc, f_add_right_neg, f_add_zero]
                have hR : fSub F (F.add (F.add (F.add (F.mul (F.mul xi xi) xi) (F.mul (coeffA2 C) (F.mul xi xi)))
                    (F.mul (coeffA4 C) xi)) (coeffA6 C)) (F.mul (F.mul xi xi) (F.mul lam lam)) =
                    F.add (fSub F (F.mul (F.mul xi xi) xi) (F.mul (F.mul xi xi) (F.mul lam lam)))
                      (F.add (F.add (F.mul (coeffA2 C) (F.mul xi xi)) (F.mul (coeffA4 C) xi)) (coeffA6 C)) := by
                  unfold fSub
                  rw [F.add_assoc (F.mul (F.mul xi xi) xi), F.add_assoc (F.mul (F.mul xi xi) xi)]
                  rw [F.add_assoc (F.mul (F.mul xi xi) xi), F.add_comm _ (F.neg (F.mul (F.mul xi xi) (F.mul lam lam))),
                      ← F.add_assoc (F.mul (F.mul xi xi) xi)]
                rw [hL, hR] at hdiff
                have hfin := congrArg (fun z => fSub F z (F.add (F.add (F.mul (coeffA2 C) (F.mul xi xi)) (F.mul (coeffA4 C) xi)) (coeffA6 C))) hdiff
                rw [show fSub F (F.add (fSub F (F.mul (F.mul xi xi) xi) (F.mul (F.mul xi xi) (F.mul lam lam)))
                    (F.add (F.add (F.mul (coeffA2 C) (F.mul xi xi)) (F.mul (coeffA4 C) xi)) (coeffA6 C)))
                    (F.add (F.add (F.mul (coeffA2 C) (F.mul xi xi)) (F.mul (coeffA4 C) xi)) (coeffA6 C)) =
                    fSub F (F.mul (F.mul xi xi) xi) (F.mul (F.mul xi xi) (F.mul lam lam)) from by
                  unfold fSub; rw [F.add_assoc, f_add_right_neg, f_add_zero]] at hfin
                exact hfin.symm
              have hge6 : vGe F (6 * m1 + 1) (F.mul (F.mul xi xi) (fSub F xi (F.mul lam lam))) := by
                rw [heq]
                have ht1 : vGe F (6 * m1 + 1) (F.mul (F.mul (F.add F.one F.one) (F.mul lam xi)) nu) :=
                  vGe_mono F (by omega) (vGe_mul F (vGe_mul F (vGe_of_val F F.val_two (Int.le_refl _))
                    (vGe_mul F (vGe_of_val F hlam_v (Int.le_refl _)) (vGe_of_val F hxiv (Int.le_refl _)))) hnu_ge)
                have ht2 : vGe F (6 * m1 + 1) (F.mul nu nu) :=
                  vGe_mono F (by omega) (vGe_mul F hnu_ge hnu_ge)
                have ha2 : vGe F (6 * m1 + 1) (F.mul (coeffA2 C) (F.mul xi xi)) :=
                  vGe_mono F (by omega) (vGe_mul F (vGe_of_val F (val_coeffA2 C) (Int.le_refl _))
                    (vGe_mul F (vGe_of_val F hxiv (Int.le_refl _)) (vGe_of_val F hxiv (Int.le_refl _))))
                have ha4 : vGe F (6 * m1 + 1) (F.mul (coeffA4 C) xi) :=
                  vGe_mono F (by omega) (vGe_mul F (vGe_coeffA4 C) (vGe_of_val F hxiv (Int.le_refl _)))
                have ha6 : vGe F (6 * m1 + 1) (coeffA6 C) := vGe_mono F (by omega) (vGe_coeffA6 C)
                exact vGe_sub F (vGe_add F ht1 ht2) (vGe_add F (vGe_add F ha2 ha4) ha6)
              intro m hm
              have hxi2 := F.val_mul xi xi (2 * m1) (2 * m1) hxiv hxiv
              have hmul := F.val_mul (F.mul xi xi) (fSub F xi (F.mul lam lam)) (2 * m1 + 2 * m1) m hxi2 hm
              have := hge6 (2 * m1 + 2 * m1 + m) hmul
              omega
            have hd1 := hdiff_lam2 x1 y1 h1 hx1_v hy1_l
            have hd2 := hdiff_lam2 x2 y2 h2 hx2_v hy2_l
            -- x3 = -lam^2 - a2 - (x1 - lam^2) - (x2 - lam^2) has val = 2*m1 <= 0!
            have hx3_eq : x3 = F.add (F.neg (F.mul lam lam))
                (F.add (F.neg (coeffA2 C)) (F.add (F.neg (fSub F x1 (F.mul lam lam))) (F.neg (fSub F x2 (F.mul lam lam))))) := by
              have hx3' : x3 = fSub F (fSub F (F.mul lam lam) (coeffA2 C)) (F.add x1 x2) := by
                rw [← hv1]; unfold fSub; rw [F.add_comm (F.add x1 x2), F.add_assoc, f_add_right_neg, f_add_zero]
              rw [hx3']
              unfold fSub
              rw [f_neg_add, f_neg_add, f_neg_add, f_neg_neg]
              have hrearr : ∀ (L a b c : F.K),
                  F.add (F.add L a) (F.add b c) =
                  F.add (F.neg L) (F.add a (F.add (F.add b L) (F.add c L))) := by
                intro L a b c
                rw [F.add_comm (F.neg L), F.add_assoc a,
                    F.add_comm (F.add (F.add b L) (F.add c L)) (F.neg L),
                    ← F.add_assoc (F.neg L) (F.add b L) (F.add c L),
                    F.add_comm b L, ← F.add_assoc (F.neg L) L b, F.add_left_neg, F.zero_add,
                    ← F.add_assoc b c L, F.add_comm (F.add b c) L, ← F.add_assoc a L, F.add_comm a L]
              exact hrearr (F.mul lam lam) (F.neg (coeffA2 C)) (F.neg x1) (F.neg x2)
            have hnl2 : F.val (F.neg (F.mul lam lam)) = some (2 * m1) := by
              rw [F.val_neg]
              have := F.val_mul lam lam m1 m1 hlam_v hlam_v
              have heq : m1 + m1 = 2 * m1 := by omega
              rwa [heq] at this
            have hrest : vGe F (2 * m1 + 1)
                (F.add (F.neg (coeffA2 C)) (F.add (F.neg (fSub F x1 (F.mul lam lam))) (F.neg (fSub F x2 (F.mul lam lam))))) :=
              vGe_add F (vGe_neg F (vGe_of_val F (val_coeffA2 C) (by omega)))
                (vGe_add F (vGe_neg F hd1) (vGe_neg F hd2))
            have hx3_v : F.val x3 = some (2 * m1) := by
              rw [hx3_eq]; exact f_val_add_of_lt F hnl2 hrest
            have := hv3 (2 * m1) hx3_v
            omega
          -- Helper for (false, false) + c2 -> c2 (for c2 != (false, false))
          have h_id_other : ∀ (xa ya xb yb : F.K) (ha : F.mul ya ya = weierRHS C xa)
              (hb : F.mul yb yb = weierRHS C xb) (cb : Comp),
              IsSum C (Point.affine xa ya ha) (Point.affine xb yb hb) (Point.affine x3 y3 h3) →
              ¬ vGe F 1 xa → InComp C (Point.affine xb yb hb) cb → cb ≠ (false, false) →
              InComp C (Point.affine x3 y3 h3) cb := by
            intro xa ya xb yb ha hb cb hs hnid hcb hcbne
            rcases affine_sum_vieta C ha hb h3 hs with ⟨lam, nu, hya_l, hyb_l, hny3_l, hv1, hv2, hv3⟩
            rcases identity_comp_vals C ha hnid with ⟨m, hm_le, hxa_v, hya_v⟩
            have hxb_ge1 : vGe F 1 xb := by
              rcases cb with ⟨a, b⟩
              cases a <;> cases b
              · exact absurd rfl hcbne
              · exact vGe_of_val F hcb (Int.le_refl _)
              · exact vGe_mono F (by omega) (vGe_of_far C C.r1_int hcb)
              · exact vGe_mono F (by omega) (vGe_of_far C C.r2_int hcb)
            have hyb_ge2 : vGe F 2 yb := by
              rcases cb with ⟨a, b⟩
              cases a <;> cases b
              · exact absurd rfl hcbne
              · exact (part2 C xb yb hb hcb).2
              · exact vGe_mono F (by omega) (part3 C xb yb hb (vGe_of_far C C.r1_int hcb)).1
              · exact vGe_mono F (by omega) (part3 C xb yb hb (vGe_of_far C C.r2_int hcb)).1
            have hlam_eq : F.mul lam (fSub F xa xb) = fSub F ya yb := by
              rw [f_mul_sub, hya_l, hyb_l]; unfold fSub
              rw [f_neg_add, F.add_assoc (F.mul lam xa), F.add_comm nu,
                  F.add_assoc (F.neg (F.mul lam xb)), F.add_left_neg, f_add_zero]
            have hxab_v : F.val (fSub F xa xb) = some (2 * m) :=
              f_val_sub_of_lt F hxa_v (vGe_mono F (by omega) hxb_ge1)
            have hyab_v : F.val (fSub F ya yb) = some (3 * m) :=
              f_val_sub_of_lt F hya_v (vGe_mono F (by omega) hyb_ge2)
            have hlam_v : F.val lam = some m := by
              have hne : lam ≠ F.zero := by
                intro h0; rw [h0, f_zero_mul] at hlam_eq
                rw [← hlam_eq, F.val_zero] at hyab_v; cases hyab_v
              rcases F.val_ne_zero lam hne with ⟨kl, hkl⟩
              have hmul := F.val_mul lam (fSub F xa xb) kl (2 * m) hkl hxab_v
              rw [hlam_eq, hyab_v] at hmul; injection hmul with heq
              have : kl = m := by omega
              subst this; exact hkl
            have hnu_eq : nu = fSub F yb (F.mul lam xb) := by
              rw [hyb_l]; unfold fSub; rw [F.add_comm (F.mul lam xb), F.add_assoc, f_add_right_neg, f_add_zero]
            rcases cb with ⟨a, b⟩
            cases a
            · cases b
              · exact absurd rfl hcbne
              · -- Subcase B1: cb = (false, true), v(xb) = 1
                have hxb_v : F.val xb = some 1 := hcb
                have hnu_v : F.val nu = some (m + 1) := by
                  rw [hnu_eq]
                  exact f_val_sub_of_gt F (vGe_mono F (by omega) hyb_ge2) (F.val_mul lam xb m 1 hlam_v hxb_v)
                have hnu2_v : F.val (F.mul nu nu) = some (2 * m + 2) := by
                  have := F.val_mul nu nu (m + 1) (m + 1) hnu_v hnu_v
                  have heq : (m + 1) + (m + 1) = 2 * m + 2 := by omega
                  rwa [heq] at this
                have hprod_v : F.val (F.mul (F.mul xa xb) x3) = some (2 * m + 2) := by
                  rw [hv3]
                  exact f_val_sub_of_lt F hnu2_v (vGe_mono F (by omega) (vGe_coeffA6 C))
                have hxab_mul := F.val_mul xa xb (2 * m) 1 hxa_v hxb_v
                have hx3_ne : x3 ≠ F.zero := by
                  intro h0; rw [h0, f_mul_zero, F.val_zero] at hprod_v; cases hprod_v
                rcases F.val_ne_zero x3 hx3_ne with ⟨k3, hk3⟩
                have h3' := F.val_mul (F.mul xa xb) x3 (2 * m + 1) k3 hxab_mul hk3
                rw [hprod_v] at h3'; injection h3' with heq
                have : k3 = 1 := by omega
                subst this; exact hk3
            · -- Subcase B2: cb = (true, b), far component with root r
              have hfar_gen : ∀ (r : F.K), vGe F 0 r →
                  vGe F ((C.n : Int) + 2) (fSub F xb (F.mul (fPow F F.pi (C.n + 1)) r)) →
                  vGe F ((C.n : Int) + 2) (fSub F x3 (F.mul (fPow F F.pi (C.n + 1)) r)) := by
                intro r hr hxb_r
                have hxb_n1 : vGe F ((C.n : Int) + 1) xb := vGe_of_far C hr hxb_r
                have hyb_n2 : vGe F ((C.n : Int) + 2) yb := (part3 C xb yb hb hxb_n1).1
                -- From hv2: xa * (x3 - xb) + xb * x3 = a4 - 2*lam*nu - 2*xa*xb
                -- Actually simpler: xa * x3 + xb * x3 - xa * xb = a4 - 2*lam*(yb - lam*xb) - 2*xa*xb
                -- => (xa + xb) * (x3 - xb) = a4 - 2*lam*yb + 2*(lam^2 - xa)*xb - xb^2!
                have hkey : F.mul (F.add xa xb) (fSub F x3 xb) =
                    fSub F (F.add (fSub F (coeffA4 C) (F.mul (F.mul (F.add F.one F.one) lam) yb))
                      (F.mul (F.mul (F.add F.one F.one) (fSub F (F.mul lam lam) xa)) xb))
                      (F.mul xb xb) := by
                  have hnu_sub : F.mul (F.mul (F.add F.one F.one) lam) nu =
                      fSub F (F.mul (F.mul (F.add F.one F.one) lam) yb)
                        (F.mul (F.mul (F.add F.one F.one) (F.mul lam lam)) xb) := by
                    rw [hnu_eq, f_mul_sub, ← F.mul_assoc (F.mul (F.add F.one F.one) lam) lam xb,
                        F.mul_assoc (F.add F.one F.one) lam lam]
                  rw [hnu_sub] at hv2
                  -- hv2: xa*xb + xa*x3 + xb*x3 = a4 - (2*lam*yb - 2*lam^2*xb)
                  -- Subtract 2*xa*xb + xb^2 from both sides!
                  have hL : F.mul (F.add xa xb) (fSub F x3 xb) =
                      fSub F (fSub F (F.add (F.add (F.mul xa xb) (F.mul xa x3)) (F.mul xb x3))
                        (F.mul (F.mul (F.add F.one F.one) xa) xb)) (F.mul xb xb) := by
                    rw [f_right_distrib, f_mul_sub, f_mul_sub, f_right_distrib F F.one F.one, F.one_mul, f_right_distrib]
                    unfold fSub
                    rw [f_neg_add, F.add_assoc (F.add (F.mul xa xb) (F.mul xa x3)) (F.mul xb x3)]
                    rw [F.add_comm (F.mul xb x3) (F.add (F.neg (F.mul xa xb)) (F.neg (F.mul xa xb)))]
                    rw [← F.add_assoc (F.add (F.mul xa xb) (F.mul xa x3))]
                    rw [← F.add_assoc (F.add (F.mul xa x3) (F.neg (F.mul xa xb))) (F.mul xb x3) (F.neg (F.mul xb xb))]
                    congr 1; congr 1
                    rw [F.add_comm (F.mul xa xb) (F.mul xa x3), F.add_assoc (F.mul xa x3) (F.mul xa xb),
                        ← F.add_assoc (F.mul xa xb) (F.neg (F.mul xa xb)), f_add_right_neg, F.zero_add]
                  rw [hL, hv2]
                  rw [f_mul_sub F (F.add F.one F.one), f_sub_mul]
                  unfold fSub
                  rw [f_neg_add, f_neg_neg]
                  congr 1
                  rw [← F.add_assoc (coeffA4 C), F.add_assoc (F.add (coeffA4 C) (F.neg (F.mul (F.mul (F.add F.one F.one) lam) yb)))]
                -- We need v(lam^2 - xa) >= 2*m + 1:
                have hnu_ge : vGe F (m + 1) nu := by
                  rw [hnu_eq]
                  exact vGe_sub F (vGe_mono F (by omega) hyb_n2)
                    (vGe_mono F (by omega) (vGe_mul F (vGe_of_val F hlam_v (Int.le_refl _)) hxb_n1))
                have hlam2_xa : vGe F (2 * m + 1) (fSub F (F.mul lam lam) xa) := by
                  -- xa^2 * (xa - lam^2) = (2*lam*xa*nu + nu^2) - (a2*xa^2 + a4*xa + a6)
                  have heq : F.mul (F.mul xa xa) (fSub F xa (F.mul lam lam)) =
                      fSub F (F.add (F.mul (F.mul (F.add F.one F.one) (F.mul lam xa)) nu) (F.mul nu nu))
                        (F.add (F.add (F.mul (coeffA2 C) (F.mul xa xa)) (F.mul (coeffA4 C) xa)) (coeffA6 C)) := by
                    have hysq : F.mul ya ya = F.add (F.add (F.mul (F.mul xa xa) (F.mul lam lam))
                        (F.mul (F.mul (F.add F.one F.one) (F.mul lam xa)) nu)) (F.mul nu nu) := by
                      rw [hya_l, F.left_distrib, f_right_distrib, f_right_distrib]
                      have hll : F.mul (F.mul lam xa) (F.mul lam xa) = F.mul (F.mul xa xa) (F.mul lam lam) := by
                        rw [F.mul_assoc, ← F.mul_assoc xa lam xa, F.mul_comm xa lam, F.mul_assoc lam xa xa,
                            ← F.mul_assoc, F.mul_comm (F.mul lam lam)]
                      have h2ln : F.add (F.mul (F.mul lam xa) nu) (F.mul nu (F.mul lam xa)) =
                          F.mul (F.mul (F.add F.one F.one) (F.mul lam xa)) nu := by
                        rw [F.mul_comm nu (F.mul lam xa), f_right_distrib F F.one F.one, F.one_mul, f_right_distrib]
                      rw [hll, F.add_assoc (F.mul (F.mul xa xa) (F.mul lam lam)),
                          ← F.add_assoc (F.mul nu (F.mul lam xa)) (F.mul (F.mul lam xa) nu),
                          F.add_comm (F.mul nu (F.mul lam xa)), h2ln, ← F.add_assoc]
                    have hdiff := congrArg (fun z => fSub F z (F.mul (F.mul xa xa) (F.mul lam lam))) ha
                    rw [hysq] at hdiff
                    unfold weierRHS at hdiff
                    rw [f_mul_sub]
                    have hL : fSub F (F.add (F.add (F.mul (F.mul xa xa) (F.mul lam lam))
                        (F.mul (F.mul (F.add F.one F.one) (F.mul lam xa)) nu)) (F.mul nu nu))
                        (F.mul (F.mul xa xa) (F.mul lam lam)) =
                        F.add (F.mul (F.mul (F.add F.one F.one) (F.mul lam xa)) nu) (F.mul nu nu) := by
                      unfold fSub
                      rw [F.add_assoc (F.mul (F.mul xa xa) (F.mul lam lam)),
                          F.add_comm (F.mul (F.mul xa xa) (F.mul lam lam)),
                          F.add_assoc, f_add_right_neg, f_add_zero]
                    have hR : fSub F (F.add (F.add (F.add (F.mul (F.mul xa xa) xa) (F.mul (coeffA2 C) (F.mul xa xa)))
                        (F.mul (coeffA4 C) xa)) (coeffA6 C)) (F.mul (F.mul xa xa) (F.mul lam lam)) =
                        F.add (fSub F (F.mul (F.mul xa xa) xa) (F.mul (F.mul xa xa) (F.mul lam lam)))
                          (F.add (F.add (F.mul (coeffA2 C) (F.mul xa xa)) (F.mul (coeffA4 C) xa)) (coeffA6 C)) := by
                      unfold fSub
                      rw [F.add_assoc (F.mul (F.mul xa xa) xa), F.add_assoc (F.mul (F.mul xa xa) xa)]
                      rw [F.add_assoc (F.mul (F.mul xa xa) xa), F.add_comm _ (F.neg (F.mul (F.mul xa xa) (F.mul lam lam))),
                          ← F.add_assoc (F.mul (F.mul xa xa) xa)]
                    rw [hL, hR] at hdiff
                    have hfin := congrArg (fun z => fSub F z (F.add (F.add (F.mul (coeffA2 C) (F.mul xa xa)) (F.mul (coeffA4 C) xa)) (coeffA6 C))) hdiff
                    rw [show fSub F (F.add (fSub F (F.mul (F.mul xa xa) xa) (F.mul (F.mul xa xa) (F.mul lam lam)))
                        (F.add (F.add (F.mul (coeffA2 C) (F.mul xa xa)) (F.mul (coeffA4 C) xa)) (coeffA6 C)))
                        (F.add (F.add (F.mul (coeffA2 C) (F.mul xa xa)) (F.mul (coeffA4 C) xa)) (coeffA6 C)) =
                        fSub F (F.mul (F.mul xa xa) xa) (F.mul (F.mul xa xa) (F.mul lam lam)) from by
                      unfold fSub; rw [F.add_assoc, f_add_right_neg, f_add_zero]] at hfin
                    exact hfin.symm
                  have hge6 : vGe F (6 * m + 1) (F.mul (F.mul xa xa) (fSub F xa (F.mul lam lam))) := by
                    rw [heq]
                    have ht1 : vGe F (6 * m + 1) (F.mul (F.mul (F.add F.one F.one) (F.mul lam xa)) nu) :=
                      vGe_mono F (by omega) (vGe_mul F (vGe_mul F (vGe_of_val F F.val_two (Int.le_refl _))
                        (vGe_mul F (vGe_of_val F hlam_v (Int.le_refl _)) (vGe_of_val F hxa_v (Int.le_refl _)))) hnu_ge)
                    have ht2 : vGe F (6 * m + 1) (F.mul nu nu) :=
                      vGe_mono F (by omega) (vGe_mul F hnu_ge hnu_ge)
                    have ha2 : vGe F (6 * m + 1) (F.mul (coeffA2 C) (F.mul xa xa)) :=
                      vGe_mono F (by omega) (vGe_mul F (vGe_of_val F (val_coeffA2 C) (Int.le_refl _))
                        (vGe_mul F (vGe_of_val F hxa_v (Int.le_refl _)) (vGe_of_val F hxa_v (Int.le_refl _))))
                    have ha4 : vGe F (6 * m + 1) (F.mul (coeffA4 C) xa) :=
                      vGe_mono F (by omega) (vGe_mul F (vGe_coeffA4 C) (vGe_of_val F hxa_v (Int.le_refl _)))
                    have ha6 : vGe F (6 * m + 1) (coeffA6 C) := vGe_mono F (by omega) (vGe_coeffA6 C)
                    exact vGe_sub F (vGe_add F ht1 ht2) (vGe_add F (vGe_add F ha2 ha4) ha6)
                  have hneg : fSub F (F.mul lam lam) xa = F.neg (fSub F xa (F.mul lam lam)) := (f_neg_sub F _ _).symm
                  rw [hneg]
                  apply vGe_neg F
                  intro k hk
                  have hxa2 := F.val_mul xa xa (2 * m) (2 * m) hxa_v hxa_v
                  have hmul := F.val_mul (F.mul xa xa) (fSub F xa (F.mul lam lam)) (2 * m + 2 * m) k hxa2 hk
                  have := hge6 (2 * m + 2 * m + k) hmul
                  omega
                have hrhs_ge : vGe F (2 * m + (C.n : Int) + 2) (F.mul (F.add xa xb) (fSub F x3 xb)) := by
                  rw [hkey]
                  have ht1 : vGe F (2 * m + (C.n : Int) + 2) (coeffA4 C) :=
                    vGe_mono F (by omega) (vGe_coeffA4 C)
                  have ht2 : vGe F (2 * m + (C.n : Int) + 2) (F.mul (F.mul (F.add F.one F.one) lam) yb) :=
                    vGe_mono F (by omega) (vGe_mul F (vGe_mul F (vGe_of_val F F.val_two (Int.le_refl _))
                      (vGe_of_val F hlam_v (Int.le_refl _))) hyb_n2)
                  have ht3 : vGe F (2 * m + (C.n : Int) + 2) (F.mul (F.mul (F.add F.one F.one) (fSub F (F.mul lam lam) xa)) xb) :=
                    vGe_mono F (by omega) (vGe_mul F (vGe_mul F (vGe_of_val F F.val_two (Int.le_refl _)) hlam2_xa) hxb_n1)
                  have ht4 : vGe F (2 * m + (C.n : Int) + 2) (F.mul xb xb) :=
                    vGe_mono F (by omega) (vGe_mul F hxb_n1 hxb_n1)
                  exact vGe_sub F (vGe_add F (vGe_sub F ht1 ht2) ht3) ht4
                have hxab_val : F.val (F.add xa xb) = some (2 * m) :=
                  f_val_add_of_lt F hxa_v (vGe_mono F (by omega) hxb_n1)
                have hx3b_ge : vGe F ((C.n : Int) + 2) (fSub F x3 xb) := by
                  intro k hk
                  have hmul := F.val_mul (F.add xa xb) (fSub F x3 xb) (2 * m) k hxab_val hk
                  have := hrhs_ge (2 * m + k) hmul
                  omega
                have hsplit : fSub F x3 (F.mul (fPow F F.pi (C.n + 1)) r) =
                    F.add (fSub F x3 xb) (fSub F xb (F.mul (fPow F F.pi (C.n + 1)) r)) := by
                  unfold fSub; rw [F.add_assoc, ← F.add_assoc (F.neg xb) xb, F.add_left_neg, F.zero_add]
                rw [hsplit]
                exact vGe_add F hx3b_ge hxb_r
              cases b
              · exact hfar_gen C.r1 C.r1_int hcb
              · exact hfar_gen C.r2 C.r2_int hcb
          -- Helper for (false, true) + (true, b) -> (true, !b)
          have h_near_far : ∀ (xa ya xb yb : F.K) (ha : F.mul ya ya = weierRHS C xa)
              (hb : F.mul yb yb = weierRHS C xb) (b : Bool),
              IsSum C (Point.affine xa ya ha) (Point.affine xb yb hb) (Point.affine x3 y3 h3) →
              F.val xa = some 1 → InComp C (Point.affine xb yb hb) (true, b) →
              InComp C (Point.affine x3 y3 h3) (true, !b) := by
            intro xa ya xb yb ha hb b hs hxa_v hcb
            rcases affine_sum_vieta C ha hb h3 hs with ⟨lam, nu, hya_l, hyb_l, _, hv1, hv2, _⟩
            have ⟨hxa_a2, hya_ge2⟩ := part2 C xa ya ha hxa_v
            have hxb_n1 : vGe F ((C.n : Int) + 1) xb := by
              cases b
              · exact vGe_of_far C C.r1_int hcb
              · exact vGe_of_far C C.r2_int hcb
            have hyb_n2 : vGe F ((C.n : Int) + 2) yb := (part3 C xb yb hb hxb_n1).1
            have hlam_eq : F.mul lam (fSub F xa xb) = fSub F ya yb := by
              rw [f_mul_sub, hya_l, hyb_l]; unfold fSub
              rw [f_neg_add, F.add_assoc (F.mul lam xa), F.add_comm nu,
                  F.add_assoc (F.neg (F.mul lam xb)), F.add_left_neg, f_add_zero]
            have hxab_v : F.val (fSub F xa xb) = some 1 :=
              f_val_sub_of_lt F hxa_v (vGe_mono F (by omega) hxb_n1)
            have hlam_ge1 : vGe F 1 lam := by
              intro kl hkl
              have hmul := F.val_mul lam (fSub F xa xb) kl 1 hkl hxab_v
              rw [hlam_eq] at hmul
              have := vGe_sub F hya_ge2 (vGe_mono F (by omega) hyb_n2) (kl + 1) hmul
              omega
            have hnu_ge : vGe F ((C.n : Int) + 2) nu := by
              have heq : nu = fSub F yb (F.mul lam xb) := by
                rw [hyb_l]; unfold fSub; rw [F.add_comm (F.mul lam xb), F.add_assoc, f_add_right_neg, f_add_zero]
              rw [heq]
              exact vGe_sub F hyb_n2 (vGe_mono F (by omega) (vGe_mul F hlam_ge1 hxb_n1))
            have hx3_ge2 : vGe F 2 x3 := by
              have hx3_eq : x3 = fSub F (fSub F (F.mul lam lam) (F.add xa (coeffA2 C))) xb := by
                have h1' : x3 = fSub F (fSub F (F.mul lam lam) (coeffA2 C)) (F.add xa xb) := by
                  rw [← hv1]; unfold fSub; rw [F.add_comm (F.add xa xb), F.add_assoc, f_add_right_neg, f_add_zero]
                rw [h1']; unfold fSub
                rw [f_neg_add, f_neg_add, F.add_assoc (F.mul lam lam), F.add_comm (F.neg (coeffA2 C)),
                    ← F.add_assoc (F.mul lam lam), F.add_assoc (F.mul lam lam),
                    F.add_assoc (F.neg xa) (F.neg xb) (F.neg (coeffA2 C)),
                    F.add_comm (F.neg xb) (F.neg (coeffA2 C)),
                    ← F.add_assoc (F.neg xa) (F.neg (coeffA2 C)) (F.neg xb),
                    ← F.add_assoc (F.mul lam lam) (F.add (F.neg xa) (F.neg (coeffA2 C))) (F.neg xb)]
              rw [hx3_eq]
              exact vGe_sub F (vGe_sub F (vGe_mul F hlam_ge1 hlam_ge1) hxa_a2) (vGe_mono F (by omega) hxb_n1)
            have hx3_n1 : vGe F ((C.n : Int) + 1) x3 := by
              intro k hk
              have hk2 := hx3_ge2 k hk
              have hgap := part1 C x3 y3 k h3 hk
              omega
            have hsum_mod := near_far_sum_mod C hxa_v hxa_a2 hxb_n1 hx3_n1 hlam_ge1 hnu_ge hv2
            have hpair : ∀ (a b r1 r2 : F.K),
                F.add a (F.neg r2) =
                F.add (F.add (F.add b a) (F.add (F.neg r1) (F.neg r2))) (F.add (F.neg b) r1) := by
              intro a b r1 r2
              rw [F.add_assoc (F.add b a), F.add_assoc (F.neg r1) (F.neg r2), F.add_comm (F.neg r2),
                  ← F.add_assoc (F.neg r1), F.add_comm (F.neg b) r1, ← F.add_assoc (F.neg r1) r1,
                  F.add_left_neg, F.zero_add, ← F.add_assoc (F.add b a), F.add_assoc b a (F.neg b),
                  F.add_comm a (F.neg b), ← F.add_assoc b (F.neg b), f_add_right_neg, F.zero_add]
            cases b
            · -- xb ~ pi^(n+1)*r1 => x3 ~ pi^(n+1)*r2
              change vGe F ((C.n : Int) + 2) (fSub F x3 (F.mul (fPow F F.pi (C.n + 1)) C.r2))
              have heq : fSub F x3 (F.mul (fPow F F.pi (C.n + 1)) C.r2) =
                  fSub F (fSub F (F.add xb x3) (F.mul (fPow F F.pi (C.n + 1)) (F.add C.r1 C.r2)))
                    (fSub F xb (F.mul (fPow F F.pi (C.n + 1)) C.r1)) := by
                rw [F.left_distrib]; unfold fSub; rw [f_neg_add, f_neg_add, f_neg_neg]
                exact hpair x3 xb (F.mul (fPow F F.pi (C.n + 1)) C.r1) (F.mul (fPow F F.pi (C.n + 1)) C.r2)
              rw [heq]
              exact vGe_sub F hsum_mod hcb
            · -- xb ~ pi^(n+1)*r2 => x3 ~ pi^(n+1)*r1
              change vGe F ((C.n : Int) + 2) (fSub F x3 (F.mul (fPow F F.pi (C.n + 1)) C.r1))
              have heq : fSub F x3 (F.mul (fPow F F.pi (C.n + 1)) C.r1) =
                  fSub F (fSub F (F.add xb x3) (F.mul (fPow F F.pi (C.n + 1)) (F.add C.r1 C.r2)))
                    (fSub F xb (F.mul (fPow F F.pi (C.n + 1)) C.r2)) := by
                rw [F.add_comm C.r1 C.r2, F.left_distrib]; unfold fSub; rw [f_neg_add, f_neg_add, f_neg_neg]
                exact hpair x3 xb (F.mul (fPow F F.pi (C.n + 1)) C.r2) (F.mul (fPow F F.pi (C.n + 1)) C.r1)
              rw [heq]
              exact vGe_sub F hsum_mod hcb
          -- Now dispatch on all 16 pairs (c1, c2)
          rcases c1 with ⟨a1, b1⟩
          rcases c2 with ⟨a2, b2⟩
          cases a1 <;> cases b1 <;> cases a2 <;> cases b2
          · -- (false, false) + (false, false) -> (false, false)
            exact h_id_id hc1 hc2
          · -- (false, false) + (false, true) -> (false, true)
            exact h_id_other x1 y1 x2 y2 h1 h2 (false, true) hsum hc1 hc2 (by decide)
          · -- (false, false) + (true, false) -> (true, false)
            exact h_id_other x1 y1 x2 y2 h1 h2 (true, false) hsum hc1 hc2 (by decide)
          · -- (false, false) + (true, true) -> (true, true)
            exact h_id_other x1 y1 x2 y2 h1 h2 (true, true) hsum hc1 hc2 (by decide)
          · -- (false, true) + (false, false) -> (false, true)
            exact h_id_other x2 y2 x1 y1 h2 h1 (false, true) (isSum_symm C _ _ _ hsum) hc2 hc1 (by decide)
          · -- (false, true) + (false, true) -> (false, false)
            intro hv3
            rcases affine_sum_vieta C h1 h2 h3 hsum with ⟨lam, _, _, _, _, hv1, _, _⟩
            have ⟨hx1_a2, _⟩ := part2 C x1 y1 h1 hc1
            have ⟨hx2_a2, _⟩ := part2 C x2 y2 h2 hc2
            have hx3_eq : x3 = fSub F (F.mul lam lam) (F.add (F.add x1 x2) (coeffA2 C)) := by
              have h1' := congrArg (fun z => fSub F z (F.add x1 x2)) hv1
              have hL : fSub F (F.add (F.add x1 x2) x3) (F.add x1 x2) = x3 := by
                unfold fSub; rw [F.add_comm (F.add x1 x2) x3, F.add_assoc, f_add_right_neg, f_add_zero]
              rw [hL] at h1'
              rw [h1']; unfold fSub; rw [F.add_assoc (F.mul lam lam), F.add_comm (F.neg (coeffA2 C)), ← f_neg_add]
            -- x1 + x2 + a2 = (x1 + a2) + (x2 + a2) - a2 has val = 1
            have h12a : F.val (F.add (F.add x1 x2) (coeffA2 C)) = some 1 := by
              have heq : F.add (F.add x1 x2) (coeffA2 C) =
                  F.add (F.neg (coeffA2 C)) (F.add (F.add x1 (coeffA2 C)) (F.add x2 (coeffA2 C))) := by
                rw [F.add_comm (F.neg (coeffA2 C)), F.add_assoc (F.add x1 (coeffA2 C)),
                    F.add_assoc x2 (coeffA2 C), f_add_right_neg, f_add_zero,
                    F.add_assoc x1 (coeffA2 C) x2, F.add_comm (coeffA2 C) x2, ← F.add_assoc x1 x2 (coeffA2 C)]
              rw [heq]
              exact f_val_add_of_lt F (by rw [F.val_neg]; exact val_coeffA2 C) (vGe_add F hx1_a2 hx2_a2)
            by_cases hlam1 : vGe F 1 lam
            · -- Then v(x3) = 1, so v(x3 + a2) >= 2, contradicting x3 + a2 = lam^2 - (x1+a2) - (x2+a2) + 2*a2!
              have hx3_v : F.val x3 = some 1 := by
                rw [hx3_eq]
                exact f_val_sub_of_gt F (vGe_mul F hlam1 hlam1) h12a
              have hx3_a2 := (part2 C x3 y3 h3 hx3_v).1
              have h2a2 : F.add x3 (coeffA2 C) =
                  F.add (F.mul (F.add F.one F.one) (coeffA2 C))
                    (F.add (F.mul lam lam) (F.add (F.neg (F.add x1 (coeffA2 C))) (F.neg (F.add x2 (coeffA2 C))))) := by
                rw [hx3_eq, f_right_distrib F F.one F.one, F.one_mul]
                unfold fSub
                rw [f_neg_add, f_neg_add, f_neg_add, f_neg_add]
                -- (lam^2 + (-x1 - x2 - a2)) + a2 = lam^2 - x1 - x2
                -- RHS = (a2 + a2) + (lam^2 + ((-x1 - a2) + (-x2 - a2))) = lam^2 - x1 - x2
                have hL : F.add (F.add (F.mul lam lam) (F.add (F.add (F.neg x1) (F.neg x2)) (F.neg (coeffA2 C)))) (coeffA2 C) =
                    F.add (F.mul lam lam) (F.add (F.neg x1) (F.neg x2)) := by
                  rw [F.add_assoc (F.mul lam lam), F.add_assoc (F.add (F.neg x1) (F.neg x2)),
                      F.add_left_neg, f_add_zero]
                rw [hL]
                rw [F.add_comm (F.add (coeffA2 C) (coeffA2 C)) (F.add (F.mul lam lam) _),
                    F.add_assoc (F.mul lam lam)]
                congr 1
                rw [F.add_assoc (F.neg x1) (F.neg (coeffA2 C)),
                    ← F.add_assoc (F.neg (coeffA2 C)) (F.neg x2),
                    F.add_comm (F.neg (coeffA2 C)) (F.neg x2),
                    F.add_assoc (F.neg x2) (F.neg (coeffA2 C)) (F.neg (coeffA2 C)),
                    ← F.add_assoc (F.neg x1) (F.neg x2),
                    F.add_assoc (F.add (F.neg x1) (F.neg x2))]
                have hcan : F.add (F.add (F.neg (coeffA2 C)) (F.neg (coeffA2 C))) (F.add (coeffA2 C) (coeffA2 C)) = F.zero := by
                  rw [F.add_assoc (F.neg (coeffA2 C)), ← F.add_assoc (F.neg (coeffA2 C)) (coeffA2 C),
                      F.add_left_neg, F.zero_add, F.add_left_neg]
                rw [hcan, f_add_zero]
              have hv2a2 : F.val (F.mul (F.add F.one F.one) (coeffA2 C)) = some 1 := by
                have := F.val_mul (F.add F.one F.one) (coeffA2 C) 0 1 F.val_two (val_coeffA2 C)
                simpa using this
              have hx3a2_v : F.val (F.add x3 (coeffA2 C)) = some 1 := by
                rw [h2a2]
                exact f_val_add_of_lt F hv2a2 (vGe_add F (vGe_mul F hlam1 hlam1)
                  (vGe_add F (vGe_neg F hx1_a2) (vGe_neg F hx2_a2)))
              have := hx3_a2 1 hx3a2_v
              omega
            · -- v(lam) <= 0 => v(x3) = 2*v(lam) <= 0, contradicting hv3
              have hlam_ne : lam ≠ F.zero := fun h0 => hlam1 (h0 ▸ vGe_zero F 1)
              rcases F.val_ne_zero lam hlam_ne with ⟨kl, hkl⟩
              have hkl_le : kl ≤ 0 := by
                by_cases h1' : 1 ≤ kl
                · exact absurd (vGe_of_val F hkl h1') hlam1
                · omega
              have hx3_v : F.val x3 = some (kl + kl) := by
                rw [hx3_eq]
                exact f_val_sub_of_lt F (F.val_mul lam lam kl kl hkl hkl) (vGe_of_val F h12a (by omega))
              have := hv3 (kl + kl) hx3_v
              omega
          · -- (false, true) + (true, false) -> (true, true)
            exact h_near_far x1 y1 x2 y2 h1 h2 false hsum hc1 hc2
          · -- (false, true) + (true, true) -> (true, false)
            exact h_near_far x1 y1 x2 y2 h1 h2 true hsum hc1 hc2
          · -- (true, false) + (false, false) -> (true, false)
            exact h_id_other x2 y2 x1 y1 h2 h1 (true, false) (isSum_symm C _ _ _ hsum) hc2 hc1 (by decide)
          · -- (true, false) + (false, true) -> (true, true)
            exact h_near_far x2 y2 x1 y1 h2 h1 false (isSum_symm C _ _ _ hsum) hc2 hc1
          · -- (true, false) + (true, false) -> (false, false)
            intro hv3
            rcases affine_sum_vieta C h1 h2 h3 hsum with ⟨lam, nu, _, hy2_l, _, hv1, hv2, _⟩
            have hx1_n1 := vGe_of_far C C.r1_int hc1
            have hx2_n1 := vGe_of_far C C.r1_int hc2
            have hy2_n2 := (part3 C x2 y2 h2 hx2_n1).1
            have hx3_eq : x3 = fSub F (F.mul lam lam) (F.add (F.add x1 x2) (coeffA2 C)) := by
              have h1' := congrArg (fun z => fSub F z (F.add x1 x2)) hv1
              have hL : fSub F (F.add (F.add x1 x2) x3) (F.add x1 x2) = x3 := by
                unfold fSub; rw [F.add_comm (F.add x1 x2) x3, F.add_assoc, f_add_right_neg, f_add_zero]
              rw [hL] at h1'; rw [h1']; unfold fSub; rw [F.add_assoc (F.mul lam lam), F.add_comm (F.neg (coeffA2 C)), ← f_neg_add]
            have h12a : F.val (F.add (F.add x1 x2) (coeffA2 C)) = some 1 :=
              f_val_add_of_gt F (vGe_mono F (by omega) (vGe_add F hx1_n1 hx2_n1)) (val_coeffA2 C)
            by_cases hlam1 : vGe F 1 lam
            · have hx3_v : F.val x3 = some 1 := by
                rw [hx3_eq]; exact f_val_sub_of_gt F (vGe_mul F hlam1 hlam1) h12a
              have hx3_a2 := (part2 C x3 y3 h3 hx3_v).1
              have hnu_ge : vGe F ((C.n : Int) + 2) nu := by
                have heq : nu = fSub F y2 (F.mul lam x2) := by
                  rw [hy2_l]; unfold fSub; rw [F.add_comm (F.mul lam x2), F.add_assoc, f_add_right_neg, f_add_zero]
                rw [heq]; exact vGe_sub F hy2_n2 (vGe_mono F (by omega) (vGe_mul F hlam1 hx2_n1))
              have hv2' : F.add (F.add (F.mul x3 x1) (F.mul x3 x2)) (F.mul x1 x2) =
                  fSub F (coeffA4 C) (F.mul (F.mul (F.add F.one F.one) lam) nu) := by
                rw [← hv2, F.mul_comm x3 x1, F.mul_comm x3 x2, F.add_assoc (F.mul x1 x2), F.add_comm (F.mul x1 x2)]
              have hsum_mod := near_far_sum_mod C hx3_v hx3_a2 hx1_n1 hx2_n1 hlam1 hnu_ge hv2'
              -- (x1 - pi^(n+1)*r1) + (x2 - pi^(n+1)*r1) - ((x1 + x2) - pi^(n+1)*(r1 + r2)) = pi^(n+1)*(r2 - r1)
              have hdiff : F.mul (fPow F F.pi (C.n + 1)) (fSub F C.r2 C.r1) =
                  fSub F (F.add (fSub F x1 (F.mul (fPow F F.pi (C.n + 1)) C.r1))
                    (fSub F x2 (F.mul (fPow F F.pi (C.n + 1)) C.r1)))
                    (fSub F (F.add x1 x2) (F.mul (fPow F F.pi (C.n + 1)) (F.add C.r1 C.r2))) := by
                rw [f_mul_sub, F.left_distrib]
                unfold fSub
                rw [f_neg_add, f_neg_add, f_neg_neg]
                have h4 : F.add (F.add x1 (F.neg (F.mul (fPow F F.pi (C.n + 1)) C.r1)))
                    (F.add x2 (F.neg (F.mul (fPow F F.pi (C.n + 1)) C.r1))) =
                    F.add (F.add x1 x2) (F.add (F.neg (F.mul (fPow F F.pi (C.n + 1)) C.r1))
                      (F.neg (F.mul (fPow F F.pi (C.n + 1)) C.r1))) := by
                  rw [F.add_assoc x1, ← F.add_assoc (F.neg _) x2, F.add_comm (F.neg _) x2,
                      F.add_assoc x2, ← F.add_assoc x1 x2]
                rw [h4, ← f_neg_add F x1 x2, F.add_assoc (F.add x1 x2),
                    ← F.add_assoc (F.add (F.neg _) (F.neg _)) (F.neg (F.add x1 x2)),
                    F.add_comm (F.add (F.neg _) (F.neg _)) (F.neg (F.add x1 x2)),
                    F.add_assoc (F.neg (F.add x1 x2)),
                    ← F.add_assoc (F.add x1 x2) (F.neg (F.add x1 x2)), f_add_right_neg, F.zero_add]
                rw [F.add_assoc (F.neg (F.mul _ C.r1)), ← F.add_assoc (F.neg (F.mul _ C.r1)) (F.mul _ C.r1),
                    F.add_left_neg, F.zero_add, F.add_comm]
              have hge : vGe F ((C.n : Int) + 2) (F.mul (fPow F F.pi (C.n + 1)) (fSub F C.r2 C.r1)) := by
                rw [hdiff]; exact vGe_sub F (vGe_add F hc1 hc2) hsum_mod
              have hr21 : F.val (fSub F C.r2 C.r1) = some 0 := by
                rw [← f_neg_sub, F.val_neg]; exact C.r1_ne_r2
              have hval := F.val_mul (fPow F F.pi (C.n + 1)) (fSub F C.r2 C.r1) ((C.n + 1 : Nat) : Int) 0
                (f_val_pow_pi F (C.n + 1)) hr21
              have := hge (((C.n + 1 : Nat) : Int) + 0) hval
              omega
            · have hlam_ne : lam ≠ F.zero := fun h0 => hlam1 (h0 ▸ vGe_zero F 1)
              rcases F.val_ne_zero lam hlam_ne with ⟨kl, hkl⟩
              have hkl_le : kl ≤ 0 := by
                by_cases h1' : 1 ≤ kl
                · exact absurd (vGe_of_val F hkl h1') hlam1
                · omega
              have hx3_v : F.val x3 = some (kl + kl) := by
                rw [hx3_eq]; exact f_val_sub_of_lt F (F.val_mul lam lam kl kl hkl hkl) (vGe_of_val F h12a (by omega))
              have := hv3 (kl + kl) hx3_v
              omega
          · -- (true, false) + (true, true) -> (false, true)
            rcases affine_sum_vieta C h1 h2 h3 hsum with ⟨lam, nu, hy1_l, hy2_l, _, hv1, _, _⟩
            have hx1_n1 := vGe_of_far C C.r1_int hc1
            have hx2_n1 := vGe_of_far C C.r2_int hc2
            have hy1_n2 := (part3 C x1 y1 h1 hx1_n1).1
            have hy2_n2 := (part3 C x2 y2 h2 hx2_n1).1
            have hlam_eq : F.mul lam (fSub F x1 x2) = fSub F y1 y2 := by
              rw [f_mul_sub, hy1_l, hy2_l]; unfold fSub
              rw [f_neg_add, F.add_assoc (F.mul lam x1), F.add_comm nu, F.add_assoc (F.neg (F.mul lam x2)),
                  F.add_left_neg, f_add_zero]
            -- x1 - x2 = pi^(n+1)*(r1 - r2) + (x1 - pi^(n+1)*r1) - (x2 - pi^(n+1)*r2) has val = n + 1
            have hx12_v : F.val (fSub F x1 x2) = some ((C.n : Int) + 1) := by
              have heq : fSub F x1 x2 = F.add (F.mul (fPow F F.pi (C.n + 1)) (fSub F C.r1 C.r2))
                  (fSub F (fSub F x1 (F.mul (fPow F F.pi (C.n + 1)) C.r1))
                    (fSub F x2 (F.mul (fPow F F.pi (C.n + 1)) C.r2))) := by
                rw [f_mul_sub]; unfold fSub
                rw [f_neg_add, f_neg_neg]
                have hcan1 : F.add (F.mul (fPow F F.pi (C.n + 1)) C.r1)
                    (F.add x1 (F.neg (F.mul (fPow F F.pi (C.n + 1)) C.r1))) = x1 := by
                  rw [F.add_comm x1, ← F.add_assoc, f_add_right_neg, F.zero_add]
                have hcan2 : F.add (F.neg (F.mul (fPow F F.pi (C.n + 1)) C.r2))
                    (F.add (F.neg x2) (F.mul (fPow F F.pi (C.n + 1)) C.r2)) = F.neg x2 := by
                  rw [F.add_comm (F.neg x2), ← F.add_assoc, F.add_left_neg, F.zero_add]
                rw [F.add_assoc (F.mul _ C.r1), ← F.add_assoc (F.neg (F.mul _ C.r2)),
                    F.add_comm (F.neg (F.mul _ C.r2)) (F.add x1 (F.neg (F.mul _ C.r1))),
                    F.add_assoc (F.add x1 (F.neg (F.mul _ C.r1))) (F.neg (F.mul _ C.r2)),
                    hcan2, ← F.add_assoc (F.mul _ C.r1), hcan1]
              rw [heq]
              have hpr : F.val (F.mul (fPow F F.pi (C.n + 1)) (fSub F C.r1 C.r2)) = some ((C.n : Int) + 1) := by
                have := F.val_mul (fPow F F.pi (C.n + 1)) (fSub F C.r1 C.r2) ((C.n + 1 : Nat) : Int) 0
                  (f_val_pow_pi F (C.n + 1)) C.r1_ne_r2
                have heq' : ((C.n + 1 : Nat) : Int) + 0 = (C.n : Int) + 1 := by omega
                rwa [heq'] at this
              exact f_val_add_of_lt F hpr (vGe_sub F hc1 hc2)
            have hlam_ge1 : vGe F 1 lam := by
              intro kl hkl
              have hmul := F.val_mul lam (fSub F x1 x2) kl ((C.n : Int) + 1) hkl hx12_v
              rw [hlam_eq] at hmul
              have := vGe_sub F hy1_n2 hy2_n2 (kl + ((C.n : Int) + 1)) hmul
              omega
            have hx3_eq : x3 = fSub F (F.mul lam lam) (F.add (F.add x1 x2) (coeffA2 C)) := by
              have h1' := congrArg (fun z => fSub F z (F.add x1 x2)) hv1
              have hL : fSub F (F.add (F.add x1 x2) x3) (F.add x1 x2) = x3 := by
                unfold fSub; rw [F.add_comm (F.add x1 x2) x3, F.add_assoc, f_add_right_neg, f_add_zero]
              rw [hL] at h1'; rw [h1']; unfold fSub; rw [F.add_assoc (F.mul lam lam), F.add_comm (F.neg (coeffA2 C)), ← f_neg_add]
            have h12a : F.val (F.add (F.add x1 x2) (coeffA2 C)) = some 1 :=
              f_val_add_of_gt F (vGe_mono F (by omega) (vGe_add F hx1_n1 hx2_n1)) (val_coeffA2 C)
            change F.val x3 = some 1
            rw [hx3_eq]
            exact f_val_sub_of_gt F (vGe_mul F hlam_ge1 hlam_ge1) h12a
          · -- (true, true) + (false, false) -> (true, true)
            exact h_id_other x2 y2 x1 y1 h2 h1 (true, true) (isSum_symm C _ _ _ hsum) hc2 hc1 (by decide)
          · -- (true, true) + (false, true) -> (true, false)
            exact h_near_far x2 y2 x1 y1 h2 h1 true (isSum_symm C _ _ _ hsum) hc2 hc1
          · -- (true, true) + (true, false) -> (false, true)
            -- Symmetric to (true, false) + (true, true)
            have hsum' := isSum_symm C _ _ _ hsum
            rcases affine_sum_vieta C h2 h1 h3 hsum' with ⟨lam, nu, hy2_l, hy1_l, _, hv1, _, _⟩
            have hx2_n1 := vGe_of_far C C.r1_int hc2
            have hx1_n1 := vGe_of_far C C.r2_int hc1
            have hy2_n2 := (part3 C x2 y2 h2 hx2_n1).1
            have hy1_n2 := (part3 C x1 y1 h1 hx1_n1).1
            have hlam_eq : F.mul lam (fSub F x2 x1) = fSub F y2 y1 := by
              rw [f_mul_sub, hy2_l, hy1_l]; unfold fSub
              rw [f_neg_add, F.add_assoc (F.mul lam x2), F.add_comm nu, F.add_assoc (F.neg (F.mul lam x1)),
                  F.add_left_neg, f_add_zero]
            have hx21_v : F.val (fSub F x2 x1) = some ((C.n : Int) + 1) := by
              have heq : fSub F x2 x1 = F.add (F.mul (fPow F F.pi (C.n + 1)) (fSub F C.r1 C.r2))
                  (fSub F (fSub F x2 (F.mul (fPow F F.pi (C.n + 1)) C.r1))
                    (fSub F x1 (F.mul (fPow F F.pi (C.n + 1)) C.r2))) := by
                rw [f_mul_sub]; unfold fSub
                rw [f_neg_add, f_neg_neg]
                have hcan1 : F.add (F.mul (fPow F F.pi (C.n + 1)) C.r1)
                    (F.add x2 (F.neg (F.mul (fPow F F.pi (C.n + 1)) C.r1))) = x2 := by
                  rw [F.add_comm x2, ← F.add_assoc, f_add_right_neg, F.zero_add]
                have hcan2 : F.add (F.neg (F.mul (fPow F F.pi (C.n + 1)) C.r2))
                    (F.add (F.neg x1) (F.mul (fPow F F.pi (C.n + 1)) C.r2)) = F.neg x1 := by
                  rw [F.add_comm (F.neg x1), ← F.add_assoc, F.add_left_neg, F.zero_add]
                rw [F.add_assoc (F.mul _ C.r1), ← F.add_assoc (F.neg (F.mul _ C.r2)),
                    F.add_comm (F.neg (F.mul _ C.r2)) (F.add x2 (F.neg (F.mul _ C.r1))),
                    F.add_assoc (F.add x2 (F.neg (F.mul _ C.r1))) (F.neg (F.mul _ C.r2)),
                    hcan2, ← F.add_assoc (F.mul _ C.r1), hcan1]
              rw [heq]
              have hpr : F.val (F.mul (fPow F F.pi (C.n + 1)) (fSub F C.r1 C.r2)) = some ((C.n : Int) + 1) := by
                have := F.val_mul (fPow F F.pi (C.n + 1)) (fSub F C.r1 C.r2) ((C.n + 1 : Nat) : Int) 0
                  (f_val_pow_pi F (C.n + 1)) C.r1_ne_r2
                have heq' : ((C.n + 1 : Nat) : Int) + 0 = (C.n : Int) + 1 := by omega
                rwa [heq'] at this
              exact f_val_add_of_lt F hpr (vGe_sub F hc2 hc1)
            have hlam_ge1 : vGe F 1 lam := by
              intro kl hkl
              have hmul := F.val_mul lam (fSub F x2 x1) kl ((C.n : Int) + 1) hkl hx21_v
              rw [hlam_eq] at hmul
              have := vGe_sub F hy2_n2 hy1_n2 (kl + ((C.n : Int) + 1)) hmul
              omega
            have hx3_eq : x3 = fSub F (F.mul lam lam) (F.add (F.add x2 x1) (coeffA2 C)) := by
              have h1' := congrArg (fun z => fSub F z (F.add x2 x1)) hv1
              have hL : fSub F (F.add (F.add x2 x1) x3) (F.add x2 x1) = x3 := by
                unfold fSub; rw [F.add_comm (F.add x2 x1) x3, F.add_assoc, f_add_right_neg, f_add_zero]
              rw [hL] at h1'; rw [h1']; unfold fSub; rw [F.add_assoc (F.mul lam lam), F.add_comm (F.neg (coeffA2 C)), ← f_neg_add]
            have h21a : F.val (F.add (F.add x2 x1) (coeffA2 C)) = some 1 :=
              f_val_add_of_gt F (vGe_mono F (by omega) (vGe_add F hx2_n1 hx1_n1)) (val_coeffA2 C)
            change F.val x3 = some 1
            rw [hx3_eq]
            exact f_val_sub_of_gt F (vGe_mul F hlam_ge1 hlam_ge1) h21a
          · -- (true, true) + (true, true) -> (false, false)
            intro hv3
            rcases affine_sum_vieta C h1 h2 h3 hsum with ⟨lam, nu, _, hy2_l, _, hv1, hv2, _⟩
            have hx1_n1 := vGe_of_far C C.r2_int hc1
            have hx2_n1 := vGe_of_far C C.r2_int hc2
            have hy2_n2 := (part3 C x2 y2 h2 hx2_n1).1
            have hx3_eq : x3 = fSub F (F.mul lam lam) (F.add (F.add x1 x2) (coeffA2 C)) := by
              have h1' := congrArg (fun z => fSub F z (F.add x1 x2)) hv1
              have hL : fSub F (F.add (F.add x1 x2) x3) (F.add x1 x2) = x3 := by
                unfold fSub; rw [F.add_comm (F.add x1 x2) x3, F.add_assoc, f_add_right_neg, f_add_zero]
              rw [hL] at h1'; rw [h1']; unfold fSub; rw [F.add_assoc (F.mul lam lam), F.add_comm (F.neg (coeffA2 C)), ← f_neg_add]
            have h12a : F.val (F.add (F.add x1 x2) (coeffA2 C)) = some 1 :=
              f_val_add_of_gt F (vGe_mono F (by omega) (vGe_add F hx1_n1 hx2_n1)) (val_coeffA2 C)
            by_cases hlam1 : vGe F 1 lam
            · have hx3_v : F.val x3 = some 1 := by
                rw [hx3_eq]; exact f_val_sub_of_gt F (vGe_mul F hlam1 hlam1) h12a
              have hx3_a2 := (part2 C x3 y3 h3 hx3_v).1
              have hnu_ge : vGe F ((C.n : Int) + 2) nu := by
                have heq : nu = fSub F y2 (F.mul lam x2) := by
                  rw [hy2_l]; unfold fSub; rw [F.add_comm (F.mul lam x2), F.add_assoc, f_add_right_neg, f_add_zero]
                rw [heq]; exact vGe_sub F hy2_n2 (vGe_mono F (by omega) (vGe_mul F hlam1 hx2_n1))
              have hv2' : F.add (F.add (F.mul x3 x1) (F.mul x3 x2)) (F.mul x1 x2) =
                  fSub F (coeffA4 C) (F.mul (F.mul (F.add F.one F.one) lam) nu) := by
                rw [← hv2, F.mul_comm x3 x1, F.mul_comm x3 x2, F.add_assoc (F.mul x1 x2), F.add_comm (F.mul x1 x2)]
              have hsum_mod := near_far_sum_mod C hx3_v hx3_a2 hx1_n1 hx2_n1 hlam1 hnu_ge hv2'
              have hdiff : F.mul (fPow F F.pi (C.n + 1)) (fSub F C.r1 C.r2) =
                  fSub F (F.add (fSub F x1 (F.mul (fPow F F.pi (C.n + 1)) C.r2))
                    (fSub F x2 (F.mul (fPow F F.pi (C.n + 1)) C.r2)))
                    (fSub F (F.add x1 x2) (F.mul (fPow F F.pi (C.n + 1)) (F.add C.r1 C.r2))) := by
                rw [f_mul_sub, F.left_distrib]
                unfold fSub
                rw [f_neg_add, f_neg_add, f_neg_neg]
                have h4 : F.add (F.add x1 (F.neg (F.mul (fPow F F.pi (C.n + 1)) C.r2)))
                    (F.add x2 (F.neg (F.mul (fPow F F.pi (C.n + 1)) C.r2))) =
                    F.add (F.add x1 x2) (F.add (F.neg (F.mul (fPow F F.pi (C.n + 1)) C.r2))
                      (F.neg (F.mul (fPow F F.pi (C.n + 1)) C.r2))) := by
                  rw [F.add_assoc x1, ← F.add_assoc (F.neg _) x2, F.add_comm (F.neg _) x2,
                      F.add_assoc x2, ← F.add_assoc x1 x2]
                rw [h4, ← f_neg_add F x1 x2, F.add_assoc (F.add x1 x2),
                    ← F.add_assoc (F.add (F.neg _) (F.neg _)) (F.neg (F.add x1 x2)),
                    F.add_comm (F.add (F.neg _) (F.neg _)) (F.neg (F.add x1 x2)),
                    F.add_assoc (F.neg (F.add x1 x2)),
                    ← F.add_assoc (F.add x1 x2) (F.neg (F.add x1 x2)), f_add_right_neg, F.zero_add]
                rw [F.add_assoc (F.neg (F.mul _ C.r2)), F.add_comm (F.mul _ C.r1) (F.mul _ C.r2),
                    ← F.add_assoc (F.neg (F.mul _ C.r2)) (F.mul _ C.r2),
                    F.add_left_neg, F.zero_add, F.add_comm]
              have hge : vGe F ((C.n : Int) + 2) (F.mul (fPow F F.pi (C.n + 1)) (fSub F C.r1 C.r2)) := by
                rw [hdiff]; exact vGe_sub F (vGe_add F hc1 hc2) hsum_mod
              have hval := F.val_mul (fPow F F.pi (C.n + 1)) (fSub F C.r1 C.r2) ((C.n + 1 : Nat) : Int) 0
                (f_val_pow_pi F (C.n + 1)) C.r1_ne_r2
              have := hge (((C.n + 1 : Nat) : Int) + 0) hval
              omega
            · have hlam_ne : lam ≠ F.zero := fun h0 => hlam1 (h0 ▸ vGe_zero F 1)
              rcases F.val_ne_zero lam hlam_ne with ⟨kl, hkl⟩
              have hkl_le : kl ≤ 0 := by
                by_cases h1' : 1 ≤ kl
                · exact absurd (vGe_of_val F hkl h1') hlam1
                · omega
              have hx3_v : F.val x3 = some (kl + kl) := by
                rw [hx3_eq]; exact f_val_sub_of_lt F (F.val_mul lam lam kl kl hkl hkl) (vGe_of_val F h12a (by omega))
              have := hv3 (kl + kl) hx3_v
              omega

end Part5Hom

section Part6NonVacuity

private def natVal3 : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 3 = 0 then
      have : (n + 1) / 3 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      1 + natVal3 ((n + 1) / 3)
    else 0

private lemma natVal3_zero : natVal3 0 = 0 := by rw [natVal3]

private lemma natVal3_of_dvd {n : Nat} (hn : n ≠ 0) (h3 : n % 3 = 0) :
    natVal3 n = 1 + natVal3 (n / 3) := by
  cases n with
  | zero => exact absurd rfl hn
  | succ m =>
    rw [natVal3, if_pos h3]

private lemma natVal3_of_not_dvd {n : Nat} (h3 : n % 3 ≠ 0) :
    natVal3 n = 0 := by
  cases n with
  | zero => exact natVal3_zero
  | succ m =>
    rw [natVal3, if_neg h3]

private lemma natVal3_mul (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) :
    natVal3 (a * b) = natVal3 a + natVal3 b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha3 : a % 3 = 0
    · have hab3 : (a * b) % 3 = 0 := by rw [Nat.mul_mod, ha3]; simp
      have habne : a * b ≠ 0 := Nat.mul_ne_zero ha hb
      have hdiv : a * b / 3 = a / 3 * b := by
        have : a = 3 * (a / 3) := by omega
        conv => lhs; rw [this, Nat.mul_assoc]
        rw [Nat.mul_div_right _ (by decide)]
      have hne : a / 3 ≠ 0 := by omega
      rw [natVal3_of_dvd ha ha3, natVal3_of_dvd habne hab3, hdiv, ih (a / 3) (by omega) b hne hb]
      omega
    · induction b using Nat.strongRecOn with
      | ind b ihb =>
        by_cases hb3 : b % 3 = 0
        · have hab3 : (a * b) % 3 = 0 := by rw [Nat.mul_mod, hb3]; simp
          have habne : a * b ≠ 0 := Nat.mul_ne_zero ha hb
          have hdiv : a * b / 3 = a * (b / 3) := by
            have : b = 3 * (b / 3) := by omega
            conv => lhs; rw [this, ← Nat.mul_assoc, Nat.mul_comm a 3, Nat.mul_assoc]
            rw [Nat.mul_div_right _ (by decide)]
          have hne : b / 3 ≠ 0 := by omega
          rw [natVal3_of_dvd hb hb3, natVal3_of_dvd habne hab3, hdiv, ihb (b / 3) (by omega) hne]
          omega
        · have hab3 : (a * b) % 3 ≠ 0 := by
            rw [Nat.mul_mod]
            have h1 : a % 3 = 1 ∨ a % 3 = 2 := by omega
            have h2 : b % 3 = 1 ∨ b % 3 = 2 := by omega
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide
          rw [natVal3_of_not_dvd ha3, natVal3_of_not_dvd hb3, natVal3_of_not_dvd hab3]

private lemma pow3_dvd_iff_le_natVal3 (a : Nat) (ha : a ≠ 0) :
    ∀ k : Nat, 3 ^ k ∣ a ↔ k ≤ natVal3 a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      by_cases ha3 : a % 3 = 0
      · have hne : a / 3 ≠ 0 := by omega
        have heq : a = 3 * (a / 3) := by omega
        rw [natVal3_of_dvd ha ha3]
        constructor
        · intro ⟨m, hm⟩
          have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow, Nat.mul_assoc] at hm
          have hdiv : a / 3 = 3 ^ k * m := by omega
          have := (ih (a / 3) (by omega) hne k).mp ⟨m, hdiv⟩
          omega
        · intro hle
          rcases (ih (a / 3) (by omega) hne k).mpr (by omega) with ⟨m, hm⟩
          refine ⟨m, ?_⟩
          have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow, Nat.mul_assoc, ← hm]
          exact heq
      · rw [natVal3_of_not_dvd ha3]
        constructor
        · intro ⟨m, hm⟩
          have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow, Nat.mul_assoc] at hm
          omega
        · intro hle; omega

private def ratVal3 (q : Rat) : Option Int :=
  if q = 0 then none
  else some ((natVal3 q.num.natAbs : Int) - (natVal3 q.den : Int))

private lemma rat_eq_zero_of_num_eq_zero {a : Rat} (h : a.num = 0) : a = 0 := by
  have hden : a.den = 1 := by
    have := a.reduced
    rw [h, Int.natAbs_zero] at this
    simpa [Nat.Coprime] using this
  exact Rat.ext h hden

private lemma ratVal3_normalize (a : Int) (b : Nat) (hb : b ≠ 0) (ha : a ≠ 0) :
    ratVal3 (Rat.normalize a b hb) = some ((natVal3 a.natAbs : Int) - (natVal3 b : Int)) := by
  let g := Nat.gcd a.natAbs b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a.natAbs (Nat.pos_of_ne_zero hb)
  have hg_ne : g ≠ 0 := by omega
  have hqnum : (Rat.normalize a b hb).num.natAbs = a.natAbs / g := by
    unfold Rat.normalize Rat.maybeNormalize
    split
    · next h =>
      have : g = 1 := h
      rw [this, Nat.div_one]
    · have hdvd : ((a.natAbs.gcd b : Nat) : Int) ∣ a := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left a.natAbs b)
      simp only [Int.divExact_eq_ediv, Int.natAbs_ediv, Int.natAbs_natCast, hdvd, or_true, ↓reduceIte, Nat.add_zero]; rfl
  have hqden : (Rat.normalize a b hb).den = b / g := by
    unfold Rat.normalize Rat.maybeNormalize
    split
    · next h =>
      have : g = 1 := h
      rw [this, Nat.div_one]
    · rfl
  have hqa_mul : (Rat.normalize a b hb).num.natAbs * g = a.natAbs := by
    rw [hqnum]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left a.natAbs b)
  have hqb_mul : (Rat.normalize a b hb).den * g = b := by
    rw [hqden]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right a.natAbs b)
  have hqnum_ne : (Rat.normalize a b hb).num.natAbs ≠ 0 := by
    intro h0; rw [h0, Nat.zero_mul] at hqa_mul; exact Int.natAbs_ne_zero.mpr ha hqa_mul.symm
  have hqne : Rat.normalize a b hb ≠ 0 := by
    intro h0; apply hqnum_ne; rw [h0]; rfl
  unfold ratVal3
  rw [if_neg hqne]
  congr 1
  have hv1 := congrArg natVal3 hqa_mul
  have hv2 := congrArg natVal3 hqb_mul
  rw [natVal3_mul _ g hqnum_ne hg_ne] at hv1
  rw [natVal3_mul _ g (Rat.normalize a b hb).den_nz hg_ne] at hv2
  omega

private def ratDVField : DVField where
  K := Rat
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := Rat.inv
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_comm := Rat.add_comm
  add_left_neg := Rat.neg_add_cancel
  mul_assoc := Rat.mul_assoc
  one_mul := Rat.one_mul
  mul_comm := Rat.mul_comm
  left_distrib := Rat.mul_add
  one_ne_zero := by decide
  mul_inv_cancel := Rat.mul_inv_cancel
  val := ratVal3
  val_zero := by simp [ratVal3]
  val_ne_zero := fun a ha => ⟨_, by unfold ratVal3; rw [if_neg ha]⟩
  val_mul := fun a b ka kb ha hb => by
    have hane : a ≠ 0 := by intro h0; subst h0; simp [ratVal3] at ha
    have hbne : b ≠ 0 := by intro h0; subst h0; simp [ratVal3] at hb
    have hanum : a.num ≠ 0 := fun h0 => hane (rat_eq_zero_of_num_eq_zero h0)
    have hbnum : b.num ≠ 0 := fun h0 => hbne (rat_eq_zero_of_num_eq_zero h0)
    rw [Rat.mul_def, ratVal3_normalize (a.num * b.num) (a.den * b.den)
      (Nat.mul_ne_zero a.den_nz b.den_nz) (Int.mul_ne_zero hanum hbnum)]
    unfold ratVal3 at ha hb
    rw [if_neg hane] at ha; injection ha with ha'
    rw [if_neg hbne] at hb; injection hb with hb'
    congr 1
    rw [Int.natAbs_mul, natVal3_mul a.num.natAbs b.num.natAbs (Int.natAbs_ne_zero.mpr hanum) (Int.natAbs_ne_zero.mpr hbnum),
        natVal3_mul a.den b.den a.den_nz b.den_nz]
    omega
  val_add_ge := fun a b k ha hb kc hc => by
    by_cases ha0 : a = 0
    · subst ha0; rw [Rat.zero_add] at hc; exact hb kc hc
    · by_cases hb0 : b = 0
      · subst hb0; rw [Rat.add_zero] at hc; exact ha kc hc
      · have hab0 : a + b ≠ 0 := by intro h0; rw [h0] at hc; simp [ratVal3] at hc
        have hnum : a.num * (b.den : Int) + b.num * (a.den : Int) ≠ 0 := by
          intro h0; apply hab0
          rw [Rat.add_def, h0]
          exact rat_eq_zero_of_num_eq_zero (by simp [Rat.normalize])
        have hsum : ratVal3 (a + b) =
            some ((natVal3 (a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs : Int) -
                  (natVal3 (a.den * b.den) : Int)) := by
          rw [Rat.add_def]
          exact ratVal3_normalize _ _ (Nat.mul_ne_zero a.den_nz b.den_nz) hnum
        rw [hc] at hsum; injection hsum with hkc
        have hka : k ≤ (natVal3 a.num.natAbs : Int) - (natVal3 a.den : Int) :=
          ha _ (by unfold ratVal3; rw [if_neg ha0])
        have hkb : k ≤ (natVal3 b.num.natAbs : Int) - (natVal3 b.den : Int) :=
          hb _ (by unfold ratVal3; rw [if_neg hb0])
        have hden : natVal3 (a.den * b.den) = natVal3 a.den + natVal3 b.den :=
          natVal3_mul a.den b.den a.den_nz b.den_nz
        by_cases hneg : k + (natVal3 (a.den * b.den) : Int) ≤ 0
        · omega
        · let m : Nat := (k + (natVal3 (a.den * b.den) : Int)).toNat
          have hm_eq : (m : Int) = k + (natVal3 (a.den * b.den) : Int) := by omega
          have hanum : a.num ≠ 0 := fun h0 => ha0 (rat_eq_zero_of_num_eq_zero h0)
          have hbnum : b.num ≠ 0 := fun h0 => hb0 (rat_eq_zero_of_num_eq_zero h0)
          have hd1 : 3 ^ m ∣ (a.num * (b.den : Int)).natAbs := by
            rw [pow3_dvd_iff_le_natVal3 _ (Int.natAbs_ne_zero.mpr (Int.mul_ne_zero hanum (by exact_mod_cast b.den_nz)))]
            rw [Int.natAbs_mul, Int.natAbs_natCast, natVal3_mul a.num.natAbs b.den (Int.natAbs_ne_zero.mpr hanum) b.den_nz]
            omega
          have hd2 : 3 ^ m ∣ (b.num * (a.den : Int)).natAbs := by
            rw [pow3_dvd_iff_le_natVal3 _ (Int.natAbs_ne_zero.mpr (Int.mul_ne_zero hbnum (by exact_mod_cast a.den_nz)))]
            rw [Int.natAbs_mul, Int.natAbs_natCast, natVal3_mul b.num.natAbs a.den (Int.natAbs_ne_zero.mpr hbnum) a.den_nz]
            omega
          have hd_sum : 3 ^ m ∣ (a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs := by
            have hd1' : ((3 ^ m : Nat) : Int) ∣ a.num * (b.den : Int) := Int.ofNat_dvd_left.mpr hd1
            have hd2' : ((3 ^ m : Nat) : Int) ∣ b.num * (a.den : Int) := Int.ofNat_dvd_left.mpr hd2
            exact Int.ofNat_dvd_left.mp (Int.dvd_add hd1' hd2')
          have hle := (pow3_dvd_iff_le_natVal3 _ (Int.natAbs_ne_zero.mpr hnum) m).mp hd_sum
          omega
  val_neg := fun a => by
    unfold ratVal3
    by_cases ha : a = 0
    · subst ha; simp
    · have hna : -a ≠ 0 := fun h0 => ha (by have := congrArg (- ·) h0; simpa using this)
      rw [if_neg hna, if_neg ha]
      simp [Rat.neg_num, Rat.neg_den, Int.natAbs_neg]
  pi := 3
  val_pi := by
    have h1 : natVal3 1 = 0 := natVal3_of_not_dvd (by decide)
    have h3 : natVal3 3 = 1 := by rw [natVal3_of_dvd (by decide) (by decide)]; exact congrArg (1 + ·) h1
    unfold ratVal3
    rw [if_neg (by decide : (3 : Rat) ≠ 0)]
    change some ((natVal3 3 : Int) - (natVal3 1 : Int)) = some 1
    rw [h3, h1]; rfl
  val_two := by
    have h1 : natVal3 1 = 0 := natVal3_of_not_dvd (by decide)
    have h2 : natVal3 2 = 0 := natVal3_of_not_dvd (by decide)
    unfold ratVal3
    have h11 : ((1 : Rat) + 1) = 2 := by rw [← Rat.intCast_one, ← Rat.intCast_add]; rfl
    rw [h11, if_neg (by decide : (2 : Rat) ≠ 0)]
    change some ((natVal3 2 : Int) - (natVal3 1 : Int)) = some 0
    rw [h2, h1]; rfl

private lemma part6 : ∀ n : Nat, 1 ≤ n → ∃ (F : DVField) (C : I2nStarCurve F), C.n = n := by
  intro n hn
  have h1 : natVal3 1 = 0 := natVal3_of_not_dvd (by decide)
  have hv1 : ratVal3 1 = some 0 := by
    unfold ratVal3
    rw [if_neg (by decide : (1 : Rat) ≠ 0)]
    change some ((natVal3 1 : Int) - (natVal3 1 : Int)) = some 0
    rw [h1]; rfl
  have hvm1 : ratVal3 (-1) = some 0 := by
    unfold ratVal3
    rw [if_neg (by decide : (-1 : Rat) ≠ 0)]
    change some ((natVal3 1 : Int) - (natVal3 1 : Int)) = some 0
    rw [h1]; rfl
  have hv0 : ratVal3 0 = none := by simp [ratVal3]
  refine ⟨ratDVField,
    { n := n
      n_pos := hn
      alpha := (1 : Rat)
      beta := (-1 : Rat)
      gamma := (0 : Rat)
      r1 := (0 : Rat)
      r2 := (1 : Rat)
      val_alpha := hv1
      beta_int := fun m hm => by
        change ratVal3 (-1) = some m at hm
        rw [hvm1] at hm; injection hm with heq; omega
      gamma_int := fun m hm => by
        change ratVal3 0 = some m at hm
        rw [hv0] at hm; cases hm
      r1_int := fun m hm => by
        change ratVal3 0 = some m at hm
        rw [hv0] at hm; cases hm
      r2_int := fun m hm => by
        change ratVal3 1 = some m at hm
        rw [hv1] at hm; injection hm with heq; omega
      r1_ne_r2 := by
        change ratVal3 ((0 : Rat) + -(1 : Rat)) = some 0
        rw [Rat.zero_add]; exact hvm1
      quad_sum := fun m hm => by
        change ratVal3 ((-1 : Rat) + (1 : Rat) * ((0 : Rat) + (1 : Rat))) = some m at hm
        rw [Rat.zero_add, Rat.one_mul, Rat.neg_add_cancel, hv0] at hm; cases hm
      quad_prod := fun m hm => by
        change ratVal3 ((0 : Rat) + -(((1 : Rat) * (0 : Rat)) * (1 : Rat))) = some m at hm
        rw [Rat.mul_zero, Rat.zero_mul, Rat.neg_zero, Rat.add_zero, hv0] at hm; cases hm }, rfl⟩

end Part6NonVacuity

theorem OMA.solution : type_of% @OMA.S_mo_281090.main :=
  ⟨fun _ C x y k hon hx => part1 C x y k hon hx,
   fun _ C x y hon hx => part2 C x y hon hx,
   fun _ C x y hon hx => part3 C x y hon hx,
   fun _ C P => part4 C P,
   fun _ C => part5 C,
   part6⟩
