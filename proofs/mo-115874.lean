import OMAStatements.S_mo_115874

namespace OMA.S_mo_115874

/-! ### Part 0: Basic `FieldObj`, `FrobField`, and `FieldAut` Lemmas -/

private lemma mul_one (K : FieldObj) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private lemma inv_mul_cancel (K : FieldObj) (a : K.Carrier) (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private lemma mul_ne_zero (K : FieldObj) {a b : K.Carrier} (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.mul a b ≠ K.zero := by
  intro h
  have h1 : K.mul (K.mul (K.inv a) a) b = K.zero := by
    rw [K.mul_assoc, h, K.mul_zero]
  rw [inv_mul_cancel K a ha, K.one_mul] at h1
  exact hb h1

private lemma inv_ne_zero (K : FieldObj) {a : K.Carrier} (ha : a ≠ K.zero) :
    K.inv a ≠ K.zero := by
  intro h
  have h1 := K.mul_inv_cancel a ha
  rw [h, K.mul_zero] at h1
  exact K.zero_ne_one h1

private lemma inv_one (K : FieldObj) : K.inv K.one = K.one := by
  have h := K.mul_inv_cancel K.one K.zero_ne_one.symm
  rw [K.one_mul] at h
  exact h

private lemma inv_mul (K : FieldObj) {a b : K.Carrier} (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    K.inv (K.mul a b) = K.mul (K.inv a) (K.inv b) := by
  have hab : K.mul a b ≠ K.zero := mul_ne_zero K ha hb
  have h1 : K.mul (K.mul a b) (K.mul (K.inv a) (K.inv b)) = K.one := by
    calc K.mul (K.mul a b) (K.mul (K.inv a) (K.inv b))
        = K.mul (K.mul a (K.inv a)) (K.mul b (K.inv b)) := by
          rw [K.mul_assoc, ← K.mul_assoc b, K.mul_comm b (K.inv a), K.mul_assoc (K.inv a), ← K.mul_assoc]
      _ = K.mul K.one K.one := by rw [K.mul_inv_cancel a ha, K.mul_inv_cancel b hb]
      _ = K.one := K.one_mul K.one
  calc K.inv (K.mul a b)
      = K.mul (K.inv (K.mul a b)) K.one := (mul_one K _).symm
    _ = K.mul (K.inv (K.mul a b)) (K.mul (K.mul a b) (K.mul (K.inv a) (K.inv b))) := by rw [h1]
    _ = K.mul (K.mul (K.inv (K.mul a b)) (K.mul a b)) (K.mul (K.inv a) (K.inv b)) := by rw [← K.mul_assoc]
    _ = K.mul K.one (K.mul (K.inv a) (K.inv b)) := by rw [inv_mul_cancel K _ hab]
    _ = K.mul (K.inv a) (K.inv b) := K.one_mul _

private lemma inv_inv (K : FieldObj) {a : K.Carrier} (ha : a ≠ K.zero) :
    K.inv (K.inv a) = a := by
  have hia := inv_ne_zero K ha
  calc K.inv (K.inv a)
      = K.mul (K.inv (K.inv a)) K.one := (mul_one K _).symm
    _ = K.mul (K.inv (K.inv a)) (K.mul (K.inv a) a) := by rw [inv_mul_cancel K a ha]
    _ = K.mul (K.mul (K.inv (K.inv a)) (K.inv a)) a := by rw [K.mul_assoc]
    _ = K.mul K.one a := by rw [inv_mul_cancel K _ hia]
    _ = a := K.one_mul a

private lemma fpow_one (K : FieldObj) (n : Nat) : fpow K K.one n = K.one := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fpow, ih, K.one_mul]

private lemma fpow_mul (K : FieldObj) (a b : K.Carrier) (n : Nat) :
    fpow K (K.mul a b) n = K.mul (fpow K a n) (fpow K b n) := by
  induction n with
  | zero => simp only [fpow, K.one_mul]
  | succ n ih =>
    simp only [fpow, ih]
    rw [K.mul_assoc, ← K.mul_assoc (fpow K b n), K.mul_comm (fpow K b n) a, K.mul_assoc a, ← K.mul_assoc]

private lemma fpow_ne_zero (K : FieldObj) {a : K.Carrier} (ha : a ≠ K.zero) (n : Nat) :
    fpow K a n ≠ K.zero := by
  induction n with
  | zero => exact K.zero_ne_one.symm
  | succ n ih => exact mul_ne_zero K ih ha

private lemma iterFrob_one (K : FrobField) (i : Nat) : iterFrob K i K.field.one = K.field.one := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [iterFrob, frob, ih, fpow_one]

private lemma iterFrob_mul (K : FrobField) (a b : K.field.Carrier) (i : Nat) :
    iterFrob K i (K.field.mul a b) = K.field.mul (iterFrob K i a) (iterFrob K i b) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [iterFrob, frob, ih, fpow_mul]

private lemma iterFrob_ne_zero (K : FrobField) {a : K.field.Carrier} (ha : a ≠ K.field.zero) (i : Nat) :
    iterFrob K i a ≠ K.field.zero := by
  induction i with
  | zero => exact ha
  | succ i ih => exact fpow_ne_zero K.field ih K.q

private lemma iterFrob_add (K : FrobField) (m n : Nat) (x : K.field.Carrier) :
    iterFrob K (m + n) x = iterFrob K n (iterFrob K m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (frob K) ih

private lemma iterFrob_mul_eq (K : FrobField) {d : Nat} {u : K.field.Carrier}
    (hu : iterFrob K d u = u) (k : Nat) : iterFrob K (d * k) u = u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, iterFrob_add, ih, hu]

private lemma aut_ne_zero (K : FrobField) (σ : FieldAut K) {a : K.field.Carrier} (ha : a ≠ K.field.zero) :
    σ.toFun a ≠ K.field.zero := by
  intro h
  apply ha
  have h1 := congrArg σ.invFun h
  rw [σ.left_inv] at h1
  have h0 : σ.invFun K.field.zero = K.field.zero := by
    have hm := congrArg σ.invFun σ.map_zero
    rw [σ.left_inv] at hm
    exact hm.symm
  exact h1.trans h0

private lemma aut_map_fpow (K : FrobField) (σ : FieldAut K) (a : K.field.Carrier) (n : Nat) :
    σ.toFun (fpow K.field a n) = fpow K.field (σ.toFun a) n := by
  induction n with
  | zero => exact σ.map_one
  | succ n ih => simp only [fpow, σ.map_mul, ih]

private lemma aut_map_iterFrob (K : FrobField) (σ : FieldAut K) (i : Nat) (a : K.field.Carrier) :
    σ.toFun (iterFrob K i a) = iterFrob K i (σ.toFun a) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [iterFrob, frob, aut_map_fpow, ih]

/-! ### Part 1 Proofs -/

private lemma part1a_one (K : FrobField) (f : TwistPoly K) :
    twistPolyEq (conjTwistPoly K K.field.one f) f := by
  intro i
  simp only [conjTwistPoly, iterFrob_one, inv_one, K.field.one_mul, mul_one]

private lemma part1a_mul (K : FrobField) (u v : K.field.Carrier) (f : TwistPoly K)
    (hu : u ≠ K.field.zero) (hv : v ≠ K.field.zero) :
    twistPolyEq (conjTwistPoly K u (conjTwistPoly K v f))
      (conjTwistPoly K (K.field.mul u v) f) := by
  intro i
  simp only [conjTwistPoly]
  rw [iterFrob_mul, inv_mul K.field (iterFrob_ne_zero K hu i) (iterFrob_ne_zero K hv i)]
  rw [K.field.mul_assoc, K.field.mul_assoc, K.field.mul_assoc]
  congr 1; congr 1; congr 1
  exact K.field.mul_comm _ _

private lemma part1b (K : FrobField) (Idx : Type) (d : Nat) (sgn : Idx → K.field.Carrier)
    (φ : DrinfeldFamily K Idx) (u : K.field.Carrier)
    (hsn : IsSignNormalized K d sgn φ) (hu : u ≠ K.field.zero) (hfd : iterFrob K d u = u) :
    PreservesSignNorm K sgn φ u := by
  refine ⟨hu, fun a => ?_⟩
  obtain ⟨k, hk⟩ := hsn.1 a
  simp only [conjTwistPoly, hk, iterFrob_mul_eq K hfd k]
  rw [← hk, hsn.2 a, K.field.mul_comm (sgn a), ← K.field.mul_assoc, K.field.mul_inv_cancel u hu, K.field.one_mul]

private lemma part1c (K : FrobField) (Idx : Type) (φ : DrinfeldFamily K Idx) (u : K.field.Carrier)
    (hc1 : ∃ a, (φ.phi a).coeff 1 ≠ K.field.zero) (haut : IsAutScalar K φ u) :
    frob K u = u := by
  obtain ⟨a, ha⟩ := hc1
  have hu : u ≠ K.field.zero := haut.1
  have hfu : frob K u ≠ K.field.zero := iterFrob_ne_zero K hu 1
  have h1 : (φ.phi a).coeff 1 = K.field.mul u (K.field.mul ((φ.phi a).coeff 1) (K.field.inv (frob K u))) :=
    haut.2 a 1
  have h2 : K.field.mul (K.field.inv ((φ.phi a).coeff 1)) ((φ.phi a).coeff 1) =
      K.field.mul (K.field.inv ((φ.phi a).coeff 1))
        (K.field.mul u (K.field.mul ((φ.phi a).coeff 1) (K.field.inv (frob K u)))) :=
    congrArg (K.field.mul (K.field.inv ((φ.phi a).coeff 1))) h1
  rw [inv_mul_cancel K.field _ ha] at h2
  have h3 : K.field.mul (K.field.inv ((φ.phi a).coeff 1))
      (K.field.mul u (K.field.mul ((φ.phi a).coeff 1) (K.field.inv (frob K u)))) =
      K.field.mul u (K.field.inv (frob K u)) := by
    rw [← K.field.mul_assoc, K.field.mul_comm (K.field.inv _) u, K.field.mul_assoc u,
      ← K.field.mul_assoc (K.field.inv _), inv_mul_cancel K.field _ ha, K.field.one_mul]
  rw [h3] at h2
  have h4 := congrArg (fun x => K.field.mul x (frob K u)) h2
  rw [K.field.one_mul, K.field.mul_assoc, inv_mul_cancel K.field _ hfu, mul_one] at h4
  exact h4

private lemma part1d (q d : Nat) (hq : 2 ≤ q) (hd : 1 ≤ d) :
    (q - 1) * geomSum q d = q ^ d - 1 ∧
    (geomSum q d = 1 ↔ d = 1) ∧
    (2 ≤ d → 1 < geomSum q d) := by
  have hgeom : ∀ n, (q - 1) * geomSum q n = q ^ n - 1 := by
    intro n
    induction n with
    | zero => simp [geomSum]
    | succ n ih =>
      simp only [geomSum, Nat.mul_add, ih]
      have hpow : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
      have hmul : (q - 1) * q ^ n = q ^ (n + 1) - q ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm (q ^ n) q, Nat.sub_mul, Nat.one_mul]
      rw [hmul]
      have hle : q ^ n ≤ q ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ n)
      omega
  refine ⟨hgeom d, ?_, ?_⟩
  · constructor
    · intro h1
      have h2 := hgeom d
      rw [h1, Nat.mul_one] at h2
      by_cases hd1 : d = 1
      · exact hd1
      · have hd2 : 2 ≤ d := by omega
        have hpow : q ^ 2 ≤ q ^ d := Nat.pow_le_pow_right (by omega) hd2
        have hq2 : q * q ≥ 2 * q := Nat.mul_le_mul_right q hq
        rw [Nat.pow_two] at hpow
        omega
    · intro h1; subst h1; simp [geomSum]
  · intro hd2
    cases d with
    | zero => omega
    | succ d' =>
      cases d' with
      | zero => omega
      | succ d'' =>
        simp only [geomSum]
        have h1 : 1 ≤ q ^ 0 := Nat.le_refl 1
        have h2 : 2 ≤ q ^ (d'' + 1) := by
          calc 2 ≤ q := hq
            _ = q ^ 1 := (Nat.pow_one q).symm
            _ ≤ q ^ (d'' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : 1 ≤ geomSum q (d'' + 1) := by
          cases d'' with
          | zero => simp [geomSum]
          | succ m =>
            have : 1 ≤ q ^ (m + 1) := Nat.one_le_pow _ q (by omega)
            simp only [geomSum]; omega
        omega

/-! ### Part 2 Proofs -/

private lemma part2 (K : FrobField) (G : FieldAut K → Prop) (Idx : Type) (d : Nat)
    (sgn : Idx → K.field.Carrier) (φ : DrinfeldFamily K Idx)
    (c : ∀ σ, G σ → K.field.Carrier)
    (_hsn : IsSignNormalized K d sgn φ)
    (hc : ∀ σ (hσ : G σ), IsIsoDrinfeld K φ (actDrinfeld K σ φ) (c σ hσ)) :
    ((∀ u : K.field.Carrier,
        u ≠ K.field.zero →
        (∀ σ (hσ : G σ), K.field.mul (σ.toFun u) (K.field.inv u) = c σ hσ) →
        ∃ ψ : DrinfeldFamily K Idx,
          IsIsoDrinfeld K φ ψ (K.field.inv u) ∧
          IsDefinedOver K (IsFixedField K G) ψ) ∧
     ((∃ σ, G σ ∧ ¬ (∀ a, twistPolyEq (actTwistPoly K σ (φ.phi a)) (φ.phi a))) →
        ¬ IsDefinedOver K (IsFixedField K G) φ ∧
        ((∀ v, iterFrob K d v = v → IsFixedField K G v) →
          ∀ (v : K.field.Carrier) (ψ : DrinfeldFamily K Idx),
            iterFrob K d v = v →
            IsIsoDrinfeld K φ ψ v →
            ¬ IsDefinedOver K (IsFixedField K G) ψ)) ∧
     (∀ (w : K.field.Carrier) (ψ : DrinfeldFamily K Idx) (τ : FieldAut K),
        IsIsoDrinfeld K φ ψ w →
        (∀ a i, τ.toFun ((ψ.phi a).coeff i) = (ψ.phi a).coeff i) →
        ∃ v : K.field.Carrier, IsIsoDrinfeld K φ (actDrinfeld K τ φ) v)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (2a) Descent via Hilbert 90
    intro u hu hcob
    have hiu : K.field.inv u ≠ K.field.zero := inv_ne_zero K.field hu
    let ψ : DrinfeldFamily K Idx :=
      { phi := fun a => conjTwistPoly K (K.field.inv u) (φ.phi a)
        deg := φ.deg
        lead_ne_zero := fun a => by
          dsimp only [conjTwistPoly]
          exact mul_ne_zero K.field hiu
            (mul_ne_zero K.field (φ.lead_ne_zero a) (inv_ne_zero K.field (iterFrob_ne_zero K hiu _)))
        coeff_gt_deg := fun a i hi => by
          dsimp only [conjTwistPoly]
          rw [φ.coeff_gt_deg a i hi, K.field.zero_mul, K.field.mul_zero] }
    refine ⟨ψ, ⟨hiu, fun a i => rfl⟩, fun a i σ hσ => ?_⟩
    have hsu : σ.toFun u ≠ K.field.zero := aut_ne_zero K σ hu
    have hisu : K.field.inv (σ.toFun u) ≠ K.field.zero := inv_ne_zero K.field hsu
    have hc_ne : c σ hσ ≠ K.field.zero := (hc σ hσ).1
    have h1 : σ.toFun ((ψ.phi a).coeff i) =
        (conjTwistPoly K (K.field.inv (σ.toFun u)) (actTwistPoly K σ (φ.phi a))).coeff i := by
      dsimp only [ψ, conjTwistPoly, actTwistPoly]
      rw [σ.map_mul, σ.map_mul, σ.map_inv, σ.map_inv, aut_map_iterFrob, σ.map_inv]
    have h2 : (conjTwistPoly K (K.field.inv (σ.toFun u)) (actTwistPoly K σ (φ.phi a))).coeff i =
        (conjTwistPoly K (K.field.inv (σ.toFun u)) (conjTwistPoly K (c σ hσ) (φ.phi a))).coeff i := by
      dsimp only [conjTwistPoly]
      exact congrArg (fun z => K.field.mul _ (K.field.mul z _)) ((hc σ hσ).2 a i)
    have h3 : (conjTwistPoly K (K.field.inv (σ.toFun u)) (conjTwistPoly K (c σ hσ) (φ.phi a))).coeff i =
        (conjTwistPoly K (K.field.mul (K.field.inv (σ.toFun u)) (c σ hσ)) (φ.phi a)).coeff i :=
      part1a_mul K _ _ (φ.phi a) hisu hc_ne i
    have h4 : K.field.mul (K.field.inv (σ.toFun u)) (c σ hσ) = K.field.inv u := by
      rw [← hcob σ hσ, ← K.field.mul_assoc, inv_mul_cancel K.field _ hsu, K.field.one_mul]
    rw [h1, h2, h3, h4]
  · -- (2b) Obstruction to normalized descent
    rintro ⟨σ, hσ, hnotfix⟩
    refine ⟨?_, ?_⟩
    · intro hdef
      apply hnotfix
      intro a i
      exact hdef a i σ hσ
    · intro hfix v ψ hv hiso hdef
      apply hnotfix
      intro a i
      have hv_ne : v ≠ K.field.zero := hiso.1
      have hiv_ne : K.field.inv v ≠ K.field.zero := inv_ne_zero K.field hv_ne
      have hφ_eq : (φ.phi a).coeff i = (conjTwistPoly K (K.field.inv v) (ψ.phi a)).coeff i := by
        have h1 : (conjTwistPoly K (K.field.inv v) (ψ.phi a)).coeff i =
            (conjTwistPoly K (K.field.inv v) (conjTwistPoly K v (φ.phi a))).coeff i := by
          dsimp only [conjTwistPoly]; rw [hiso.2 a i]; rfl
        have h2 := part1a_mul K (K.field.inv v) v (φ.phi a) hiv_ne hv_ne i
        rw [inv_mul_cancel K.field v hv_ne, part1a_one K (φ.phi a) i] at h2
        exact (h1.trans h2).symm
      dsimp only [actTwistPoly]
      rw [hφ_eq]
      dsimp only [conjTwistPoly]
      rw [σ.map_mul, σ.map_mul, σ.map_inv, σ.map_inv, aut_map_iterFrob, σ.map_inv,
        hfix v hv σ hσ, hdef a i σ hσ]
  · -- (2c) Minimality of the field of moduli
    intro w ψ τ hiso hfix
    have hw : w ≠ K.field.zero := hiso.1
    have htw : τ.toFun w ≠ K.field.zero := aut_ne_zero K τ hw
    have hitw : K.field.inv (τ.toFun w) ≠ K.field.zero := inv_ne_zero K.field htw
    refine ⟨K.field.mul (K.field.inv (τ.toFun w)) w, mul_ne_zero K.field hitw hw, fun a i => ?_⟩
    have h1 : (actDrinfeld K τ φ).phi a = actTwistPoly K τ (φ.phi a) := rfl
    have h2 : (actTwistPoly K τ (φ.phi a)).coeff i =
        (conjTwistPoly K (K.field.inv (τ.toFun w)) (actTwistPoly K τ (ψ.phi a))).coeff i := by
      have hφ : (φ.phi a).coeff i = (conjTwistPoly K (K.field.inv w) (ψ.phi a)).coeff i := by
        have ha : (conjTwistPoly K (K.field.inv w) (ψ.phi a)).coeff i =
            (conjTwistPoly K (K.field.inv w) (conjTwistPoly K w (φ.phi a))).coeff i := by
          dsimp only [conjTwistPoly]; rw [hiso.2 a i]; rfl
        have hb := part1a_mul K (K.field.inv w) w (φ.phi a) (inv_ne_zero K.field hw) hw i
        rw [inv_mul_cancel K.field w hw, part1a_one K (φ.phi a) i] at hb
        exact (ha.trans hb).symm
      dsimp only [actTwistPoly, conjTwistPoly]
      rw [hφ]
      dsimp only [conjTwistPoly]
      rw [τ.map_mul, τ.map_mul, τ.map_inv, τ.map_inv, aut_map_iterFrob, τ.map_inv]
    have h3 : (conjTwistPoly K (K.field.inv (τ.toFun w)) (actTwistPoly K τ (ψ.phi a))).coeff i =
        (conjTwistPoly K (K.field.inv (τ.toFun w)) (conjTwistPoly K w (φ.phi a))).coeff i := by
      dsimp only [conjTwistPoly, actTwistPoly]
      rw [hfix a i, hiso.2 a i]; rfl
    exact h2.trans (h3.trans (part1a_mul K (K.field.inv (τ.toFun w)) w (φ.phi a) hitw hw i))

/-! ### Part 3: Concrete Finite Field `F_64 = F_4[x]/(x^3 - ω)` -/

private abbrev F4 := Fin 4

private def f4Add (a b : F4) : F4 :=
  match a.val, b.val with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 | 2, 2 | 3, 3 => ⟨0, by omega⟩
  | 1, 2 | 2, 1 => ⟨3, by omega⟩
  | 1, 3 | 3, 1 => ⟨2, by omega⟩
  | 2, 3 | 3, 2 => ⟨1, by omega⟩
  | _, _ => ⟨0, by omega⟩

private def f4Mul (a b : F4) : F4 :=
  match a.val, b.val with
  | 0, _ | _, 0 => ⟨0, by omega⟩
  | 1, _ => b
  | _, 1 => a
  | 2, 2 => ⟨3, by omega⟩
  | 2, 3 | 3, 2 => ⟨1, by omega⟩
  | 3, 3 => ⟨2, by omega⟩
  | _, _ => ⟨0, by omega⟩

private lemma f4Add_assoc : ∀ a b c : F4, f4Add (f4Add a b) c = f4Add a (f4Add b c) := by decide
private lemma f4Add_comm : ∀ a b : F4, f4Add a b = f4Add b a := by decide
private lemma f4Zero_add : ∀ a : F4, f4Add ⟨0, by omega⟩ a = a := by decide
private lemma f4Add_self : ∀ a : F4, f4Add a a = ⟨0, by omega⟩ := by decide
private lemma f4Mul_assoc : ∀ a b c : F4, f4Mul (f4Mul a b) c = f4Mul a (f4Mul b c) := by decide
private lemma f4Mul_comm : ∀ a b : F4, f4Mul a b = f4Mul b a := by decide
private lemma f4One_mul : ∀ a : F4, f4Mul ⟨1, by omega⟩ a = a := by decide
private lemma f4Zero_mul : ∀ a : F4, f4Mul ⟨0, by omega⟩ a = ⟨0, by omega⟩ := by decide
private lemma f4Mul_zero : ∀ a : F4, f4Mul a ⟨0, by omega⟩ = ⟨0, by omega⟩ := by decide
private lemma f4Left_distrib : ∀ a b c : F4, f4Mul a (f4Add b c) = f4Add (f4Mul a b) (f4Mul a c) := by decide
private lemma f4Right_distrib : ∀ a b c : F4, f4Mul (f4Add a b) c = f4Add (f4Mul a c) (f4Mul b c) := by decide

private abbrev F64 := F4 × F4 × F4

private def f64Zero : F64 := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
private def f64One : F64 := (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
private def f64Omega : F4 := ⟨2, by omega⟩
private def f64Omega2 : F4 := ⟨3, by omega⟩

private def f64Add (x y : F64) : F64 :=
  (f4Add x.1 y.1, f4Add x.2.1 y.2.1, f4Add x.2.2 y.2.2)

private def f64Mul (x y : F64) : F64 :=
  (f4Add (f4Mul x.1 y.1) (f4Mul f64Omega (f4Add (f4Mul x.2.1 y.2.2) (f4Mul x.2.2 y.2.1))),
   f4Add (f4Add (f4Mul x.1 y.2.1) (f4Mul x.2.1 y.1)) (f4Mul f64Omega (f4Mul x.2.2 y.2.2)),
   f4Add (f4Add (f4Mul x.1 y.2.2) (f4Mul x.2.1 y.2.1)) (f4Mul x.2.2 y.1))

private def f64Inv (x : F64) : F64 :=
  let x2 := f64Mul x x
  let x4 := f64Mul x2 x2
  let x8 := f64Mul x4 x4
  let x16 := f64Mul x8 x8
  let x32 := f64Mul x16 x16
  f64Mul x2 (f64Mul x4 (f64Mul x8 (f64Mul x16 x32)))

private lemma f64Add_assoc (a b c : F64) : f64Add (f64Add a b) c = f64Add a (f64Add b c) := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
  simp only [f64Add, f4Add_assoc]

private lemma f64Add_comm (a b : F64) : f64Add a b = f64Add b a := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  simp only [f64Add, f4Add_comm]

private lemma f64Zero_add (a : F64) : f64Add f64Zero a = a := by
  rcases a with ⟨a1, a2, a3⟩
  simp only [f64Add, f64Zero, f4Zero_add]

private lemma f64Add_self (a : F64) : f64Add a a = f64Zero := by
  rcases a with ⟨a1, a2, a3⟩
  simp only [f64Add, f64Zero, f4Add_self]

private lemma f64Mul_comm (a b : F64) : f64Mul a b = f64Mul b a := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  simp only [f64Mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only; rw [f4Mul_comm a1 b1, f4Mul_comm a2 b3, f4Mul_comm a3 b2, f4Add_comm (f4Mul b3 a2)]
  · dsimp only; rw [f4Mul_comm a1 b2, f4Mul_comm a2 b1, f4Add_comm (f4Mul b2 a1), f4Mul_comm a3 b3]
  · dsimp only; rw [f4Mul_comm a1 b3, f4Mul_comm a2 b2, f4Mul_comm a3 b1, f4Add_assoc, f4Add_comm (f4Mul b2 a2),
      ← f4Add_assoc, f4Add_comm (f4Mul b3 a1), f4Add_assoc, f4Add_comm (f4Mul b3 a1) (f4Mul b2 a2), ← f4Add_assoc]

private lemma f64One_mul (a : F64) : f64Mul f64One a = a := by
  rcases a with ⟨a1, a2, a3⟩
  simp only [f64Mul, f64One, f4One_mul, f4Zero_mul, f4Mul_zero, f4Zero_add, f4Add_comm _ (⟨0, _⟩ : F4)]

private lemma f64Zero_mul (a : F64) : f64Mul f64Zero a = f64Zero := by
  rcases a with ⟨a1, a2, a3⟩
  simp only [f64Mul, f64Zero, f4Zero_mul, f4Mul_zero, f4Zero_add]

private lemma f64Mul_zero (a : F64) : f64Mul a f64Zero = f64Zero := by
  rw [f64Mul_comm, f64Zero_mul]

private lemma f64Left_distrib (a b c : F64) :
    f64Mul a (f64Add b c) = f64Add (f64Mul a b) (f64Mul a c) := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
  have h4 : ∀ x1 x2 y1 y2 : F4, f4Add (f4Add x1 y1) (f4Add x2 y2) = f4Add (f4Add x1 x2) (f4Add y1 y2) := by decide
  simp only [f64Mul, f64Add, f4Left_distrib]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only; rw [h4 (f4Mul f64Omega (f4Mul a2 b3)), h4]
  · dsimp only; rw [h4 (f4Mul a1 b2), h4]
  · dsimp only; rw [h4 (f4Mul a1 b3), h4]

private lemma f64Mul_assoc (a b c : F64) : f64Mul (f64Mul a b) c = f64Mul a (f64Mul b c) := by
  -- Use bilinearity + basis {1, x, x^2}
  have hbasis : ∀ (i j k : Fin 3),
      let e : Fin 3 → F64 := fun
        | ⟨0, _⟩ => (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
        | ⟨1, _⟩ => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)
        | ⟨2, _⟩ => (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩)
      f64Mul (f64Mul (e i) (e j)) (e k) = f64Mul (e i) (f64Mul (e j) (e k)) := by decide
  have hsmulL : ∀ (s : F4) (u v : F64),
      let sm : F4 → F64 → F64 := fun r x => (f4Mul r x.1, f4Mul r x.2.1, f4Mul r x.2.2)
      f64Mul (sm s u) v = sm s (f64Mul u v) := by
    intro s ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩
    have hsw : ∀ x : F4, f4Mul f64Omega (f4Mul s x) = f4Mul s (f4Mul f64Omega x) := fun x => by
      rw [← f4Mul_assoc, f4Mul_comm f64Omega s, f4Mul_assoc]
    simp only [f64Mul, f4Left_distrib, f4Mul_assoc]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only; rw [hsw, hsw]
    · dsimp only; rw [hsw]
    · rfl
  have hsmulR : ∀ (s : F4) (u v : F64),
      let sm : F4 → F64 → F64 := fun r x => (f4Mul r x.1, f4Mul r x.2.1, f4Mul r x.2.2)
      f64Mul u (sm s v) = sm s (f64Mul u v) := fun s u v => by
    dsimp only
    rw [f64Mul_comm u, hsmulL s v u, f64Mul_comm v u]
  have hright : ∀ x y z : F64, f64Mul (f64Add x y) z = f64Add (f64Mul x z) (f64Mul y z) := fun x y z => by
    rw [f64Mul_comm, f64Left_distrib, f64Mul_comm z x, f64Mul_comm z y]
  let sm : F4 → F64 → F64 := fun r x => (f4Mul r x.1, f4Mul r x.2.1, f4Mul r x.2.2)
  let e : Fin 3 → F64 := fun
    | ⟨0, _⟩ => (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
    | ⟨1, _⟩ => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)
    | ⟨2, _⟩ => (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩)
  have hdecomp : ∀ x : F64, x = f64Add (sm x.1 (e ⟨0, by omega⟩))
      (f64Add (sm x.2.1 (e ⟨1, by omega⟩)) (sm x.2.2 (e ⟨2, by omega⟩))) := by
    rintro ⟨x1, x2, x3⟩
    simp only [sm, e, f64Add, f4Mul_zero, f4Mul_comm _ (⟨1, _⟩ : F4), f4One_mul, f4Zero_add,
      f4Add_comm _ (⟨0, _⟩ : F4)]
  have hlin : ∀ (s1 s2 s3 : F4) (i j k : Fin 3),
      f64Mul (f64Mul (sm s1 (e i)) (sm s2 (e j))) (sm s3 (e k)) =
      f64Mul (sm s1 (e i)) (f64Mul (sm s2 (e j)) (sm s3 (e k))) := by
    intro s1 s2 s3 i j k
    have hL : f64Mul (f64Mul (sm s1 (e i)) (sm s2 (e j))) (sm s3 (e k)) =
        sm s1 (sm s2 (sm s3 (f64Mul (f64Mul (e i) (e j)) (e k)))) := by
      rw [hsmulL s1, hsmulR s2, hsmulL s1, hsmulL s2, hsmulR s3]
    have hR : f64Mul (sm s1 (e i)) (f64Mul (sm s2 (e j)) (sm s3 (e k))) =
        sm s1 (sm s2 (sm s3 (f64Mul (e i) (f64Mul (e j) (e k))))) := by
      rw [hsmulL s1, hsmulL s2, hsmulR s2, hsmulR s3, hsmulR s3]
    rw [hL, hR, hbasis i j k]
  rw [hdecomp a, hdecomp b, hdecomp c]
  simp only [hright, f64Left_distrib, hlin]

private lemma f64Mul_inv_cancel : ∀ a : F64, a ≠ f64Zero → f64Mul a (f64Inv a) = f64One := by
  rintro ⟨a, b, c⟩; revert a b c; decide

private def f64FieldObj : FieldObj where
  Carrier := F64
  zero := f64Zero
  one := f64One
  add := f64Add
  neg := id
  mul := f64Mul
  inv := f64Inv
  zero_ne_one := by decide
  add_assoc := f64Add_assoc
  add_comm := f64Add_comm
  zero_add := f64Zero_add
  add_neg := f64Add_self
  mul_assoc := f64Mul_assoc
  mul_comm := f64Mul_comm
  one_mul := f64One_mul
  zero_mul := f64Zero_mul
  mul_zero := f64Mul_zero
  left_distrib := f64Left_distrib
  mul_inv_cancel := f64Mul_inv_cancel
  inv_zero := rfl

private lemma f64Frob_add (a b : F64) :
    f64Mul (f64Mul f64One (f64Add a b)) (f64Add a b) =
      f64Add (f64Mul (f64Mul f64One a) a) (f64Mul (f64Mul f64One b) b) := by
  rw [f64One_mul, f64One_mul, f64One_mul, f64Left_distrib]
  have hright : ∀ x y z : F64, f64Mul (f64Add x y) z = f64Add (f64Mul x z) (f64Mul y z) := fun x y z => by
    rw [f64Mul_comm, f64Left_distrib, f64Mul_comm z x, f64Mul_comm z y]
  rw [hright, hright, f64Mul_comm b a]
  rw [f64Add_assoc, ← f64Add_assoc (f64Mul a b), f64Add_self, f64Zero_add]

private def f64FrobField : FrobField where
  field := f64FieldObj
  q := 2
  q_ge_two := Nat.le_refl 2
  frob_add := f64Frob_add

private def f64SigmaFun (x : F64) : F64 :=
  (x.1, f4Mul f64Omega x.2.1, f4Mul f64Omega2 x.2.2)

private def f64SigmaInvFun (x : F64) : F64 :=
  (x.1, f4Mul f64Omega2 x.2.1, f4Mul f64Omega x.2.2)

private def f64Sigma : FieldAut f64FrobField where
  toFun := f64SigmaFun
  invFun := f64SigmaInvFun
  left_inv := fun ⟨a, b, c⟩ => by
    dsimp only [f64SigmaFun, f64SigmaInvFun]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only; revert b; decide
    · dsimp only; revert c; decide
  right_inv := fun ⟨a, b, c⟩ => by
    dsimp only [f64SigmaFun, f64SigmaInvFun]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only; revert b; decide
    · dsimp only; revert c; decide
  map_zero := rfl
  map_one := rfl
  map_add := fun a b => by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    simp only [f64SigmaFun, f64FrobField, f64FieldObj, f64Add, f4Left_distrib]
  map_mul := fun a b => by
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    have hw3 : f4Mul f64Omega f64Omega2 = ⟨1, by omega⟩ := by decide
    have hw2 : f4Mul f64Omega f64Omega = f64Omega2 := by decide
    have hw4 : f4Mul f64Omega2 f64Omega2 = f64Omega := by decide
    dsimp only [f64SigmaFun, f64FrobField, f64FieldObj, f64Mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only
      have h1 : f4Mul (f4Mul f64Omega a2) (f4Mul f64Omega2 b3) = f4Mul a2 b3 := by
        revert a2 b3; decide
      have h2 : f4Mul (f4Mul f64Omega2 a3) (f4Mul f64Omega b2) = f4Mul a3 b2 := by
        revert a3 b2; decide
      rw [h1, h2]
    · dsimp only
      rw [f4Left_distrib, f4Left_distrib]
      congr 1
      · congr 1
        · revert a1 b2; decide
        · revert a2 b1; decide
      · revert a3 b3; decide
    · dsimp only
      rw [f4Left_distrib, f4Left_distrib]
      congr 1
      · congr 1
        · revert a1 b3; decide
        · revert a2 b2; decide
      · revert a3 b1; decide
  map_inv := fun ⟨a, b, c⟩ => by
    dsimp only [f64FrobField, f64FieldObj]
    revert a b c; decide

private lemma f64_iterFrob2_fixed : ∀ v : F64, iterFrob f64FrobField 2 v = v → f64SigmaFun v = v := by
  rintro ⟨a, b, c⟩
  dsimp only [iterFrob, frob, fpow, f64FrobField, f64FieldObj]
  revert a b c; decide

private lemma part3 :
    ∃ (K : FrobField) (G : FieldAut K → Prop) (Idx : Type)
       (sgn : Idx → K.field.Carrier) (φ ψ : DrinfeldFamily K Idx) (u : K.field.Carrier),
      K.q = 2 ∧
      IsSignNormalized K 2 sgn φ ∧
      IsIsoDrinfeld K φ ψ u ∧
      IsDefinedOver K (IsFixedField K G) ψ ∧
      ¬ IsDefinedOver K (IsFixedField K G) φ ∧
      (∀ (v : K.field.Carrier) (ψ' : DrinfeldFamily K Idx),
        iterFrob K 2 v = v →
        IsIsoDrinfeld K φ ψ' v →
        ¬ IsDefinedOver K (IsFixedField K G) ψ') := by
  let x : f64FrobField.field.Carrier := (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩)
  have hx_ne : x ≠ f64FrobField.field.zero := by dsimp only [x, f64FrobField, f64FieldObj]; decide
  let φPoly : TwistPoly f64FrobField :=
    { coeff := fun
        | 1 => x
        | 2 => f64One
        | _ => f64Zero
      bound := 3
      coeff_ge := fun i hi => by
        match i with
        | 0 | 1 | 2 => omega
        | _ + 3 => rfl }
  let φ : DrinfeldFamily f64FrobField Unit :=
    { phi := fun _ => φPoly
      deg := fun _ => 2
      lead_ne_zero := fun _ => by dsimp only [φPoly, f64FrobField, f64FieldObj]; decide
      coeff_gt_deg := fun _ i hi => by
        match i with
        | 0 | 1 | 2 => omega
        | _ + 3 => rfl }
  let ψ : DrinfeldFamily f64FrobField Unit :=
    { phi := fun _ => conjTwistPoly f64FrobField x φPoly
      deg := fun _ => 2
      lead_ne_zero := fun _ => by
        dsimp only [conjTwistPoly]
        exact mul_ne_zero f64FrobField.field hx_ne
          (mul_ne_zero f64FrobField.field (φ.lead_ne_zero ())
            (inv_ne_zero f64FrobField.field (iterFrob_ne_zero f64FrobField hx_ne 2)))
      coeff_gt_deg := fun _ i hi => by
        dsimp only [conjTwistPoly]
        have h0 : φPoly.coeff i = f64FrobField.field.zero := by
          match i with
          | 0 | 1 | 2 => omega
          | _ + 3 => rfl
        rw [h0, f64FrobField.field.zero_mul, f64FrobField.field.mul_zero] }
  let G : FieldAut f64FrobField → Prop := fun τ => τ = f64Sigma
  refine ⟨f64FrobField, G, Unit, fun _ => f64One, φ, ψ, x, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => ⟨1, rfl⟩, fun _ => rfl⟩
  · exact ⟨hx_ne, fun _ _ => rfl⟩
  · intro ⟨⟩ i σ hσ
    subst hσ
    match i with
    | 0 => dsimp only [ψ, conjTwistPoly, φPoly, x, iterFrob, frob, fpow, f64FrobField, f64FieldObj, f64Sigma]; decide
    | 1 => dsimp only [ψ, conjTwistPoly, φPoly, x, iterFrob, frob, fpow, f64FrobField, f64FieldObj, f64Sigma]; decide
    | 2 => dsimp only [ψ, conjTwistPoly, φPoly, x, iterFrob, frob, fpow, f64FrobField, f64FieldObj, f64Sigma]; decide
    | n + 3 =>
      have h0 : (ψ.phi ()).coeff (n + 3) = f64Zero := ψ.coeff_gt_deg () (n + 3) (by dsimp [ψ]; omega)
      rw [h0]; exact f64Sigma.map_zero
  · intro hdef
    have h1 := hdef () 1 f64Sigma rfl
    change f64SigmaFun x = x at h1
    revert h1; decide
  · intro v ψ' hv hiso hdef
    have h1 := hdef () 1 f64Sigma rfl
    have hv_fix : f64Sigma.toFun v = v := f64_iterFrob2_fixed v hv
    have hv_ne : v ≠ f64FrobField.field.zero := hiso.1
    have hiv_ne : f64FrobField.field.inv v ≠ f64FrobField.field.zero := inv_ne_zero f64FrobField.field hv_ne
    have hφ1 : (φ.phi ()).coeff 1 = (conjTwistPoly f64FrobField (f64FrobField.field.inv v) (ψ'.phi ())).coeff 1 := by
      have ha : (conjTwistPoly f64FrobField (f64FrobField.field.inv v) (ψ'.phi ())).coeff 1 =
          (conjTwistPoly f64FrobField (f64FrobField.field.inv v) (conjTwistPoly f64FrobField v (φ.phi ()))).coeff 1 := by
        dsimp only [conjTwistPoly]; rw [hiso.2 () 1]; rfl
      have hb := part1a_mul f64FrobField (f64FrobField.field.inv v) v (φ.phi ()) hiv_ne hv_ne 1
      rw [inv_mul_cancel f64FrobField.field v hv_ne, part1a_one f64FrobField (φ.phi ()) 1] at hb
      exact (ha.trans hb).symm
    have hx_fix : f64Sigma.toFun x = x := by
      change f64Sigma.toFun ((φ.phi ()).coeff 1) = (φ.phi ()).coeff 1
      rw [hφ1]
      dsimp only [conjTwistPoly]
      rw [f64Sigma.map_mul, f64Sigma.map_mul, f64Sigma.map_inv, f64Sigma.map_inv,
        aut_map_iterFrob, f64Sigma.map_inv, hv_fix, h1]
    change f64SigmaFun x = x at hx_fix
    revert hx_fix; decide

end OMA.S_mo_115874

theorem OMA.solution : type_of% @OMA.S_mo_115874.main :=
  ⟨⟨OMA.S_mo_115874.part1a_one, OMA.S_mo_115874.part1a_mul, OMA.S_mo_115874.part1b,
    OMA.S_mo_115874.part1c, OMA.S_mo_115874.part1d⟩,
   OMA.S_mo_115874.part2,
   OMA.S_mo_115874.part3⟩
