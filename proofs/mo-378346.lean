import OMAStatements.S_mo_378346
import Mathlib

-- Credit: @pankajarm

open TensorProduct

namespace OMA.X255W3B

open OMA.S_mo_378346

section inst

variable (R : CRing)

instance cZero : Zero R.Carrier := ⟨R.zero⟩
instance cOne : One R.Carrier := ⟨R.one⟩
instance cAdd : Add R.Carrier := ⟨R.add⟩
instance cNeg : Neg R.Carrier := ⟨R.neg⟩
instance cMul : Mul R.Carrier := ⟨R.mul⟩

instance cRing : CommRing R.Carrier where
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := fun a => by
    show R.add a R.zero = a
    rw [R.add_comm, R.zero_add]
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := fun a => by
    show R.mul a R.one = a
    rw [R.mul_comm, R.one_mul]
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib := fun a b c => by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  zero_mul := fun a => by
    show R.mul R.zero a = R.zero
    have h1 : R.add (R.mul R.zero a) (R.mul R.zero a) = R.mul R.zero a := by
      rw [R.mul_comm, ← R.left_distrib, R.zero_add, R.mul_comm]
    have h2 := congrArg (R.add (R.neg (R.mul R.zero a))) h1
    rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
    exact h2
  mul_zero := fun a => by
    show R.mul a R.zero = R.zero
    have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
      rw [← R.left_distrib, R.zero_add]
    have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
    rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
    exact h2
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma c_add (a b : R.Carrier) : R.add a b = a + b := rfl
@[simp] lemma c_mul (a b : R.Carrier) : R.mul a b = a * b := rfl
@[simp] lemma c_neg (a : R.Carrier) : R.neg a = -a := rfl
@[simp] lemma c_zero : R.zero = 0 := rfl
@[simp] lemma c_one : R.one = 1 := rfl

end inst

section modinst

variable {R : CRing} (M : RMod R)

instance mZero : Zero M.Carrier := ⟨M.zero⟩
instance mAdd : Add M.Carrier := ⟨M.add⟩
instance mNeg : Neg M.Carrier := ⟨M.neg⟩
instance mSMul : SMul R.Carrier M.Carrier := ⟨M.smul⟩

instance mACG : AddCommGroup M.Carrier where
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := fun a => by
    show M.add a M.zero = a
    rw [M.add_comm, M.zero_add]
  add_comm := M.add_comm
  neg_add_cancel := M.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma m_add (a b : M.Carrier) : M.add a b = a + b := rfl
@[simp] lemma m_neg (a : M.Carrier) : M.neg a = -a := rfl
@[simp] lemma m_zero : M.zero = 0 := rfl
@[simp] lemma m_smul (r : R.Carrier) (a : M.Carrier) : M.smul r a = r • a := rfl

instance mMod : Module R.Carrier M.Carrier where
  one_smul := M.one_smul
  mul_smul := M.mul_smul
  smul_add := M.smul_add
  add_smul := M.add_smul
  smul_zero := fun r => by
    show M.smul r M.zero = M.zero
    have h1 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero := by
      rw [← M.smul_add, M.zero_add]
    have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
    rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
    exact h2
  zero_smul := fun m => by
    show M.smul R.zero m = M.zero
    have h1 : M.add (M.smul R.zero m) (M.smul R.zero m) = M.smul R.zero m := by
      rw [← M.add_smul, R.zero_add]
    have h2 := congrArg (M.add (M.neg (M.smul R.zero m))) h1
    rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
    exact h2

end modinst

/-- Linear map attached to a module hom. -/
def linOf {R : CRing} {M N : RMod R} (f : RModHom M N) : M.Carrier →ₗ[R.Carrier] N.Carrier where
  toFun := f.toFun
  map_add' := f.map_add
  map_smul' := f.map_smul

section bridge

variable {R : CRing} (M N : RMod R)

/-- The bridge map to Mathlib tensor products. -/
def toTP : (tensorMod R M N).Carrier → M.Carrier ⊗[R.Carrier] N.Carrier :=
  Quot.lift (fun l => (l.map (fun p => p.1 ⊗ₜ[R.Carrier] p.2)).sum) (by
    intro a b h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | app _ _ ih1 ih2 => simp only [List.map_append, List.sum_append, ih1, ih2]
    | swap a b => simp [add_comm]
    | add_left m1 m2 n => simp [add_tmul]
    | add_right m n1 n2 => simp [tmul_add]
    | smul_mid r m n => simp [smul_tmul]
    | zero_left n => simp
    | zero_right m => simp)

lemma toTP_mk (l : List (M.Carrier × N.Carrier)) :
    toTP M N (Quot.mk _ l) = (l.map (fun p => p.1 ⊗ₜ[R.Carrier] p.2)).sum := rfl

lemma toTP_add (x y : (tensorMod R M N).Carrier) : toTP M N (x + y) = toTP M N x + toTP M N y := by
  induction x using Quot.ind with | _ l1 =>
  induction y using Quot.ind with | _ l2 =>
  show toTP M N (Quot.mk _ (l1 ++ l2)) = _
  simp only [toTP_mk, List.map_append, List.sum_append]

lemma toTP_smul (r : R.Carrier) (x : (tensorMod R M N).Carrier) :
    toTP M N (r • x) = r • toTP M N x := by
  induction x using Quot.ind with | _ l =>
  show toTP M N (Quot.mk _ (l.map (fun p => (M.smul r p.1, p.2)))) = _
  simp only [toTP_mk, List.map_map]
  induction l with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.sum_cons, smul_add, ← ih]
    simp [smul_tmul']

/-- toTP as a linear map. -/
def toTPl : (tensorMod R M N).Carrier →ₗ[R.Carrier] M.Carrier ⊗[R.Carrier] N.Carrier where
  toFun := toTP M N
  map_add' := toTP_add M N
  map_smul' := toTP_smul M N

/-- Bilinear map into the custom tensor product. -/
def bil : M.Carrier →ₗ[R.Carrier] N.Carrier →ₗ[R.Carrier] (tensorMod R M N).Carrier :=
  LinearMap.mk₂ R.Carrier (fun m n => (tmk m n : (tensorMod R M N).Carrier))
    (fun m1 m2 n => Quot.sound (TensorRel.add_left m1 m2 n))
    (fun c m n => rfl)
    (fun m n1 n2 => Quot.sound (TensorRel.add_right m n1 n2))
    (fun c m n => Quot.sound (TensorRel.symm (TensorRel.smul_mid c m n)))

/-- Inverse bridge. -/
noncomputable def fromTP : M.Carrier ⊗[R.Carrier] N.Carrier →ₗ[R.Carrier] (tensorMod R M N).Carrier :=
  TensorProduct.lift (bil M N)

lemma fromTP_toTP (x : (tensorMod R M N).Carrier) : fromTP M N (toTP M N x) = x := by
  induction x using Quot.ind with | _ l =>
  rw [toTP_mk]
  induction l with
  | nil => simp; rfl
  | cons p t ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih]
    simp only [fromTP, lift.tmul]
    rfl

lemma toTP_fromTP (y : M.Carrier ⊗[R.Carrier] N.Carrier) : toTP M N (fromTP M N y) = y := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]; rfl
  | tmul m n =>
    simp only [fromTP, lift.tmul]
    show toTP M N (Quot.mk _ [(m, n)]) = _
    simp [toTP_mk]
  | add x y hx hy => rw [map_add, toTP_add, hx, hy]

lemma toTP_injective : Function.Injective (toTP M N) := by
  intro x y h
  rw [← fromTP_toTP M N x, h, fromTP_toTP]

lemma toTP_surjective : Function.Surjective (toTP M N) :=
  fun y => ⟨fromTP M N y, toTP_fromTP M N y⟩

lemma toTP_tmk (m : M.Carrier) (n : N.Carrier) : toTP M N (tmk m n) = m ⊗ₜ n := by
  show toTP M N (Quot.mk _ [(m, n)]) = _
  simp [toTP_mk]

lemma toTP_tensorMap {M1 M2 N1 N2 : RMod R} (f : RModHom M1 M2) (g : RModHom N1 N2)
    (x : (tensorMod R M1 N1).Carrier) :
    toTP M2 N2 ((tensorMap f g).toFun x) = TensorProduct.map (linOf f) (linOf g) (toTP M1 N1 x) := by
  induction x using Quot.ind with | _ l =>
  show toTP M2 N2 (Quot.mk _ (l.map (fun p => (f.toFun p.1, g.toFun p.2)))) = _
  simp only [toTP_mk, List.map_map]
  induction l with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ← ih]
    simp [linOf]

end bridge

lemma linOf_id {R : CRing} (M : RMod R) : linOf (rModHomId M) = LinearMap.id := rfl

theorem flat_of {R : CRing} (B : RMod R) [Module.Flat R.Carrier B.Carrier] : IsFlatOver B := by
  intro M1 M2 f hf u v huv
  apply toTP_injective
  have h1 := congrArg (toTP M2 B) huv
  rw [toTP_tensorMap, toTP_tensorMap, linOf_id] at h1
  exact Module.Flat.rTensor_preserves_injective_linearMap (M := B.Carrier) (linOf f) hf h1


section rings

variable (K : FieldK)

lemma finSum_eq (n : Nat) (g : Nat → K.Carrier) :
    finSum K.add K.zero n g = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum, ih, Finset.sum_range_succ]; rfl

theorem isFieldK : IsField K.Carrier where
  exists_pair_ne := ⟨0, 1, K.zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel := fun {a} ha => ⟨K.inv a, K.mul_inv_cancel a ha⟩

noncomputable instance kField : Field K.Carrier := (isFieldK K).toField

lemma ps_mul_apply (f g : (powerSeriesRing K).Carrier) (n : Nat) :
    (f * g) n = ∑ i ∈ Finset.range (n + 1), f i * g (n - i) := by
  show finSum K.add K.zero (n + 1) (fun i => K.mul (f i) (g (n - i))) = _
  rw [finSum_eq]; rfl

lemma ps_add_apply (f g : (powerSeriesRing K).Carrier) (n : Nat) : (f + g) n = f n + g n := rfl
lemma ps_neg_apply (f : (powerSeriesRing K).Carrier) (n : Nat) : (-f) n = -(f n) := rfl
lemma ps_zero_apply (n : Nat) : (0 : (powerSeriesRing K).Carrier) n = 0 := rfl
lemma ps_one_apply (n : Nat) : (1 : (powerSeriesRing K).Carrier) n = if n = 0 then 1 else 0 := rfl

/-- custom power series to Mathlib power series -/
noncomputable def eP : (powerSeriesRing K).Carrier →+* PowerSeries K.Carrier where
  toFun f := PowerSeries.mk (fun n => f n)
  map_one' := by
    ext n; simp [PowerSeries.coeff_one, ps_one_apply]
  map_mul' f g := by
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, ps_mul_apply,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [PowerSeries.coeff_mk]
  map_zero' := by ext n; simp [ps_zero_apply]
  map_add' f g := by ext n; simp [ps_add_apply]

lemma eP_coeff (f : (powerSeriesRing K).Carrier) (n : Nat) : PowerSeries.coeff n (eP K f) = f n := by
  show PowerSeries.coeff n (PowerSeries.mk (fun n => f n)) = f n
  rw [PowerSeries.coeff_mk]

lemma eP_injective : Function.Injective (eP K) := by
  intro f g h
  funext n
  rw [← eP_coeff K f n, ← eP_coeff K g n, h]

lemma eP_surjective : Function.Surjective (eP K) := by
  intro F
  refine ⟨fun n => PowerSeries.coeff n F, ?_⟩
  ext n
  exact eP_coeff K (fun n => PowerSeries.coeff n F) n

instance psIsDom : IsDomain (powerSeriesRing K).Carrier :=
  (eP_injective K).isDomain (eP K)

/-- Mathlib polynomials to custom polynomials -/
noncomputable def ePolyFun (q : Polynomial K.Carrier) : (polyRing K).Carrier :=
  ⟨fun n => q.coeff n, ⟨q.natDegree + 1, fun n hn => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩⟩

lemma poly_ext (p q : (polyRing K).Carrier) (h : p.1 = q.1) : p = q := Subtype.ext h

lemma poly_mul_val (p q : (polyRing K).Carrier) :
    (p * q).1 = (polyToPowerSeries K).toFun p * (polyToPowerSeries K).toFun q := rfl
lemma poly_add_val (p q : (polyRing K).Carrier) :
    (p + q).1 = (polyToPowerSeries K).toFun p + (polyToPowerSeries K).toFun q := rfl
lemma poly_one_val : (1 : (polyRing K).Carrier).1 = (1 : (powerSeriesRing K).Carrier) := rfl
lemma poly_zero_val : (0 : (polyRing K).Carrier).1 = (0 : (powerSeriesRing K).Carrier) := rfl

noncomputable def ePolyHom : Polynomial K.Carrier →+* (polyRing K).Carrier where
  toFun := ePolyFun K
  map_one' := by
    apply poly_ext; funext n
    simp [ePolyFun, poly_one_val, ps_one_apply, Polynomial.coeff_one]
  map_mul' p q := by
    apply poly_ext; funext n
    rw [poly_mul_val]
    show (p * q).coeff n = ((polyToPowerSeries K).toFun (ePolyFun K p) *
      (polyToPowerSeries K).toFun (ePolyFun K q)) n
    rw [ps_mul_apply, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rfl
  map_zero' := by apply poly_ext; funext n; simp [ePolyFun, poly_zero_val, ps_zero_apply]
  map_add' p q := by
    apply poly_ext; funext n
    rw [poly_add_val]
    show (p + q).coeff n = ((polyToPowerSeries K).toFun (ePolyFun K p) +
      (polyToPowerSeries K).toFun (ePolyFun K q)) n
    rw [ps_add_apply, Polynomial.coeff_add]; rfl

lemma ePolyHom_bij : Function.Bijective (ePolyHom K) := by
  constructor
  · intro p q h
    ext n
    have := congrArg (fun x : (polyRing K).Carrier => x.1 n) h
    exact this
  · rintro ⟨c, N, hc⟩
    refine ⟨∑ i ∈ Finset.range N, Polynomial.monomial i (c i), ?_⟩
    apply poly_ext; funext n
    show (∑ i ∈ Finset.range N, Polynomial.monomial i (c i)).coeff n = c n
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · simp at h; exact (hc n h).symm

noncomputable def ePoly : Polynomial K.Carrier ≃+* (polyRing K).Carrier :=
  RingEquiv.ofBijective (ePolyHom K) (ePolyHom_bij K)

instance polyIsDom : IsDomain (polyRing K).Carrier :=
  (ePoly K).symm.injective.isDomain ((ePoly K).symm : (polyRing K).Carrier →+* Polynomial K.Carrier)

instance polyPID : IsPrincipalIdealRing (polyRing K).Carrier :=
  IsPrincipalIdealRing.of_surjective ((ePoly K) : Polynomial K.Carrier →+* (polyRing K).Carrier)
    (ePoly K).surjective

end rings


section loc

lemma powR_eq (R : CRing) (t : R.Carrier) (n : Nat) : powR R t n = t ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powR, ih, pow_succ, mul_comm]; rfl

/-- typed localization constructor -/
def lmk (R : CRing) (t : R.Carrier) (a : R.Carrier) (m : Nat) : (locRing R t).Carrier := locMk R t a m

lemma loc_exact (R : CRing) [IsDomain R.Carrier] (t : R.Carrier) (ht : t ≠ 0)
    (a b : R.Carrier) (m k : Nat) (h : lmk R t a m = lmk R t b k) :
    t ^ k * a = t ^ m * b := by
  have eqv : Equivalence (LocRel R t) := by
    refine ⟨fun x => rfl, fun h => h.symm, ?_⟩
    intro x y z hxy hyz
    unfold LocRel at *
    simp only [powR_eq, c_mul] at *
    have hy : t ^ y.2 ≠ 0 := pow_ne_zero _ ht
    apply mul_left_cancel₀ hy
    calc t ^ y.2 * (t ^ z.2 * x.1) = t ^ z.2 * (t ^ y.2 * x.1) := by ring
      _ = t ^ z.2 * (t ^ x.2 * y.1) := by rw [hxy]
      _ = t ^ x.2 * (t ^ z.2 * y.1) := by ring
      _ = t ^ x.2 * (t ^ y.2 * z.1) := by rw [hyz]
      _ = t ^ y.2 * (t ^ x.2 * z.1) := by ring
  have := (eqv.eqvGen_iff).1 (Quot.eqvGen_exact h)
  unfold LocRel at this
  simpa only [powR_eq, c_mul] using this

lemma loc_sound (R : CRing) (t : R.Carrier) (a b : R.Carrier) (m k : Nat)
    (h : t ^ k * a = t ^ m * b) : lmk R t a m = lmk R t b k := by
  apply Quot.sound
  show R.mul (powR R t k) a = R.mul (powR R t m) b
  simpa only [powR_eq, c_mul] using h

lemma loc_add (R : CRing) (t : R.Carrier) (a b : R.Carrier) (m k : Nat) :
    lmk R t a m + lmk R t b k =
      lmk R t (t ^ k * a + t ^ m * b) (m + k) := by
  show lmk R t (R.add (R.mul (powR R t k) a) (R.mul (powR R t m) b)) (m + k) = _
  simp only [powR_eq, c_mul, c_add]

lemma loc_mul (R : CRing) (t : R.Carrier) (a b : R.Carrier) (m k : Nat) :
    lmk R t a m * lmk R t b k = lmk R t (a * b) (m + k) := rfl

lemma loc_neg (R : CRing) (t : R.Carrier) (a : R.Carrier) (m : Nat) :
    -lmk R t a m = lmk R t (-a) m := rfl

lemma loc_zero (R : CRing) (t : R.Carrier) : (0 : (locRing R t).Carrier) = lmk R t 0 0 := rfl
lemma loc_one (R : CRing) (t : R.Carrier) : (1 : (locRing R t).Carrier) = lmk R t 1 0 := rfl

lemma loc_ind (R : CRing) (t : R.Carrier) (x : (locRing R t).Carrier) :
    ∃ a m, x = lmk R t a m := by
  induction x using Quot.ind with | _ p => exact ⟨p.1, p.2, rfl⟩

variable (K : FieldK)

lemma eP_psT : eP K (psT K) = PowerSeries.X := by
  ext n
  rw [eP_coeff, PowerSeries.coeff_X]
  rfl

lemma psT_ne : (psT K : (powerSeriesRing K).Carrier) ≠ 0 := by
  intro h
  have := congrArg (eP K) h
  rw [eP_psT, map_zero] at this
  exact PowerSeries.X_ne_zero this

lemma powR_val (n : Nat) : (polyToPowerSeries K).toFun (powR (polyRing K) (polyT K) n) =
    powR (powerSeriesRing K) (psT K) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show psT K * (polyToPowerSeries K).toFun (powR (polyRing K) (polyT K) n) = psT K * _
    rw [ih]

lemma polyT_val : (polyToPowerSeries K).toFun (polyT K) = psT K := rfl

lemma polyT_ne : (polyT K : (polyRing K).Carrier) ≠ 0 := by
  intro h
  apply psT_ne K
  rw [← polyT_val, h]; rfl

lemma pts_inj (p q : (polyRing K).Carrier)
    (h : (polyToPowerSeries K).toFun p = (polyToPowerSeries K).toFun q) : p = q := Subtype.ext h

lemma pts_pow (n : Nat) : (polyToPowerSeries K).toFun ((polyT K) ^ n) = (psT K) ^ n := by
  rw [← powR_eq, ← powR_eq, powR_val]

end loc


section exc

variable (K : FieldK)

lemma eP_powR (n : Nat) : eP K (psT K ^ n) = PowerSeries.X ^ n := by
  rw [map_pow, eP_psT]

theorem exc2 (f : (powerSeriesRing K).Carrier) (g : (laurentPolyRing K).Carrier) :
    (powerSeriesToLaurentSeries K).toFun f = (laurentPolyToLaurentSeries K).toFun g ↔
    ∃ p : (polyRing K).Carrier,
      (polyToPowerSeries K).toFun p = f ∧ (polyToLaurentPoly K).toFun p = g := by
  obtain ⟨q, n, rfl⟩ := loc_ind (polyRing K) (polyT K) g
  constructor
  · intro h
    have h' : lmk (powerSeriesRing K) (psT K) f 0 =
        lmk (powerSeriesRing K) (psT K) ((polyToPowerSeries K).toFun q) n := h
    have he := loc_exact _ _ (psT_ne K) _ _ _ _ h'
    rw [pow_zero, one_mul] at he
    obtain ⟨N, hN⟩ := q.2
    have hf : ∀ j, N ≤ j → f j = K.zero := by
      intro j hj
      have h1 := congrArg (fun x => PowerSeries.coeff (j + n) (eP K x)) he
      simp only [map_mul, eP_powR, PowerSeries.coeff_X_pow_mul, eP_coeff] at h1
      rw [h1]
      exact hN _ (by omega)
    refine ⟨⟨f, N, hf⟩, rfl, ?_⟩
    show lmk (polyRing K) (polyT K) ⟨f, N, hf⟩ 0 = lmk (polyRing K) (polyT K) q n
    apply loc_sound
    apply pts_inj
    rw [pow_zero, one_mul]
    rw [show (polyToPowerSeries K).toFun (polyT K ^ n * ⟨f, N, hf⟩) =
      (polyToPowerSeries K).toFun (polyT K ^ n) * f from rfl, pts_pow]
    exact he
  · rintro ⟨p, rfl, hg⟩
    rw [← hg]
    rfl

theorem exc3 (h : (laurentSeriesRing K).Carrier) :
    ∃ (f : (powerSeriesRing K).Carrier) (g : (laurentPolyRing K).Carrier),
      (laurentSeriesRing K).add ((powerSeriesToLaurentSeries K).toFun f)
        ((laurentSeriesRing K).neg ((laurentPolyToLaurentSeries K).toFun g)) = h := by
  obtain ⟨a, n, rfl⟩ := loc_ind (powerSeriesRing K) (psT K) h
  let f : (powerSeriesRing K).Carrier := fun j => a (j + n)
  let P : (polyRing K).Carrier := ⟨fun j => if j < n then a j else K.zero, n, fun j hj => by
    simp only [ite_eq_right_iff]; intro h; omega⟩
  refine ⟨f, lmk (polyRing K) (polyT K) (-P) n, ?_⟩
  show lmk (powerSeriesRing K) (psT K) f 0 + -(lmk (powerSeriesRing K) (psT K)
    (-(polyToPowerSeries K).toFun P) n) = lmk (powerSeriesRing K) (psT K) a n
  rw [loc_neg, loc_add, neg_neg, pow_zero, one_mul, Nat.zero_add]
  congr 1
  apply eP_injective
  ext j
  rw [map_add, map_mul, eP_powR, map_add, PowerSeries.coeff_X_pow_mul', eP_coeff, eP_coeff, eP_coeff]
  show (if n ≤ j then a (j - n + n) else 0) + (if j < n then a j else K.zero) = a j
  by_cases hj : n ≤ j
  · rw [if_pos hj, if_neg (by omega), Nat.sub_add_cancel hj]; exact add_zero _
  · rw [if_neg hj, if_pos (by omega)]; exact zero_add _

end exc


section flat

variable (K : FieldK)

instance modB : Module (polyRing K).Carrier (powerSeriesRing K).Carrier :=
  mMod (ringAsMod (polyToPowerSeries K))
instance modC : Module (polyRing K).Carrier (laurentPolyRing K).Carrier :=
  mMod (ringAsMod (polyToLaurentPoly K))
instance modD : Module (polyRing K).Carrier (laurentSeriesRing K).Carrier :=
  mMod (ringAsMod (polyToLaurentSeries K))

lemma torsB : Submodule.torsion (polyRing K).Carrier (ringAsMod (polyToPowerSeries K)).Carrier = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_torsion_iff] at hx
  obtain ⟨⟨r, hr⟩, h⟩ := hx
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  have h' : (polyToPowerSeries K).toFun r * (x : (powerSeriesRing K).Carrier) = 0 := h
  have hne : (polyToPowerSeries K).toFun r ≠ 0 := fun h0 => hr0 (pts_inj K _ _ h0)
  rw [Submodule.mem_bot]
  exact (mul_eq_zero.1 h').resolve_left hne

lemma torsD : Submodule.torsion (polyRing K).Carrier (ringAsMod (polyToLaurentSeries K)).Carrier = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_torsion_iff] at hx
  obtain ⟨⟨r, hr⟩, h⟩ := hx
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  have hne : (polyToPowerSeries K).toFun r ≠ 0 := fun h0 => hr0 (pts_inj K _ _ h0)
  obtain ⟨a, n, rfl⟩ := loc_ind (powerSeriesRing K) (psT K) x
  have h' : lmk (powerSeriesRing K) (psT K) ((polyToPowerSeries K).toFun r * a) (0 + n) =
      lmk (powerSeriesRing K) (psT K) 0 0 := h
  have he := loc_exact _ _ (psT_ne K) _ _ _ _ h'
  rw [pow_zero, one_mul, mul_zero] at he
  have ha : a = 0 := (mul_eq_zero.1 he).resolve_left hne
  subst ha
  exact (Submodule.mem_bot _).2 (loc_sound _ _ _ _ _ _ (by simp))

instance flatB : Module.Flat (polyRing K).Carrier (ringAsMod (polyToPowerSeries K)).Carrier :=
  (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2 (torsB K)

instance flatD : Module.Flat (polyRing K).Carrier (ringAsMod (polyToLaurentSeries K)).Carrier :=
  (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2 (torsD K)

/-- k[[t]] to k((t)) linear. -/
def jB : (ringAsMod (polyToPowerSeries K)).Carrier →ₗ[(polyRing K).Carrier]
    (ringAsMod (polyToLaurentSeries K)).Carrier where
  toFun := (powerSeriesToLaurentSeries K).toFun
  map_add' := (powerSeriesToLaurentSeries K).map_add
  map_smul' r b := (powerSeriesToLaurentSeries K).map_mul _ _

/-- k[t,1/t] to k((t)) linear. -/
def jC : (ringAsMod (polyToLaurentPoly K)).Carrier →ₗ[(polyRing K).Carrier]
    (ringAsMod (polyToLaurentSeries K)).Carrier where
  toFun := (laurentPolyToLaurentSeries K).toFun
  map_add' := (laurentPolyToLaurentSeries K).map_add
  map_smul' r b := by
    have := (laurentPolyToLaurentSeries K).map_mul ((polyToLaurentPoly K).toFun r) b
    exact this

lemma jB_apply (b : (powerSeriesRing K).Carrier) : jB K b = (powerSeriesToLaurentSeries K).toFun b := rfl
lemma jC_apply (b : (laurentPolyRing K).Carrier) : jC K b = (laurentPolyToLaurentSeries K).toFun b := rfl

/-- the diagonal map -/
def gMap : (polyRing K).Carrier →ₗ[(polyRing K).Carrier]
    (ringAsMod (polyToPowerSeries K)).Carrier × (ringAsMod (polyToLaurentPoly K)).Carrier :=
  (LinearMap.toSpanSingleton _ _ 1).prod (LinearMap.toSpanSingleton _ _ 1)

/-- the difference map -/
def fMap : (ringAsMod (polyToPowerSeries K)).Carrier × (ringAsMod (polyToLaurentPoly K)).Carrier
    →ₗ[(polyRing K).Carrier] (ringAsMod (polyToLaurentSeries K)).Carrier :=
  (jB K).coprod (-(jC K))

lemma gMap_apply (p : (polyRing K).Carrier) :
    gMap K p = ((polyToPowerSeries K).toFun p, (polyToLaurentPoly K).toFun p) := by
  show (p • (1 : (ringAsMod (polyToPowerSeries K)).Carrier),
    p • (1 : (ringAsMod (polyToLaurentPoly K)).Carrier)) = _
  ext
  · exact mul_one ((polyToPowerSeries K).toFun p : (powerSeriesRing K).Carrier)
  · exact mul_one ((polyToLaurentPoly K).toFun p : (laurentPolyRing K).Carrier)

lemma fMap_apply (b : (ringAsMod (polyToPowerSeries K)).Carrier)
    (c : (ringAsMod (polyToLaurentPoly K)).Carrier) :
    fMap K (b, c) = jB K b - jC K c := by
  simp [fMap, sub_eq_add_neg]

lemma gMap_inj : Function.Injective (gMap K) := by
  intro p q h
  rw [gMap_apply, gMap_apply] at h
  exact pts_inj K _ _ (congrArg Prod.fst h)

lemma fMap_surj : Function.Surjective (fMap K) := by
  intro h
  obtain ⟨f, g, hfg⟩ := exc3 K h
  refine ⟨(f, g), ?_⟩
  rw [fMap_apply, sub_eq_add_neg, jB_apply, jC_apply]
  exact hfg

lemma gf_exact : Function.Exact (gMap K) (fMap K) := by
  rintro ⟨b, c⟩
  rw [fMap_apply, sub_eq_zero, jB_apply, jC_apply, exc2]
  constructor
  · rintro ⟨p, h1, h2⟩
    exact ⟨p, by rw [gMap_apply, h1, h2]⟩
  · rintro ⟨p, hp⟩
    rw [gMap_apply] at hp
    exact ⟨p, congrArg Prod.fst hp, congrArg Prod.snd hp⟩

end flat


section c1c

variable (K : FieldK) (M : RMod (polyRing K))

lemma toTP_iotaFor (m : M.Carrier) :
    toTP M (ringAsMod (polyToPowerSeries K)) (iotaFor K M m) =
      m ⊗ₜ[(polyRing K).Carrier] (1 : (powerSeriesRing K).Carrier) := by
  unfold iotaFor
  rw [toTP_tmk]; rfl

lemma toTP_iotaLoc (m : M.Carrier) :
    toTP M (ringAsMod (polyToLaurentPoly K)) (iotaLoc K M m) =
      m ⊗ₜ[(polyRing K).Carrier] (1 : (laurentPolyRing K).Carrier) := by
  unfold iotaLoc
  rw [toTP_tmk]; rfl

lemma toTP_jFor (u : (baseChange (polyToPowerSeries K) M).Carrier) :
    toTP M (ringAsMod (polyToLaurentSeries K)) ((jFor K M).toFun u) =
      LinearMap.lTensor M.Carrier (jB K) (toTP M (ringAsMod (polyToPowerSeries K)) u) := by
  exact toTP_tensorMap _ _ u

lemma toTP_jLoc (u : (baseChange (polyToLaurentPoly K) M).Carrier) :
    toTP M (ringAsMod (polyToLaurentSeries K)) ((jLoc K M).toFun u) =
      LinearMap.lTensor M.Carrier (jC K) (toTP M (ringAsMod (polyToLaurentPoly K)) u) := by
  exact toTP_tensorMap _ _ u

lemma prodRight_lTensor_g (m : M.Carrier) :
    TensorProduct.prodRight (polyRing K).Carrier (polyRing K).Carrier M.Carrier
      (powerSeriesRing K).Carrier (laurentPolyRing K).Carrier
      (LinearMap.lTensor M.Carrier (gMap K) (m ⊗ₜ 1)) =
    (m ⊗ₜ (1 : (powerSeriesRing K).Carrier), m ⊗ₜ (1 : (laurentPolyRing K).Carrier)) := by
  rw [LinearMap.lTensor_tmul, gMap_apply, TensorProduct.prodRight_tmul]
  rfl

theorem c1c_inj (m1 m2 : M.Carrier) (h1 : iotaFor K M m1 = iotaFor K M m2)
    (h2 : iotaLoc K M m1 = iotaLoc K M m2) : m1 = m2 := by
  have e1 := congrArg (toTP M (ringAsMod (polyToPowerSeries K))) h1
  rw [toTP_iotaFor, toTP_iotaFor] at e1
  have e2 := congrArg (toTP M (ringAsMod (polyToLaurentPoly K))) h2
  rw [toTP_iotaLoc, toTP_iotaLoc] at e2
  have inj := LinearMap.lTensor_injective_of_exact_of_flat (fMap K) (fMap_surj K) (gMap K)
    (gMap_inj K) (gf_exact K) M.Carrier
  have h3 : LinearMap.lTensor M.Carrier (gMap K) (m1 ⊗ₜ 1) =
      LinearMap.lTensor M.Carrier (gMap K) (m2 ⊗ₜ 1) := by
    apply (TensorProduct.prodRight (polyRing K).Carrier (polyRing K).Carrier M.Carrier
      (powerSeriesRing K).Carrier (laurentPolyRing K).Carrier).injective
    rw [prodRight_lTensor_g, prodRight_lTensor_g, e1, e2]
  have h4 := congrArg (TensorProduct.rid (polyRing K).Carrier M.Carrier) (inj h3)
  simpa using h4

lemma key_fMap (x : M.Carrier ⊗[(polyRing K).Carrier]
      ((ringAsMod (polyToPowerSeries K)).Carrier × (ringAsMod (polyToLaurentPoly K)).Carrier)) :
    LinearMap.lTensor M.Carrier (fMap K) x =
      LinearMap.lTensor M.Carrier (jB K) (TensorProduct.prodRight (polyRing K).Carrier
        (polyRing K).Carrier M.Carrier (powerSeriesRing K).Carrier (laurentPolyRing K).Carrier x).1 -
      LinearMap.lTensor M.Carrier (jC K) (TensorProduct.prodRight (polyRing K).Carrier
        (polyRing K).Carrier M.Carrier (powerSeriesRing K).Carrier (laurentPolyRing K).Carrier x).2 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m bc =>
    obtain ⟨b, c⟩ := bc
    rw [LinearMap.lTensor_tmul, fMap_apply, TensorProduct.prodRight_tmul, TensorProduct.tmul_sub]
    rfl
  | add x y hx hy =>
    rw [map_add, hx, hy, map_add, Prod.fst_add, Prod.snd_add, map_add, map_add]
    abel

theorem c1c_mid (u : (baseChange (polyToPowerSeries K) M).Carrier)
    (v : (baseChange (polyToLaurentPoly K) M).Carrier) :
    (jFor K M).toFun u = (jLoc K M).toFun v ↔
      ∃ m : M.Carrier, iotaFor K M m = u ∧ iotaLoc K M m = v := by
  constructor
  · intro h
    let PR := TensorProduct.prodRight (polyRing K).Carrier (polyRing K).Carrier M.Carrier
      (powerSeriesRing K).Carrier (laurentPolyRing K).Carrier
    let x0 := PR.symm (toTP M (ringAsMod (polyToPowerSeries K)) u,
      toTP M (ringAsMod (polyToLaurentPoly K)) v)
    have hx0 : LinearMap.lTensor M.Carrier (fMap K) x0 = 0 := by
      rw [key_fMap]
      simp only [x0, PR, LinearEquiv.apply_symm_apply]
      rw [← toTP_jFor, ← toTP_jLoc, h, sub_self]
    obtain ⟨y, hy⟩ := (lTensor_exact M.Carrier (gf_exact K) (fMap_surj K) x0).1 hx0
    have hy' : y = (TensorProduct.rid (polyRing K).Carrier M.Carrier y) ⊗ₜ 1 := by
      rw [← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]
    have h5 := congrArg PR hy
    rw [hy', prodRight_lTensor_g] at h5
    simp only [x0, LinearEquiv.apply_symm_apply] at h5
    refine ⟨TensorProduct.rid (polyRing K).Carrier M.Carrier y, ?_, ?_⟩
    · apply toTP_injective
      rw [toTP_iotaFor]
      exact congrArg Prod.fst h5
    · apply toTP_injective
      rw [toTP_iotaLoc]
      exact congrArg Prod.snd h5
  · rintro ⟨m, rfl, rfl⟩
    rfl

lemma toTP_neg {R : CRing} (M N : RMod R) (x : (tensorMod R M N).Carrier) :
    toTP M N (-x) = -(toTP M N x) := (toTPl M N).map_neg x

theorem c1c_surj (w : (baseChange (polyToLaurentSeries K) M).Carrier) :
    ∃ (u : (baseChange (polyToPowerSeries K) M).Carrier)
      (v : (baseChange (polyToLaurentPoly K) M).Carrier),
      (baseChange (polyToLaurentSeries K) M).add ((jFor K M).toFun u)
        ((baseChange (polyToLaurentSeries K) M).neg ((jLoc K M).toFun v)) = w := by
  let PR := TensorProduct.prodRight (polyRing K).Carrier (polyRing K).Carrier M.Carrier
      (powerSeriesRing K).Carrier (laurentPolyRing K).Carrier
  obtain ⟨y, hy⟩ := LinearMap.lTensor_surjective M.Carrier (fMap_surj K)
    (toTP M (ringAsMod (polyToLaurentSeries K)) w)
  refine ⟨fromTP M (ringAsMod (polyToPowerSeries K)) (PR y).1,
    fromTP M (ringAsMod (polyToLaurentPoly K)) (PR y).2, ?_⟩
  apply toTP_injective
  have e1 := toTP_add M (ringAsMod (polyToLaurentSeries K))
    ((jFor K M).toFun (fromTP M (ringAsMod (polyToPowerSeries K)) (PR y).1))
    (-((jLoc K M).toFun (fromTP M (ringAsMod (polyToLaurentPoly K)) (PR y).2)))
  refine e1.trans ?_
  erw [toTP_neg, toTP_jFor, toTP_jLoc, toTP_fromTP, toTP_fromTP, ← hy, key_fMap, sub_eq_add_neg]

end c1c


section part2

lemma hom_neg {R : CRing} {M N : RMod R} (f : RModHom M N) (x : M.Carrier) :
    f.toFun (-x) = -(f.toFun x) := (AddMonoidHom.mk' f.toFun f.map_add).map_neg x

lemma hom_add {R : CRing} {M N : RMod R} (f : RModHom M N) (x y : M.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y

variable {K : FieldK} (F : QCohP1 K)

lemma phi_add (x y : F.M_south.Carrier) :
    F.southToOverlap (x + y) = F.southToOverlap x + F.southToOverlap y := F.southToOverlap_add x y

lemma phi_neg (x : F.M_south.Carrier) : F.southToOverlap (-x) = -(F.southToOverlap x) :=
  (AddMonoidHom.mk' F.southToOverlap (phi_add F)).map_neg x

lemma phi_zero : F.southToOverlap 0 = 0 := F.southToOverlap_zero

lemma dZar_eq (x : F.M_south.Carrier × F.M_north.Carrier) :
    dZar F x = F.southToOverlap x.1 + -(iotaLoc K F.M_north x.2) := rfl

lemma dFor_eq (y : F.M_south.Carrier × (baseChange (polyToPowerSeries K) F.M_north).Carrier) :
    dFor F y = (jLoc K F.M_north).toFun (F.southToOverlap y.1) +
      -((jFor K F.M_north).toFun y.2) := rfl

lemma jj (m : F.M_north.Carrier) :
    (jFor K F.M_north).toFun (iotaFor K F.M_north m) = (jLoc K F.M_north).toFun (iotaLoc K F.M_north m) :=
  (c1c_mid K F.M_north _ _).2 ⟨m, rfl, rfl⟩

theorem part2 :
      (∀ x : F.M_south.Carrier × F.M_north.Carrier,
        dFor F (comp0 F x) = comp1 F (dZar F x)) ∧
      ((∀ x1 x2 : F.M_south.Carrier × F.M_north.Carrier,
          dZar F x1 = (baseChange (polyToLaurentPoly K) F.M_north).zero →
          dZar F x2 = (baseChange (polyToLaurentPoly K) F.M_north).zero →
          comp0 F x1 = comp0 F x2 → x1 = x2) ∧
       (∀ y : F.M_south.Carrier × (baseChange (polyToPowerSeries K) F.M_north).Carrier,
          dFor F y = (baseChange (polyToLaurentSeries K) F.M_north).zero →
          ∃ x : F.M_south.Carrier × F.M_north.Carrier,
            dZar F x = (baseChange (polyToLaurentPoly K) F.M_north).zero ∧
            comp0 F x = y)) ∧
      ((∀ v : (baseChange (polyToLaurentPoly K) F.M_north).Carrier,
          (∃ y : F.M_south.Carrier × (baseChange (polyToPowerSeries K) F.M_north).Carrier,
            dFor F y = comp1 F v) →
          ∃ x : F.M_south.Carrier × F.M_north.Carrier, dZar F x = v) ∧
       (∀ w : (baseChange (polyToLaurentSeries K) F.M_north).Carrier,
          ∃ (v : (baseChange (polyToLaurentPoly K) F.M_north).Carrier)
            (y : F.M_south.Carrier × (baseChange (polyToPowerSeries K) F.M_north).Carrier),
            (baseChange (polyToLaurentSeries K) F.M_north).add (comp1 F v) (dFor F y) = w)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x
    rw [dFor_eq, dZar_eq]
    show _ = (jLoc K F.M_north).toFun (_ + _)
    rw [hom_add, hom_neg]
    simp only [comp0]
    rw [jj]
  · intro x1 x2 h1 h2 h3
    rw [dZar_eq] at h1 h2
    have e1 := add_neg_eq_zero.1 h1
    have e2 := add_neg_eq_zero.1 h2
    simp only [comp0, Prod.mk.injEq] at h3
    obtain ⟨h3a, h3b⟩ := h3
    have e3 : iotaLoc K F.M_north x1.2 = iotaLoc K F.M_north x2.2 := by
      rw [← e1, ← e2, h3a]
    exact Prod.ext h3a (c1c_inj K F.M_north _ _ h3b e3)
  · intro y hy
    rw [dFor_eq] at hy
    have e1 := (add_neg_eq_zero.1 hy).symm
    obtain ⟨m, hm1, hm2⟩ := (c1c_mid K F.M_north _ _).1 e1
    refine ⟨(y.1, m), ?_, ?_⟩
    · rw [dZar_eq]
      show F.southToOverlap y.1 + -(iotaLoc K F.M_north m) = 0
      rw [hm2, add_neg_cancel]
    · simp only [comp0, hm1]
  · rintro v ⟨y, hy⟩
    rw [dFor_eq] at hy
    have e1 : (jFor K F.M_north).toFun y.2 =
        (jLoc K F.M_north).toFun (F.southToOverlap y.1 + -v) := by
      rw [hom_add, hom_neg]
      show _ = _ + -(comp1 F v)
      rw [← hy]; abel
    obtain ⟨m, hm1, hm2⟩ := (c1c_mid K F.M_north _ _).1 e1
    refine ⟨(y.1, m), ?_⟩
    rw [dZar_eq]
    show F.southToOverlap y.1 + -(iotaLoc K F.M_north m) = v
    rw [hm2]; abel
  · intro w
    obtain ⟨u, v, huv⟩ := c1c_surj K F.M_north w
    refine ⟨-v, (0, -u), ?_⟩
    show comp1 F (-v) + dFor F (0, -u) = w
    rw [dFor_eq]
    show (jLoc K F.M_north).toFun (-v) + ((jLoc K F.M_north).toFun (F.southToOverlap 0) +
      -((jFor K F.M_north).toFun (-u))) = w
    rw [phi_zero, hom_neg, hom_neg, ← huv]
    have : (jLoc K F.M_north).toFun 0 = 0 :=
      (AddMonoidHom.mk' (jLoc K F.M_north).toFun (jLoc K F.M_north).map_add).map_zero
    rw [this]
    show _ = (jFor K F.M_north).toFun u + -((jLoc K F.M_north).toFun v)
    abel

end part2


section part3

lemma foldl_eq {S : CRing} {α : Type} (g : α → S.Carrier) (l : List α) (init : S.Carrier) :
    l.foldl (fun acc p => S.add acc (g p)) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons p t ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, c_add, add_assoc]

variable (K : FieldK)

/-- multiplication pairing for Part 3 -/
noncomputable def mu3 : (ringAsMod (polyToPowerSeries K)).Carrier ⊗[(polyRing K).Carrier]
    (ringAsMod (polyToLaurentPoly K)).Carrier →ₗ[(polyRing K).Carrier]
    (ringAsMod (polyToLaurentSeries K)).Carrier :=
  TensorProduct.lift (LinearMap.mk₂ (polyRing K).Carrier
    (fun (b : (ringAsMod (polyToPowerSeries K)).Carrier) (c : (ringAsMod (polyToLaurentPoly K)).Carrier) =>
      (jB K b * jC K c : (laurentSeriesRing K).Carrier))
    (fun b1 b2 c => by simp only [map_add, add_mul])
    (fun r b c => by
      rw [map_smul]
      show (polyToLaurentSeries K).toFun r * jB K b * jC K c = (polyToLaurentSeries K).toFun r * _
      rw [mul_assoc])
    (fun b c1 c2 => by simp only [map_add, mul_add])
    (fun r b c => by
      rw [map_smul]
      show jB K b * ((polyToLaurentSeries K).toFun r * jC K c) = (polyToLaurentSeries K).toFun r * _
      ring))

lemma mu3_tmul (b : (ringAsMod (polyToPowerSeries K)).Carrier) (c : (ringAsMod (polyToLaurentPoly K)).Carrier) :
    mu3 K (b ⊗ₜ c) = (jB K b * jC K c : (laurentSeriesRing K).Carrier) := by
  simp [mu3]

lemma fiber_eq (x : TensorProd (polyRing K) (ringAsMod (polyToPowerSeries K))
    (ringAsMod (polyToLaurentPoly K))) :
    fiberProdMul K x = mu3 K (toTP (ringAsMod (polyToPowerSeries K)) (ringAsMod (polyToLaurentPoly K)) x) := by
  induction x using Quot.ind with | _ l =>
  show l.foldl _ _ = _
  rw [foldl_eq (S := laurentSeriesRing K), toTP_mk, map_list_sum, List.map_map]
  show 0 + _ = _
  rw [zero_add]
  congr 1

/-- typed Laurent polynomial -/
def lpk (q : (polyRing K).Carrier) (n : Nat) : (ringAsMod (polyToLaurentPoly K)).Carrier :=
  lmk (polyRing K) (polyT K) q n

lemma lp_smul (q : (polyRing K).Carrier) (n : Nat) :
    lpk K q n = q • lpk K 1 n := by
  show _ = lmk (polyRing K) (polyT K) q 0 * lmk (polyRing K) (polyT K) 1 n
  rw [loc_mul]
  apply loc_sound
  ring

lemma tensor_normal (x : (ringAsMod (polyToPowerSeries K)).Carrier ⊗[(polyRing K).Carrier]
    (ringAsMod (polyToLaurentPoly K)).Carrier) :
    ∃ (b : (ringAsMod (polyToPowerSeries K)).Carrier) (n : Nat),
      x = b ⊗ₜ lpk K 1 n := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by rw [TensorProduct.zero_tmul]⟩
  | tmul b c =>
    obtain ⟨q, n, hc⟩ := loc_ind (polyRing K) (polyT K) c
    rw [show c = lpk K q n from hc]
    refine ⟨q • b, n, ?_⟩
    rw [TensorProduct.smul_tmul]
    exact congrArg (b ⊗ₜ ·) (lp_smul K q n)
  | add x y hx hy =>
    obtain ⟨b1, n1, rfl⟩ := hx
    obtain ⟨b2, n2, rfl⟩ := hy
    refine ⟨(polyT K ^ n2) • b1 + (polyT K ^ n1) • b2, n1 + n2, ?_⟩
    rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
    congr 2
    · show _ = lmk (polyRing K) (polyT K) (polyT K ^ n2) 0 * lmk (polyRing K) (polyT K) 1 (n1 + n2)
      rw [loc_mul]; apply loc_sound; ring
    · show _ = lmk (polyRing K) (polyT K) (polyT K ^ n1) 0 * lmk (polyRing K) (polyT K) 1 (n1 + n2)
      rw [loc_mul]; apply loc_sound; ring

lemma mu3_inj : Function.Injective (mu3 K) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨b, n, rfl⟩ := tensor_normal K x
  rw [mu3_tmul] at hx
  have h' : lmk (powerSeriesRing K) (psT K) (b * (polyToPowerSeries K).toFun 1) (0 + n) =
      lmk (powerSeriesRing K) (psT K) 0 0 := hx
  have he := loc_exact _ _ (psT_ne K) _ _ _ _ h'
  have hb : b = 0 := by
    rw [pow_zero, one_mul, mul_zero] at he
    have h1 : (polyToPowerSeries K).toFun 1 = 1 := rfl
    rw [h1, mul_one] at he
    exact he
  rw [hb, TensorProduct.zero_tmul]

lemma mu3_surj : Function.Surjective (mu3 K) := by
  intro h
  obtain ⟨a, n, rfl⟩ := loc_ind (powerSeriesRing K) (psT K) h
  refine ⟨(a : (ringAsMod (polyToPowerSeries K)).Carrier) ⊗ₜ lpk K 1 n, ?_⟩
  rw [mu3_tmul]
  show lmk (powerSeriesRing K) (psT K) (a * (polyToPowerSeries K).toFun 1) (0 + n) = _
  apply loc_sound
  rw [show (polyToPowerSeries K).toFun 1 = 1 from rfl]
  ring

theorem part3 : (∀ x y, fiberProdMul K x = fiberProdMul K y → x = y) ∧
    (∀ h : (laurentSeriesRing K).Carrier, ∃ x, fiberProdMul K x = h) := by
  constructor
  · intro x y hxy
    rw [fiber_eq, fiber_eq] at hxy
    exact toTP_injective _ _ (mu3_inj K hxy)
  · intro h
    obtain ⟨z, hz⟩ := mu3_surj K h
    refine ⟨fromTP _ _ z, ?_⟩
    have := fiber_eq K (fromTP _ _ z)
    rw [toTP_fromTP] at this
    exact this.trans hz

end part3


section part4

variable (K : FieldK)

/-- lacunary power series -/
def lac : (powerSeriesRing K).Carrier := fun n => if Nat.sqrt n * Nat.sqrt n = n then K.one else K.zero

lemma lac_sq (m : Nat) : lac K (m * m) = 1 := by
  show (if Nat.sqrt (m * m) * Nat.sqrt (m * m) = m * m then K.one else K.zero) = 1
  rw [Nat.sqrt_eq, if_pos rfl]; rfl

lemma lac_gap (m j : Nat) (h1 : 0 < j) (h2 : j ≤ 2 * m) : lac K (m * m + j) = 0 := by
  unfold lac
  rw [if_neg]
  · rfl
  intro h
  set s := Nat.sqrt (m * m + j)
  have hlt1 : m * m < s * s := by omega
  have hlt2 : s * s < (m + 1) * (m + 1) := by nlinarith
  have a1 : m < s := Nat.mul_self_lt_mul_self_iff.1 hlt1
  have a2 : s < m + 1 := Nat.mul_self_lt_mul_self_iff.1 hlt2
  omega

lemma ePoly_val (P : Polynomial K.Carrier) (i : Nat) :
    (polyToPowerSeries K).toFun (ePoly K P) i = P.coeff i := rfl

lemma lac_irr (a b : (polyRing K).Carrier)
    (h : (polyToPowerSeries K).toFun a + (polyToPowerSeries K).toFun b * lac K = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    refine ⟨?_, rfl⟩
    apply pts_inj
    rw [show (polyToPowerSeries K).toFun 0 = 0 from rfl, zero_mul, add_zero] at h
    exact h
  · exfalso
    set P := (ePoly K).symm b with hPdef
    have hbP : b = ePoly K P := by rw [hPdef, RingEquiv.apply_symm_apply]
    have hP : P ≠ 0 := by
      intro h0; apply hb; rw [hbP, h0, map_zero]
    obtain ⟨N, hN⟩ := a.2
    set D := P.natDegree
    set m := N + D + 1
    have hc := congrArg (fun x : (powerSeriesRing K).Carrier => x (m * m + D)) h
    rw [ps_add_apply, ps_zero_apply, ps_mul_apply] at hc
    have hmN : N + D + 1 ≤ m := le_refl _
    have ha0 : (polyToPowerSeries K).toFun a (m * m + D) = 0 := hN _ (by nlinarith)
    rw [ha0, zero_add, Finset.sum_eq_single D] at hc
    · rw [Nat.add_sub_cancel, lac_sq, mul_one, hbP, ePoly_val] at hc
      exact hP (Polynomial.leadingCoeff_eq_zero.1 hc)
    · intro i hi hiD
      rcases Nat.lt_or_gt_of_ne hiD with hlt | hgt
      · rw [show m * m + D - i = m * m + (D - i) by omega, lac_gap K m (D - i) (by omega) (by omega),
          mul_zero]
      · rw [hbP, ePoly_val, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    · intro hD
      exfalso; apply hD; rw [Finset.mem_range]; omega

/-- the embedding of R^2 -/
def iMap : ((polyRing K).Carrier × (polyRing K).Carrier) →ₗ[(polyRing K).Carrier]
    (ringAsMod (polyToPowerSeries K)).Carrier :=
  (LinearMap.toSpanSingleton _ _ 1).coprod (LinearMap.toSpanSingleton _ _ (lac K))

lemma iMap_apply (a b : (polyRing K).Carrier) :
    iMap K (a, b) = (polyToPowerSeries K).toFun a + (polyToPowerSeries K).toFun b * lac K := by
  show (polyToPowerSeries K).toFun a * 1 + (polyToPowerSeries K).toFun b * lac K = _
  rw [mul_one]

lemma iMap_inj : Function.Injective (iMap K) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a, b⟩ h
  rw [iMap_apply] at h
  obtain ⟨rfl, rfl⟩ := lac_irr K a b h
  rfl

/-- multiplication for Part 4 -/
noncomputable def nu4 : (ringAsMod (polyToPowerSeries K)).Carrier ⊗[(polyRing K).Carrier]
    (ringAsMod (polyToPowerSeries K)).Carrier →ₗ[(polyRing K).Carrier]
    (ringAsMod (polyToPowerSeries K)).Carrier :=
  TensorProduct.lift (LinearMap.mk₂ (polyRing K).Carrier
    (fun (b : (ringAsMod (polyToPowerSeries K)).Carrier) (c : (ringAsMod (polyToPowerSeries K)).Carrier) =>
      (b * c : (powerSeriesRing K).Carrier))
    (fun b1 b2 c => add_mul _ _ _)
    (fun r b c => by
      show (polyToPowerSeries K).toFun r * b * c = (polyToPowerSeries K).toFun r * (b * c)
      rw [mul_assoc])
    (fun b c1 c2 => mul_add _ _ _)
    (fun r b c => by
      show b * ((polyToPowerSeries K).toFun r * c) = (polyToPowerSeries K).toFun r * (b * c)
      ring))

lemma nu4_tmul (b c : (ringAsMod (polyToPowerSeries K)).Carrier) :
    nu4 K (b ⊗ₜ c) = (b * c : (powerSeriesRing K).Carrier) := by
  simp [nu4]

lemma self_eq (x : TensorProd (polyRing K) (ringAsMod (polyToPowerSeries K))
    (ringAsMod (polyToPowerSeries K))) :
    selfInterMul K x = nu4 K (toTP (ringAsMod (polyToPowerSeries K)) (ringAsMod (polyToPowerSeries K)) x) := by
  induction x using Quot.ind with | _ l =>
  show l.foldl _ _ = _
  rw [foldl_eq (S := powerSeriesRing K), toTP_mk, map_list_sum, List.map_map]
  show 0 + _ = _
  rw [zero_add]
  congr 1

theorem part4 : ∃ z : TensorProd (polyRing K)
          (ringAsMod (polyToPowerSeries K))
          (ringAsMod (polyToPowerSeries K)),
        z ≠ (tensorMod (polyRing K)
              (ringAsMod (polyToPowerSeries K))
              (ringAsMod (polyToPowerSeries K))).zero ∧
        selfInterMul K z = (powerSeriesRing K).zero := by
  let B := (ringAsMod (polyToPowerSeries K)).Carrier
  let W : B ⊗[(polyRing K).Carrier] B :=
    (lac K : B) ⊗ₜ (1 : (powerSeriesRing K).Carrier) - (1 : (powerSeriesRing K).Carrier) ⊗ₜ (lac K : B)
  refine ⟨fromTP _ _ W, ?_, ?_⟩
  · intro hz
    have h1 := congrArg (toTP (ringAsMod (polyToPowerSeries K)) (ringAsMod (polyToPowerSeries K))) hz
    rw [toTP_fromTP] at h1
    have hW : W = 0 := h1
    let z' : ((polyRing K).Carrier × (polyRing K).Carrier) ⊗[(polyRing K).Carrier] B :=
      ((0 : (polyRing K).Carrier), (1 : (polyRing K).Carrier)) ⊗ₜ (1 : (powerSeriesRing K).Carrier) -
        ((1 : (polyRing K).Carrier), (0 : (polyRing K).Carrier)) ⊗ₜ (lac K : B)
    have hz' : LinearMap.rTensor B (iMap K) z' = W := by
      simp only [z', W, map_sub, LinearMap.rTensor_tmul, iMap_apply]
      congr 2
      · rw [iMap_apply]
        show (0 : (powerSeriesRing K).Carrier) + 1 * lac K = lac K
        ring
      · rw [iMap_apply]
        show (1 : (powerSeriesRing K).Carrier) + 0 * lac K = 1
        ring
    have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := B) (iMap K) (iMap_inj K)
    have hz0 : z' = 0 := by
      apply hinj
      rw [hz', hW, map_zero]
    let φ := (TensorProduct.lid (polyRing K).Carrier B).toLinearMap ∘ₗ
      LinearMap.rTensor B (LinearMap.snd (polyRing K).Carrier (polyRing K).Carrier (polyRing K).Carrier)
    have hφ := congrArg φ hz0
    simp only [z', φ, map_sub, LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.snd_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul, zero_smul,
      sub_zero, map_zero] at hφ
    have := congrFun hφ 0
    exact K.zero_ne_one this.symm
  · have hs := self_eq K (fromTP _ _ W)
    rw [toTP_fromTP] at hs
    rw [hs]
    simp only [W, map_sub]
    erw [nu4_tmul, nu4_tmul]
    show lac K * 1 - 1 * lac K = (0 : (powerSeriesRing K).Carrier)
    ring

end part4

end OMA.X255W3B

open OMA.X255W3B in
theorem OMA.solution : type_of% @OMA.S_mo_378346.main :=
  ⟨fun K => ⟨⟨fun p1 p2 h _ => pts_inj K _ _ h, exc2 K, exc3 K⟩,
      ⟨flat_of _, flat_of _⟩,
      fun M => ⟨c1c_inj K M, c1c_mid K M, c1c_surj K M⟩⟩,
    fun _ F => part2 F, fun K => part3 K, fun K => part4 K⟩
