import OMAStatements.S_mo_149103
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_149103
open PowerSeries

namespace OMA.P149103

theorem mulz_aux {K : Type} {z o : K} {add : K → K → K} {neg : K → K} {mul : K → K → K}
    (h : IsCommRing K z o add neg mul) (a : K) : mul a z = z := by
  obtain ⟨hassoc, hcomm, hzero, hneg, -, -, -, hdist⟩ := h
  have hx : mul a z = add (mul a z) (mul a z) := by
    rw [← hdist, hzero]
  calc mul a z = add z (mul a z) := (hzero _).symm
    _ = add (add (neg (mul a z)) (mul a z)) (mul a z) := by rw [hneg]
    _ = add (neg (mul a z)) (add (mul a z) (mul a z)) := hassoc _ _ _
    _ = add (neg (mul a z)) (mul a z) := by rw [← hx]
    _ = z := hneg _

abbrev mkRing {K : Type} {z o : K} {add : K → K → K} {neg : K → K} {mul : K → K → K}
    (h : IsCommRing K z o add neg mul) : CommRing K where
  zero := z
  one := o
  add := add
  neg := neg
  mul := mul
  add_assoc := h.1
  zero_add := h.2.2.1
  add_zero := fun a => by
    show add a z = a
    rw [h.2.1]; exact h.2.2.1 a
  nsmul := fun k a => Nat.rec z (fun _ acc => add acc a) k
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fun k a => match k with
    | Int.ofNat m => Nat.rec z (fun _ acc => add acc a) m
    | Int.negSucc m => neg (Nat.rec z (fun _ acc => add acc a) (m + 1))
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  natCast := fun k => Nat.rec z (fun _ acc => add acc o) k
  natCast_zero := rfl
  natCast_succ := fun _ => rfl
  intCast := fun k => match k with
    | Int.ofNat m => Nat.rec z (fun _ acc => add acc o) m
    | Int.negSucc m => neg (Nat.rec z (fun _ acc => add acc o) (m + 1))
  intCast_ofNat := fun _ => rfl
  intCast_negSucc := fun _ => rfl
  npow := fun k a => Nat.rec o (fun _ acc => mul acc a) k
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  neg_add_cancel := h.2.2.2.1
  add_comm := h.2.1
  mul_assoc := h.2.2.2.2.1
  one_mul := h.2.2.2.2.2.2.1
  mul_one := fun a => by
    show mul a o = a
    rw [h.2.2.2.2.2.1]; exact h.2.2.2.2.2.2.1 a
  left_distrib := h.2.2.2.2.2.2.2
  right_distrib := fun a b c => by
    show mul (add a b) c = add (mul a c) (mul b c)
    rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.2.1 c a, h.2.2.2.2.2.1 c b]
  zero_mul := fun a => by
    show mul z a = z
    rw [h.2.2.2.2.2.1]; exact mulz_aux h a
  mul_zero := fun a => mulz_aux h a
  mul_comm := h.2.2.2.2.2.1

theorem finSum_eq {R : Type} [AddCommMonoid R] (m : ℕ) (f : Fin m → R) :
    finSum 0 (fun a b => a + b) m f = ∑ i, f i := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

variable {R : Type} [CommRing R]

def toPS {n : ℕ} (f : JetRing R n) : PowerSeries R :=
  PowerSeries.mk (fun k => if h : k < n then f ⟨k, h⟩ else 0)

theorem coeff_toPS {n : ℕ} (f : JetRing R n) (k : ℕ) :
    coeff k (toPS f) = if h : k < n then f ⟨k, h⟩ else 0 := coeff_mk _ _

theorem jm {n : ℕ} (f g : JetRing R n) (i : Fin n) :
    jetMul 0 (fun a b => a + b) (fun a b => a * b) f g i = coeff i (toPS f * toPS g) := by
  unfold jetMul
  rw [finSum_eq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hj := j.isLt
  have hi := i.isLt
  simp only [coeff_toPS]
  rw [dif_pos (by omega), dif_pos (by omega)]

theorem agreeL {p q : PowerSeries R} (r : PowerSeries R) (n : ℕ)
    (h : ∀ k < n, coeff k p = coeff k q) (i : ℕ) (hi : i < n) :
    coeff i (p * r) = coeff i (q * r) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h x.1 (by omega)]

theorem agreeR {p q : PowerSeries R} (r : PowerSeries R) (n : ℕ)
    (h : ∀ k < n, coeff k p = coeff k q) (i : ℕ) (hi : i < n) :
    coeff i (r * p) = coeff i (r * q) := by
  rw [mul_comm r p, mul_comm r q]; exact agreeL r n h i hi

theorem toPS_mul_agree {n : ℕ} (f g : JetRing R n) :
    ∀ k < n, coeff k (toPS (jetMul 0 (fun a b => a + b) (fun a b => a * b) f g)) =
      coeff k (toPS f * toPS g) := by
  intro k hk
  rw [coeff_toPS, dif_pos hk, jm]

theorem toPS_add {n : ℕ} (f g : JetRing R n) :
    toPS (jetAdd (fun a b => a + b) f g) = toPS f + toPS g := by
  ext k
  simp only [coeff_toPS, map_add, jetAdd]
  split_ifs <;> simp

theorem toPS_one_agree (n : ℕ) :
    ∀ k < n, coeff k (toPS (jetOne (0 : R) 1 n)) = coeff k (1 : PowerSeries R) := by
  intro k hk
  rw [coeff_toPS, dif_pos hk, coeff_one]
  rfl

theorem jetExt {n : ℕ} {f g : JetRing R n} (h : ∀ i, f i = g i) : f = g := funext h

theorem jet_isCommRing (n : ℕ) :
    IsCommRing (JetRing R n) (jetZero 0 n) (jetOne 0 1 n) (jetAdd (fun a b => a + b))
      (jetNeg (fun a => -a)) (jetMul 0 (fun a b => a + b) (fun a b => a * b)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; apply jetExt; intro i; simp only [jetAdd]; ring
  · intro a b; apply jetExt; intro i; simp only [jetAdd]; ring
  · intro a; apply jetExt; intro i; simp only [jetAdd, jetZero]; ring
  · intro a; apply jetExt; intro i; simp only [jetAdd, jetZero, jetNeg]; ring
  · intro a b c; apply jetExt; intro i
    rw [jm, jm, agreeL _ n (toPS_mul_agree a b) _ i.isLt,
      agreeR _ n (toPS_mul_agree b c) _ i.isLt, mul_assoc]
  · intro a b; apply jetExt; intro i; rw [jm, jm, mul_comm]
  · intro a; apply jetExt; intro i
    rw [jm, agreeL _ n (toPS_one_agree n) _ i.isLt, one_mul, coeff_toPS, dif_pos i.isLt]
  · intro a b c; apply jetExt; intro i
    simp only [jetAdd]
    rw [jm, jm, jm, toPS_add, mul_add, map_add]

instance jetCR (n : ℕ) : CommRing (JetRing R n) := mkRing (jet_isCommRing (R := R) n)

end OMA.P149103

namespace OMA.P149103

variable {R : Type} [CommRing R]

theorem toPS_const (n : ℕ) (a : R) : toPS (jetConst 0 n a) = C a := by
  ext k
  rw [coeff_toPS, coeff_C]
  by_cases hk : k = 0
  · subst hk; simp [jetConst]
  · rw [if_neg hk]
    split_ifs with h
    · simp [jetConst, hk]
    · rfl

def ev0 (n : ℕ) : JetRing R (n + 1) →+* R where
  toFun := jetEval0
  map_one' := by show jetOne 0 1 (n + 1) ⟨0, Nat.zero_lt_succ n⟩ = 1; rfl
  map_mul' := fun f g => by
    show jetMul 0 (fun a b => a + b) (fun a b => a * b) f g ⟨0, _⟩ = f ⟨0, _⟩ * g ⟨0, _⟩
    simp [jetMul, finSum]
  map_zero' := rfl
  map_add' := fun _ _ => rfl

def cst (n : ℕ) : R →+* JetRing R (n + 1) where
  toFun := jetConst 0 n
  map_one' := rfl
  map_mul' := fun a b => by
    apply jetExt; intro i
    show jetConst 0 n (a * b) i = jetMul 0 (fun a b => a + b) (fun a b => a * b)
      (jetConst 0 n a) (jetConst 0 n b) i
    rw [jm, toPS_const, toPS_const, ← map_mul, coeff_C]
    simp [jetConst]
  map_zero' := by
    apply jetExt; intro i
    show jetConst 0 n 0 i = 0
    simp [jetConst]
  map_add' := fun a b => by
    apply jetExt; intro i
    show jetConst 0 n (a + b) i = jetConst 0 n a i + jetConst 0 n b i
    simp only [jetConst]
    split_ifs <;> simp

theorem toPS_trunc_agree (m : ℕ) (f : JetRing R (m + 1)) :
    ∀ k < m, coeff k (toPS (jetTrunc f)) = coeff k (toPS f) := by
  intro k hk
  rw [coeff_toPS, coeff_toPS, dif_pos hk, dif_pos (by omega)]
  rfl

def trc (m : ℕ) : JetRing R (m + 1) →+* JetRing R m where
  toFun := jetTrunc
  map_one' := rfl
  map_mul' := fun f g => by
    apply jetExt; intro i
    show jetMul 0 (fun a b => a + b) (fun a b => a * b) f g i.castSucc =
      jetMul 0 (fun a b => a + b) (fun a b => a * b) (jetTrunc f) (jetTrunc g) i
    rw [jm, jm, agreeL _ m (toPS_trunc_agree m f) _ i.isLt,
      agreeR _ m (toPS_trunc_agree m g) _ i.isLt]
    rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

theorem isRingHom_of {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    IsRingHom (0 : A) 1 (fun a b => a + b) (fun a b => a * b) (0 : B) 1 (fun a b => a + b)
      (fun a b => a * b) φ :=
  ⟨map_zero φ, map_one φ, map_add φ, map_mul φ⟩

theorem unit_crit (n : ℕ) (f : JetRing R (n + 1)) :
    (∃ g, f * g = 1) ↔ ∃ u, jetEval0 f * u = 1 := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨ev0 n g, ?_⟩
    show ev0 n f * ev0 n g = 1
    rw [← map_mul, hg, map_one]
  · rintro ⟨u, hu⟩
    let U : Rˣ := ⟨jetEval0 f, u, hu, by rw [mul_comm]; exact hu⟩
    let ψ := invOfUnit (toPS f) U
    let g : JetRing R (n + 1) := fun i => coeff i ψ
    refine ⟨g, ?_⟩
    apply jetExt; intro i
    show jetMul 0 (fun a b => a + b) (fun a b => a * b) f g i =
      jetOne 0 1 (n + 1) i
    have hagree : ∀ k < n + 1, coeff k (toPS g) = coeff k ψ := by
      intro k hk; rw [coeff_toPS, dif_pos hk]
    rw [jm, agreeR _ (n + 1) hagree _ i.isLt, mul_invOfUnit]
    · rw [coeff_one]; rfl
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_toPS, dif_pos (Nat.zero_lt_succ n)]
      rfl

end OMA.P149103

namespace OMA.P149103

section mat
variable {A : Type} [CommRing A]

abbrev MM (X Y : Mat2 A) : Mat2 A := matMul (fun a b => a + b) (fun a b => a * b) X Y
abbrev MD (X : Mat2 A) : A := matDet (fun a b => a + b) (fun a => -a) (fun a b => a * b) X
abbrev MI (X : Mat2 A) : Mat2 A := matInv (fun a => -a) X
abbrev MO : Mat2 A := matOne 0 1

theorem mext {M N : Mat2 A} (h1 : M.1 = N.1) (h2 : M.2.1 = N.2.1) (h3 : M.2.2.1 = N.2.2.1)
    (h4 : M.2.2.2 = N.2.2.2) : M = N :=
  Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

theorem MM_assoc (X Y Z : Mat2 A) : MM (MM X Y) Z = MM X (MM Y Z) := by
  apply mext <;> simp only [MM, matMul] <;> ring

theorem MM_one_left (X : Mat2 A) : MM MO X = X := by
  apply mext <;> simp only [MM, MO, matMul, matOne] <;> ring

theorem MM_one_right (X : Mat2 A) : MM X MO = X := by
  apply mext <;> simp only [MM, MO, matMul, matOne] <;> ring

theorem MD_mul (X Y : Mat2 A) : MD (MM X Y) = MD X * MD Y := by
  simp only [MD, MM, matDet, matMul]; ring

theorem MD_inv (X : Mat2 A) : MD (MI X) = MD X := by
  simp only [MD, MI, matDet, matInv]; ring

theorem MM_inv (X : Mat2 A) (h : MD X = 1) : MM X (MI X) = MO := by
  simp only [MD, matDet] at h
  apply mext <;> simp only [MM, MI, MO, matMul, matInv, matOne] <;> first | ring1 | linear_combination h

theorem MM_inv' (X : Mat2 A) (h : MD X = 1) : MM (MI X) X = MO := by
  simp only [MD, matDet] at h
  apply mext <;> simp only [MM, MI, MO, matMul, matInv, matOne] <;> first | ring1 | linear_combination h

variable {B : Type} [CommRing B]

theorem map_MM (φ : A →+* B) (X Y : Mat2 A) :
    matMap φ (MM X Y) = MM (matMap φ X) (matMap φ Y) := by
  apply mext <;> simp only [MM, matMul, matMap, map_add, map_mul]

theorem map_MI (φ : A →+* B) (X : Mat2 A) : matMap φ (MI X) = MI (matMap φ X) := by
  apply mext <;> simp only [MI, matInv, matMap, map_neg]

theorem map_MD (φ : A →+* B) (X : Mat2 A) : MD (matMap φ X) = φ (MD X) := by
  simp only [MD, matDet, matMap, map_add, map_mul, map_neg]

theorem map_MO (φ : A →+* B) : matMap φ (MO : Mat2 A) = MO := by
  apply mext <;> simp only [MO, matOne, matMap, map_zero, map_one]

end mat

variable {R : Type} [CommRing R]

theorem ev_cst (n : ℕ) (X : Mat2 R) : matMap (ev0 n) (matMap (cst n) X) = X := by
  apply mext <;> rfl

theorem levi (n : ℕ) (M : Mat2 (JetRing R (n + 1))) (hM : MD M = 1) :
    ∃ g : Mat2 R, ∃ u : Mat2 (JetRing R (n + 1)),
      MD g = 1 ∧ MD u = 1 ∧ matMap (ev0 n) u = MO ∧ M = MM (matMap (cst n) g) u ∧
      (∀ g' u', MD g' = 1 → MD u' = 1 → matMap (ev0 n) u' = MO →
        M = MM (matMap (cst n) g') u' → g' = g ∧ u' = u) := by
  have hg : MD (matMap (ev0 n) M) = 1 := by rw [map_MD, hM, map_one]
  have key : MM (matMap (cst n) (matMap (ev0 n) M)) (matMap (cst n) (MI (matMap (ev0 n) M)))
      = MO := by
    rw [← map_MM, MM_inv _ hg, map_MO]
  have key' : MM (matMap (cst n) (MI (matMap (ev0 n) M))) (matMap (cst n) (matMap (ev0 n) M))
      = MO := by
    rw [← map_MM, MM_inv' _ hg, map_MO]
  refine ⟨matMap (ev0 n) M, MM (matMap (cst n) (MI (matMap (ev0 n) M))) M, hg, ?_, ?_, ?_, ?_⟩
  · rw [MD_mul, map_MD, MD_inv, hg, hM, map_one, one_mul]
  · rw [map_MM, ev_cst, MM_inv' _ hg]
  · rw [← MM_assoc, key, MM_one_left]
  · intro g' u' hg' hu' hu0 hMe
    have e1 : matMap (ev0 n) M = g' := by
      rw [hMe, map_MM, ev_cst, hu0, MM_one_right]
    subst e1
    refine ⟨rfl, ?_⟩
    conv_lhs => rw [← MM_one_left u', ← key', MM_assoc, ← hMe]

theorem conjL (n : ℕ) (M u : Mat2 (JetRing R (n + 1))) (hM : MD M = 1) (hu : MD u = 1)
    (hu0 : matMap (ev0 n) u = MO) :
    MD (MM (MM M u) (MI M)) = 1 ∧ matMap (ev0 n) (MM (MM M u) (MI M)) = MO := by
  refine ⟨?_, ?_⟩
  · rw [MD_mul, MD_mul, MD_inv, hM, hu]; ring
  · have hg : MD (matMap (ev0 n) M) = 1 := by rw [map_MD, hM, map_one]
    rw [map_MM, map_MM, map_MI, hu0, MM_one_right, MM_inv _ hg]

end OMA.P149103

namespace OMA.P149103

theorem elemC {A : Type} [CommRing A] (M : Mat2 A) (hdet : MD M = 1) (ci : A)
    (hc : M.2.2.1 * ci = 1) : InElemSL2 (0 : A) 1 (fun a b => a + b) (fun a b => a * b) M := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [MD, matDet] at hdet
  simp only at hc
  have key : ((a, b, c, d) : Mat2 A) = MM (elemPos 0 1 ((a - 1) * ci))
      (MM (elemNeg 0 1 c) (MM (elemPos 0 1 ((d - 1) * ci)) MO)) := by
    apply mext <;> simp only [MM, MO, matMul, matOne, elemPos, elemNeg]
    · linear_combination (-(a - 1)) * hc
    · linear_combination (-(b + (a - 1) * (d - 1) * ci)) * hc - ci * hdet
    · ring
    · linear_combination (-(d - 1)) * hc
  rw [key]
  exact InElemSL2.mulPos _ _ (InElemSL2.mulNeg _ _ (InElemSL2.mulPos _ _ InElemSL2.one))

variable {R : Type} [CommRing R]

theorem elemAll (n : ℕ) (hF : ∀ a : R, a = 0 ∨ ∃ b, a * b = 1)
    (M : Mat2 (JetRing R (n + 1))) (hM : MD M = 1) :
    InElemSL2 (0 : JetRing R (n + 1)) 1 (fun a b => a + b) (fun a b => a * b) M := by
  have hε := map_MD (ev0 n) M
  rw [hM, map_one] at hε
  have hM2 := hM
  simp only [MD, matDet, matMap] at hε hM2
  rcases hF (ev0 n M.1) with h0 | ⟨ai, hai⟩
  · obtain ⟨ci, hci⟩ := (unit_crit n M.2.2.1).mpr ⟨-(ev0 n M.2.1), by
      show ev0 n M.2.2.1 * -(ev0 n M.2.1) = 1
      rw [h0] at hε; linear_combination hε⟩
    exact elemC _ hM ci hci
  · obtain ⟨ainv, ha⟩ := (unit_crit n M.1).mpr ⟨ai, hai⟩
    obtain ⟨t, ht⟩ : ∃ t, t = (1 - M.2.2.1) * ainv := ⟨_, rfl⟩
    have hM' : MD (MM (elemNeg 0 1 t) M) = 1 := by
      rw [MD_mul, hM]
      simp only [MD, matDet, elemNeg]
      ring
    have hc' : (MM (elemNeg 0 1 t) M).2.2.1 * 1 = 1 := by
      simp only [MM, matMul, elemNeg]
      rw [ht]; linear_combination (1 - M.2.2.1) * ha
    have h1 := elemC _ hM' 1 hc'
    have heq : M = MM (elemNeg 0 1 (-t)) (MM (elemNeg 0 1 t) M) := by
      apply mext <;> simp only [MM, matMul, elemNeg] <;> ring
    rw [heq]
    exact InElemSL2.mulNeg _ _ h1

theorem toPS_term (m : ℕ) (a : R) : toPS (jetTerm 0 m a) = C a * X ^ m := by
  ext k
  rw [coeff_toPS, coeff_C_mul, coeff_X_pow]
  by_cases hk : k = m
  · subst hk; simp [jetTerm]
  · rw [if_neg hk, mul_zero]
    split_ifs with h
    · simp [jetTerm, hk]
    · rfl

theorem T1 (m : ℕ) (a : R) : jetTerm 0 m a = cst m a * jetTerm 0 m 1 := by
  apply jetExt; intro i
  show jetTerm 0 m a i = jetMul 0 (fun a b => a + b) (fun a b => a * b)
    (jetConst 0 m a) (jetTerm 0 m 1) i
  rw [jm, toPS_const, toPS_term, coeff_C_mul, coeff_C_mul, coeff_X_pow, one_mul]
  simp only [jetTerm]
  split_ifs <;> simp

theorem T2 (m : ℕ) (hm : 1 ≤ m) : jetTerm (0 : R) m 1 * jetTerm 0 m 1 = 0 := by
  apply jetExt; intro i
  show jetMul 0 (fun a b => a + b) (fun a b => a * b) (jetTerm 0 m 1) (jetTerm 0 m 1) i = 0
  rw [jm, toPS_term, map_one, one_mul, ← pow_add, coeff_X_pow, if_neg (by have := i.isLt; omega)]

theorem shift_eq (m : ℕ) (Xm : Mat2 R) :
    jetShift 0 1 (fun a b => a + b) m Xm =
      ((1 : JetRing R (m + 1)) + cst m Xm.1 * jetTerm 0 m 1, cst m Xm.2.1 * jetTerm 0 m 1,
        cst m Xm.2.2.1 * jetTerm 0 m 1, 1 + cst m Xm.2.2.2 * jetTerm 0 m 1) := by
  rw [← T1, ← T1, ← T1, ← T1]
  rfl

theorem term_eval (m : ℕ) (a : R) : jetTerm 0 m a ⟨m, Nat.lt_succ_self m⟩ = a := by
  simp [jetTerm]

theorem term_zero_iff (m : ℕ) (a : R) : cst m a * jetTerm 0 m 1 = 0 ↔ a = 0 := by
  rw [← T1]
  constructor
  · intro h
    have := congrFun h ⟨m, Nat.lt_succ_self m⟩
    rw [term_eval] at this
    exact this
  · rintro rfl
    apply jetExt; intro i
    show jetTerm 0 m 0 i = 0
    simp [jetTerm]

theorem shift_det (m : ℕ) (hm : 1 ≤ m) (Xm : Mat2 R) :
    MD (jetShift 0 1 (fun a b => a + b) m Xm) = 1 + cst m (Xm.1 + Xm.2.2.2) * jetTerm 0 m 1 := by
  rw [shift_eq]
  simp only [MD, matDet, map_add]
  linear_combination (cst m Xm.1 * cst m Xm.2.2.2 - cst m Xm.2.1 * cst m Xm.2.2.1) * T2 (R := R) m hm

theorem sl_iff (m : ℕ) (hm : 1 ≤ m) (Xm : Mat2 R) :
    MD (jetShift 0 1 (fun a b => a + b) m Xm) = 1 ↔ Xm.1 + Xm.2.2.2 = 0 := by
  rw [shift_det m hm, ← term_zero_iff (R := R) m]
  constructor
  · intro h; linear_combination h
  · intro h; rw [h, add_zero]

theorem shift_mul (m : ℕ) (hm : 1 ≤ m) (Xm Ym : Mat2 R) :
    MM (jetShift 0 1 (fun a b => a + b) m Xm) (jetShift 0 1 (fun a b => a + b) m Ym) =
      jetShift 0 1 (fun a b => a + b) m (matAdd (fun a b => a + b) Xm Ym) := by
  rw [shift_eq, shift_eq, shift_eq]
  have h2 := T2 (R := R) m hm
  apply mext <;> simp only [MM, matMul, matAdd, map_add]
  · linear_combination (cst m Xm.1 * cst m Ym.1 + cst m Xm.2.1 * cst m Ym.2.2.1) * h2
  · linear_combination (cst m Xm.1 * cst m Ym.2.1 + cst m Xm.2.1 * cst m Ym.2.2.2) * h2
  · linear_combination (cst m Xm.2.2.1 * cst m Ym.1 + cst m Xm.2.2.2 * cst m Ym.2.2.1) * h2
  · linear_combination (cst m Xm.2.2.1 * cst m Ym.2.1 + cst m Xm.2.2.2 * cst m Ym.2.2.2) * h2

theorem entry_diag (m : ℕ) (hm : 1 ≤ m) (f : JetRing R (m + 1))
    (h : jetTrunc f = jetOne 0 1 m) :
    f = jetAdd (fun a b => a + b) (jetOne 0 1 (m + 1)) (jetTerm 0 m (f ⟨m, Nat.lt_succ_self m⟩)) := by
  apply jetExt; intro i
  show f i = jetOne 0 1 (m + 1) i + jetTerm 0 m (f ⟨m, Nat.lt_succ_self m⟩) i
  by_cases hi : i.val < m
  · have e : f i = jetOne 0 1 m ⟨i.val, hi⟩ := congrFun h ⟨i.val, hi⟩
    rw [e]
    simp only [jetOne, jetTerm]
    rw [if_neg (show i.val ≠ m by omega), add_zero]
  · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.isLt; simp; omega)
    subst him
    simp [jetOne, jetTerm, show m ≠ 0 by omega]

theorem entry_off (m : ℕ) (f : JetRing R (m + 1)) (h : jetTrunc f = jetZero 0 m) :
    f = jetTerm 0 m (f ⟨m, Nat.lt_succ_self m⟩) := by
  apply jetExt; intro i
  by_cases hi : i.val < m
  · have e : f i = jetZero 0 m ⟨i.val, hi⟩ := congrFun h ⟨i.val, hi⟩
    rw [e]
    simp [jetZero, jetTerm, show i.val ≠ m by omega]
  · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.isLt; simp; omega)
    subst him
    simp [jetTerm]

theorem shift_entry (m : ℕ) (hm : 1 ≤ m) (Ym : Mat2 R) :
    (jetShift 0 1 (fun a b => a + b) m Ym).1 ⟨m, Nat.lt_succ_self m⟩ = Ym.1 ∧
    (jetShift 0 1 (fun a b => a + b) m Ym).2.1 ⟨m, Nat.lt_succ_self m⟩ = Ym.2.1 ∧
    (jetShift 0 1 (fun a b => a + b) m Ym).2.2.1 ⟨m, Nat.lt_succ_self m⟩ = Ym.2.2.1 ∧
    (jetShift 0 1 (fun a b => a + b) m Ym).2.2.2 ⟨m, Nat.lt_succ_self m⟩ = Ym.2.2.2 := by
  have hm0 : m ≠ 0 := by omega
  simp [jetShift, jetAdd, jetOne, jetTerm, hm0]

theorem kernel (m : ℕ) (hm : 1 ≤ m) (M : Mat2 (JetRing R (m + 1))) (hM : MD M = 1)
    (htr : matMap jetTrunc M = matOne (jetZero (0 : R) m) (jetOne 0 1 m)) :
    ∃ Xm : Mat2 R, matTrace (fun a b => a + b) Xm = 0 ∧ M = jetShift 0 1 (fun a b => a + b) m Xm ∧
      ∀ Ym : Mat2 R, M = jetShift 0 1 (fun a b => a + b) m Ym → Ym = Xm := by
  have h1 : jetTrunc M.1 = jetOne 0 1 m := congrArg Prod.fst htr
  have h2 : jetTrunc M.2.1 = jetZero 0 m := congrArg (fun x => x.2.1) htr
  have h3 : jetTrunc M.2.2.1 = jetZero 0 m := congrArg (fun x => x.2.2.1) htr
  have h4 : jetTrunc M.2.2.2 = jetOne 0 1 m := congrArg (fun x => x.2.2.2) htr
  let mm : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  have hMe : M = jetShift 0 1 (fun a b => a + b) m (M.1 mm, M.2.1 mm, M.2.2.1 mm, M.2.2.2 mm) :=
    mext (entry_diag m hm _ h1) (entry_off m _ h2) (entry_off m _ h3) (entry_diag m hm _ h4)
  refine ⟨(M.1 mm, M.2.1 mm, M.2.2.1 mm, M.2.2.2 mm), ?_, hMe, ?_⟩
  · have := (sl_iff m hm (M.1 mm, M.2.1 mm, M.2.2.1 mm, M.2.2.2 mm)).mp (hMe ▸ hM)
    exact this
  · intro Ym hY
    obtain ⟨e1, e2, e3, e4⟩ := shift_entry m hm Ym
    rw [← hY] at e1 e2 e3 e4
    exact mext e1.symm e2.symm e3.symm e4.symm

theorem conj_shift (m : ℕ) (g Xm : Mat2 R) (hg : MD g = 1) :
    MM (MM (matMap (cst m) g) (jetShift 0 1 (fun a b => a + b) m Xm)) (matMap (cst m) (MI g)) =
      jetShift 0 1 (fun a b => a + b) m (MM (MM g Xm) (MI g)) := by
  have hd : cst m g.1 * cst m g.2.2.2 + -(cst m g.2.1 * cst m g.2.2.1) = 1 := by
    have := map_MD (cst m) g
    rw [hg, map_one] at this
    exact this
  rw [shift_eq, shift_eq]
  apply mext <;> simp only [MM, MI, matMul, matMap, matInv, map_add, map_mul, map_neg] <;>
    first | ring1 | linear_combination hd

end OMA.P149103

namespace OMA.P149103

theorem sumL {R : Type} [CommRing R] {n : ℕ} (f g h k : JetRing R n) (i : Fin n) :
    finSum 0 (fun a b => a + b) (i.val + 1) (fun j =>
      f ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩ *
        g ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩ +
      h ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩ *
        k ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩) =
    (f * g + h * k) i := by
  show _ = jetMul 0 (fun a b => a + b) (fun a b => a * b) f g i +
    jetMul 0 (fun a b => a + b) (fun a b => a * b) h k i
  simp only [jetMul]
  rw [finSum_eq, finSum_eq, finSum_eq, Finset.sum_add_distrib]

theorem general (K : Type) [CommRing K] :
      ((∀ n : Nat,
          IsCommRing (JetRing K n) (jetZero (0 : K) n) (jetOne (0 : K) (1 : K) n)
            (jetAdd (fun a b : K => a + b)) (jetNeg (fun a : K => -a)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b))) ∧
       (∀ n : Nat,
          IsRingHom (jetZero (0 : K) (n + 1)) (jetOne (0 : K) (1 : K) (n + 1)) (jetAdd (fun a b : K => a + b)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b))
            (0 : K) (1 : K) (fun a b : K => a + b) (fun a b : K => a * b) (@jetEval0 K n) ∧
          IsRingHom (0 : K) (1 : K) (fun a b : K => a + b) (fun a b : K => a * b)
            (jetZero (0 : K) (n + 1)) (jetOne (0 : K) (1 : K) (n + 1)) (jetAdd (fun a b : K => a + b)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b))
            (jetConst (0 : K) n) ∧
          (∀ a : K, jetEval0 (jetConst (0 : K) n a) = a) ∧
          IsRingHom (jetZero (0 : K) (n + 1)) (jetOne (0 : K) (1 : K) (n + 1)) (jetAdd (fun a b : K => a + b)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b))
            (jetZero (0 : K) n) (jetOne (0 : K) (1 : K) n) (jetAdd (fun a b : K => a + b)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) (@jetTrunc K n)) ∧
       (∀ (n : Nat) (f : JetRing K (n + 1)),
          (∃ g : JetRing K (n + 1), jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b) f g = jetOne (0 : K) (1 : K) (n + 1)) ↔
          (∃ u : K, (fun a b : K => a * b) (jetEval0 f) u = (1 : K)))) ∧
      ((∀ (n : Nat) (M : Mat2 (JetRing K (n + 1))),
          IsSL2 (jetOne (0 : K) (1 : K) (n + 1)) (jetAdd (fun a b : K => a + b)) (jetNeg (fun a : K => -a)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) M →
          ∃ g : Mat2 K, ∃ u : Mat2 (JetRing K (n + 1)),
            IsSL2 (1 : K) (fun a b : K => a + b) (fun a : K => -a) (fun a b : K => a * b) g ∧
            IsSL2 (jetOne (0 : K) (1 : K) (n + 1)) (jetAdd (fun a b : K => a + b)) (jetNeg (fun a : K => -a)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) u ∧
            matMap jetEval0 u = matOne (0 : K) (1 : K) ∧
            M = matMul (jetAdd (fun a b : K => a + b)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) (matMap (jetConst (0 : K) n) g) u ∧
            (∀ g' u',
              IsSL2 (1 : K) (fun a b : K => a + b) (fun a : K => -a) (fun a b : K => a * b) g' →
              IsSL2 (jetOne (0 : K) (1 : K) (n + 1)) (jetAdd (fun a b : K => a + b)) (jetNeg (fun a : K => -a)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) u' →
              matMap jetEval0 u' = matOne (0 : K) (1 : K) →
              M = matMul (jetAdd (fun a b : K => a + b)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) (matMap (jetConst (0 : K) n) g') u' →
              g' = g ∧ u' = u)) ∧
       (∀ (n : Nat) (M u : Mat2 (JetRing K (n + 1))),
          IsSL2 (jetOne (0 : K) (1 : K) (n + 1)) (jetAdd (fun a b : K => a + b)) (jetNeg (fun a : K => -a)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) M →
          IsSL2 (jetOne (0 : K) (1 : K) (n + 1)) (jetAdd (fun a b : K => a + b)) (jetNeg (fun a : K => -a)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) u →
          matMap jetEval0 u = matOne (0 : K) (1 : K) →
          let conj := matMul (jetAdd (fun a b : K => a + b)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b))
            (matMul (jetAdd (fun a b : K => a + b)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) M u) (matInv (jetNeg (fun a : K => -a)) M)
          IsSL2 (jetOne (0 : K) (1 : K) (n + 1)) (jetAdd (fun a b : K => a + b)) (jetNeg (fun a : K => -a)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) conj ∧
          matMap jetEval0 conj = matOne (0 : K) (1 : K)) ∧
       (IsField K (0 : K) (1 : K) (fun a b : K => a + b) (fun a : K => -a) (fun a b : K => a * b) →
        ∀ (n : Nat) (M : Mat2 (JetRing K (n + 1))),
          IsSL2 (jetOne (0 : K) (1 : K) (n + 1)) (jetAdd (fun a b : K => a + b)) (jetNeg (fun a : K => -a)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) M →
          InElemSL2 (jetZero (0 : K) (n + 1)) (jetOne (0 : K) (1 : K) (n + 1))
            (jetAdd (fun a b : K => a + b)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) M)) ∧
      (∀ (m : Nat), 1 ≤ m →
        (∀ X : Mat2 K,
          IsSL2 (jetOne (0 : K) (1 : K) (m + 1)) (jetAdd (fun a b : K => a + b)) (jetNeg (fun a : K => -a)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b))
            (jetShift (0 : K) (1 : K) (fun a b : K => a + b) m X) ↔ matTrace (fun a b : K => a + b) X = (0 : K)) ∧
        (∀ X Y : Mat2 K,
          matMul (jetAdd (fun a b : K => a + b)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) (jetShift (0 : K) (1 : K) (fun a b : K => a + b) m X) (jetShift (0 : K) (1 : K) (fun a b : K => a + b) m Y) =
            jetShift (0 : K) (1 : K) (fun a b : K => a + b) m (matAdd (fun a b : K => a + b) X Y)) ∧
        (∀ M : Mat2 (JetRing K (m + 1)),
          IsSL2 (jetOne (0 : K) (1 : K) (m + 1)) (jetAdd (fun a b : K => a + b)) (jetNeg (fun a : K => -a)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) M →
          matMap jetTrunc M = matOne (jetZero (0 : K) m) (jetOne (0 : K) (1 : K) m) →
          ∃ X : Mat2 K, matTrace (fun a b : K => a + b) X = (0 : K) ∧ M = jetShift (0 : K) (1 : K) (fun a b : K => a + b) m X ∧
            ∀ Y : Mat2 K, M = jetShift (0 : K) (1 : K) (fun a b : K => a + b) m Y → Y = X) ∧
        (∀ (g X : Mat2 K),
          IsSL2 (1 : K) (fun a b : K => a + b) (fun a : K => -a) (fun a b : K => a * b) g →
          matMul (jetAdd (fun a b : K => a + b)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b))
            (matMul (jetAdd (fun a b : K => a + b)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) (matMap (jetConst (0 : K) m) g) (jetShift (0 : K) (1 : K) (fun a b : K => a + b) m X))
            (matMap (jetConst (0 : K) m) (matInv (fun a : K => -a) g)) =
            jetShift (0 : K) (1 : K) (fun a b : K => a + b) m (matMul (fun a b : K => a + b) (fun a b : K => a * b) (matMul (fun a b : K => a + b) (fun a b : K => a * b) g X) (matInv (fun a : K => -a) g)))) ∧
      (∀ (n : Nat) (M N : Mat2 (JetRing K n)) (i : Fin n),
        IsSL2 (jetOne (0 : K) (1 : K) n) (jetAdd (fun a b : K => a + b)) (jetNeg (fun a : K => -a)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) M →
        let MN := matMul (jetAdd (fun a b : K => a + b)) (jetMul (0 : K) (fun a b : K => a + b) (fun a b : K => a * b)) M N
        let I2 := matOne (jetZero (0 : K) n) (jetOne (0 : K) (1 : K) n)
        (hopfComulA (0 : K) (fun a b : K => a + b) (fun a b : K => a * b) M N i = coordA MN i ∧
         hopfComulB (0 : K) (fun a b : K => a + b) (fun a b : K => a * b) M N i = coordB MN i ∧
         hopfComulC (0 : K) (fun a b : K => a + b) (fun a b : K => a * b) M N i = coordC MN i ∧
         hopfComulD (0 : K) (fun a b : K => a + b) (fun a b : K => a * b) M N i = coordD MN i) ∧
        (coordA I2 i = hopfCounitDiag (0 : K) (1 : K) i ∧
         coordB I2 i = (0 : K) ∧
         coordC I2 i = (0 : K) ∧
         coordD I2 i = hopfCounitDiag (0 : K) (1 : K) i) ∧
        (hopfAntipodeA M i = coordA (matInv (jetNeg (fun a : K => -a)) M) i ∧
         hopfAntipodeB (fun a : K => -a) M i = coordB (matInv (jetNeg (fun a : K => -a)) M) i ∧
         hopfAntipodeC (fun a : K => -a) M i = coordC (matInv (jetNeg (fun a : K => -a)) M) i ∧
         hopfAntipodeD M i = coordD (matInv (jetNeg (fun a : K => -a)) M) i) ∧
        (finSum (0 : K) (fun a b : K => a + b) (i.val + 1) (fun j =>
           let j1 : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
           let j2 : Fin n := ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
           (fun a b : K => a + b) ((fun a b : K => a * b) (hopfAntipodeA M j1) (coordA M j2))
               ((fun a b : K => a * b) (hopfAntipodeB (fun a : K => -a) M j1) (coordC M j2))) = hopfCounitDiag (0 : K) (1 : K) i ∧
         finSum (0 : K) (fun a b : K => a + b) (i.val + 1) (fun j =>
           let j1 : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
           let j2 : Fin n := ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
           (fun a b : K => a + b) ((fun a b : K => a * b) (hopfAntipodeA M j1) (coordB M j2))
               ((fun a b : K => a * b) (hopfAntipodeB (fun a : K => -a) M j1) (coordD M j2))) = (0 : K) ∧
         finSum (0 : K) (fun a b : K => a + b) (i.val + 1) (fun j =>
           let j1 : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
           let j2 : Fin n := ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
           (fun a b : K => a + b) ((fun a b : K => a * b) (hopfAntipodeC (fun a : K => -a) M j1) (coordA M j2))
               ((fun a b : K => a * b) (hopfAntipodeD M j1) (coordC M j2))) = (0 : K) ∧
         finSum (0 : K) (fun a b : K => a + b) (i.val + 1) (fun j =>
           let j1 : Fin n := ⟨j.val, Nat.lt_of_lt_of_le j.isLt i.isLt⟩
           let j2 : Fin n := ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
           (fun a b : K => a + b) ((fun a b : K => a * b) (hopfAntipodeC (fun a : K => -a) M j1) (coordB M j2))
               ((fun a b : K => a * b) (hopfAntipodeD M j1) (coordD M j2))) = hopfCounitDiag (0 : K) (1 : K) i)) := by
  refine ⟨⟨fun n => jet_isCommRing n, fun n => ⟨isRingHom_of (ev0 n), isRingHom_of (cst n),
    fun a => rfl, isRingHom_of (trc n)⟩, fun n f => unit_crit n f⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n M hM
    exact levi n M hM
  · intro n M u hM hu hu0
    exact conjL n M u hM hu hu0
  · intro hF n M hM
    exact elemAll n hF.2.2 M hM
  · intro m hm
    exact ⟨fun Xm => sl_iff m hm Xm, fun Xm Ym => shift_mul m hm Xm Ym,
      fun M hM htr => kernel m hm M hM htr, fun g Xm hg => conj_shift m g Xm hg⟩
  · intro n M N i hM
    have hM' : M.1 * M.2.2.2 + -(M.2.1 * M.2.2.1) = (1 : JetRing K n) := hM
    refine ⟨⟨sumL M.1 N.1 M.2.1 N.2.2.1 i, sumL M.1 N.2.1 M.2.1 N.2.2.2 i,
      sumL M.2.2.1 N.1 M.2.2.2 N.2.2.1 i, sumL M.2.2.1 N.2.1 M.2.2.2 N.2.2.2 i⟩,
      ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
    · refine (sumL M.2.2.2 M.1 (-M.2.1) M.2.2.1 i).trans ?_
      rw [show M.2.2.2 * M.1 + -M.2.1 * M.2.2.1 = 1 by linear_combination hM']
      rfl
    · refine (sumL M.2.2.2 M.2.1 (-M.2.1) M.2.2.2 i).trans ?_
      rw [show M.2.2.2 * M.2.1 + -M.2.1 * M.2.2.2 = 0 by ring]
      rfl
    · refine (sumL (-M.2.2.1) M.1 M.1 M.2.2.1 i).trans ?_
      rw [show -M.2.2.1 * M.1 + M.1 * M.2.2.1 = 0 by ring]
      rfl
    · refine (sumL (-M.2.2.1) M.2.1 M.1 M.2.2.2 i).trans ?_
      rw [show -M.2.2.1 * M.2.1 + M.1 * M.2.2.2 = 1 by linear_combination hM']
      rfl

end OMA.P149103

theorem OMA.solution : type_of% @OMA.S_mo_149103.main := by
  intro K z o add neg mul h
  letI := OMA.P149103.mkRing h
  exact OMA.P149103.general K
