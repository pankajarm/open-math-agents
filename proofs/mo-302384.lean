import OMAStatements.S_mo_302384
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_302384

instance y_z (R : CommRingData) : Zero R.El := ⟨R.zero⟩
instance y_o (R : CommRingData) : One R.El := ⟨R.one⟩
instance y_a (R : CommRingData) : Add R.El := ⟨R.add⟩
instance y_n (R : CommRingData) : Neg R.El := ⟨R.neg⟩
instance y_m (R : CommRingData) : Mul R.El := ⟨R.mul⟩

instance y_acg (R : CommRingData) : AddCommGroup R.El where
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := fun a => by
    show R.add a R.zero = a
    rw [R.add_comm]; exact R.zero_add a
  neg_add_cancel := R.add_left_neg
  add_comm := R.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem y_rdistr (R : CommRingData) (a b c : R.El) : (a + b) * c = a * c + b * c := by
  show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem y_zero_mul (R : CommRingData) (a : R.El) : 0 * a = 0 := by
  have h : 0 * a = 0 * a + 0 * a := by rw [← y_rdistr, add_zero]
  calc 0 * a = (0 * a + 0 * a) - 0 * a := by abel
    _ = 0 * a - 0 * a := by rw [← h]
    _ = 0 := sub_self _

instance y_cr (R : CommRingData) : CommRing R.El where
  __ := y_acg R
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := fun a => by
    show R.mul a R.one = a
    rw [R.mul_comm]; exact R.one_mul a
  left_distrib := R.left_distrib
  right_distrib := y_rdistr R
  zero_mul := y_zero_mul R
  mul_zero := fun a => by
    show R.mul a R.zero = R.zero
    rw [R.mul_comm]; exact y_zero_mul R a
  mul_comm := R.mul_comm

def y_hom {R S : CommRingData} (f : RingHomData R S) : R.El →+* S.El where
  toFun := f.toFun
  map_one' := f.map_one
  map_mul' := f.map_mul
  map_zero' := f.map_zero
  map_add' := f.map_add

theorem y_hom_apply {R S : CommRingData} (f : RingHomData R S) (x : R.El) :
    y_hom f x = f.toFun x := rfl

theorem y_part1a {U : CechCover} (D : DoubleCover U) (i : U.Idx) (s : (D.S i).El) :
    ∃ q : (D.S i).El,
      (D.S i).add ((D.tau i).toFun s) ((D.S i).neg s) = (D.S i).mul q (D.t i) := by
  have hs := D.decomp i s
  generalize D.evenPart i s = a at hs
  generalize D.oddPart i s = b at hs
  subst hs
  refine ⟨-((D.pi i).toFun b + (D.pi i).toFun b), ?_⟩
  show (D.tau i).toFun ((D.pi i).toFun a + (D.pi i).toFun b * D.t i) +
    -((D.pi i).toFun a + (D.pi i).toFun b * D.t i) =
    -((D.pi i).toFun b + (D.pi i).toFun b) * D.t i
  rw [← y_hom_apply (D.tau i), map_add, map_mul, y_hom_apply, y_hom_apply, y_hom_apply,
    D.tau_pi, D.tau_pi, D.tau_t]
  show _ + _ * -(D.t i) + _ = _
  ring

theorem y_part1b {U : CechCover} (D : DoubleCover U) (i : U.Idx) :
    doubleCoverNorm D i (D.t i) = (U.R i).neg (D.e i) := by
  have h1 := D.decomp i (D.t i)
  have h2 : D.t i = (D.S i).add ((D.pi i).toFun (U.R i).zero)
      ((D.S i).mul ((D.pi i).toFun (U.R i).one) (D.t i)) := by
    rw [(D.pi i).map_zero, (D.pi i).map_one]
    show D.t i = 0 + 1 * D.t i
    ring
  obtain ⟨ha, hb⟩ := D.decomp_unique i _ _ _ _ (h1.symm.trans h2)
  show (U.R i).add ((U.R i).mul (D.evenPart i (D.t i)) (D.evenPart i (D.t i)))
    ((U.R i).neg ((U.R i).mul ((U.R i).mul (D.oddPart i (D.t i)) (D.oddPart i (D.t i))) (D.e i))) = _
  rw [ha, hb]
  show (0 : (U.R i).El) * 0 + -(1 * 1 * D.e i) = -D.e i
  ring

theorem y_cocycle {U : CechCover} (D : DoubleCover U) (i j k : U.Idx) :
    (U.R3 i j k).mul ((U.res12 i j k).toFun (D.tTrans i j).val)
                     ((U.res23 i j k).toFun (D.tTrans j k).val) =
      (U.res13 i j k).toFun (D.tTrans i k).val := by
  apply D.pi3_inj
  apply D.t_nzd3
  have hR : (D.sRes13 i j k).toFun ((D.sResL i k).toFun (D.t i)) =
      (D.S3 i j k).mul ((D.pi3 i j k).toFun ((U.res13 i j k).toFun (D.tTrans i k).val))
        ((D.sRes13 i j k).toFun ((D.sResR i k).toFun (D.t k))) := by
    rw [D.t_glue i k, (D.sRes13 i j k).map_mul, D.pi3_compat13]
  have hL : (D.sRes13 i j k).toFun ((D.sResL i k).toFun (D.t i)) =
      (D.S3 i j k).mul ((D.pi3 i j k).toFun ((U.R3 i j k).mul ((U.res12 i j k).toFun (D.tTrans i j).val)
                     ((U.res23 i j k).toFun (D.tTrans j k).val)))
        ((D.sRes13 i j k).toFun ((D.sResR i k).toFun (D.t k))) := by
    rw [← D.s_compatL, D.t_glue i j, (D.sRes12 i j k).map_mul, D.pi3_compat12, D.s_compatM,
      D.t_glue j k, (D.sRes23 i j k).map_mul, D.pi3_compat23, D.s_compatR, (D.pi3 i j k).map_mul,
      (D.S3 i j k).mul_assoc]
  rw [(D.S3 i j k).mul_comm _ ((D.pi3 i j k).toFun _), ← hL,
    (D.S3 i j k).mul_comm _ ((D.pi3 i j k).toFun _), ← hR]

def y_F {U : CechCover} (D : DoubleCover U) : CechPic U :=
  Quot.mk _ { g := D.tTrans, cocycle := y_cocycle D }

theorem y_FF {U : CechCover} (D : DoubleCover U) :
    picMul U (y_F D) (y_F D) = divClass U (branchDiv D) := rfl

theorem y_part2 (R : CommRingData) (inv2 b c : R.El)
    (hinv : R.mul (R.add R.one R.one) inv2 = R.one) :
      let w : R.El × R.El := (b, R.add R.one R.one)
      quadTrace R b w = R.zero ∧
      quadMul R b c w w = (quadDisc R b c, R.zero) ∧
      (∀ p : R.El × R.El, quadTrace R b p = R.zero →
        ∃ r : R.El, p = (R.mul r w.1, R.mul r w.2)) := by
  intro w
  have hinv' : (1 + 1 : R.El) * inv2 = 1 := hinv
  refine ⟨?_, ?_, ?_⟩
  · show (b + b) + -(b * (1 + 1)) = (0 : R.El)
    ring
  · show ((b * b) + -(c * ((1 + 1) * (1 + 1))),
      ((b * (1 + 1)) + ((1 + 1) * b)) + -(b * ((1 + 1) * (1 + 1)))) =
      ((b * b) + -(((1 + 1) + (1 + 1)) * c), (0 : R.El))
    ext
    · show (b * b) + -(c * ((1 + 1) * (1 + 1))) = (b * b) + -(((1 + 1) + (1 + 1)) * c)
      ring
    · show ((b * (1 + 1)) + ((1 + 1) * b)) + -(b * ((1 + 1) * (1 + 1))) = (0 : R.El)
      ring
  · intro p hp
    have hp' : (p.1 + p.1) + -(b * p.2) = 0 := hp
    refine ⟨p.2 * inv2, ?_⟩
    ext
    · show p.1 = p.2 * inv2 * b
      linear_combination inv2 * hp' - p.1 * hinv'
    · show p.2 = p.2 * inv2 * (1 + 1)
      linear_combination (-p.2) * hinv'

end OMA.S_mo_302384
namespace OMA.S_mo_302384

theorem y_sumFin3 (n : ℕ) (f : ℕ → Fin 3) : sumFin3 n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rw [Finset.sum_range_zero]; rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem y_mulcoeff (p q : RawPoly2) (m : ℕ) (n : ℤ) :
    (rawPoly2Mul p q).coeff m n = ∑ a ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (2 * p.bound + 1),
      p.coeff a (-(p.bound : ℤ) + k) * q.coeff (m - a) (n - (-(p.bound : ℤ) + k)) := by
  simp only [rawPoly2Mul, sumInt3, y_sumFin3]
  rfl

theorem y_slice (p q : RawPoly2) (n : ℤ) :
    (rawPoly2Mul p q).coeff 0 n = ∑ k ∈ Finset.range (2 * p.bound + 1),
      p.coeff 0 (-(p.bound : ℤ) + k) * q.coeff 0 (n - (-(p.bound : ℤ) + k)) := by
  rw [y_mulcoeff, Finset.sum_range_one]

theorem y_fin3_mul_ne (x y : Fin 3) : x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by
  revert x y; decide

theorem y_zero_out (p : RawPoly2) (m : ℕ) (n : ℤ) (h : m > p.bound ∨ n < -(p.bound : Int) ∨ n > (p.bound : Int)) :
    p.coeff m n = 0 := p.zero_outside m n h

def IsTopR (p : RawPoly2) (i : ℤ) : Prop := p.coeff 0 i ≠ 0 ∧ ∀ n, i < n → p.coeff 0 n = 0

theorem y_top_mul (p q : RawPoly2) (i j : ℤ) (hp : IsTopR p i) (hq : IsTopR q j) :
    IsTopR (rawPoly2Mul p q) (i + j) := by
  have hib : -(p.bound : ℤ) ≤ i ∧ i ≤ p.bound := by
    by_contra hc
    apply hp.1
    apply y_zero_out
    right; omega
  constructor
  · rw [y_slice]
    rw [Finset.sum_eq_single (i + p.bound).toNat]
    · have e1 : -(p.bound : ℤ) + ((i + p.bound).toNat : ℕ) = i := by omega
      rw [e1, show i + j - i = j by ring]
      exact y_fin3_mul_ne _ _ hp.1 hq.1
    · intro k _ hk
      by_cases hb : -(p.bound : ℤ) + k > i
      · rw [hp.2 _ hb, zero_mul]
      · rw [hq.2 _ (by omega), mul_zero]
    · intro hk
      exfalso; apply hk
      rw [Finset.mem_range]; omega
  · intro n hn
    rw [y_slice]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hb : -(p.bound : ℤ) + k > i
    · rw [hp.2 _ hb, zero_mul]
    · rw [hq.2 _ (by omega), mul_zero]

theorem y_top_ex (p : RawPoly2) (h : ∃ n, p.coeff 0 n ≠ 0) : ∃ i, IsTopR p i := by
  classical
  obtain ⟨i, hi, hmax⟩ := Int.exists_greatest_of_bdd (P := fun n => p.coeff 0 n ≠ 0)
    ⟨p.bound, fun z hz => by
      by_contra hc
      exact hz (y_zero_out p 0 z (Or.inr (Or.inr (by omega))))⟩ h
  refine ⟨i, hi, fun n hn => ?_⟩
  by_contra hc
  have := hmax n hc
  omega

theorem y_slice_zero (p q : RawPoly2) (h : ∀ n, p.coeff 0 n = 0) (n : ℤ) :
    (rawPoly2Mul p q).coeff 0 n = 0 := by
  rw [y_slice]
  apply Finset.sum_eq_zero
  intro k _
  rw [h, zero_mul]

def IsTopE (x : Poly2) (i : ℤ) : Prop := poly2Coeff x 0 i ≠ 0 ∧ ∀ n, i < n → poly2Coeff x 0 n = 0

theorem y_topE_mul (x y : Poly2) (i j : ℤ) (hx : IsTopE x i) (hy : IsTopE y j) :
    IsTopE (poly2Ring.mul x y) (i + j) := by
  induction x using Quot.ind with
  | _ p =>
  induction y using Quot.ind with
  | _ q => exact y_top_mul p q i j hx hy

theorem y_one_coeff (n : ℤ) : poly2Coeff poly2Ring.one 0 n = if n = 0 then 1 else 0 := by
  show (if 0 = 0 ∧ n = 0 then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩) = _
  by_cases h : n = 0
  · rw [if_pos ⟨rfl, h⟩, if_pos h]; rfl
  · rw [if_neg (fun h' => h h'.2), if_neg h]; rfl

theorem y_top_one : IsTopE poly2Ring.one 0 := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [y_one_coeff, if_pos rfl]; decide
  · rw [y_one_coeff, if_neg (by omega)]

theorem y_unit_top (x y : Poly2) (h : poly2Ring.mul x y = poly2Ring.one) : ∃ i, IsTopE x i := by
  induction x using Quot.ind with
  | _ p =>
  induction y using Quot.ind with
  | _ q =>
    apply y_top_ex
    by_contra hc
    simp only [not_exists, not_not] at hc
    have h1 : poly2Coeff (poly2Ring.mul (Quot.mk _ p) (Quot.mk _ q)) 0 0 = poly2Coeff poly2Ring.one 0 0 :=
      congrArg (fun z => poly2Coeff z 0 0) h
    have h2 : poly2Coeff poly2Ring.one 0 0 = 1 := by rw [y_one_coeff, if_pos rfl]
    rw [h2] at h1
    have h3 : (rawPoly2Mul p q).coeff 0 0 = 0 := y_slice_zero p q hc 0
    have h4 : (rawPoly2Mul p q).coeff 0 0 = 1 := h1
    rw [h3] at h4
    exact absurd h4 (by decide)

theorem y_top_unique (x : Poly2) (i j : ℤ) (hi : IsTopE x i) (hj : IsTopE x j) : i = j := by
  by_contra hc
  rcases lt_or_gt_of_ne hc with h | h
  · exact hj.1 (hi.2 j h)
  · exact hi.1 (hj.2 i h)

theorem y_nonneg_top (x : Poly2Nonneg) (i : ℤ) (h : IsTopE x.1 i) : 0 ≤ i := by
  by_contra hc
  exact h.1 (x.2 0 i (by omega))

theorem y_glue_top (x : Poly2Nonneg) (i : ℤ) (h : IsTopE (hilb2Glue.toFun x) i) : i ≤ 0 := by
  rcases x with ⟨x, hx⟩
  induction x using Quot.ind with
  | _ p =>
    by_contra hc
    apply h.1
    show p.coeff 0 (2 * ((0 : ℕ) : ℤ) - i) = 0
    exact hx 0 _ (by omega)

theorem y_unitN_top (h : RingUnit poly2NonnegRing) : IsTopE h.val.1 0 := by
  have hm : poly2Ring.mul h.val.1 h.inv.1 = poly2Ring.one := congrArg Subtype.val h.mul_inv
  obtain ⟨i, hi⟩ := y_unit_top _ _ hm
  obtain ⟨j, hj⟩ := y_unit_top h.inv.1 h.val.1 ((poly2Ring.mul_comm _ _).trans hm)
  have h1 := y_topE_mul _ _ i j hi hj
  rw [hm] at h1
  have h2 := y_top_unique _ _ _ h1 y_top_one
  have h3 := y_nonneg_top _ _ hi
  have h4 := y_nonneg_top _ _ hj
  have : i = 0 := by omega
  rw [this] at hi; exact hi

theorem y_unitG_top (h : RingUnit poly2NonnegRing) : IsTopE (hilb2Glue.toFun h.inv) 0 := by
  have hm : poly2Ring.mul (hilb2Glue.toFun h.val) (hilb2Glue.toFun h.inv) = poly2Ring.one := by
    rw [← hilb2Glue.map_mul, h.mul_inv, hilb2Glue.map_one]
  obtain ⟨i, hi⟩ := y_unit_top _ _ hm
  obtain ⟨j, hj⟩ := y_unit_top (hilb2Glue.toFun h.inv) (hilb2Glue.toFun h.val)
    ((poly2Ring.mul_comm _ _).trans hm)
  have h1 := y_topE_mul _ _ i j hi hj
  rw [hm] at h1
  have h2 := y_top_unique _ _ _ h1 y_top_one
  have h3 := y_glue_top _ _ hi
  have h4 := y_glue_top _ _ hj
  have : j = 0 := by omega
  rw [this] at hj; exact hj

end OMA.S_mo_302384
namespace OMA.S_mo_302384

def y_qe (R : CommRingData) (e : R.El) : CommRingData where
  El := R.El × R.El
  zero := (0, 0)
  one := (1, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  neg := fun p => (-p.1, -p.2)
  mul := fun p q => (p.1 * q.1 + e * (p.2 * q.2), p.1 * q.2 + p.2 * q.1)
  add_assoc := fun a b c => by ext <;> dsimp only <;> ring
  add_comm := fun a b => by ext <;> dsimp only <;> ring
  zero_add := fun a => by ext <;> dsimp only <;> ring
  add_left_neg := fun a => by ext <;> dsimp only <;> ring
  mul_assoc := fun a b c => by ext <;> dsimp only <;> ring
  mul_comm := fun a b => by ext <;> dsimp only <;> ring
  one_mul := fun a => by ext <;> dsimp only <;> ring
  left_distrib := fun a b c => by ext <;> dsimp only <;> ring

def y_qh {R S : CommRingData} (f : RingHomData R S) (e : R.El) (e' : S.El) (g : S.El)
    (h : f.toFun e = g * g * e') : RingHomData (y_qe R e) (y_qe S e') where
  toFun := fun p => (f.toFun p.1, f.toFun p.2 * g)
  map_zero := by
    show (f.toFun 0, f.toFun 0 * g) = ((0 : S.El), (0 : S.El))
    rw [← y_hom_apply, map_zero, zero_mul]
  map_one := by
    show (f.toFun 1, f.toFun 0 * g) = ((1 : S.El), (0 : S.El))
    rw [← y_hom_apply, ← y_hom_apply, map_zero, map_one, zero_mul]
  map_add := fun p q => by
    show (f.toFun (p.1 + q.1), f.toFun (p.2 + q.2) * g) =
      (f.toFun p.1 + f.toFun q.1, f.toFun p.2 * g + f.toFun q.2 * g)
    simp only [← y_hom_apply, map_add]
    ext <;> dsimp only <;> ring
  map_mul := fun p q => by
    show (f.toFun (p.1 * q.1 + e * (p.2 * q.2)), f.toFun (p.1 * q.2 + p.2 * q.1) * g) =
      (f.toFun p.1 * f.toFun q.1 + e' * ((f.toFun p.2 * g) * (f.toFun q.2 * g)),
       f.toFun p.1 * (f.toFun q.2 * g) + (f.toFun p.2 * g) * f.toFun q.1)
    have h' : y_hom f e = g * g * e' := h
    simp only [← y_hom_apply, map_add, map_mul, h']
    ext <;> dsimp only <;> ring

theorem y_qh_apply {R S : CommRingData} (f : RingHomData R S) (e : R.El) (e' : S.El) (g : S.El)
    (h : f.toFun e = g * g * e') (p : R.El × R.El) :
    (y_qh f e e' g h).toFun p = (f.toFun p.1, f.toFun p.2 * g) := rfl

def y_inc (R : CommRingData) (e : R.El) : RingHomData R (y_qe R e) where
  toFun := fun a => (a, 0)
  map_zero := rfl
  map_one := rfl
  map_add := fun a b => by
    show (a + b, (0 : R.El)) = (a + b, 0 + 0)
    rw [add_zero]
  map_mul := fun a b => by
    show (a * b, (0 : R.El)) = (a * b + e * (0 * 0), a * 0 + 0 * b)
    ext <;> dsimp only <;> ring

def y_conj (R : CommRingData) (e : R.El) : RingHomData (y_qe R e) (y_qe R e) where
  toFun := fun p => (p.1, -p.2)
  map_zero := by
    show ((0 : R.El), -(0 : R.El)) = (0, 0)
    rw [neg_zero]
  map_one := by
    show ((1 : R.El), -(0 : R.El)) = (1, 0)
    rw [neg_zero]
  map_add := fun a b => by
    show (a.1 + b.1, -(a.2 + b.2)) = (a.1 + b.1, -a.2 + -b.2)
    ext <;> dsimp only <;> ring
  map_mul := fun a b => by
    show (a.1 * b.1 + e * (a.2 * b.2), -(a.1 * b.2 + a.2 * b.1)) =
      (a.1 * b.1 + e * (-a.2 * -b.2), a.1 * -b.2 + -a.2 * b.1)
    ext <;> dsimp only <;> ring

theorem y_map_zero {R S : CommRingData} (f : RingHomData R S) : f.toFun 0 = 0 := f.map_zero
theorem y_map_one {R S : CommRingData} (f : RingHomData R S) : f.toFun 1 = 1 := f.map_one
theorem y_map_mul {R S : CommRingData} (f : RingHomData R S) (a b : R.El) :
    f.toFun (a * b) = f.toFun a * f.toFun b := f.map_mul a b

def y_D (U : CechCover) (e : ∀ i, (U.R i).El) (g : ∀ i j, RingUnit (U.R2 i j))
    (inv2 : ∀ i, (U.R i).El)
    (hglue : ∀ i j, (U.resL i j).toFun (e i) = (g i j).val * (g i j).val * (U.resR i j).toFun (e j))
    (hcoc : ∀ i j k, (U.res12 i j k).toFun (g i j).val * (U.res23 i j k).toFun (g j k).val =
      (U.res13 i j k).toFun (g i k).val)
    (hinv2 : ∀ i, (U.R i).mul ((U.R i).add (U.R i).one (U.R i).one) (inv2 i) = (U.R i).one)
    (hnzd : ∀ i, IsNonZeroDivisor (U.R i) (e i))
    (hnzd3 : ∀ i j k, IsNonZeroDivisor (U.R3 i j k) ((U.res13 i j k).toFun ((U.resR i k).toFun (e k)))) :
    DoubleCover U where
  S i := y_qe (U.R i) (e i)
  S2 i j := y_qe (U.R2 i j) ((U.resR i j).toFun (e j))
  S3 i j k := y_qe (U.R3 i j k) ((U.res13 i j k).toFun ((U.resR i k).toFun (e k)))
  pi i := y_inc _ _
  pi2 i j := y_inc _ _
  pi3 i j k := y_inc _ _
  sResL i j := y_qh (U.resL i j) _ _ (g i j).val (hglue i j)
  sResR i j := y_qh (U.resR i j) _ _ 1 (by rw [one_mul, one_mul])
  sRes12 i j k := y_qh (U.res12 i j k) _ _ ((U.res23 i j k).toFun (g j k).val) (by
    rw [U.compatM, hglue j k, y_map_mul, y_map_mul, U.compatR])
  sRes23 i j k := y_qh (U.res23 i j k) _ _ 1 (by rw [one_mul, one_mul, U.compatR])
  sRes13 i j k := y_qh (U.res13 i j k) _ _ 1 (by rw [one_mul, one_mul])
  pi_compatL i j x := by
    show ((U.resL i j).toFun x, (U.resL i j).toFun 0 * (g i j).val) = ((U.resL i j).toFun x, 0)
    rw [y_map_zero, zero_mul]
  pi_compatR i j x := by
    show ((U.resR i j).toFun x, (U.resR i j).toFun 0 * 1) = ((U.resR i j).toFun x, 0)
    rw [y_map_zero, zero_mul]
  s_compatL i j k x := by
    show ((U.res12 i j k).toFun ((U.resL i j).toFun x.1),
        (U.res12 i j k).toFun ((U.resL i j).toFun x.2 * (g i j).val) * (U.res23 i j k).toFun (g j k).val) =
      ((U.res13 i j k).toFun ((U.resL i k).toFun x.1),
        (U.res13 i j k).toFun ((U.resL i k).toFun x.2 * (g i k).val) * 1)
    rw [U.compatL, y_map_mul, U.compatL, mul_assoc, hcoc, y_map_mul, mul_one]
  s_compatM i j k x := by
    show ((U.res12 i j k).toFun ((U.resR i j).toFun x.1),
        (U.res12 i j k).toFun ((U.resR i j).toFun x.2 * 1) * (U.res23 i j k).toFun (g j k).val) =
      ((U.res23 i j k).toFun ((U.resL j k).toFun x.1),
        (U.res23 i j k).toFun ((U.resL j k).toFun x.2 * (g j k).val) * 1)
    rw [U.compatM, mul_one, U.compatM, y_map_mul, mul_one]
  s_compatR i j k x := by
    show ((U.res23 i j k).toFun ((U.resR j k).toFun x.1),
        (U.res23 i j k).toFun ((U.resR j k).toFun x.2 * 1) * 1) =
      ((U.res13 i j k).toFun ((U.resR i k).toFun x.1),
        (U.res13 i j k).toFun ((U.resR i k).toFun x.2 * 1) * 1)
    simp only [mul_one, U.compatR]
  inv2 := inv2
  two_inv2 := hinv2
  tau i := y_conj _ _
  tau_involution i x := by
    show (x.1, - -x.2) = x
    rw [neg_neg]; rfl
  tau_pi i a := by
    show (a, -(0 : (U.R i).El)) = (a, 0)
    rw [neg_zero]
  t i := (0, 1)
  tau_t i := by
    show ((0 : (U.R i).El), -(1 : (U.R i).El)) = (-0, -1)
    rw [neg_zero]
  e := e
  t_sq i := by
    show ((0 : (U.R i).El) * 0 + e i * (1 * 1), (0 : (U.R i).El) * 1 + 1 * 0) = (e i, 0)
    ext <;> dsimp only <;> ring
  e_nzd := hnzd
  e_nzd3 := hnzd3
  t_nzd3 i j k := by
    intro x y hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    change (U.res13 i j k).toFun ((U.resR i k).toFun 0) * x.1 +
        (U.res13 i j k).toFun ((U.resR i k).toFun (e k)) *
          ((U.res13 i j k).toFun ((U.resR i k).toFun 1 * 1) * 1 * x.2) =
      (U.res13 i j k).toFun ((U.resR i k).toFun 0) * y.1 +
        (U.res13 i j k).toFun ((U.resR i k).toFun (e k)) *
          ((U.res13 i j k).toFun ((U.resR i k).toFun 1 * 1) * 1 * y.2) at h1
    change (U.res13 i j k).toFun ((U.resR i k).toFun 0) * x.2 +
        (U.res13 i j k).toFun ((U.resR i k).toFun 1 * 1) * 1 * x.1 =
      (U.res13 i j k).toFun ((U.resR i k).toFun 0) * y.2 +
        (U.res13 i j k).toFun ((U.resR i k).toFun 1 * 1) * 1 * y.1 at h2
    simp only [y_map_zero, y_map_one, mul_one, one_mul, zero_mul, zero_add] at h1 h2
    exact Prod.ext h2 (hnzd3 i j k _ _ h1)
  pi3_inj i j k x y h := congrArg Prod.fst h
  pi3_compat12 i j k x := by
    show ((U.res12 i j k).toFun x, (U.res12 i j k).toFun 0 * (U.res23 i j k).toFun (g j k).val) =
      ((U.res12 i j k).toFun x, 0)
    rw [y_map_zero, zero_mul]
  pi3_compat23 i j k x := by
    show ((U.res23 i j k).toFun x, (U.res23 i j k).toFun 0 * 1) = ((U.res23 i j k).toFun x, 0)
    rw [y_map_zero, zero_mul]
  pi3_compat13 i j k x := by
    show ((U.res13 i j k).toFun x, (U.res13 i j k).toFun 0 * 1) = ((U.res13 i j k).toFun x, 0)
    rw [y_map_zero, zero_mul]
  pi2_inj i j x y h := congrArg Prod.fst h
  evenPart i s := s.1
  oddPart i s := s.2
  decomp i s := by
    show s = (s.1 + (s.2 * 0 + e i * (0 * 1)), 0 + (s.2 * 1 + 0 * 0))
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  decomp_unique i a b a' b' h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change a + (b * 0 + e i * (0 * 1)) = a' + (b' * 0 + e i * (0 * 1)) at h1
    change 0 + (b * 1 + 0 * 0) = 0 + (b' * 1 + 0 * 0) at h2
    constructor
    · simpa using h1
    · simpa using h2
  tTrans := g
  t_glue i j := by
    show ((U.resL i j).toFun 0, (U.resL i j).toFun 1 * (g i j).val) =
      ((g i j).val * (U.resR i j).toFun 0 + (U.resR i j).toFun (e j) * (0 * ((U.resR i j).toFun 1 * 1)),
       (g i j).val * ((U.resR i j).toFun 1 * 1) + 0 * (U.resR i j).toFun 0)
    rw [y_map_zero, y_map_zero, y_map_one, y_map_one]
    ext <;> dsimp only <;> ring

end OMA.S_mo_302384
namespace OMA.S_mo_302384

def y_mono (n0 : ℤ) : RawPoly2 where
  coeff m n := if m = 0 ∧ n = n0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  bound := n0.natAbs
  zero_outside m n h := by rw [if_neg (by omega)]

def y_L (n0 : ℤ) : poly2Ring.El := Quot.mk _ (y_mono n0)

theorem y_L_mul (a b : ℤ) : poly2Ring.mul (y_L a) (y_L b) = y_L (a + b) := by
  apply Quot.sound
  funext m n
  show (rawPoly2Mul (y_mono a) (y_mono b)).coeff m n = (y_mono (a + b)).coeff m n
  rw [y_mulcoeff, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single (a + (a.natAbs : ℤ)).toNat]
    · have e1 : -((y_mono a).bound : ℤ) + (((a + (a.natAbs : ℤ)).toNat : ℕ) : ℤ) = a := by
        show -((a.natAbs : ℕ) : ℤ) + _ = a
        omega
      rw [e1]
      show (if (0 : ℕ) = 0 ∧ a = a then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩) *
        (if m - 0 = 0 ∧ n - a = b then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩) =
        (if m = 0 ∧ n = a + b then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩)
      rw [if_pos ⟨rfl, rfl⟩]
      by_cases h : m = 0 ∧ n = a + b
      · rw [if_pos (by omega), if_pos h]; rfl
      · rw [if_neg (by omega), if_neg h]; rfl
    · intro k _ hk
      show (if (0 : ℕ) = 0 ∧ -((a.natAbs : ℕ) : ℤ) + (k : ℤ) = a then (⟨1, by decide⟩ : Fin 3)
        else ⟨0, by decide⟩) * _ = 0
      rw [if_neg (by omega)]; exact zero_mul _
    · intro hk
      exfalso; apply hk
      rw [Finset.mem_range]
      show _ < 2 * a.natAbs + 1
      omega
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro k _
    show (if c = 0 ∧ _ then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩) * _ = 0
    rw [if_neg (by omega)]; exact zero_mul _
  · intro h; exfalso; apply h; simp

theorem y_L_zero : y_L 0 = poly2Ring.one := by
  apply Quot.sound
  funext m n
  rfl

theorem y_top_L (k : ℤ) : IsTopE (y_L k) k := by
  refine ⟨?_, fun n hn => ?_⟩
  · show (if (0 : ℕ) = 0 ∧ k = k then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩) ≠ 0
    rw [if_pos ⟨rfl, rfl⟩]; decide
  · show (if (0 : ℕ) = 0 ∧ n = k then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩) = 0
    rw [if_neg (by omega)]; rfl

def y_N2 : poly2NonnegRing.El := ⟨y_L 2, fun m n hn => by
  show (if m = 0 ∧ n = 2 then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩) = ⟨0, by decide⟩
  rw [if_neg (by omega)]⟩

theorem y_nzd_of_unit (R : CommRingData) (a b : R.El) (h : b * a = 1) : IsNonZeroDivisor R a := by
  intro x y hxy
  have hxy' : a * x = a * y := hxy
  calc x = b * a * x := by rw [h, one_mul]
    _ = b * a * y := by rw [mul_assoc, hxy', ← mul_assoc]
    _ = y := by rw [h, one_mul]

theorem y_nzdL : IsNonZeroDivisor poly2Ring (y_L 2) := by
  apply y_nzd_of_unit poly2Ring _ (y_L (-2))
  show poly2Ring.mul (y_L (-2)) (y_L 2) = poly2Ring.one
  rw [y_L_mul]; exact y_L_zero

theorem y_nzdN : IsNonZeroDivisor poly2NonnegRing y_N2 := by
  intro x y hxy
  apply Subtype.ext
  exact y_nzdL x.1 y.1 (congrArg Subtype.val hxy)

theorem y_nzd_one (R : CommRingData) (a : R.El) (h : a = R.one) : IsNonZeroDivisor R a := by
  intro x y hxy
  have hxy' : a * x = a * y := hxy
  rw [h] at hxy'
  have h1 : (R.one : R.El) = 1 := rfl
  rw [h1, one_mul, one_mul] at hxy'
  exact hxy'

theorem y_three : poly2Ring.add (poly2Ring.add poly2Ring.one poly2Ring.one) poly2Ring.one = poly2Ring.zero := by
  apply Quot.sound
  funext m n
  show (⟨((((if m = 0 ∧ n = 0 then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩).val +
      (if m = 0 ∧ n = 0 then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩).val) % 3) +
      (if m = 0 ∧ n = 0 then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩).val) % 3,
        Nat.mod_lt _ (by decide)⟩ : Fin 3) = ⟨0, by decide⟩
  split_ifs <;> rfl

theorem y_three' : (1 + 1 + 1 : poly2NonnegRing.El) = 0 := Subtype.ext y_three

def y_e (i : Fin 2) : (hilb2Cover.R i).El := if i.val = 0 then y_N2 else poly2NonnegRing.one

def y_g : ∀ i j : Fin 2, RingUnit (hilb2Cover.R2 i j)
  | 0, 0 => unitOne _
  | 1, 1 => unitOne _
  | 0, 1 => ⟨y_L 1, y_L (-1), by
      show poly2Ring.mul (y_L 1) (y_L (-1)) = poly2Ring.one
      rw [y_L_mul]; exact y_L_zero⟩
  | 1, 0 => ⟨y_L (-1), y_L 1, by
      show poly2Ring.mul (y_L (-1)) (y_L 1) = poly2Ring.one
      rw [y_L_mul]; exact y_L_zero⟩

theorem y_hglue : ∀ i j : Fin 2, (hilb2Cover.resL i j).toFun (y_e i) =
    (y_g i j).val * (y_g i j).val * (hilb2Cover.resR i j).toFun (y_e j)
  | 0, 0 => by
    show y_N2 = poly2NonnegRing.mul (poly2NonnegRing.mul poly2NonnegRing.one poly2NonnegRing.one) y_N2
    rw [poly2NonnegRing.one_mul, poly2NonnegRing.one_mul]
  | 1, 1 => by
    show poly2NonnegRing.one = poly2NonnegRing.mul (poly2NonnegRing.mul poly2NonnegRing.one
      poly2NonnegRing.one) poly2NonnegRing.one
    rw [poly2NonnegRing.one_mul, poly2NonnegRing.one_mul]
  | 0, 1 => by
    show y_L 2 = poly2Ring.mul (poly2Ring.mul (y_L 1) (y_L 1)) (hilb2Glue.toFun poly2NonnegRing.one)
    rw [hilb2Glue.map_one, poly2Ring.mul_comm, poly2Ring.one_mul, y_L_mul]
    norm_num
  | 1, 0 => by
    show hilb2Glue.toFun poly2NonnegRing.one = poly2Ring.mul (poly2Ring.mul (y_L (-1)) (y_L (-1))) (y_L 2)
    rw [hilb2Glue.map_one, y_L_mul, y_L_mul]
    exact y_L_zero.symm

theorem y_hcoc : ∀ i j k : Fin 2, (hilb2Cover.res12 i j k).toFun (y_g i j).val *
    (hilb2Cover.res23 i j k).toFun (y_g j k).val = (hilb2Cover.res13 i j k).toFun (y_g i k).val
  | 0, 0, 0 => by
    show poly2NonnegRing.mul poly2NonnegRing.one poly2NonnegRing.one = poly2NonnegRing.one
    rw [poly2NonnegRing.one_mul]
  | 1, 1, 1 => by
    show poly2NonnegRing.mul poly2NonnegRing.one poly2NonnegRing.one = poly2NonnegRing.one
    rw [poly2NonnegRing.one_mul]
  | 0, 0, 1 => by
    show poly2Ring.mul (poly2Incl.toFun poly2NonnegRing.one) (y_L 1) = y_L 1
    rw [poly2Incl.map_one, poly2Ring.one_mul]
  | 0, 1, 0 => by
    show poly2Ring.mul (y_L 1) (y_L (-1)) = poly2Incl.toFun poly2NonnegRing.one
    rw [poly2Incl.map_one, y_L_mul]; exact y_L_zero
  | 0, 1, 1 => by
    show poly2Ring.mul (y_L 1) (hilb2Glue.toFun poly2NonnegRing.one) = y_L 1
    rw [hilb2Glue.map_one, poly2Ring.mul_comm, poly2Ring.one_mul]
  | 1, 0, 0 => by
    show poly2Ring.mul (y_L (-1)) (poly2Incl.toFun poly2NonnegRing.one) = y_L (-1)
    rw [poly2Incl.map_one, poly2Ring.mul_comm, poly2Ring.one_mul]
  | 1, 0, 1 => by
    show poly2Ring.mul (y_L (-1)) (y_L 1) = hilb2Glue.toFun poly2NonnegRing.one
    rw [hilb2Glue.map_one, y_L_mul]; exact y_L_zero
  | 1, 1, 0 => by
    show poly2Ring.mul (hilb2Glue.toFun poly2NonnegRing.one) (y_L (-1)) = y_L (-1)
    rw [hilb2Glue.map_one, poly2Ring.one_mul]

theorem y_hinv2 (i : Fin 2) : (hilb2Cover.R i).mul ((hilb2Cover.R i).add (hilb2Cover.R i).one
    (hilb2Cover.R i).one) ((1 + 1 : poly2NonnegRing.El)) = (hilb2Cover.R i).one := by
  show ((1 + 1) * (1 + 1) : poly2NonnegRing.El) = 1
  linear_combination y_three'

theorem y_hnzd : ∀ i : Fin 2, IsNonZeroDivisor (hilb2Cover.R i) (y_e i)
  | 0 => y_nzdN
  | 1 => y_nzd_one _ _ rfl

theorem y_hnzd3 : ∀ i j k : Fin 2, IsNonZeroDivisor (hilb2Cover.R3 i j k)
    ((hilb2Cover.res13 i j k).toFun ((hilb2Cover.resR i k).toFun (y_e k)))
  | i, j, 1 => y_nzd_one _ _ (by
      rw [show y_e 1 = (hilb2Cover.R (1 : Fin 2)).one from rfl, (hilb2Cover.resR i (1 : Fin 2)).map_one,
        (hilb2Cover.res13 i j (1 : Fin 2)).map_one])
  | 0, 0, 0 => y_nzdN
  | 0, 1, 0 => y_nzdL
  | 1, 0, 0 => y_nzdL
  | 1, 1, 0 => y_nzdL

def y_Dc : DoubleCover hilb2Cover :=
  y_D hilb2Cover y_e y_g (fun _ => (1 + 1 : poly2NonnegRing.El)) y_hglue y_hcoc y_hinv2 y_hnzd y_hnzd3

end OMA.S_mo_302384
namespace OMA.S_mo_302384

theorem y_cyc_top (c : CechCocycle hilb2Cover) : ∃ i, IsTopE (c.g (0 : Fin 2) (1 : Fin 2)).val i :=
  y_unit_top (c.g (0 : Fin 2) (1 : Fin 2)).val (c.g (0 : Fin 2) (1 : Fin 2)).inv (c.g (0 : Fin 2) (1 : Fin 2)).mul_inv

noncomputable def y_I (c : CechCocycle hilb2Cover) : ℤ := Classical.choose (y_cyc_top c)

theorem y_I_spec (c : CechCocycle hilb2Cover) : IsTopE (c.g (0 : Fin 2) (1 : Fin 2)).val (y_I c) :=
  Classical.choose_spec (y_cyc_top c)

theorem y_I_wd (c1 c2 : CechCocycle hilb2Cover) (h : CechRel hilb2Cover c1 c2) : y_I c1 = y_I c2 := by
  obtain ⟨h, hh⟩ := h
  have e := hh (0 : Fin 2) (1 : Fin 2)
  change (c1.g (0 : Fin 2) (1 : Fin 2)).val = poly2Ring.mul (poly2Ring.mul (h (0 : Fin 2)).val.1 (c2.g (0 : Fin 2) (1 : Fin 2)).val)
    (hilb2Glue.toFun (h (1 : Fin 2)).inv) at e
  have t := y_topE_mul _ _ _ _ (y_topE_mul _ _ _ _ (y_unitN_top (h (0 : Fin 2))) (y_I_spec c2)) (y_unitG_top (h (1 : Fin 2)))
  rw [← e] at t
  have := y_top_unique _ _ _ (y_I_spec c1) t
  omega

theorem y_I_ne (c : CechCocycle hilb2Cover) (k : ℤ) (hk : k ≠ 0) (htop : IsTopE (c.g (0 : Fin 2) (1 : Fin 2)).val k) :
    Quot.mk (CechRel hilb2Cover) c ≠ picOne hilb2Cover := by
  intro h
  obtain ⟨c0, hc0, ht0⟩ : ∃ c0 : CechCocycle hilb2Cover, picOne hilb2Cover = Quot.mk _ c0 ∧
      IsTopE (c0.g (0 : Fin 2) (1 : Fin 2)).val 0 := ⟨_, rfl, y_top_one⟩
  rw [hc0] at h
  have h1 : y_I c = y_I c0 := congrArg (Quot.lift y_I y_I_wd) h
  have h2 := y_top_unique _ _ _ (y_I_spec c) htop
  have h3 := y_top_unique _ _ _ (y_I_spec c0) ht0
  exact hk (h2 ▸ h1.trans h3)

theorem y_part3 : ∃ (D : DoubleCover hilb2Cover) (F : CechPic hilb2Cover),
      picMul hilb2Cover F F = divClass hilb2Cover (branchDiv D) ∧
      F ≠ picOne hilb2Cover ∧
      divClass hilb2Cover (branchDiv D) ≠ picOne hilb2Cover := by
  refine ⟨y_Dc, y_F y_Dc, y_FF y_Dc, ?_, ?_⟩
  · exact y_I_ne _ 1 one_ne_zero (y_top_L 1)
  · have t := y_topE_mul _ _ _ _ (y_top_L 1) (y_top_L 1)
    exact y_I_ne _ (1 + 1) (by norm_num) t

end OMA.S_mo_302384

theorem OMA.solution : type_of% @OMA.S_mo_302384.main :=
  ⟨fun _ D => ⟨fun i s => OMA.S_mo_302384.y_part1a D i s, fun i => OMA.S_mo_302384.y_part1b D i,
      ⟨OMA.S_mo_302384.y_F D, OMA.S_mo_302384.y_FF D⟩⟩,
    fun R inv2 b c h => OMA.S_mo_302384.y_part2 R inv2 b c h, OMA.S_mo_302384.y_part3⟩
