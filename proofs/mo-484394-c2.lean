import OMAStatements.S_mo_484394_c2
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Exact.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_484394_c2
open LaurentPolynomial
open scoped RatFunc
variable {p : ℕ} [Fact p.Prime]

private lemma splitLaurent (z : L p) :
    ∃ u v : P p, z = u.toLaurent - invert v.toLaurent := by
  induction z using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
    obtain ⟨u,v,rfl⟩ := hx
    obtain ⟨a,b,rfl⟩ := hy
    exact ⟨u+a,v+b,by simp only [map_add]; abel⟩
  | C_mul_T n c =>
    by_cases hn : 0 ≤ n
    · exact ⟨Polynomial.monomial n.toNat c,0,by simp [Int.toNat_of_nonneg hn]⟩
    · exact ⟨0,-Polynomial.monomial (-n).toNat c,by
        simp [Int.toNat_of_nonneg (show 0 ≤ -n by omega)]⟩

private lemma common (x y : P p) (e : x.toLaurent = invert y.toLaurent) :
    ∃ a : ZMod p, x = Polynomial.C a ∧ y = Polynomial.C a := by
  have H (g : P p) : ∃ a : ZMod p, trunc (invert g.toLaurent) = Polynomial.C a := by
    induction g using Polynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨s,hs⟩ := ha
      obtain ⟨t,ht⟩ := hb
      exact ⟨s+t,by simp only [map_add,hs,ht]⟩
    | monomial n a =>
      cases n with
      | zero => exact ⟨a,by rw [Polynomial.toLaurent_C_mul_T,map_mul,invert_C,invert_T,Int.ofNat_zero,neg_zero,T_zero,mul_one,← Polynomial.toLaurent_C,Polynomial.trunc_toLaurent]⟩
      | succ n => exact ⟨0,by simp [trunc_C_mul_T]; intro h; omega⟩
  obtain ⟨a,ha⟩ := H y
  rw [← e,Polynomial.trunc_toLaurent] at ha
  refine ⟨a,ha,Polynomial.toLaurent_injective ?_⟩
  rw [ha,Polynomial.toLaurent_C] at e
  rw [← involutive_invert y.toLaurent,← e,invert_C,Polynomial.toLaurent_C]

private lemma cech (p : ℕ) [Fact p.Prime] : Function.Exact (d₀ p) (d₁ p) := by
  have : CharP (L p) p := charP_of_injective_ringHom (C : ZMod p →+* L p).injective p
  rintro ⟨x,y,z⟩
  constructor
  · change x.toLaurent - invert y.toLaurent - z^p = 0 → _
    obtain ⟨u,v,rfl⟩ := splitLaurent z
    intro h
    rw [sub_pow_char] at h
    have hx : (x-u^p).toLaurent = invert (y-v^p).toLaurent := by
      simp only [map_sub,map_pow]
      linear_combination (norm := abel) h
    obtain ⟨a,ha,hb⟩ := common _ _ hx
    refine ⟨(u + Polynomial.C a,v + Polynomial.C a),?_⟩
    change ((u + Polynomial.C a)^p,(v + Polynomial.C a)^p,
      (u + Polynomial.C a).toLaurent - invert (v + Polynomial.C a).toLaurent) = _
    rw [add_pow_char,add_pow_char,← map_pow,ZMod.pow_card,
      add_comm,← sub_eq_iff_eq_add.mp ha,add_comm (v^p),← sub_eq_iff_eq_add.mp hb]
    simp
  · rintro ⟨⟨u,v⟩,h⟩
    rw [← h]
    change (u^p).toLaurent - invert (v^p).toLaurent -
      (u.toLaurent - invert v.toLaurent)^p = 0
    rw [map_pow,map_pow,map_pow,sub_pow_char,sub_self]

private lemma polyPower (f : P p) (y : LaurentSeries (ZMod p))
    (hy : y^p = algebraMap (P p) _ f) : ∃ g : P p, g^p = f := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (PowerSeries (ZMod p)) y
  have b0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have H : a^p = (f : PowerSeries (ZMod p)) * b^p := by
    apply IsFractionRing.injective (PowerSeries (ZMod p)) (LaurentSeries (ZMod p))
    rw [map_mul,map_pow,map_pow]
    rw [← e,div_pow] at hy
    have hne := (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries (ZMod p))
      (LaurentSeries (ZMod p)))).mpr b0
    rw [div_eq_iff (pow_ne_zero p hne)] at hy
    rw [hy]
    rfl
  have : CharP (PowerSeries (ZMod p)) p := charP_of_injective_ringHom (PowerSeries.C : ZMod p →+* PowerSeries (ZMod p)).injective p
  have hd := congrArg (PowerSeries.derivative (ZMod p)) H
  rw [Derivation.leibniz,PowerSeries.derivative_pow,PowerSeries.derivative_pow,
    CharP.cast_eq_zero (PowerSeries (ZMod p)) p,zero_mul,zero_mul,zero_mul,zero_mul,smul_zero,
    zero_add,smul_eq_mul,PowerSeries.derivative_coe] at hd
  have hdf := Polynomial.coe_eq_zero_iff.mp
    ((mul_eq_zero.mp hd.symm).resolve_left (pow_ne_zero _ b0))
  refine ⟨Polynomial.contract p f,?_⟩
  rw [← Polynomial.map_frobenius_expand p,Polynomial.expand_contract p hdf
    (Fact.out : p.Prime).ne_zero,ZMod.frobenius_zmod,Polynomial.map_id]

private lemma ratPower (f : RatFunc (ZMod p)) (y : LaurentSeries (ZMod p))
    (hy : y^p = algebraMap _ _ f) : ∃ g : RatFunc (ZMod p), g^p = f := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (P p) f
  let i := algebraMap (P p) (RatFunc (ZMod p))
  let j := algebraMap (RatFunc (ZMod p)) (LaurentSeries (ZMod p))
  have b0 : i b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (P p)
    (RatFunc (ZMod p)))).mpr (nonZeroDivisors.ne_zero hb)
  have he : f * i b = i a := (div_eq_iff b0).mp e |>.symm
  have hp := (Fact.out : p.Prime).pos
  have h : f * i b^p = i (a * b^(p-1)) := by
    rw [map_mul,map_pow,← he,mul_assoc,← pow_succ',Nat.sub_add_cancel hp]
  obtain ⟨g,hg⟩ := polyPower (a*b^(p-1)) (y * j (i b)) (by
    change y^p = j f at hy
    rw [mul_pow,hy,← map_pow,← map_mul,h]
    exact (IsScalarTower.algebraMap_apply (P p) (RatFunc (ZMod p))
      (LaurentSeries (ZMod p)) _).symm)
  refine ⟨i g / i b,?_⟩
  rw [div_pow,← map_pow,hg,div_eq_iff (pow_ne_zero _ b0),h]

theorem OMA.solution : type_of% @OMA.S_mo_484394_c2.main := by
  intro p _
  have ha : Subsingleton (Alpha p) := by
    have hz (x : Alpha p) : x = 0 := by
      induction x using QuotientAddGroup.induction_on with
      | H y =>
        rw [QuotientAddGroup.eq_zero_iff]
        exact (cech p y.val).mp y.property
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  refine ⟨?_,cech p,ha,?_⟩
  · intro f
    constructor
    · rintro ⟨y,hy⟩
      exact ratPower _ y hy
    · rintro ⟨x,rfl⟩
      exact ⟨_,(map_pow _ _ _).symm⟩
  · intro M W D _ _ _ i q k loc h lift
    have hm (m : M) : m = 0 := by
      obtain ⟨a,rfl⟩ := (h m).mp (ha.elim _ _)
      rw [ha.elim a 0,map_zero]
    refine ⟨⟨fun m n => (hm m).trans (hm n).symm⟩,?_⟩
    intro x hx px
    obtain ⟨m,rfl⟩ := lift x hx px
    rw [hm m,map_zero]
