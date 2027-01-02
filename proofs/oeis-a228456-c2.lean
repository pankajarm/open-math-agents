import OMAStatements.S_oeis_a228456_c2
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open OMA.S_oeis_a228456_c2 Finset
namespace Triangular
noncomputable section
open Polynomial
variable {R : Type} [CommRing R]

lemma linear (a u : R) (n k : ℕ) :
    ((C a * X + C u)^n).coeff k =
      (n.choose k:R) * a^k * u^(n-k) := by
  rw [add_pow,finsetSum_coeff]
  simp only [mul_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp;ring
  · intro j _ h
    simp [h.symm]
  · intro h
    simp only [mem_range] at h
    simp [Nat.choose_eq_zero_of_lt (show n < k by omega)]

lemma catNat (j : ℕ) (hj : 1 ≤ j) :
    (2*j).choose j = catalan j + (2*j).choose (j-1) := by
  have hc := succ_mul_catalan_eq_centralBinom j
  rw [Nat.centralBinom_eq_two_mul_choose] at hc
  have hs := Nat.choose_succ_right_eq (2*j) j
  rw [show 2*j-j=j by omega] at hs
  rw [show j-1=2*j-(j+1) by omega,Nat.choose_symm (by omega : j+1 ≤ 2*j)]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < j+1 by omega)
  rw [mul_add,hc,mul_comm (j+1) ((2*j).choose (j+1)),hs]
  ring

lemma catC (k : ℕ) :
    ((1-X)*(X+1)^(2*k) : R[X]).coeff k = (catalan k:R) := by
  cases k with
  | zero => simp
  | succ n =>
    rw [sub_mul,one_mul,coeff_sub,coeff_X_mul,coeff_X_add_one_pow,coeff_X_add_one_pow]
    rw [catNat (n+1) (by omega)]
    simp

def base (R : Type) [CommRing R] : R[X][X] :=
  (C (X+1) * X + C X) * (X + C (X+1))
def diag (k : ℕ) (P : R[X][X]) := ((1-X) * P.coeff k).coeff k

lemma moment (R : Type) [CommRing R] (n : ℕ) :
    diag n ((base R)^n) = (b n : R) := by
  unfold base diag
  rw [mul_pow,coeff_mul (R:=R[X]), Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((C (X+1) * X + C X : R[X][X])^n).coeff i * ((X+C (X+1) : R[X][X])^n).coeff j),
    Finset.mul_sum,finsetSum_coeff,b, Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [linear,coeff_X_add_C_pow,Nat.sub_sub_self h,Nat.choose_symm h]
  have e : (1-X) * ( ((n.choose k : R[X]) * (X+1)^k * X^(n-k)) *
        ((X+1)^k * (n.choose k : R[X]))) =
      C ((n.choose k : R)^2) * (((1-X)*(X+1)^(2*k)) * X^(n-k)) := by
    rw [map_pow,map_natCast,two_mul,pow_add]
    ring
  rw [e,coeff_C_mul,coeff_mul_X_pow', if_pos (by omega : n-k ≤ n),
    Nat.sub_sub_self h, catC]
  push_cast
  rfl

def pair (R : Type) [CommRing R] : R[X][X] := C X * X

lemma diag_pair (k j : ℕ) (P : R[X][X]) :
    diag (k+j) (P * pair R ^ j) = diag k P := by
  unfold diag pair
  rw [mul_pow,← C_pow,← mul_assoc,coeff_mul_X_pow,coeff_mul_C,
    ← mul_assoc,coeff_mul_X_pow]

lemma diag_sub (n : ℕ) (P Q : R[X][X]) :
    diag n (P-Q) = diag n P - diag n Q := by simp [diag,mul_sub]

lemma diag_nat (n k : ℕ) (P : R[X][X]) :
    diag n (P*(k:R[X][X])) = diag n P * (k:R) := by
  rw [mul_comm,diag,coeff_natCast_mul,mul_left_comm,coeff_natCast_mul,mul_comm]
  rfl

def root (R : Type) [CommRing R] := base R - 3 * pair R

lemma shift_diag (R : Type) [CommRing R] (m j : ℕ) :
    diag (j+m) (base R ^ j * root R ^ m) = ((shift^[m] b j:ℤ):R) := by
  induction m generalizing j with
  | zero => simpa using moment R j
  | succ m ih =>
    rw [Function.iterate_succ_apply',shift,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      ← ih (j+1),← ih j, pow_succ (root R),← mul_assoc]
    let Z := base R ^ j * root R ^ m
    have hx : Z * root R = base R ^ (j+1) * root R ^ m - Z * pair R ^ 1 * ((3:ℕ):R[X][X]) := by
      unfold Z root
      push_cast
      ring
    rw [hx,diag_sub,diag_nat,show j+m.succ = j+m+1 by omega,diag_pair,
      show j+m+1=j+1+m by omega]
    simp [Z,mul_comm]

lemma dpoly (R : Type) [CommRing R] (n : ℕ) : (d n:R) = diag n (root R ^ n) := by
  simpa [d] using (shift_diag R n 0).symm

def subst (R : Type) [CommRing R] : R[X] →+* R[X][X] :=
  eval₂RingHom (C.comp C) (X + C X)

lemma subst_X (R : Type) [CommRing R] : subst R X = X + C X := by
  exact eval₂_X _ _

lemma subst_C (a : R) : subst R (C a) = C (C a) := by
  exact eval₂_C _ _

lemma diag_monom (k n : ℕ) (a : R) :
    diag k (subst R (monomial n a)) =
    a * ((n.choose k:R) * ((if k=n-k then (1:R) else 0) -
      (if k=n-k+1 then (1:R) else 0))) := by
  rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,subst_X,subst_C,diag,coeff_C_mul,
    coeff_X_add_C_pow]
  have e : (1-X) * (C a * (X^(n-k) * (n.choose k : R[X]))) =
      C (a * (n.choose k:R)) * (X^(n-k) - X^(n-k+1)) := by
    rw [map_mul,map_natCast,pow_succ];ring
  rw [e,coeff_C_mul,coeff_sub,coeff_X_pow,coeff_X_pow,mul_assoc]

lemma binom_double {k n : ℕ} (h : n+1=2*k) :
    ((2*k).choose k) = 2 * n.choose k := by
  cases k with
  | zero => omega
  | succ k =>
    have e : n = k + (k+1) := by omega
    rw [← h,Nat.choose_succ_succ,Nat.choose_symm_of_eq_add e, two_mul]

lemma diagonal (k : ℕ) (f : R[X]) :
    2 * diag k (subst R f) =
    (k.centralBinom : R) * (((2 - X) * f).coeff (2*k)) := by
  induction f using Polynomial.induction_on' with
  | add f g h j =>
    rw [map_add,show diag k (subst R f + subst R g) =
      diag k (subst R f) + diag k (subst R g) by simp [diag, mul_add],
      mul_add,h,j,mul_add (2-X), coeff_add, mul_add]
  | monomial n a =>
    rw [diag_monom,← C_mul_X_pow_eq_monomial,
      show (2-X) * (C a * X^n) = C a * (C 2 * X^n - X^(n+1)) by
        rw [map_ofNat,pow_succ]; ring,
      coeff_C_mul, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow,
      Nat.centralBinom_eq_two_mul_choose]
    by_cases h : n < k
    · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero]
      simp [show 2*k ≠ n by omega,show 2*k ≠ n+1 by omega]
    by_cases e : 2*k=n
    · subst n
      rw [if_pos (by omega : k=2*k-k),if_neg (by omega : k≠2*k-k+1),if_pos rfl,
        if_neg (by omega : 2*k≠2*k+1)]
      ring
    by_cases t : 2*k=n+1
    · rw [if_neg (by omega : k≠n-k),if_pos (by omega : k=n-k+1),
        if_neg e,if_pos t,binom_double t.symm,Nat.cast_mul,Nat.cast_ofNat]
      ring
    rw [if_neg (by omega : k≠n-k),if_neg (by omega : k≠n-k+1),if_neg e,if_neg t]
    ring

def leg (R : Type) [CommRing R] : R[X] := X * (X-2)
def rowP (R : Type) [CommRing R] (n k : ℕ) : R[X] :=
  leg R ^ (n-k) * (X+1)^k

lemma split_root (R : Type) [CommRing R] :
    root R = subst R (X*(X+1)) + subst R (X-2) * pair R := by
  unfold root base pair
  simp only [map_mul,map_add,map_one,map_sub,map_ofNat,subst_X]
  ring

lemma diag_sum {ι : Type} (s : Finset ι) (n : ℕ) (f : ι → R[X][X]) :
    diag n (∑ k ∈ s, f k) = ∑ k ∈ s, diag n (f k) := by
  simp only [diag,finsetSum_coeff,Finset.mul_sum]

lemma row_diag {n k : ℕ} (h : k ≤ n) :
    2 * diag n (subst R (X*(X+1))^k * (subst R (X-2)*pair R)^(n-k)) =
    (k.centralBinom : R) * ((2 - X) * rowP R n k).coeff n := by
  let f : R[X] := X^k * (X+1)^k * (X-2)^(n-k)
  have ew : subst R (X*(X+1))^k * (subst R (X-2)*pair R)^(n-k) =
      subst R f * pair R ^ (n-k) := by
    unfold f
    rw [map_mul,mul_pow,mul_pow]
    simp only [map_mul,map_pow]
    ring
  have dd : diag n (subst R f * pair R ^ (n-k)) = diag k (subst R f) := by
    simpa [Nat.add_sub_of_le h] using diag_pair k (n-k) (subst R f)
  rw [ew,dd,diagonal]
  congr 1
  let z : R[X] := (2-X) * (X+1)^k * (X-2)^(n-k)
  rw [show (2-X) * f = z * X^k by unfold f z;ring,
    show (2-X) * rowP R n k = z * X^(n-k) by unfold rowP leg z;rw [mul_pow];ring,
    coeff_mul_X_pow', if_pos (by omega : k≤2*k),
    coeff_mul_X_pow',if_pos (by omega : n-k ≤ n)]
  congr 1
  omega

def terms (R : Type) [CommRing R] (n : ℕ) : R[X] :=
  ∑ k ∈ range (n+1), C ((n.choose k:R) * (k.centralBinom:R)) * rowP R n k

lemma formula (R : Type) [CommRing R] (n : ℕ) :
    2 * (d n:R) = ((2-X) * terms R n).coeff n := by
  rw [dpoly, split_root,add_pow,diag_sum,terms,Finset.mul_sum,Finset.mul_sum,finsetSum_coeff]
  refine sum_congr rfl fun k hk => ?_
  rw [diag_nat,← mul_assoc,row_diag (Nat.le_of_lt_succ (mem_range.mp hk)),
      mul_left_comm (2-X),coeff_C_mul]
  ring

section Modulo
variable {p m : ℕ} [hp : Fact p.Prime]

lemma choose_step (n k : ℕ) :
    ((n.choose (k+1):R)) * ((k:R)+1) = (n.choose k:R) * ((n:R) - (k:R)) := by
  by_cases h : k ≤ n
  · have e := congrArg (Nat.cast (R:=R)) (Nat.choose_succ_right_eq n k)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] using e
  simp [Nat.choose_eq_zero_of_lt (show n<k by omega),
    Nat.choose_eq_zero_of_lt (show n<k+1 by omega)]

lemma scalar (he : 2*m+1=p) (k : ℕ) (hk : k < p) :
    ((2*m).choose k : ZMod p) * (k.centralBinom:ZMod p) = (m.choose k : ZMod p) * 4^k := by
  have hz : 2*(m:ZMod p)+1=0 := by
    have e := congrArg (Nat.cast (R:=ZMod p)) he
    simpa using e
  induction k with
  | zero => simp [Nat.centralBinom]
  | succ k ih =>
    have nz : (k:ZMod p)+1 ≠ 0 := by
      rw [← Nat.cast_succ,Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk
    have h := choose_step (R:=ZMod p) (2*m) k
    rw [Nat.cast_mul,Nat.cast_ofNat,show 2*(m:ZMod p) = -1 by linear_combination hz] at h
    have a : ((2*m).choose (k+1) : ZMod p) = - ((2*m).choose k : ZMod p) := by
      apply mul_right_cancel₀ nz
      linear_combination h
    have g := congrArg (Nat.cast (R:=ZMod p)) (Nat.succ_mul_centralBinom_succ k)
    push_cast at g
    rw [a,pow_succ]
    apply mul_right_cancel₀ nz
    rw [mul_assoc, mul_comm _ ((k:ZMod p)+1),g]
    rw [show 2*(2*(k:ZMod p)+1) = -4*((m:ZMod p)-k) by linear_combination 2*hz]
    rw [show ∀ x y z : ZMod p, -x * (-4*z*y) = (x*y)*4*z by intros;ring,ih (by omega)]
    linear_combination -(4:ZMod p)^k * 4 * (choose_step (R:=ZMod p) m k)

lemma collapse (he : 2*m+1 = p) :
    terms (ZMod p) (2*m) = X^m * (X^3 - 8)^m := by
  let t : (ZMod p)[X] := leg (ZMod p)
  have h : (X:(ZMod p)[X]) * (X^3 - 8) = t * (4 * (X + 1) + t) := by
    unfold t leg
    ring
  rw [← mul_pow,h,mul_pow,add_pow,Finset.mul_sum]
  unfold terms
  calc
    _ = ∑ k ∈ range (m+1), C (((2*m).choose k:ZMod p) * (k.centralBinom:ZMod p)) *
          rowP (ZMod p) (2*m) k := by
      symm
      refine sum_subset (range_mono (by omega)) fun k hk hn => ?_
      rw [mem_range] at hk hn
      rw [scalar he k (by omega),Nat.choose_eq_zero_of_lt (by omega : m < k)]
      simp
    _ = _ := by
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [scalar he k (by omega),map_mul,map_pow,map_ofNat,map_natCast,rowP,
        show 2*m-k=m+(m-k) by omega,pow_add,mul_pow]
      unfold t
      ring

lemma coeff_cubic (m j : ℕ) (h : ¬ 3 ∣ j) :
    ((X^3 - 8 : R[X])^m).coeff j = 0 := by
  rw [sub_eq_add_neg,add_pow,finsetSum_coeff]
  refine sum_eq_zero fun i _ => ?_
  rw [← pow_mul,← C_eq_natCast,coeff_mul_C,show (-8:R[X])= C (-8) by rw [map_neg,map_ofNat],
    ← C_pow,coeff_mul_C,coeff_X_pow,if_neg (fun e => h ⟨i,e⟩),zero_mul,zero_mul]

lemma cubic_hit (m i : ℕ) :
    ((X^3 - 8 : R[X])^m).coeff (3*i) = (-8)^(m-i) * (m.choose i:R) := by
  rw [sub_eq_add_neg,add_pow,finsetSum_coeff]
  simp only [← pow_mul,← C_eq_natCast,coeff_mul_C,show (-8:R[X])= C (-8) by rw [map_neg,map_ofNat],
    ← C_pow,coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hn
    simp [hn.symm]
  · intro h
    simp only [mem_range] at h
    simp [Nat.choose_eq_zero_of_lt (show m < i by omega)]

lemma final_coeff (he : 2*m+1=p) (h : 3 < p) :
    2 * (d (2*m) : ZMod p) =
    2 * ((X^3 - 8 : (ZMod p)[X])^m).coeff m -
      ((X^3 - 8 : (ZMod p)[X])^m).coeff (m-1) := by
  rw [formula,collapse he,mul_left_comm (2-X),coeff_X_pow_mul',
    if_pos (by omega : m≤2*m),show 2*m-m=m by omega,sub_mul,coeff_sub,
    show (2:(ZMod p)[X]) = C 2 by rw [map_ofNat],coeff_C_mul,
    ← pow_one (X:(ZMod p)[X]),coeff_X_pow_mul', if_pos (by omega : 1 ≤ m)]

lemma two_nz (h : 3 < p) : (2 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_ofNat,Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

lemma inert (he : 2*m+1=p) (h : 3 < p) (ha : p % 3 = 2) :
    (p:ℤ) ∣ d (2*m) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply mul_left_cancel₀ (two_nz h)
  rw [final_coeff he h,coeff_cubic m m (by omega),coeff_cubic m (m-1) (by omega)]
  ring

lemma splitp (he : 2*m+1=p) (h : 3 < p) (ha : p%3=1) :
    (d (2*m):ZMod p) = m.choose (m/3) := by
  have hx : (-8:ZMod p)^(m-m/3) = 1 := by
    rw [show m-m/3=2*(m/3) by omega,pow_mul,show (-8:ZMod p)^2=2^6 by ring,
      ← pow_mul,show 6*(m/3)=p-1 by omega,ZMod.pow_card_sub_one_eq_one (two_nz h)]
  apply mul_left_cancel₀ (two_nz h)
  rw [final_coeff he h,coeff_cubic m (m-1) (by omega),
    show ((X^3 - 8 : (ZMod p)[X])^m).coeff m =
      (-8)^(m-m/3)*(m.choose (m/3):ZMod p) by
      simpa only [show 3*(m/3)=m by omega] using cubic_hit (R:=ZMod p) m (m/3),hx,one_mul,sub_zero]

end Modulo
end
end Triangular

open OMA.S_oeis_a228456_c2 Finset Matrix

section Lucas
variable {p : ℕ} [hp : Fact p.Prime]

private theorem luc (n k : ℕ) :
    (n.choose k : ZMod p) =
      ((n%p).choose (k%p) : ZMod p) * ((n/p).choose (k/p) : ZMod p) := by
  rw [←Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

private theorem double (j : ℕ) (h : j < p) :
    ((2*(p+j)).choose (p+j) : ZMod p) = 2 * ((2*j).choose j : ZMod p) := by
  have pos := hp.out.pos
  rw [luc,luc (p:=p) (2*j) j,show 2*(p+j) = 2*j+p+p by omega]
  simp only [Nat.add_mod_right,Nat.add_div_right _ pos, Nat.add_mod_left, Nat.mod_eq_of_lt h,
    show (p+j)/p = 1 by rw [Nat.add_comm,Nat.add_div_right _ pos,Nat.div_eq_of_lt h],
    Nat.div_eq_of_lt h]
  by_cases h2 : 2*j < p
  · simp [Nat.div_eq_of_lt h2]
    exact mul_comm _ _
  have he : 2*j%p < j := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  simp [Nat.choose_eq_zero_of_lt he]

private theorem catPlus (j : ℕ) (h : j+1 < p) :
    (catalan (p+j) : ZMod p) = 2 * (catalan j : ZMod p) := by
  have non : ((j+1:ℕ) : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) h
  apply mul_left_cancel₀ non
  have e : ((p+j+1:ℕ):ZMod p) = ((j+1:ℕ):ZMod p) := by simp
  calc
    _ = (((p+j).centralBinom : ℕ) : ZMod p) := by
      rw [←e,←Nat.cast_mul,succ_mul_catalan_eq_centralBinom]
    _ = 2 * ((j.centralBinom : ℕ) : ZMod p) := double j (by omega)
    _ = _ := by rw [←succ_mul_catalan_eq_centralBinom j,Nat.cast_mul];ring

private theorem lucasStep (j : ℕ) (hj : j+1 < p) :
    (b (p+j) : ZMod p) = 3 * (b j : ZMod p) := by
  let F (n k : ℕ) := (n.choose k : ZMod p)^2 * (catalan k : ZMod p)
  have red (n) : (b n : ZMod p) = ∑ k ∈ range (n+1), F n k := by
    simp [b,F]
  have pos := hp.out.pos
  have h' : j < p := by omega
  have sm (k : ℕ) (hk : k < p) :
      ((p+j).choose k : ZMod p) = (j.choose k : ZMod p) := by
    rw [luc]
    simp [Nat.mod_eq_of_lt hk,Nat.div_eq_of_lt hk,Nat.add_mod_left,Nat.mod_eq_of_lt h']
  have lg (k : ℕ) (hk : k < p) :
      ((p+j).choose (p+k) : ZMod p) = (j.choose k : ZMod p) := by
    rw [luc, Nat.add_comm p j,Nat.add_comm p k]
    simp only [Nat.add_mod_right,Nat.mod_eq_of_lt h',Nat.mod_eq_of_lt hk,
      Nat.add_div_right _ pos,Nat.div_eq_of_lt h',Nat.div_eq_of_lt hk]
    simp
  have lo : ∑ k ∈ range p, F (p+j) k = (b j : ZMod p) := by
    rw [red]
    apply Eq.trans (b:=∑ k ∈ range p, F j k)
    · refine sum_congr rfl fun k hk => ?_
      unfold F
      rw [sm k (mem_range.mp hk)]
    symm
    refine sum_subset (range_mono hj.le) ?_
    intro k _ hk
    have : j < k := by simp only [mem_range] at hk;omega
    simp [F,Nat.choose_eq_zero_of_lt this]
  have hi : ∑ k ∈ range (j+1), F (p+j) (p+k) = 2 * (b j : ZMod p) := by
    rw [red,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    unfold F
    rw [lg k (by omega),catPlus k (by omega)]
    ring
  rw [red,Nat.add_assoc, sum_range_add,lo,hi]
  ring
end Lucas

private def c (n k : ℕ) : ℤ := (n.choose k : ℤ) * (-3)^(n-k)

private theorem shiftFormula (f : ℕ → ℤ) (n j : ℕ) :
    shift^[n] f j = ∑ k ∈ range (n+1), c n k * f (j+k) := by
  induction n generalizing j with
  | zero => simp [c]
  | succ n ih =>
    have recu (k : ℕ) (hk : k ≤ n) : c (n+1) (k+1) = c n k + (-3) * c n (k+1) := by
      rcases hk.eq_or_lt with rfl|hl
      · simp [c]
      have hkn : n-k = (n-(k+1))+1 := by omega
      simp only [c,Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub,hkn,pow_succ]
      ring
    have aux : (∑ k ∈ range (n+1), c n (k+1) * f (j+(k+1))) + c n 0 * f (j+0) =
        ∑ k ∈ range (n+1), c n k * f (j+k) := by
      change (∑ k ∈ range (n+1), (fun l => c n l * f (j+l)) (k+1)) + _ = _
      rw [←sum_range_succ' (fun k => c n k * f (j+k)) (n+1), sum_range_succ]
      simp [c]
    rw [Function.iterate_succ_apply',shift,ih,ih, sum_range_succ' (fun k => c (n+1) k * f (j+k))]
    have key : (∑ k ∈ range (n+1), c (n+1) (k+1) * f (j+(k+1))) =
        (∑ k ∈ range (n+1), c n k * f (j+1+k)) +
        (-3) * ∑ k ∈ range (n+1), c n (k+1) * f (j+(k+1)) := by
      rw [mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [recu k (Nat.le_of_lt_succ (mem_range.mp hk)),show j+1+k=j+(k+1) by omega]
      ring
    rw [key, ←aux,show c (n+1) 0 = -3*c n 0 by simp [c,pow_succ];ring]
    ring

private theorem three (p : ℕ) [hp : Fact p.Prime] : (-3 : ZMod p)^p = -3 := by
  have pos := hp.out.pos
  have one : (0:ZMod p)^p = 0 := zero_pow pos.ne'
  rw [show (-3:ZMod p) = 0 - ((1+1)+1) by ring,sub_pow_char,add_pow_char,add_pow_char,one,one_pow]

private theorem vanishing (p : ℕ) [hp : Fact p.Prime] (j : ℕ) (hj : j+1 < p) :
    (shift^[p] b j : ZMod p) = 0 := by
  have pos := hp.out.pos
  have hzero (k : ℕ) (hk : k < p) (hn : k ≠ 0) : (c p k : ZMod p) = 0 := by
    simp only [c,Int.cast_mul,Int.cast_natCast]
    rw [luc,Nat.mod_self,Nat.mod_eq_of_lt hk,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hn)]
    simp
  rw [shiftFormula,sum_range_succ,Int.cast_add,Int.cast_sum,sum_eq_single_of_mem 0 (mem_range.mpr pos)]
  · simp only [Nat.add_zero, Int.cast_mul]
    rw [show c p p = 1 by simp [c], show c p 0 = (-3)^p by simp [c]]
    simp only [Int.cast_one, Int.cast_pow, Int.cast_neg, Int.cast_ofNat,three]
    rw [Nat.add_comm j p,lucasStep (p:=p) j hj]
    ring
  intro k hk hn
  rw [Int.cast_mul,hzero k (mem_range.mp hk) hn,zero_mul]

private theorem high (p : ℕ) [Fact p.Prime] (j : ℕ) (hj : j+1 < p) :
    (p:ℤ) ∣ d (p+j) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,d,Nat.add_comm p j, Function.iterate_add_apply,
    shiftFormula, Int.cast_sum]
  refine sum_eq_zero fun k hk => ?_
  have := mem_range.mp hk
  rw [Int.cast_mul, Nat.zero_add,vanishing p k (by omega),mul_zero]

private theorem lower {R : Type} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j, i < j → A i j = 0) (hd : ∀ i, A i i = 1) :
    A.det = 1 := by
  induction n with
  | zero => exact det_fin_zero
  | succ n ih =>
    rw [det_succ_row A 0,sum_eq_single_of_mem 0 (mem_univ _)]
    · rw [hd,Fin.succAbove_zero,ih]
      · simp
      · exact fun i j e => h i.succ j.succ (Fin.succ_lt_succ_iff.mpr e)
      · exact fun i => hd i.succ
    intro j _ hj
    rw [h 0 j (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hj)),mul_zero,zero_mul]

private theorem anti {R : Type} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (r : R) (h : ∀ i j, n ≤ i.val + j.val → A i j = 0)
    (hd : ∀ i j, i.val + j.val + 1 = n → A i j = r) :
    A.det = (-1:R)^(n*(n-1)/2) * r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [det_succ_row A (Fin.last n),sum_eq_single_of_mem 0 (mem_univ _)]
    · rw [hd _ _ (by simp),Fin.succAbove_last,Fin.succAbove_zero,ih]
      · have hh : (n+1)*(n+1-1)/2 = n+n*(n-1)/2 := by
          cases n with
          | zero => rfl
          | succ n =>
            simp only [Nat.add_sub_cancel]
            have e : (n+1+1)*(n+1) = 2*(n+1)+(n+1)*n := by ring
            rw [e];omega
        rw [hh,pow_add,pow_succ r]
        simp only [Fin.val_last,Fin.val_zero]
        ring
      · intro i j e
        exact h i.castSucc j.succ (by simpa [add_assoc] using Nat.succ_le_succ e)
      · intro i j e
        exact hd i.castSucc j.succ (by simp only [Fin.val_castSucc, Fin.val_succ];omega)
    intro j _ hj
    have : 0 < j.val := Nat.pos_of_ne_zero (fun e => hj (Fin.ext e))
    rw [h _ _ (by rw [Fin.val_last];omega),mul_zero,zero_mul]

private def hankel (n : ℕ) (f : ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => f (i.val+j.val)

private theorem dot (n : ℕ) (i : Fin n) (f : ℕ → ℤ) (j : ℕ) :
    (∑ k : Fin n, c i.val k.val * f (j+k.val)) = shift^[i.val] f j := by
  rw [shiftFormula,Fin.sum_univ_eq_sum_range (fun k => c i.val k * f (j+k))]
  symm
  apply sum_subset (range_mono i.isLt)
  intro k _ hk
  have h : i.val < k := by simp only [mem_range] at hk; omega
  simp [c,Nat.choose_eq_zero_of_lt h]

private theorem changeBasis (n : ℕ) : (hankel n b).det = (hankel n d).det := by
  let L : Matrix (Fin n) (Fin n) ℤ := of (fun i j => c i.val j.val)
  have hl : L.det = 1 := by
    apply lower
    · intro i j h
      simp [L,c,Nat.choose_eq_zero_of_lt (show i.val < j.val from h)]
    · intro i
      simp [L,c]
  have h (i j : Fin n) : (L * hankel n b) i j = shift^[i.val] b j.val := by
    simp only [mul_apply,L,hankel,of_apply]
    simpa only [Nat.add_comm j.val] using dot n i b j.val
  have equal : L * hankel n b * L.transpose = hankel n d := by
    ext i j
    rw [mul_apply]
    simp only [h]
    simp only [transpose_apply,hankel,of_apply,d,L]
    rw [Nat.add_comm i.val j.val,Function.iterate_add_apply]
    simpa only [Nat.zero_add,mul_comm] using dot n j (shift^[i.val] b) 0
  rw [←equal,det_mul,det_mul,det_transpose,hl,one_mul,mul_one]

private theorem modAnti {p n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (t : ℤ)
    (h : ∀ i j, n ≤ i.val+j.val → (p:ℤ) ∣ A i j)
    (hd : ∀ i j, i.val+j.val+1 = n → A i j = t) :
    (A.det : ZMod p) = ((-1:ℤ)^(n*(n-1)/2) * t^n : ℤ) := by
  let f := Int.castRingHom (ZMod p)
  change f A.det = f _
  rw [f.map_det,map_mul,map_pow,map_neg,map_one,map_pow]
  apply anti
  · intro i j hij
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i j hij)
  intro i j hij
  exact congrArg f (hd i j hij)

-- Laplace expansion along the last row. All terms except the corner
-- contain two factors of p: one from the row and one from the last column.
private theorem corner {p n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (h : ∀ i j, n ≤ i.val+j.val → (p:ℤ) ∣ A i j) :
    (A.det : ZMod (p^2)) =
      (A (Fin.last n) (Fin.last n) : ZMod (p^2)) *
        ((A.submatrix Fin.castSucc Fin.castSucc).det : ZMod (p^2)) := by
  rw [det_succ_row A (Fin.last n),Int.cast_sum,sum_eq_single_of_mem (Fin.last n) (mem_univ _)]
  · rw [pow_add,←mul_pow,neg_one_mul,neg_neg,one_pow,one_mul,Int.cast_mul,Fin.succAbove_last]
  intro j _ hj
  let M := A.submatrix (Fin.last n).succAbove j.succAbove
  have hM : (p:ℤ) ∣ M.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    let f := Int.castRingHom (ZMod p)
    change f M.det = 0
    obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq hj.symm
    rw [f.map_det]
    apply det_eq_zero_of_column_eq_zero t
    intro i
    change ((A ((Fin.last n).succAbove i) (j.succAbove t) : ℤ) : ZMod p) = 0
    rw [ht,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h _ _ (by rw [Fin.val_last];omega)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,sq]
  exact mul_dvd_mul (dvd_mul_of_dvd_right (h _ _ (by rw [Fin.val_last];omega)) _) hM

private theorem signs (m : ℕ) :
    (-1:ℤ)^((2*m+1)*(2*m+1-1)/2) = (-1:ℤ)^m ∧
    (-1:ℤ)^((2*m)*(2*m-1)/2) = (-1:ℤ)^m := by
  constructor
  · rw [show (2*m+1)*(2*m+1-1) = 2*((2*m+1)*m) by rw [Nat.add_sub_cancel];ring,
        Nat.mul_div_cancel_left _ (by decide),pow_mul,pow_add (-1:ℤ) (2*m) 1,pow_mul (-1:ℤ) 2 m]
    norm_num
  · cases m with
    | zero => simp
    | succ m =>
      rw [show 2*(m+1)-1 = 2*m+1 by omega,
        show 2*(m+1)*(2*m+1) = 2*((2*m+1)*(m+1)) by ring,
        Nat.mul_div_cancel_left _ (by decide),pow_mul,pow_add (-1:ℤ) (2*m) 1,pow_mul (-1:ℤ) 2 m]
      norm_num

private theorem primeStep (m : ℕ) (hp : (2*m+1).Prime) :
    ((2*m+1:ℕ) : ℤ) ∣ (hankel (2*m+1) d).det - (-1:ℤ)^m * d (2*m)^(2*m+1) ∧
    (((2*m+1:ℕ) : ℤ) ∣ d (2*m) →
      ((2*m+1:ℕ) : ℤ)^2 ∣ (hankel (2*m+1) d).det -
        (-1:ℤ)^m * d (2*m+2*m) * d (2*m-1)^(2*m)) := by
  let n := 2*m
  let p := n+1
  let : Fact p.Prime := ⟨hp⟩
  have hv (k : ℕ) (hk : p ≤ k) (hk' : k ≤ n+n) : (p:ℤ) ∣ d k := by
    have e := high p (k-p) (by unfold p at *; omega)
    rwa [Nat.add_sub_of_le hk] at e
  let A := hankel (n+1) d
  constructor
  · have e : (A.det : ZMod p) = (((-1:ℤ)^(p*(p-1)/2) * d n ^ p : ℤ) : ZMod p) := by
      apply modAnti
      · intro i j h
        exact hv _ h (by omega)
      intro i j h
      exact congrArg d (show i.val+j.val = n by omega)
    have s : (-1:ℤ)^(p*(p-1)/2) = (-1:ℤ)^m := (signs m).1
    rw [s] at e
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
    exact e
  intro htop
  have high' (k : ℕ) (hk : n ≤ k) (hk' : k ≤ n+n) : (p:ℤ) ∣ d k := by
    rcases hk.eq_or_lt with rfl | l
    · exact htop
    exact hv k l hk'
  have hcorner := corner (p:=p) A (fun i j h => high' _ h (by omega))
  let E := (-1:ℤ)^m * d (n-1)^n
  have hm : ((hankel n d).det : ZMod p) = (E : ZMod p) := by
    unfold E
    rw [← (show (-1:ℤ)^(n*(n-1)/2) = (-1:ℤ)^m from (signs m).2)]
    apply modAnti
    · intro i j h
      exact high' _ h (by omega)
    intro i j h
    exact congrArg d (show i.val+j.val = n-1 by omega)
  have diff : (p:ℤ) ∣ (hankel n d).det - E := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
    exact hm
  have hprod : (p:ℤ)^2 ∣ d (n+n) * ((hankel n d).det - E) := by
    rw [sq]
    exact mul_dvd_mul (high' _ (by omega) le_rfl) diff
  rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,mul_sub,Int.cast_sub,sub_eq_zero,
      Int.cast_mul,Int.cast_mul] at hprod
  have hh : (A.det : ZMod (p^2)) = ((d (n+n) * E : ℤ) : ZMod (p^2)) := by
    rw [Int.cast_mul,←hprod]
    exact hcorner
  have ed : (-1:ℤ)^m * d (n+n) * d (n-1)^n = d (n+n) * E := by unfold E;ring
  change (p:ℤ)^2 ∣ A.det - (-1:ℤ)^m * d (n+n) * d (n-1)^n
  rw [ed, ← Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  exact hh


theorem OMA.solution : type_of% @OMA.S_oeis_a228456_c2.main := by
  intro m p hp hg
  let : Fact p.Prime := ⟨hp⟩
  have step :
      (p:ℤ) ∣ a (p-1) - (-1:ℤ)^m * d (2*m)^p ∧
      ((p:ℤ) ∣ d (2*m) →
        (p:ℤ)^2 ∣ a (p-1) - (-1:ℤ)^m * d (2*p-2) * d (p-2)^(p-1)) := by
    rw [show p-1 = 2*m by unfold p;omega,
        show 2*p-2 = 2*m+2*m by unfold p;omega,
        show p-2 = 2*m-1 by unfold p;omega]
    change (_ ∣ (hankel (2*m+1) b).det - _) ∧ (_ → _ ∣ (hankel (2*m+1) b).det - _)
    rw [changeBasis]
    exact primeStep m hp
  have e := step.1
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero,Int.cast_mul,
    Int.cast_pow (d _), ZMod.pow_card] at e
  constructor
  · intro ht
    have hd := Triangular.inert (m:=m) (p:=p) rfl hg ht
    refine ⟨?_,step.2 hd⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd ⊢
    rw [e,hd,mul_zero]
  · intro ht
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero,Int.cast_mul,
      Int.cast_natCast,e,Triangular.splitp (m:=m) rfl hg ht]
