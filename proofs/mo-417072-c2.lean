import OMAStatements.S_mo_417072_c2
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

open OMA.S_mo_417072_c2 Polynomial
variable {R : Type} [CommRing R]

private theorem firstOrder (z : R) (n : ℕ) :
    ∃ r, (1+z)^n = 1+(n:R)*z + z^2*r := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨r*(1+z)+(n:R),?_⟩
    rw [pow_succ,hr,Nat.cast_succ]
    ring

private theorem comp (a b : ℕ) (x : R) : timesF a (timesF b x) = timesF (a*b) x := by
  unfold timesF
  rw [show 1+((1+x)^b-1) = (1+x)^b by ring, Nat.mul_comm a b,pow_mul]

private theorem expansion (R : Type) [CommRing R] (p m c : ℕ) [Fact p.Prime] [CharP R p] :
    ∃ r : R[X], delta R p m c = C (c:R) * X^(p^m) + X^(p^m+1) * r := by
  have hp : p.Prime := Fact.out
  have hn : 0 < p^m := Nat.pow_pos hp.pos
  obtain ⟨r,hr⟩ := firstOrder ((X : R[X])^(p^m)) c
  refine ⟨C (c:R) + (1+X)*X^(p^m-1)*r,?_⟩
  unfold delta timesF unitF
  rw [pow_add,pow_one,pow_mul,add_pow_char_pow,one_pow,hr,map_natCast]
  have hx : (X : R[X])^(p^m+1) * X^(p^m-1) = (X^(p^m))^2 := by
    rw [← pow_add,← pow_mul,show p^m + 1 + (p^m - 1) = p^m*2 by omega]
  calc
    _ = (c:R[X])*X^(p^m) + X^(p^m+1)*(c:R[X]) +
        (1+X)*(X^(p^m))^2*r := by rw [pow_succ]; ring
    _ = _ := by rw [← hx]; ring

private theorem lead (R : Type) [CommRing R] (p m c : ℕ) [Fact p.Prime] [CharP R p]
    (k : ℕ) (hk : k ≤ p^m) :
    (delta R p m c).coeff k = if k = p^m then (c:R) else 0 := by
  obtain ⟨r,hr⟩ := expansion R p m c
  rw [hr,coeff_add,coeff_C_mul_X_pow,coeff_X_pow_mul',if_neg (by omega : ¬ p^m+1 ≤ k), add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_417072_c2.main := by
  intro R _ p _ _
  refine ⟨?_,?_,?_⟩
  · simp [timesF,add_pow_char]
  · intro a b x y
    refine ⟨?_,comp a b x⟩
    unfold timesF fm
    rw [show 1 + (x+y+x*y) = (1+x)*(1+y) by ring,mul_pow]
    ring
  intro m hm
  have hp : p.Prime := Fact.out
  have hgt : 1 < p^m := one_lt_pow₀ hp.one_lt hm.ne'
  have eq (c : ℕ) : (delta R p m c).coeff (p^m) = (c:R) := by
    rw [lead R p m c _ le_rfl,if_pos rfl]
  constructor
  · intro c
    have h0 (k : ℕ) (hk : k < p^m) : (delta R p m c).coeff k = 0 := by
      rw [lead R p m c k hk.le,if_neg hk.ne]
    refine ⟨?_,h0,eq c,by rw [eq,CharP.cast_eq_zero_iff R p]⟩
    have b := h0 1 hgt
    simpa [delta,coeff_sub,sub_eq_zero] using b
  · intro c d
    rw [comp,show unitF p m c * unitF p m d = unitF p m (c+d+p^m*c*d) by
        unfold unitF; ring]
    change (delta R p m (c+d+p^m*c*d)).coeff (p^m) = _
    rw [eq,eq,eq]
    simp [zero_pow hm.ne']
