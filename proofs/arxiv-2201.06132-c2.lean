import OMAStatements.S_arxiv_2201_06132_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2201_06132_c2

namespace PairPowers

set_option maxHeartbeats 1300000 in
private theorem order {b k l : ℕ} {c d : ℝ} {F : Pt b ≃ Pt b}
    (hb : 0 < b) (hl : 0 < l) (hc : 0 < c) (hd : 0 < d)
    (cmp : comparison c k d l F) : k ≤ l := by
  obtain ⟨C,hC,side,radial,outer⟩ := cmp
  by_contra! larger
  let B := C*(2+d)
  have bp : 0 < B := mul_pos hC (by linarith)
  let A := B^l * (C*c)
  have ap : 0 < A := mul_pos (pow_pos bp _) (mul_pos hC hc)
  let t := min 1 (d/(2*A))
  have tp : 0 < t := lt_min zero_lt_one (div_pos hd (by linarith))
  have ts : t ≤ 1 := min_le_left _ _
  have small : t*(2*A) ≤ d := (le_div_iff₀ (by linarith : 0 < 2*A)).mp (min_le_right _ _)
  let p : Pt b := ⟨t,0,true,tp,ts,le_rfl,pow_nonneg tp.le _⟩
  let q : Pt b := ⟨t,0,false,tp,ts,le_rfl,pow_nonneg tp.le _⟩
  have up : ht l (F p) = (F p).x^l := by simp [ht, side, p]
  have dn : ht l (F q) = 0 := by simp [ht, side, q]
  have r : t ≤ B*(F p).x := by
    have p0 := pow_le_of_le_one (F p).pos.le (F p).small hb.ne'
    have p1 := pow_le_of_le_one (F p).pos.le (F p).small hl.ne'
    have rb : rad d l (F p) ≤ (2+d)*(F p).x := by
      unfold rad
      rw [up]
      nlinarith [(F p).high, mul_le_mul_of_nonneg_left p1 hd.le]
    unfold B
    rw [mul_assoc]
    refine le_trans ?_ ((radial p).trans (mul_le_mul_of_nonneg_left rb hC.le))
    simp [rad, ht, p, mul_nonneg hc.le (pow_nonneg tp.le k)]
  have h : d*(F p).x^l ≤ C*(c*t^k) := by
    have a := outer p q
    rw [show gap c k p q = c*t^k by simp [gap,p,q,ht,abs_of_nonneg (pow_nonneg tp.le k)]] at a
    unfold gap at a
    rw [up,dn,sub_zero,abs_of_nonneg (pow_nonneg (F p).pos.le l)] at a
    linarith [abs_nonneg ((F p).x-(F q).x), abs_nonneg ((F p).y-(F q).y)]
  have contradiction : d*t^l ≤ A*t^(l+1) := by
    calc
      _ ≤ d*(B*(F p).x)^l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le r l) hd.le
      _ = B^l*(d*(F p).x^l) := by rw [mul_pow]; ring
      _ ≤ B^l*(C*(c*t^k)) := mul_le_mul_of_nonneg_left h (pow_nonneg bp.le _)
      _ = A*t^k := by unfold A; ring
      _ ≤ A*t^(l+1) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one tp.le ts larger) ap.le
  rw [pow_succ, mul_comm (t^l) t, ← mul_assoc] at contradiction
  have wrong := (mul_le_mul_iff_left₀ (pow_pos tp l)).mp contradiction
  linarith

private theorem same {b k : ℕ} {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    comparison c k d k (Equiv.refl (Pt b)) := by
  let C := max 1 (max (c/d) (d/c))
  have h1 : 1 ≤ C := le_max_left _ _
  have cp : c ≤ C*d := (div_le_iff₀ hd).mp ((le_max_left _ _).trans (le_max_right _ _))
  have dp : d ≤ C*c := (div_le_iff₀ hc).mp ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,by linarith,fun _ => rfl,?_,?_⟩
  · intro p
    simp only [Equiv.refl_apply, rad, mul_add, ← mul_assoc]
    have ph : 0 ≤ ht k p := by unfold ht; split <;> first | exact pow_nonneg p.pos.le _ | exact le_rfl
    linarith [mul_le_mul_of_nonneg_right cp ph, mul_le_mul_of_nonneg_right h1 p.pos.le,
      mul_le_mul_of_nonneg_right h1 p.low]
  · intro p q
    simp only [Equiv.refl_apply, gap, mul_add, ← mul_assoc]
    linarith [mul_le_mul_of_nonneg_right dp (abs_nonneg (ht k p-ht k q)),
      mul_le_mul_of_nonneg_right h1 (abs_nonneg (p.x-q.x)),
      mul_le_mul_of_nonneg_right h1 (abs_nonneg (p.y-q.y))]

end PairPowers

open PairPowers

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_06132_c2.main := by
  intro b k l c d hb hk hl hc hd
  constructor
  · rintro ⟨F,a,z⟩
    exact le_antisymm (order hb hl hc hd a) (order hb hk hd hc z)
  · rintro rfl
    exact ⟨Equiv.refl _, same hc hd, same hd hc⟩
