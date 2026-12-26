import OMAStatements.S_mo_346557
import Mathlib

namespace OMA_H_O
open OMA.S_mo_346557 Set

def dpoly (c : Coeff) (x : ℝ) : ℝ :=
  6*c 0*x^5 + 5*c 1*x^4 + 4*c 2*x^3 + 3*c 3*x^2 + 2*c 4*x

lemma hasDeriv_poly (c : Coeff) (x : ℝ) : HasDerivAt (poly c) (dpoly c x) x := by
  have h := ((((hasDerivAt_pow 6 x).const_mul (c 0)).add
    ((hasDerivAt_pow 5 x).const_mul (c 1))).add
    ((hasDerivAt_pow 4 x).const_mul (c 2))).add
    ((hasDerivAt_pow 3 x).const_mul (c 3)) |>.add
    ((hasDerivAt_pow 2 x).const_mul (c 4))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · unfold dpoly; push_cast; ring
  · simp [poly]

lemma hasDeriv_dpoly (c : Coeff) (x : ℝ) : HasDerivAt (dpoly c) (force c x) x := by
  have h := ((((hasDerivAt_pow 5 x).const_mul (6 * c 0)).add
    ((hasDerivAt_pow 4 x).const_mul (5 * c 1))).add
    ((hasDerivAt_pow 3 x).const_mul (4 * c 2))).add
    ((hasDerivAt_pow 2 x).const_mul (3 * c 3)) |>.add
    ((hasDerivAt_pow 1 x).const_mul (2 * c 4))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · unfold force; push_cast; ring
  · simp [dpoly]

lemma bdry (c : Coeff) (a b : ℝ) : Boundary (force c) a b (exactY c a b) := by
  refine ⟨by simp [exactY, poly], by unfold exactY; ring,
    fun x => (b - a - poly c 1) + dpoly c x, fun x _ => ⟨?_, ?_⟩⟩
  · have h := (((hasDerivAt_id x).const_mul (b - a - poly c 1)).const_add a).add
      (hasDeriv_poly c x)
    refine HasDerivAt.hasDerivWithinAt ((h.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_))
    simp [exactY]
  · exact ((hasDeriv_dpoly c x).const_add _).hasDerivWithinAt

lemma const_of (u : ℝ → ℝ) (h : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt u 0 (Icc 0 1) x) :
    ∀ x ∈ Icc (0:ℝ) 1, u x = u 0 :=
  constant_of_has_deriv_right_zero (fun x hx => (h x hx).continuousWithinAt)
    (fun x hx => (h x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx))

lemma bdry_unique (f : ℝ → ℝ) (a b : ℝ) (y z : ℝ → ℝ) (hy : Boundary f a b y)
    (hz : Boundary f a b z) : EqOn y z (Icc 0 1) := by
  obtain ⟨y0, y1, v, hv⟩ := hy
  obtain ⟨z0, z1, w, hw⟩ := hz
  have h1 := const_of (fun x => v x - w x) (fun x hx =>
    ((hv x hx).2.sub (hw x hx).2).congr_deriv (sub_self _))
  have h2 := const_of (fun x => y x - z x - (v 0 - w 0) * x) (fun x hx => by
    refine (((hv x hx).1.sub (hw x hx).1).sub
      ((hasDerivWithinAt_id x _).const_mul (v 0 - w 0))).congr_deriv ?_
    have := h1 x hx
    beta_reduce at this
    linarith)
  have h3 := h2 1 (by simp)
  simp only [y0, y1, z0, z1] at h3
  have h4 : v 0 - w 0 = 0 := by linarith
  intro x hx
  have h5 := h2 x hx
  simp only [h4, y0, z0] at h5
  linarith

lemma path (c : Coeff) (h a s : ℝ) (i : ℕ) :
    rkPath (force c) h a s i =
      (a + s*(2*i*h) + poly c (2*i*h) - 6*c 0*h^4*(2*i*h)^2 - 8/3*c 1*h^4*(2*i*h),
       s + dpoly c (2*i*h) + 4*c 0*h^4*(2*i*h)) := by
  induction i with
  | zero => simp [rkPath, poly, dpoly]
  | succ i ih =>
    rw [rkPath, ih]
    unfold rkStep
    ext
    · simp only [force, poly, dpoly]; push_cast; ring
    · simp only [force, dpoly]; push_cast; ring

lemma grid (n : ℕ) (hn : 2 ≤ n) (h x : ℝ) :
    (∃ i : ℕ, i < n ∧ (x = 2*i*h ∨ x = 2*i*h + h ∨ x = 2*i*h + 2*h)) ↔
        ∃ j : ℕ, j ≤ 2*n ∧ x = j*h := by
  constructor
  · rintro ⟨i, hi, e | e | e⟩
    · exact ⟨2*i, by omega, by rw [e]; push_cast; ring⟩
    · exact ⟨2*i+1, by omega, by rw [e]; push_cast; ring⟩
    · exact ⟨2*i+2, by omega, by rw [e]; push_cast; ring⟩
  · rintro ⟨j, hj, e⟩
    by_cases hl : j = 2*n
    · refine ⟨n-1, by omega, Or.inr (Or.inr ?_)⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
      rw [e, hl, Nat.add_sub_cancel]; push_cast; ring
    · obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' j
      · exact ⟨k, by omega, Or.inl (by rw [e, hk]; push_cast; ring)⟩
      · exact ⟨k, by omega, Or.inr (Or.inl (by rw [e, hk]; push_cast; ring))⟩

lemma solves_exact (c : Coeff) (a b r h : ℝ) (n : ℕ) (hh : ((2*n : ℕ):ℝ)*h = 1) :
    Solves (force c) r h a b n
      (fun j => exactY c a b (j*h) + correction c r h (j*h)) := by
  refine ⟨by simp [exactY, poly, correction], ?_, fun i _ => ?_⟩
  · simp only [hh, exactY, correction]; ring
  · simp only [loadAt, force, exactY, correction, poly]; push_cast; ring

lemma solves_unique (f : ℝ → ℝ) (a b r h : ℝ) (n : ℕ) (hn : 0 < n) (v w : ℕ → ℝ)
    (hv : Solves f r h a b n v) (hw : Solves f r h a b n w) :
    ∀ j ≤ 2*n, v j = w j := by
  obtain ⟨v0, v1, hv⟩ := hv
  obtain ⟨w0, w1, hw⟩ := hw
  have key : ∀ j : ℕ, (j ≤ 2*n → v j - w j = j*(v 1 - w 1)) ∧
      (j+1 ≤ 2*n → v (j+1) - w (j+1) = (j+1)*(v 1 - w 1)) := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => by simp [v0, w0], fun _ => by simp⟩
    | succ j ih =>
      refine ⟨fun h => by rw [ih.2 h]; push_cast; ring, fun h => ?_⟩
      have e1 := ih.1 (by omega)
      have e2 := ih.2 (by omega)
      have e3 := hv j h
      have e4 := hw j h
      push_cast
      change v (j+2) - w (j+2) = _
      linear_combination e3 - e4 + 2*e2 - e1
  have h1 := (key (2*n)).1 le_rfl
  rw [v1, w1, sub_self] at h1
  have h2 : v 1 - w 1 = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd (Nat.cast_eq_zero.mp h) (by omega)
    · exact h
  intro j hj
  have := (key j).1 hj
  rw [h2, mul_zero] at this
  linarith

lemma cmp (c : Coeff) (h x N : ℝ) (h0 : 0 < c 0) (h1 : 0 ≤ c 1) (h2 : 0 ≤ c 2)
    (hh : 0 < h) (hN : 4*N^2*h^2 = 1) (hs : h^2 ≤ 1/16) (x0 : 0 < x) (x1 : x < 1) :
    0 < |6*c 0*h^4*x*(1-x)| ∧
    4*N^2*|6*c 0*h^4*x*(1-x)| ≤ 3*|correction c 0 h x| ∧
    4*|correction c 1 h x| = |6*c 0*h^4*x*(1-x)| := by
  have hx : 0 < x*(1-x) := mul_pos x0 (by linarith)
  have hp : 0 < 6*c 0*h^4*x*(1-x) := by
    have : 0 < 6*c 0*h^4*(x*(1-x)) := by positivity
    linarith
  rw [abs_of_pos hp]
  refine ⟨hp, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    have e : 4*N^2*(6*c 0*h^4*x*(1-x)) = 6*c 0*h^2*(x*(1-x)) := by
      linear_combination (6*c 0*h^2*(x*(1-x))) * hN
    have k : 0 ≤ (x*(1-x)*h^2) * (c 0*(3/2 - 9/2*h^2) + 15/2*c 0*(x+x^2)
        + 5*c 1*(1+x) + 3*c 2) := by
      have : 0 ≤ 3/2 - 9/2*h^2 := by linarith
      positivity
    rw [e]
    unfold correction
    linarith
  · have e : correction c 1 h x = -(6*c 0*h^4*x*(1-x)/4) := by
      unfold correction; ring
    rw [e, abs_neg, abs_of_pos (by linarith)]
    ring

end OMA_H_O

open OMA.S_mo_346557 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_346557.main := by
  intro c a b h0 h1 h2
  refine ⟨bdry c a b, fun y hy => bdry_unique _ a b _ _ hy (bdry c a b), ?_⟩
  intro n hn h
  have hn0 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hh : 0 < h := by positivity
  have e1 : 2*(n:ℝ)*h = 1 := by
    change 2*(n:ℝ)*(1/(2*n)) = 1
    field_simp
  have e1' : ((2*n : ℕ):ℝ)*h = 1 := by push_cast; exact e1
  clear_value h
  have hS : ∀ i : ℕ, shoot (force c) h a b n i - exactY c a b (2*i*h) =
        6*c 0*h^4*(2*i*h)*(1-2*i*h) := by
    intro i
    simp only [shoot, startSlope, path, e1, exactY]
    ring
  have hC : ∀ (r : ℝ) (v : ℕ → ℝ), Solves (force c) r h a b n v → ∀ j ≤ 2*n,
      v j - exactY c a b (j*h) = correction c r h (j*h) := by
    intro r v hv j hj
    rw [solves_unique _ a b r h n (by omega) v _ hv (solves_exact c a b r h n e1') j hj]
    ring
  refine ⟨grid n hn h, ?_, fun i _ => hS i,
    fun r => ⟨⟨_, solves_exact c a b r h n e1'⟩, hC r⟩, ?_⟩
  · intro s
    simp only [startSlope, path, e1]
    constructor <;> intro H <;> linarith
  · intro v w hv hw i hi hin
    have E1 := hC 0 v hv (2*i) (by omega)
    have E2 := hC 1 w hw (2*i) (by omega)
    push_cast at E1 E2
    have hi' : (0:ℝ) < i := by exact_mod_cast hi
    have hin' : (i:ℝ) < n := by exact_mod_cast hin
    have hq : h ≤ 1/4 := by nlinarith
    have := cmp c h (2*i*h) n h0 h1 h2 hh
      (by linear_combination (2*(n:ℝ)*h + 1) * e1) (by nlinarith) (by positivity)
      (by nlinarith)
    simp only [hS, E1, E2]
    exact this
