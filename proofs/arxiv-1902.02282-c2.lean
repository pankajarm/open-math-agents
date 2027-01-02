import OMAStatements.S_arxiv_1902_02282_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_1902_02282_c2

private lemma compareHinge : ∀ (D M : ℝ → ℝ) (A R G k : ℝ),
    expansion D A R → expansion M A (k*G) →
    (k*G ≤ R ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ,
      0 < t → t < δ → D t ≤ M t + ε*t^4) ∧
    (k*G < R → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → D t < M t) := by
  intro D M A R G k hd hm
  have approx (e : ℝ) (he : 0 < e) : ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ,
      0 < t → t < d → |3 * (D t - M t) + (R-k*G)*t^4| ≤ 2*e*t^4 := by
    obtain ⟨x,hx,u⟩ := hd e he
    obtain ⟨y,hy,v⟩ := hm e he
    refine ⟨min x y,lt_min hx hy,fun t ht h => ?_⟩
    obtain ⟨lx,ux⟩ := abs_le.mp (u t ht (lt_min_iff.mp h).1)
    obtain ⟨ly,uy⟩ := abs_le.mp (v t ht (lt_min_iff.mp h).2)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro gap e he
    obtain ⟨d,hd',a⟩ := approx e he
    refine ⟨d,hd',fun t pt td => ?_⟩
    have pw := pow_pos pt 4
    linarith only [(abs_le.mp (a t pt td)).2, mul_le_mul_of_nonneg_right gap pw.le, mul_pos he pw]
  · intro upper
    apply le_of_not_gt
    intro lt
    let e := (k*G-R)/6
    have he : 0 < e := by unfold e; linarith
    obtain ⟨d,dp,a⟩ := approx e he
    obtain ⟨y,yp,u⟩ := upper e he
    let t := min d y / 2
    have pt : 0 < t := half_pos (lt_min dp yp)
    have lt' : t < min d y := half_lt_self (lt_min dp yp)
    have l := (abs_le.mp (a t pt (lt_min_iff.mp lt').1)).1
    have z := u t pt (lt_min_iff.mp lt').2
    have p := mul_pos he (pow_pos pt 4)
    unfold e at l z p
    linarith only [l,z,p]
  · intro gap
    let e := (R-k*G)/3
    have he : 0 < e := by unfold e; linarith
    obtain ⟨d,dp,a⟩ := approx e he
    refine ⟨d,dp,fun t ht h => ?_⟩
    have u := (abs_le.mp (a t ht h)).2
    have p := mul_pos he (pow_pos ht 4)
    unfold e at u p
    linarith only [u,p]

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_02282_c2.main := by
  intro Z W d m E F a b c k hs hm
  have fact (x y : Vec) : curv a b c x y = (a*c-b^2)*gram x y := by
    unfold curv second gram ip
    ring
  have pos (x y : Vec) : 0 ≤ gram x y := by
    rw [show gram x y = (x.1*y.2-x.2*y.1)^2 by unfold gram ip;ring]
    exact sq_nonneg _
  have equiv : (∀ x y, k*gram x y ≤ curv a b c x y) ↔ k ≤ a*c-b^2 := by
    constructor
    · intro h
      have r := h (1,0) (0,1)
      rw [fact] at r
      simpa [gram,ip] using r
    · intro h x y
      rw [fact]
      exact mul_le_mul_of_nonneg_right h (pos x y)
  have hinge (x y : Vec) := compareHinge _ _ _ _ _ _ (hs x y) (hm x y)
  refine ⟨equiv,⟨?_,?_⟩,?_⟩
  · intro h x y
    exact (hinge x y).1.mp (equiv.mpr h x y)
  · intro h
    exact equiv.mp (fun x y => (hinge x y).1.mpr (h x y))
  · intro h x y indep
    apply (hinge x y).2
    rw [fact]
    exact mul_lt_mul_of_pos_right h indep
