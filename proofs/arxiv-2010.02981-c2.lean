import OMAStatements.S_arxiv_2010_02981_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum


open OMA.S_arxiv_2010_02981_c2 Finset

private def cap (u : Wave) (b : ℝ) := ∀ t, mass t u ≤ b

set_option maxHeartbeats 1800000 in
private theorem capBase {s : Finset ℤ} {u : Wave} (h : ∀ i ∉ s, u i = 0) :
    cap u (mass s u) := by
  intro t
  calc
    mass t u ≤ mass (s ∪ t) u :=
      sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => sq_nonneg _)
    _ = mass s u := by
      symm
      apply sum_subset subset_union_left
      intro i _ hi
      simp [h i hi]

set_option maxHeartbeats 1800000 in
private theorem shift {u : Wave} {b : ℝ} (h : cap u b) (s : Finset ℤ) (k : ℤ) :
    ∑ i ∈ s, u (i+k)^2 ≤ b := by
  have hi : Set.InjOn (fun i : ℤ => i+k) (↑s) := by
    intro i _ j _ e
    exact add_right_cancel e
  have H := h (s.image (fun i => i+k))
  unfold mass at H
  rw [sum_image hi] at H
  exact H

set_option maxHeartbeats 1800000 in
private theorem five (x a b c d : ℝ) :
    (x+(a+b)/4+(c+d)/20)^2 ≤ 4*x^2+a^2+b^2+c^2+d^2 := by
  have pair (u v : ℝ) : (u+v)^2 ≤ 2*u^2+2*v^2 := by
    nlinarith [sq_nonneg (u-v)]
  linarith [pair (x+(a+b)/4) ((c+d)/20),pair x ((a+b)/4),pair a b,pair c d,
    sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d]

set_option maxHeartbeats 1800000 in
private theorem capStep {u : Wave} {b : ℝ} (h : cap u b) : cap (C u) (8*b) := by
  intro s
  unfold mass
  apply le_trans (sum_le_sum (s:=s)
    (fun i _ => five (u i) (u (i+1)) (u (i + (-1))) (u (i+2)) (u (i + (-2)))))
  simp only [sum_add_distrib, ← mul_sum]
  have hs := h s
  unfold mass at hs
  linarith [shift h s 1,shift h s (-1),shift h s 2,shift h s (-2)]

set_option maxHeartbeats 1800000 in
private theorem bdd (r k : ℝ) : BddAbove (trials r k) := by
  refine ⟨64*r^2,?_⟩
  rintro y (rfl | ⟨s,t,u,hs,hp,rfl⟩)
  · exact mul_nonneg (by norm_num) (sq_nonneg r)
  · apply (div_le_iff₀ hp).2
    have h := mul_le_mul_of_nonneg_left (capStep (capStep (capBase hs)) t) (sq_nonneg r)
    have hk : 0 ≤ kinetic k s u :=
      sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith

set_option maxHeartbeats 1800000 in
private theorem moment : mass cubeModes (C (C φ)) = 24256427/6400000 := by
  norm_num [mass, cubeModes, sum_insert, C, φ]

set_option maxHeartbeats 1800000 in
private theorem kin (k : ℝ) :
    kinetic k modes φ = 29/200 + (113/100)*k^2 := by
  norm_num [kinetic,modes,sum_insert,φ]
  ring

set_option maxHeartbeats 1800000 in
private theorem minor (r k : ℝ) (lo : 21/50 ≤ r) (hi : r ≤ 23/50) :
    4/3 * cost r + 1/200 + 1/12 - k^2 ≤ band r k := by
  have m : mass modes φ = 113/100 := by norm_num [mass,modes,sum_insert,φ]
  have h : (r^2 * mass cubeModes (C (C φ)) - kinetic k modes φ) / mass modes φ ∈
      trials r k := by
    refine Or.inr ⟨modes,cubeModes,φ,?_,by rw [m]; norm_num,rfl⟩
    intro i hi'
    simp [modes] at hi'
    simp [φ,hi']
  apply le_trans _ (le_csSup (bdd r k) h)
  rw [kin,m,cost,moment]
  have B : 0 ≤ 24256427/4800000*r + 14820676897/13560000000 := by linarith
  have d := mul_nonneg (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) B
  linarith

set_option maxHeartbeats 1800000 in
private theorem midpoint (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ range n, (mid n i)^2) ≤ (n:ℝ)/12 := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have calcSum (m : ℕ) :
      (∑ i ∈ range m, (2*(i:ℝ)+1-n)^2) =
      (m:ℝ)*(4*(m:ℝ)^2-6*(n:ℝ)*m+3*(n:ℝ)^2-1)/3 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; push_cast; ring
  simp only [mid,div_pow]
  conv_lhs => simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  rw [calcSum]
  apply (div_le_iff₀ (pow_pos (mul_pos (by norm_num) pos) 2)).2
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_02981_c2.main := by
  intro r lo hi
  have level (n : ℕ) (hn : 0 < n) : 4/3 * cost r + 1/200 ≤ avg r n := by
    have pos : 0 < (n:ℝ) := by exact_mod_cast hn
    apply (le_div_iff₀ pos).2
    have hs := sum_le_sum (s:=range n) (fun i _ => minor r (mid n i) lo hi)
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hs
    linarith [midpoint n hn]
  refine ⟨by rw [cost,moment],fun k => ⟨bdd r k,minor r k lo hi⟩,level,?_⟩
  intro L hl
  apply le_of_not_gt
  intro bad
  obtain ⟨N,hN⟩ := hl _ (sub_pos.mpr bad)
  have e := (abs_lt.mp (hN (N+1) (Nat.lt_succ_self N))).2
  linarith [level (N+1) (Nat.succ_pos N)]
