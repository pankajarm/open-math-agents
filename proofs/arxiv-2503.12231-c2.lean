import OMAStatements.S_arxiv_2503_12231_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2503_12231_c2

private lemma floorTest {c T : ℝ} (h : 0 < c*T^2) (u : ℝ → ℝ → ℝ)
    (τ x : ℝ) : -36 / (c*T^2) ≤ testTerm c T u τ x := by
  apply (div_le_iff₀ h).mpr
  unfold testTerm
  nlinarith only [sq_nonneg (c * T^2 * (1-τ)^2 * u (T*τ) x + 6)]

private lemma avgBound {B : ℝ} (f : ℕ → ℝ) (h : ∀ i, B ≤ f i)
    (n : ℕ) (hn : 0 < n) : B ≤ avg n f := by
  have partialBound (m : ℕ) : B * (m:ℝ) ≤ sumN f m := by
    induction m with
    | zero => simp [sumN]
    | succ m ih =>
      rw [sumN,Nat.cast_succ,mul_add,mul_one]
      exact add_le_add ih (h m)
  exact (le_div_iff₀ (show (0 : ℝ) < n by exact_mod_cast hn)).mpr (partialBound n)

private lemma massBound {c T R M V : ℝ} {u : ℝ → ℝ → ℝ}
    (hc : 0 < c) (ht : 1 ≤ T) (hr : 0 < R) (s : strip c T R M V u) :
    -72*R ≤ (4*M + T*V)*(c*T^2) := by
  have hp : 0 < c*T^2 := mul_pos hc (pow_pos (by linarith : 0 < T) _)
  let B := -36 / (c*T^2)
  have hgrid (n : ℕ) (hn : 0 < n) : 2*R*B ≤ grid c T R u n := by
    apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ 2*R)
    exact avgBound _ (fun i => avgBound _ (fun j => floorTest hp u _ _) n hn) n hn
  have lim : 2*R*B ≤ 4*M+T*V := by
    by_contra! h
    obtain ⟨N,hN⟩ := s.2 _ (sub_pos.mpr h)
    linarith [(abs_lt.mp (hN (N+1) (by omega))).2, hgrid (N+1) (by omega)]
  unfold B at lim
  rw [← mul_div_assoc] at lim
  linarith only [(div_le_iff₀ hp).mp lim]
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_12231_c2.main := by
  intro c M V u hc hm hv
  have growth (T R : ℝ) (ht : 1 ≤ T) (hr : 0 < R) (hs : strip c T R M V u) :
      (-4*M-T*V)*c*T^2 ≤ 72*R ∧ (-M)*c*T^2 ≤ 18*R := by
    have ht' : 0 < T := by linarith
    have h := massBound hc ht hr hs
    have hv' : T*V*(c*T^2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht'.le hv) (mul_nonneg hc.le (sq_nonneg _))
    constructor <;> linarith only [h, hv']
  refine ⟨growth, ?_⟩
  rintro ⟨R, C, hC⟩
  have hd : 0 < (-M)*c := mul_pos (neg_pos.mpr hm) hc
  let T := max 1 (18*C/((-M)*c) + 1)
  have ht : 1 ≤ T := le_max_left _ _
  have ht' : 0 < T := by linarith
  have ht'' : 18*C/((-M)*c) < T :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hb := mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp ht'') ht'
  obtain ⟨hr, hs, hu⟩ := hC T ht
  linarith only [hb, (growth T _ ht hr hs).2, hu]
