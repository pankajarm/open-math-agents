import OMAStatements.S_arxiv_2607_08401_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2607_08401_c2 Finset

private lemma sample_in {l r : ℝ} (h : l ≤ r) {n j : ℕ} (hj : j ∈ range n)
    (w : ℕ → ℝ) (hw : Tags n w) :
    l ≤ sample l r n j w ∧ sample l r n j w ≤ r := by
  have jj := mem_range.mp hj
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have p : 0 ≤ ((j : ℝ)+w j)/n :=
    div_nonneg (add_nonneg (Nat.cast_nonneg _) (hw j jj).1) hn.le
  have q : ((j : ℝ)+w j)/n ≤ 1 := by
    rw [div_le_iff₀ hn, one_mul]
    have jp : ((j+1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr jj
    rw [Nat.cast_add,Nat.cast_one] at jp
    exact (add_le_add le_rfl (hw j jj).2).trans jp
  unfold sample
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) p)
  · linarith [mul_le_mul_of_nonneg_left q (sub_nonneg.mpr h)]

private lemma outer_area (f : ℝ → ℝ) (K : ℝ) (h : ∀ x, (f x)^2 ≤ K)
    (l r : ℝ) (hl : l ≤ r) (n : ℕ) (hn : 0 < n) :
    ∀ w, 0 ≤ area f l r n w ∧ area f l r n w ≤ (r-l)*K := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  intro w
  have m := div_nonneg (sub_nonneg.mpr hl) pos.le
  unfold area
  constructor
  · exact mul_nonneg m (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · apply le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := range n) (fun i _ => h (sample l r n i w))) m)
    rw [Finset.sum_const,card_range,nsmul_eq_mul,← mul_assoc,div_mul_cancel₀ _ pos.ne']

private lemma plateau (f : ℝ → ℝ) (l r A : ℝ) (hl : l ≤ r)
    (h : ∀ x, l ≤ x → x ≤ r → f x = A) (n : ℕ) (hn : 0 < n) :
    ∀ w, Tags n w → area f l r n w = (r-l)*A^2 := by
  intro w hw
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold area
  have eq : (∑ j ∈ range n, (f (sample l r n j w))^2) = ∑ _j ∈ range n, A^2 := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨p,q⟩ := sample_in hl hj w hw
    rw [h _ p q]
  rw [eq,Finset.sum_const,card_range,nsmul_eq_mul,← mul_assoc,div_mul_cancel₀ _ pos.ne']

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08401_c2.main := by
  intro f M u v A a b K ab hk profile thin
  have bound (t : ℝ) (ht : 1 ≤ t) :
      A^2*(b-a)*t ≤ M t ∧ M t ≤ A^2*(b-a)*t + K*(u t + v t) := by
    obtain ⟨hu,hv,h,flat,_,conv⟩ := profile t ht
    have tt : 0 ≤ t := by linarith
    have err (ε : ℝ) (he : 0 < ε) :
        A^2*(b-a)*t < M t + ε ∧ M t < A^2*(b-a)*t + K*(u t+v t) + ε := by
      obtain ⟨N, small⟩ := conv ε he
      let w : ℕ → ℝ := fun _ => 0
      have hw : Tags (N+1) w := fun _ _ => ⟨le_rfl,zero_le_one⟩
      have approx := abs_lt.mp (small (N+1) (by omega) w w w hw hw hw)
      have x := outer_area (f t) K h (a*t-u t) (a*t) (by linarith) (N+1) (by omega) w
      have y := outer_area (f t) K h (b*t) (b*t+v t) (by linarith) (N+1) (by omega) w
      have z := plateau (f t) (a*t) (b*t) A (mul_le_mul_of_nonneg_right ab.le tt)
        flat (N+1) (by omega) w hw
      constructor <;> linarith
    constructor
    · apply le_of_not_gt
      intro bad
      linarith [(err _ (sub_pos.mpr bad)).1]
    · apply le_of_not_gt
      intro bad
      linarith [(err _ (sub_pos.mpr bad)).2]
  let C := A^2*(b-a)
  have estimate (ε : ℝ) (he : 0 < ε) : ∃ T ≥ 1, ∀ t ≥ T, C ≤ M t/t ∧ M t/t < C + ε := by
    obtain ⟨T,hT,small⟩ := thin _ (div_pos he hk)
    refine ⟨T,hT,?_⟩
    intro t ht
    have tt : 0 < t := by linarith
    obtain ⟨lo,hi⟩ := bound t (hT.trans ht)
    have clos : K*(u t+v t) < ε*t := by
      apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left (small t ht) hk)
      rw [← mul_assoc,mul_div_cancel₀ _ hk.ne']
    have below : A^2*(b-a) ≤ M t/t := (le_div_iff₀ tt).mpr lo
    have above : M t/t < A^2*(b-a) + ε := (div_lt_iff₀ tt).mpr (by linarith)
    exact ⟨below,above⟩
  refine ⟨bound,?_,?_⟩
  · intro ε he
    obtain ⟨T,hT,est⟩ := estimate ε he
    refine ⟨T,hT,?_⟩
    intro t ht
    change |M t/t - C| < ε
    obtain ⟨lo,hi⟩ := est t ht
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · intro ε he
    have hc : 0 ≤ C := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ab.le)
    obtain ⟨T,hT,est⟩ := estimate (ε^2) (pow_pos he _)
    refine ⟨T,hT,?_⟩
    intro t ht
    obtain ⟨lo,hi⟩ := est t ht
    have pos : 0 < Real.sqrt C + ε := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) he
    have root : Real.sqrt (M t/t) < Real.sqrt C + ε := by
      apply (Real.sqrt_lt' pos).mpr
      linarith [Real.sq_sqrt hc, mul_nonneg (Real.sqrt_nonneg C) he.le]
    rw [← Real.sqrt_div' _ (by linarith : 0 ≤ t)]
    change |Real.sqrt (M t/t) - Real.sqrt C| < ε
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt lo))]
    linarith
