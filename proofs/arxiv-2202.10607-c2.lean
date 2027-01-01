import OMAStatements.S_arxiv_2202_10607_c2
import Mathlib

namespace Het2202
open Filter Topology OMA.S_arxiv_2202_10607_c2

lemma fix_r {r : ℝ} (h1 : 1 < r) (h2 : r ≤ 2) : 0 < 1 - 1 / r ∧ 1 - 1 / r ≤ 1 / 2 ∧ r * (1 - 1 / r) = r - 1 := by
  have h0 : 0 < r := by linarith
  have e : r * (1 - 1 / r) = r - 1 := by field_simp
  refine ⟨?_, ?_, e⟩
  · by_contra h; nlinarith
  · by_contra h; nlinarith

/-- limits along a recursion are fixed points -/
lemma lim_fix {r L : ℝ} {y : ℤ → ℝ} {l : Filter ℤ} [l.NeBot] (hl : Tendsto (fun i : ℤ => i + 1) l l)
    (hy : ∀ i, y (i + 1) = r * y i * (1 - y i)) (h : Tendsto y l (𝓝 L)) : L = r * L * (1 - L) := by
  have h1 : Tendsto (fun i => y (i + 1)) l (𝓝 L) := h.comp hl
  have h2 : Tendsto (fun i => y (i + 1)) l (𝓝 (r * L * (1 - L))) := by
    simp only [hy]
    exact (h.const_mul r).mul (tendsto_const_nhds.sub h)
  exact tendsto_nhds_unique h1 h2

lemma shiftTop : Tendsto (fun i : ℤ => i + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
lemma shiftBot : Tendsto (fun i : ℤ => i + 1) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id

lemma orbitY {r : ℝ} (h1 : 1 < r) (h2 : r ≤ 2) : ∃ y : ℤ → ℝ, (∀ i, y (i + 1) = r * y i * (1 - y i)) ∧
    (∀ i, 0 < y i ∧ y i < 1 - 1 / r) ∧ Tendsto y atBot (𝓝 0) ∧ Tendsto y atTop (𝓝 (1 - 1 / r)) := by
  obtain ⟨c0, c1, c2⟩ := fix_r h1 h2
  set c := 1 - 1 / r with hc
  have h0 : 0 < r := by linarith
  let S := {y : ℝ // 0 < y ∧ y < c}
  have up : ∀ y : S, 0 < r * y.1 * (1 - y.1) ∧ r * y.1 * (1 - y.1) < c ∧ y.1 < r * y.1 * (1 - y.1) := by
    rintro ⟨y, hy0, hy1⟩
    simp only
    have e : c - r * y * (1 - y) = (c - y) * (1 - r * y) := by linear_combination y * c2
    have e2 : r * y * (1 - y) - y = y * (r * (c - y)) := by linear_combination (-y) * c2
    have h3 : r * y < 1 := by nlinarith
    have h4 : 0 < (c - y) * (1 - r * y) := mul_pos (by linarith) (by linarith)
    have h5 : 0 < y * (r * (c - y)) := mul_pos hy0 (mul_pos h0 (by linarith))
    exact ⟨by linarith, by linarith, by linarith⟩
  have dn : ∀ y : S, ∃ z : S, z.1 < y.1 ∧ r * z.1 * (1 - z.1) = y.1 := by
    intro y
    have hcont : ContinuousOn (fun z : ℝ => r * z * (1 - z)) (Set.Icc 0 y.1) := by fun_prop
    obtain ⟨z, hz, hzy⟩ := intermediate_value_Icc y.2.1.le hcont
      (show y.1 ∈ _ from ⟨by simpa using y.2.1.le, (up y).2.2.le⟩)
    have hz0 : 0 < z := by
      rcases hz.1.eq_or_lt with h | h
      · rw [← h] at hzy; simp at hzy; linarith [y.2.1]
      · exact h
    have hzl : z < y.1 := by
      rcases hz.2.eq_or_lt with h | h
      · rw [h] at hzy; simp only at hzy; linarith [(up y).2.2]
      · exact h
    exact ⟨⟨z, hz0, hzl.trans y.2.2⟩, hzl, hzy⟩
  choose D hD1 hD2 using dn
  let U : S → S := fun y => ⟨r * y.1 * (1 - y.1), (up y).1, (up y).2.1⟩
  let y0 : S := ⟨c / 2, by linarith, by linarith⟩
  let y : ℤ → S := fun i => match i with
    | Int.ofNat n => U^[n] y0
    | Int.negSucc n => D^[n + 1] y0
  have hy : ∀ i, (y (i + 1)).1 = r * (y i).1 * (1 - (y i).1) := by
    intro i
    match i with
    | Int.ofNat n =>
      have : y (Int.ofNat n + 1) = U (y (Int.ofNat n)) := by
        change U^[n + 1] y0 = U (U^[n] y0)
        rw [Function.iterate_succ_apply']
      rw [this]
    | Int.negSucc 0 =>
      change y0.1 = _
      exact (hD2 y0).symm
    | Int.negSucc (n + 1) =>
      have e : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [e]
      change (D^[n + 1] y0).1 = r * (D^[n + 1 + 1] y0).1 * (1 - (D^[n + 1 + 1] y0).1)
      rw [Function.iterate_succ_apply' D (n + 1), hD2]
  have hmono : Monotone fun i => (y i).1 := monotone_int_of_le_succ fun i => by rw [hy]; exact (up (y i)).2.2.le
  have lims : ∀ L, L = r * L * (1 - L) → L = 0 ∨ L = c := by
    intro L hL
    have : L * (r * (c - L)) = 0 := by linear_combination L * c2 - hL
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · rcases mul_eq_zero.1 h with h | h
      · linarith
      · exact Or.inr (by linarith)
  refine ⟨fun i => (y i).1, hy, fun i => (y i).2, ?_, ?_⟩
  · have hb : BddBelow (Set.range fun i => (y i).1) := ⟨0, by rintro _ ⟨i, rfl⟩; exact (y i).2.1.le⟩
    have ht := tendsto_atBot_ciInf hmono hb
    rcases lims _ (lim_fix shiftBot hy ht) with h | h
    · rwa [h] at ht
    · have := ciInf_le hb 0
      rw [h] at this
      exact absurd (y 0).2.2 (not_lt.2 this)
  · have hb : BddAbove (Set.range fun i => (y i).1) := ⟨c, by rintro _ ⟨i, rfl⟩; exact (y i).2.2.le⟩
    have ht := tendsto_atTop_ciSup hmono hb
    rcases lims _ (lim_fix shiftTop hy ht) with h | h
    · have := le_ciSup hb 0
      rw [h] at this
      exact absurd (y 0).2.1 (not_lt.2 this)
    · rwa [h] at ht

lemma decay {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {x : ℤ → ℝ} {N : ℤ} (hx : ∀ i, 0 ≤ x i) (h : ∀ i ≥ N, x (i + 1) ≤ q * x i) :
    Tendsto x atTop (𝓝 0) := by
  have h1 : ∀ n : ℕ, x (N + n) ≤ q ^ n * x N := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := h (N + n) (by omega)
      push_cast
      rw [← add_assoc, pow_succ']
      nlinarith
  have h2 : Tendsto (fun n : ℕ => q ^ n * x N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (x N)
  have h3 : Tendsto (fun n : ℕ => x (N + n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => hx _) h1 h2
  have h4 : Tendsto (fun i : ℤ => (i - N).toNat) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (N + b)] with i hi
    omega
  refine (h3.comp h4).congr' ?_
  filter_upwards [eventually_ge_atTop N] with i hi
  simp only [Function.comp]
  congr 1; omega

lemma orbitX {r γ : ℝ} (h1 : 1 < r) (h2 : r ≤ 2) (hγ : r * Real.exp (-γ * (1 - 1 / r)) < 1) {y : ℤ → ℝ}
    (hy0 : ∀ i, 0 < y i) (hyb : Tendsto y atBot (𝓝 0)) (hyt : Tendsto y atTop (𝓝 (1 - 1 / r))) :
    ∃ x : ℤ → ℝ, (∀ i, x (i + 1) = r * x i * (1 - x i) * Real.exp (-γ * y i)) ∧
    (∀ i, 0 ≤ x i ∧ x i ≤ 1 - 1 / r) ∧ Tendsto x atBot (𝓝 (1 - 1 / r)) ∧ Tendsto x atTop (𝓝 0) := by
  obtain ⟨c0, c1, c2⟩ := fix_r h1 h2
  set c := 1 - 1 / r with hc
  have h0 : 0 < r := by linarith
  have hγ0 : 0 ≤ γ := by
    by_contra h
    have : 1 ≤ Real.exp (-γ * c) := Real.one_le_exp (by nlinarith)
    nlinarith
  have he1 : ∀ i, Real.exp (-γ * y i) ≤ 1 := fun i => Real.exp_le_one_iff.2 (by nlinarith [hy0 i])
  have mono : ∀ a b, 0 ≤ a → a ≤ b → b ≤ c → r * a * (1 - a) ≤ r * b * (1 - b) := by
    intro a b ha hab hb
    have : 0 ≤ r * ((b - a) * (1 - a - b)) := mul_nonneg h0.le (mul_nonneg (by linarith) (by linarith))
    nlinarith
  have fc : r * c * (1 - c) = c := by linear_combination (-c) * c2
  haveI : Fact ((0:ℝ) ≤ c) := ⟨c0.le⟩
  let Φ : (ℤ → Set.Icc 0 c) →o (ℤ → Set.Icc 0 c) :=
    { toFun := fun x i => ⟨r * (x (i - 1)).1 * (1 - (x (i - 1)).1) * Real.exp (-γ * y (i - 1)), by
        have hx := (x (i - 1)).2
        have h3 := mono _ _ hx.1 hx.2 le_rfl
        have h4 : 0 ≤ r * (x (i - 1)).1 * (1 - (x (i - 1)).1) :=
          mul_nonneg (mul_nonneg h0.le hx.1) (by linarith [hx.2])
        constructor
        · positivity
        · have := he1 (i - 1)
          have h5 := Real.exp_pos (-γ * y (i - 1))
          nlinarith⟩
      monotone' := by
        intro x x' h i
        have h3 := mono _ _ (x (i - 1)).2.1 (h (i - 1)) (x' (i - 1)).2.2
        exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le }
  let x := OrderHom.gfp Φ
  have hx : Φ x = x := OrderHom.map_gfp Φ
  have hrec : ∀ i, (x (i + 1)).1 = r * (x i).1 * (1 - (x i).1) * Real.exp (-γ * y i) := by
    intro i
    have := congrArg Subtype.val (congrFun hx (i + 1))
    rw [← this]
    change r * (x (i + 1 - 1)).1 * (1 - (x (i + 1 - 1)).1) * Real.exp (-γ * y (i + 1 - 1)) = _
    rw [add_sub_cancel_right]
  refine ⟨fun i => (x i).1, hrec, fun i => (x i).2, ?_, ?_⟩
  · rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨d, hd1, hd2⟩ := exists_between (max_lt ha c0)
      have hd0 : 0 < d := lt_of_le_of_lt (le_max_right _ _) hd1
      have had : a < d := lt_of_le_of_lt (le_max_left _ _) hd1
      have h3 : 1 < r * (1 - d) := by nlinarith
      have h4 : Tendsto (fun i => r * (1 - d) * Real.exp (-γ * y i)) atBot (𝓝 (r * (1 - d) * Real.exp (-γ * 0))) :=
        ((Real.continuous_exp.tendsto _).comp (hyb.const_mul (-γ))).const_mul _
      have h5 := (tendsto_order.1 h4).1 1 (by simpa using h3)
      obtain ⟨N, hN⟩ := eventually_atBot.1 h5
      let u : ℤ → Set.Icc 0 c := fun i => if i ≤ N then ⟨d, hd0.le, hd2.le⟩ else ⟨0, le_rfl, c0.le⟩
      have hu : u ≤ Φ u := by
        intro i
        by_cases hi : i ≤ N
        · have hu1 : u i = ⟨d, hd0.le, hd2.le⟩ := if_pos hi
          have hu2 : u (i - 1) = ⟨d, hd0.le, hd2.le⟩ := if_pos (by omega)
          rw [hu1]
          change d ≤ r * (u (i - 1)).1 * (1 - (u (i - 1)).1) * Real.exp (-γ * y (i - 1))
          rw [hu2]
          have := hN (i - 1) (by omega)
          simp only
          nlinarith
        · have hu1 : u i = ⟨0, le_rfl, c0.le⟩ := if_neg hi
          rw [hu1]
          exact (Φ u i).2.1
      have hle := OrderHom.le_gfp Φ hu
      filter_upwards [eventually_le_atBot N] with i hi
      have h6 : (u i).1 ≤ (x i).1 := hle i
      have hu1 : u i = ⟨d, hd0.le, hd2.le⟩ := if_pos hi
      rw [hu1] at h6
      exact lt_of_lt_of_le had h6
    · intro a ha
      exact Eventually.of_forall fun i => lt_of_le_of_lt (x i).2.2 ha
  · obtain ⟨q, hq1, hq2⟩ := exists_between hγ
    have h4 : Tendsto (fun i => r * Real.exp (-γ * y i)) atTop (𝓝 (r * Real.exp (-γ * c))) :=
      ((Real.continuous_exp.tendsto _).comp (hyt.const_mul (-γ))).const_mul _
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h4).2 q hq1)
    refine decay (q := q) (N := N) (le_trans (by positivity) hq1.le) hq2 (fun i => (x i).2.1) fun i hi => ?_
    rw [hrec]
    have h5 := hN i hi
    have h6 := (x i).2.1
    have h7 : 0 < r * Real.exp (-γ * y i) := by positivity
    have h8 : r * (x i).1 * (1 - (x i).1) * Real.exp (-γ * y i) = (r * Real.exp (-γ * y i)) * ((x i).1 * (1 - (x i).1)) := by
      ring
    rw [h8]
    have h9 : (x i).1 * (1 - (x i).1) ≤ (x i).1 := by nlinarith
    calc _ ≤ (r * Real.exp (-γ * y i)) * (x i).1 := mul_le_mul_of_nonneg_left h9 h7.le
      _ ≤ _ := mul_le_mul_of_nonneg_right h5.le h6

section net
variable {V : Type} [Fintype V] {A : V → V → Prop} {r γ : ℝ}

lemma state_in {Z : Set V} {k : V} (h : k ∈ Z) : state r Z k = 1 - 1 / r := if_pos h
lemma state_out {Z : Set V} {k : V} (h : k ∉ Z) : state r Z k = 0 := if_neg h

lemma step_zero {x : V → ℝ} {k : V} (h : ∀ j, A j k → x j = 0) : step r γ A x k = r * x k * (1 - x k) := by
  unfold step
  rw [Finset.sum_eq_zero, mul_zero, Real.exp_zero, mul_one]
  intro j _
  split_ifs with hj
  · exact h j hj
  · rfl

lemma connect (h1 : 1 < r) (h2 : r ≤ 2) (hγ : r * Real.exp (-γ * (1 - 1 / r)) < 1) (hA : ∀ k, ¬ A k k)
    (Z : Set V) (b : V) (hZ : Independent A Z) (hb : b ∉ Z) (hg : ∀ j ∈ Z, ¬ A j b) :
    Independent A (insert b {a ∈ Z | ¬ A b a}) ∧ Connects r γ A Z (insert b {a ∈ Z | ¬ A b a}) := by
  classical
  obtain ⟨c0, c1, c2⟩ := fix_r h1 h2
  obtain ⟨y, hy, hy1, hyb, hyt⟩ := orbitY h1 h2
  obtain ⟨x, hx, hx1, hxb, hxt⟩ := orbitX h1 h2 hγ (fun i => (hy1 i).1) hyb hyt
  refine ⟨?_, ?_, ?_⟩
  · rintro j hj k hk h
    rcases hj with rfl | hj <;> rcases hk with rfl | hk
    · exact hA _ h
    · exact hk.2 h
    · exact hg j hj.1 h
    · exact hZ j hj.1 k hk.1 h
  · intro h
    have := congrFun h b
    rw [state_out hb, state_in (Set.mem_insert _ _)] at this
    linarith
  · let w : ℤ → V → ℝ := fun i k => if k = b then y i else if k ∈ Z then (if A b k then x i else 1 - 1 / r) else 0
    have wb : ∀ i, w i b = y i := fun i => if_pos rfl
    have wa : ∀ i k, k ≠ b → k ∈ Z → A b k → w i k = x i := fun i k h h' h'' => by
      simp only [w, if_neg h, if_pos h', if_pos h'']
    have wc : ∀ i k, k ≠ b → k ∈ Z → ¬ A b k → w i k = 1 - 1 / r := fun i k h h' h'' => by
      simp only [w, if_neg h, if_pos h', if_neg h'']
    have w0 : ∀ i k, k ≠ b → k ∉ Z → w i k = 0 := fun i k h h' => by
      simp only [w, if_neg h, if_neg h']
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i
      constructor
      · ext k
        by_cases hkb : k = b
        · subst hkb
          rw [step_zero, wb, wb, hy]
          intro j hj
          exact w0 i j (fun h => hA k (h ▸ hj)) (fun h => hg j h hj)
        by_cases hkZ : k ∈ Z
        · by_cases hbk : A b k
          · rw [wa _ _ hkb hkZ hbk, hx]
            unfold step
            rw [wa _ _ hkb hkZ hbk]
            congr 2
            rw [Finset.sum_eq_single b]
            · rw [if_pos hbk, wb]
            · intro j _ hj
              split_ifs with hjk
              · exact w0 i j hj (fun h => hZ j h k hkZ hjk)
              · rfl
            · intro h; exact absurd (Finset.mem_univ b) h
          · rw [step_zero, wc _ _ hkb hkZ hbk, wc _ _ hkb hkZ hbk]
            · linear_combination (1 - 1 / r) * c2
            · intro j hj
              exact w0 i j (fun h => hbk (h ▸ hj)) (fun h => hZ j h k hkZ hj)
        · rw [w0 _ _ hkb hkZ]
          unfold step
          rw [w0 _ _ hkb hkZ]; ring
      · intro k
        by_cases hkb : k = b
        · subst hkb; rw [wb]; have := hy1 i; exact ⟨this.1.le, by linarith⟩
        by_cases hkZ : k ∈ Z
        · by_cases hbk : A b k
          · rw [wa _ _ hkb hkZ hbk]; have := hx1 i; exact ⟨this.1, by linarith⟩
          · rw [wc _ _ hkb hkZ hbk]; exact ⟨c0.le, by linarith⟩
        · rw [w0 _ _ hkb hkZ]; norm_num
    · rw [tendsto_pi_nhds]
      intro k
      by_cases hkb : k = b
      · subst hkb; simp only [wb]; rw [state_out hb]; exact hyb
      by_cases hkZ : k ∈ Z
      · rw [state_in hkZ]
        by_cases hbk : A b k
        · simp only [wa _ _ hkb hkZ hbk]; exact hxb
        · simp only [wc _ _ hkb hkZ hbk]; exact tendsto_const_nhds
      · simp only [w0 _ _ hkb hkZ]; rw [state_out hkZ]; exact tendsto_const_nhds
    · rw [tendsto_pi_nhds]
      intro k
      by_cases hkb : k = b
      · subst hkb; simp only [wb]; rw [state_in (Set.mem_insert _ _)]; exact hyt
      by_cases hkZ : k ∈ Z
      · by_cases hbk : A b k
        · simp only [wa _ _ hkb hkZ hbk]; rw [state_out]
          · exact hxt
          · rintro (h | h)
            · exact hkb h
            · exact h.2 hbk
        · simp only [wc _ _ hkb hkZ hbk]; rw [state_in (show k ∈ insert b {a ∈ Z | ¬ A b a} from Or.inr ⟨hkZ, hbk⟩)]; exact tendsto_const_nhds
      · simp only [w0 _ _ hkb hkZ]; rw [state_out]
        · exact tendsto_const_nhds
        · rintro (h | h)
          · exact hkb h
          · exact hkZ h.1

/-- contraction backwards in time forces zero -/
lemma back {q B : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {u : ℤ → ℝ} (hB : ∀ i, |u i| ≤ B)
    (h : ∀ᶠ i in atBot, |u (i + 1)| ≤ q * |u i|) : ∀ᶠ i in atBot, u i = 0 := by
  obtain ⟨N, hN⟩ := eventually_atBot.1 h
  filter_upwards [eventually_le_atBot N] with i hi
  have h1 : ∀ n : ℕ, |u i| ≤ q ^ n * B := by
    intro n
    have : ∀ m : ℕ, |u i| ≤ q ^ m * |u (i - m)| := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h3 := hN (i - (m + 1 : ℕ)) (by push_cast; omega)
        have e : i - ((m + 1 : ℕ) : ℤ) + 1 = i - m := by push_cast; ring
        rw [e] at h3
        calc _ ≤ _ := ih
          _ ≤ q ^ m * (q * |u (i - (m + 1 : ℕ))|) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = _ := by ring
    exact (this n).trans (mul_le_mul_of_nonneg_left (hB _) (by positivity))
  have h2 : Tendsto (fun n : ℕ => q ^ n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const B
  have := ge_of_tendsto' h2 h1
  exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))

lemma state_fixed (h1 : 1 < r) (h2 : r ≤ 2) {Z : Set V} (hZ : Independent A Z) : step r γ A (state r Z) = state r Z := by
  obtain ⟨c0, c1, c2⟩ := fix_r h1 h2
  ext k
  by_cases hk : k ∈ Z
  · rw [step_zero, state_in hk]
    · linear_combination (-(1 - 1 / r)) * c2
    · intro j hj
      exact state_out fun h => hZ j h k hk hj
  · unfold step; rw [state_out hk]; ring

lemma sink (h1 : 1 < r) (h2 : r ≤ 2) (hγ : r * Real.exp (-γ * (1 - 1 / r)) < 1)
    {Z : Set V} (hZ : IsKernel A Z) {x : ℤ → V → ℝ} (hx : IsOrbit r γ A x) (hl : Tendsto x atBot (𝓝 (state r Z))) :
    ∀ i, x i = state r Z := by
  classical
  obtain ⟨c0, c1, c2⟩ := fix_r h1 h2
  have h0 : 0 < r := by linarith
  have hγ0 : 0 ≤ γ := by
    by_contra h
    have : 1 ≤ Real.exp (-γ * (1 - 1 / r)) := Real.one_le_exp (by nlinarith)
    nlinarith
  rw [tendsto_pi_nhds] at hl
  have hoff : ∀ k, k ∉ Z → ∀ᶠ i in atBot, x i k = 0 := by
    intro k hk
    obtain ⟨j, hj, hjk⟩ := hZ.2 k hk
    obtain ⟨q, hq1, hq2⟩ := exists_between hγ
    have hlj := hl j
    rw [state_in hj] at hlj
    have h4 : Tendsto (fun i => r * Real.exp (-γ * x i j)) atBot (𝓝 (r * Real.exp (-γ * (1 - 1 / r)))) :=
      ((Real.continuous_exp.tendsto _).comp (hlj.const_mul (-γ))).const_mul _
    have h5 := (tendsto_order.1 h4).2 q hq1
    refine back (q := q) (B := 1) (le_trans (by positivity) hq1.le) hq2
      (fun i => by rw [abs_of_nonneg ((hx i).2 k).1]; exact ((hx i).2 k).2) ?_
    filter_upwards [h5] with i hi
    rw [abs_of_nonneg ((hx i).2 k).1, abs_of_nonneg ((hx (i + 1)).2 k).1, (hx i).1]
    unfold step
    have hs : x i j ≤ ∑ l, if A l k then x i l else 0 := by
      have := Finset.single_le_sum (f := fun l => if A l k then x i l else 0)
        (fun l _ => by split_ifs; exacts [((hx i).2 l).1, le_rfl]) (Finset.mem_univ j)
      simpa only [if_pos hjk] using this
    have he : Real.exp (-γ * ∑ l, if A l k then x i l else 0) ≤ Real.exp (-γ * x i j) :=
      Real.exp_le_exp.2 (by nlinarith)
    have ⟨p1, p2⟩ := (hx i).2 k
    calc r * x i k * (1 - x i k) * Real.exp (-γ * ∑ l, if A l k then x i l else 0)
        ≤ r * x i k * 1 * Real.exp (-γ * x i j) := by gcongr; linarith
      _ = (r * Real.exp (-γ * x i j)) * x i k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hi.le p1
  have hoff2 : ∀ᶠ i in atBot, ∀ k, k ∉ Z → x i k = 0 := by
    rw [eventually_all]
    intro k
    by_cases hk : k ∈ Z
    · exact Eventually.of_forall fun i h => absurd hk h
    · filter_upwards [hoff k hk] with i hi _ using hi
  have hon : ∀ k, k ∈ Z → ∀ᶠ i in atBot, x i k - (1 - 1 / r) = 0 := by
    intro k hk
    have hlk := hl k
    rw [state_in hk] at hlk
    obtain ⟨q, hq1, hq2⟩ := exists_between (show 2 - r < 1 by linarith)
    have h4 : Tendsto (fun i => |1 - r * x i k|) atBot (𝓝 |1 - r * (1 - 1 / r)|) :=
      (tendsto_const_nhds.sub (hlk.const_mul r)).abs
    have h6 : |1 - r * (1 - 1 / r)| = 2 - r := by rw [c2, abs_of_nonneg (by linarith)]; ring
    rw [h6] at h4
    have h5 := (tendsto_order.1 h4).2 q hq1
    refine back (q := q) (B := 1) (by linarith) hq2 (fun i => ?_) ?_
    · have := (hx i).2 k
      rw [abs_le]; constructor <;> linarith
    · filter_upwards [h5, hoff2] with i hi h7
      rw [(hx i).1, step_zero (fun j hj => h7 j fun h => hZ.1 j h k hk hj)]
      have : r * x i k * (1 - x i k) - (1 - 1 / r) = (1 - r * x i k) * (x i k - (1 - 1 / r)) := by
        linear_combination (-(x i k)) * c2
      rw [this, abs_mul]
      exact mul_le_mul_of_nonneg_right hi.le (abs_nonneg _)
  have hon2 : ∀ᶠ i in atBot, ∀ k, k ∈ Z → x i k - (1 - 1 / r) = 0 := by
    rw [eventually_all]
    intro k
    by_cases hk : k ∈ Z
    · filter_upwards [hon k hk] with i hi _ using hi
    · exact Eventually.of_forall fun i h => absurd h hk
  obtain ⟨N, hN⟩ := eventually_atBot.1 (hoff2.and hon2)
  have hN' : ∀ i ≤ N, x i = state r Z := by
    intro i hi
    ext k
    by_cases hk : k ∈ Z
    · rw [state_in hk]; linarith [(hN i hi).2 k hk]
    · rw [state_out hk]; exact (hN i hi).1 k hk
  have hfw : ∀ n : ℕ, x (N + n) = state r Z := by
    intro n
    induction n with
    | zero => exact hN' _ (by simp)
    | succ n ih =>
      push_cast
      rw [← add_assoc, (hx _).1, ih, state_fixed h1 h2 hZ.1]
  intro i
  rcases le_total i N with h | h
  · exact hN' i h
  · have := hfw (i - N).toNat
    rwa [show N + ((i - N).toNat : ℤ) = i by omega] at this

lemma cycle [Nonempty V] (h1 : 1 < r) (h2 : r ≤ 2) (hγ : r * Real.exp (-γ * (1 - 1 / r)) < 1) (hA : ∀ k, ¬ A k k)
    (hno : ∀ Z : Set V, ¬ IsKernel A Z) :
      ∃ (n : ℕ) (Z : ℕ → Set V), 0 < n ∧ (∀ i, Z (i + n) = Z i) ∧
        ∀ i, (Z i).Nonempty ∧ Independent A (Z i) ∧ Connects r γ A (Z i) (Z (i + 1)) := by
  let S := {Z : Set V // Z.Nonempty ∧ Independent A Z}
  have hnext : ∀ Z : S, ∃ W : S, Connects r γ A Z.1 W.1 := by
    rintro ⟨Z, hne, hZ⟩
    have h := hno Z
    have : ∃ b, b ∉ Z ∧ ∀ j ∈ Z, ¬ A j b := by
      by_contra hc
      push Not at hc
      exact h ⟨hZ, fun k hk => hc k hk⟩
    obtain ⟨b, hb, hg⟩ := this
    have := connect h1 h2 hγ hA Z b hZ hb hg
    exact ⟨⟨_, ⟨b, Set.mem_insert _ _⟩, this.1⟩, this.2⟩
  choose F hF using hnext
  obtain ⟨v⟩ := ‹Nonempty V›
  let z0 : S := ⟨{v}, ⟨v, rfl⟩, by rintro j rfl k rfl; exact hA _⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => F^[n] z0)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm he.symm (by omega)
  refine ⟨b - a, fun i => (F^[i] (F^[a] z0)).1, by omega, fun i => ?_, fun i => ?_⟩
  · simp only
    rw [Function.iterate_add_apply, ← Function.iterate_add_apply F (b - a) a, show b - a + a = b by omega]
    rw [he]
  · refine ⟨(F^[i] (F^[a] z0)).2.1, (F^[i] (F^[a] z0)).2.2, ?_⟩
    change Connects r γ A (F^[i] (F^[a] z0)).1 (F^[i + 1] (F^[a] z0)).1
    rw [Function.iterate_succ_apply']
    exact hF _

end net
end Het2202

open Het2202 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_10607_c2.main := by
  intro V _ _ A r γ hA h1 h2 hγ
  exact ⟨fun Z b hZ hb hg => connect h1 h2 hγ hA Z b hZ hb hg, fun Z hZ x hx hl => sink h1 h2 hγ hZ hx hl,
    fun hno => cycle h1 h2 hγ hA hno⟩
