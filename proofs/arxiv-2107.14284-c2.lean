import OMAStatements.S_arxiv_2107_14284_c2
import Mathlib

/-!
Proof of the arxiv-2107.14284-c2 edition.

First conjunct (Proposition 1.1): the merged proof of @dreadloop for the earlier edition
arxiv-2107.14284 (pull request 271169), copied with the names of this namespace.

Second conjunct (Conjecture 4.1): the classical Abelian argument. Write a_n = f(n+1) - L,
A_n = a_0 + ... + a_(n-1) and w_n = p_(n+1)^(-s). Then A_n = o(n), and summation by parts gives
Σ_(n<N) a_n w_n = A_N w_N + Σ_(n<N) A_(n+1) (w_n - w_(n+1)). The weights decrease, N w_N → 0, and
Σ (n+1) (w_n - w_(n+1)) ≤ Σ w_n, so the series converges and its value T(s) satisfies
|T(s)| ≤ K_ε + ε Σ w_n for every ε > 0. As s → 1+, Σ w_n → ∞ because Σ 1/p diverges, so
T(s) / Σ w_n → 0.
-/

open Filter Topology Finset

namespace OMA.Supernorm2107c2

noncomputable def x1 (i : ℕ+) : Nat.Primes := ⟨Nat.nth Nat.Prime (↑i - 1), Nat.prime_nth_prime _⟩

lemma abel_sum (b : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, b n * (w n : ℂ) = (∑ n ∈ range N, b n) * (w N : ℂ) +
      ∑ n ∈ range N, (∑ k ∈ range (n + 1), b k) * ((w n - w (n + 1) : ℝ) : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun n => (∑ k ∈ range (n + 1), b k) *
      ((w n - w (n + 1) : ℝ) : ℂ)), sum_range_succ b N]
    push_cast; ring

lemma tele (w : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, ((n : ℝ) + 1) * (w n - w (n + 1)) = ∑ n ∈ range N, w n - N * w N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih, sum_range_succ]; push_cast; ring

/-- For every ε > 0 the partial sums are at most K + ε n. -/
lemma lin_bound (B : ℕ → ℂ) (hB : Tendsto (fun N : ℕ => (1 / (N : ℂ)) * B N) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖B n‖ ≤ K + ε * n := by
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hB) ε hε
  refine ⟨∑ n ∈ range (N0 + 1), ‖B n‖, sum_nonneg (fun _ _ => norm_nonneg _), fun n => ?_⟩
  by_cases hn : n ≤ N0
  · have : ‖B n‖ ≤ ∑ n ∈ range (N0 + 1), ‖B n‖ :=
      single_le_sum (f := fun n => ‖B n‖) (fun _ _ => norm_nonneg _)
        (mem_range.2 (Nat.lt_succ_of_le hn))
    have : 0 ≤ ε * n := by positivity
    linarith
  · have h1 := hN0 n (by omega)
    rw [dist_zero_right, norm_mul, norm_div, norm_one, Complex.norm_natCast] at h1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [one_div, inv_mul_lt_iff₀ hnpos] at h1
    have : 0 ≤ ∑ n ∈ range (N0 + 1), ‖B n‖ := sum_nonneg (fun _ _ => norm_nonneg _)
    nlinarith

theorem core (b : ℕ → ℂ)
    (hb : Tendsto (fun N : ℕ => (1 / (N : ℂ)) * ∑ n ∈ range N, b n) atTop (𝓝 0))
    (w : ℝ → ℕ → ℝ) (hw0 : ∀ s, 1 < s → ∀ n, 0 ≤ w s n)
    (hanti : ∀ s, 1 < s → Antitone (w s)) (hsum : ∀ s, 1 < s → Summable (w s))
    (hnw : ∀ s, 1 < s → Tendsto (fun n : ℕ => (n : ℝ) * w s n) atTop (𝓝 0))
    (hW : Tendsto (fun s => ∑' n, w s n) (𝓝[>] 1) atTop) (hw1 : ∀ s, 1 < s → w s 0 ≤ 1) :
    ∃ T : ℝ → ℂ, (∀ s, 1 < s → Tendsto (fun N => ∑ n ∈ range N, b n * (w s n : ℂ)) atTop
      (𝓝 (T s))) ∧ Tendsto (fun s => T s / ((∑' n, w s n : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 0) := by
  set B : ℕ → ℂ := fun n => ∑ k ∈ range n, b k with hBdef
  set u : ℝ → ℕ → ℂ := fun s n => B (n + 1) * ((w s n - w s (n + 1) : ℝ) : ℂ) with hudef
  -- the differences are nonnegative
  have hd : ∀ s, 1 < s → ∀ n, 0 ≤ w s n - w s (n + 1) := fun s hs n =>
    sub_nonneg.2 (hanti s hs (Nat.le_succ n))
  -- a bound on the partial sums of the norms of u
  have hpart : ∀ s, 1 < s → ∀ (K ε : ℝ), 0 ≤ K → 0 ≤ ε → (∀ n : ℕ, ‖B n‖ ≤ K + ε * n) →
      ∀ N, ∑ n ∈ range N, ‖u s n‖ ≤ K + ε * ∑' n, w s n := by
    intro s hs K ε hK hε hBK N
    have h1 : ∀ n ∈ range N, ‖u s n‖ ≤ K * (w s n - w s (n + 1)) +
        ε * (((n : ℝ) + 1) * (w s n - w s (n + 1))) := by
      intro n _
      simp only [hudef, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd s hs n)]
      have := hBK (n + 1)
      push_cast at this
      nlinarith [hd s hs n]
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub', tele]
    have hwN := hw0 s hs N
    have hw00 := hw0 s hs 0
    have hle : ∑ n ∈ range N, w s n ≤ ∑' n, w s n :=
      (hsum s hs).sum_le_tsum _ (fun i _ => hw0 s hs i)
    have hNw : 0 ≤ (N : ℝ) * w s N := by positivity
    have := hw1 s hs
    nlinarith
  obtain ⟨K1, hK1, hB1⟩ := lin_bound B hb 1 one_pos
  have husum : ∀ s, 1 < s → Summable (u s) := by
    intro s hs
    refine Summable.of_norm ?_
    exact summable_of_sum_range_le (fun n => norm_nonneg _)
      (hpart s hs K1 1 hK1 zero_le_one hB1)
  refine ⟨fun s => ∑' n, u s n, fun s hs => ?_, ?_⟩
  · -- partial sums converge
    have e : (fun N => ∑ n ∈ range N, b n * (w s n : ℂ)) =
        fun N => B N * (w s N : ℂ) + ∑ n ∈ range N, u s n := by
      funext N; exact abel_sum b (w s) N
    rw [e]
    have h0 : Tendsto (fun N => B N * (w s N : ℂ)) atTop (𝓝 0) := by
      have hwt : Tendsto (w s) atTop (𝓝 0) := (hsum s hs).tendsto_atTop_zero
      have hg : Tendsto (fun N : ℕ => K1 * w s N + (N : ℝ) * w s N) atTop (𝓝 0) := by
        simpa using (hwt.const_mul K1).add (hnw s hs)
      refine squeeze_zero_norm (fun N => ?_) hg
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 s hs N)]
      have := hB1 N
      nlinarith [hw0 s hs N]
    simpa using h0.add (husum s hs).hasSum.tendsto_sum_nat
  · -- the ratio tends to zero
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK, hBK⟩ := lin_bound B hb (ε / 2) (by positivity)
    have hev := (tendsto_atTop.1 hW) (2 * K / ε + 1)
    filter_upwards [hev, self_mem_nhdsWithin] with s hs1 hs2
    have hs : 1 < s := hs2
    have hWpos : 0 < ∑' n, w s n := by
      have : 0 < 2 * K / ε + 1 := by positivity
      linarith
    have hT : ‖∑' n, u s n‖ ≤ K + ε / 2 * ∑' n, w s n := by
      refine (norm_tsum_le_tsum_norm (husum s hs).norm).trans ?_
      exact Real.tsum_le_of_sum_range_le (fun n => norm_nonneg _)
        (hpart s hs K (ε / 2) hK (by positivity) hBK)
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWpos,
      div_lt_iff₀ hWpos]
    have h2 : 2 * K < ε * ∑' n, w s n := by
      have := mul_lt_mul_of_pos_left (show 2 * K / ε < ∑' n, w s n by linarith) hε
      rwa [mul_div_cancel₀ _ hε.ne'] at this
    nlinarith

/-- The n-th prime (from 0) as an equivalence ℕ ≃ Nat.Primes. -/
noncomputable def ePrime : ℕ ≃ Nat.Primes where
  toFun n := ⟨Nat.nth Nat.Prime n, Nat.prime_nth_prime n⟩
  invFun p := Nat.count Nat.Prime p
  left_inv n := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
  right_inv p := Subtype.ext (Nat.nth_count p.2)

/-- The weights w_s(n) = p_(n+1)^(-s). -/
noncomputable def wt (s : ℝ) (n : ℕ) : ℝ := ((Nat.nth Nat.Prime n : ℕ) : ℝ) ^ (-s)

lemma nth_pos (n : ℕ) : (0 : ℝ) < ((Nat.nth Nat.Prime n : ℕ) : ℝ) :=
  Nat.cast_pos.2 (Nat.prime_nth_prime n).pos

lemma wt_nonneg (s : ℝ) (n : ℕ) : 0 ≤ wt s n := Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma wt_anti (s : ℝ) (hs : 1 < s) : Antitone (wt s) := fun m n hmn =>
  Real.rpow_le_rpow_of_nonpos (nth_pos m)
    (Nat.cast_le.2 ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hmn)) (by linarith)

lemma wt_summable (s : ℝ) (hs : 1 < s) : Summable (wt s) := by
  have h : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s)) :=
    Nat.Primes.summable_rpow.2 (by linarith)
  exact ePrime.summable_iff.2 h

lemma wt_tsum (s : ℝ) : ∑' n, wt s n = ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s) :=
  ePrime.tsum_eq (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s))

lemma wt_mul (s : ℝ) (hs : 1 < s) : Tendsto (fun n : ℕ => (n : ℝ) * wt s n) atTop (𝓝 0) := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hg : Tendsto (fun n : ℕ => ((Nat.nth Nat.Prime n : ℕ) : ℝ) ^ (-(s - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp
      (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop)
  refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _) (wt_nonneg s n)) (fun n => ?_) hg
  have hle : (n : ℝ) ≤ ((Nat.nth Nat.Prime n : ℕ) : ℝ) := Nat.cast_le.2 (hmono.id_le n)
  have e : ((Nat.nth Nat.Prime n : ℕ) : ℝ) ^ (-(s - 1)) =
      ((Nat.nth Nat.Prime n : ℕ) : ℝ) * wt s n := by
    rw [wt, show -(s - 1) = 1 + -s by ring, Real.rpow_add (nth_pos n), Real.rpow_one]
  rw [e]
  exact mul_le_mul_of_nonneg_right hle (wt_nonneg s n)

lemma wt_zero_le (s : ℝ) (hs : 1 < s) : wt s 0 ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 (Nat.prime_nth_prime 0).one_le)
    (by linarith)

lemma wt_tsum_atTop : Tendsto (fun s => ∑' n, wt s n) (𝓝[>] 1) atTop := by
  rw [tendsto_atTop]
  intro M
  have hns : ¬ Summable (wt 1) := by
    intro h
    apply Nat.Primes.not_summable_one_div
    have h2 : Summable ((fun p : Nat.Primes => (1 / (p : ℝ))) ∘ ePrime) := by
      refine h.congr (fun n => ?_)
      show ((Nat.nth Nat.Prime n : ℕ) : ℝ) ^ (-(1 : ℝ)) = 1 / ((Nat.nth Nat.Prime n : ℕ) : ℝ)
      rw [Real.rpow_neg_one, one_div]
    exact ePrime.summable_iff.1 h2
  have htop := (not_summable_iff_tendsto_nat_atTop_of_nonneg (wt_nonneg 1)).1 hns
  obtain ⟨N, hN⟩ := ((tendsto_atTop.1 htop) (M + 1)).exists
  have hc : Continuous (fun s : ℝ => ∑ n ∈ range N, wt s n) := by
    refine continuous_finsetSum _ (fun n _ => ?_)
    exact continuous_const.rpow continuous_neg (fun _ => Or.inl (nth_pos n).ne')
  have hev : ∀ᶠ s in 𝓝 (1 : ℝ), M < ∑ n ∈ range N, wt s n :=
    hc.continuousAt.eventually (lt_mem_nhds (by linarith))
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s h1 h2
  have hs : 1 < s := h2
  exact h1.le.trans ((wt_summable s hs).sum_le_tsum _ (fun i _ => wt_nonneg s i))

lemma icc_shift (g : ℕ → ℂ) (N : ℕ) : ∑ k ∈ Icc 1 N, g k = ∑ n ∈ range N, g (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

end OMA.Supernorm2107c2

open OMA.S_arxiv_2107_14284_c2 OMA.Supernorm2107c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2107_14284_c2.main := by
  refine ⟨?_, ?_⟩
  · have hf : supernorm = PrimeMultiset.prod ∘ Multiset.map x1 := by
      funext l
      show (l.map ithPrime).prod = (PrimeMultiset.toPNatMultiset (l.map x1)).prod
      unfold PrimeMultiset.toPNatMultiset
      rw [Multiset.map_map]
      rfl
    refine ⟨?_, by simp [supernorm], fun a b => by simp [supernorm]⟩
    rw [hf]
    exact PNat.factorMultisetEquiv.symm.bijective.comp
      ⟨Multiset.map_injective (fun a b h => PNat.eq (by
        have := Nat.nth_injective Nat.infinite_setOfPred_prime (congrArg Subtype.val h)
        have := a.pos; have := b.pos; omega)),
      Multiset.map_surjective_of_surjective (fun p => ⟨⟨Nat.count Nat.Prime p + 1, by omega⟩,
        Subtype.ext (by simp only [x1, PNat.mk_coe, Nat.add_sub_cancel]; exact Nat.nth_count p.2)⟩)⟩
  · intro f L hf
    set b : ℕ → ℂ := fun n => f (n + 1) - L with hbdef
    have hsumb : ∀ N : ℕ, ∑ n ∈ range N, b n = ∑ k ∈ Icc 1 N, f k - N * L := by
      intro N
      rw [icc_shift f N, hbdef, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    have hb : Tendsto (fun N : ℕ => (1 / (N : ℂ)) * ∑ n ∈ range N, b n) atTop (𝓝 0) := by
      have h := hf.sub_const L
      rw [sub_self] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      rw [hsumb, average]
      field_simp
    obtain ⟨T, hT1, hT2⟩ := core b hb wt (fun s _ n => wt_nonneg s n) wt_anti wt_summable wt_mul
      wt_tsum_atTop wt_zero_le
    refine ⟨fun s => T s + L * ((∑' n, wt s n : ℝ) : ℂ), fun s hs => ?_, ?_⟩
    · have e : primeSum f s = fun N => ∑ n ∈ range N, b n * (wt s n : ℂ) +
          L * ((∑ n ∈ range N, wt s n : ℝ) : ℂ) := by
        funext N
        rw [primeSum, icc_shift, hbdef, Complex.ofReal_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl (fun n _ => ?_)
        simp only [wt, Nat.add_sub_cancel]
        ring
      rw [e]
      refine (hT1 s hs).add (Tendsto.const_mul L ?_)
      exact (Complex.continuous_ofReal.tendsto _).comp (wt_summable s hs).hasSum.tendsto_sum_nat
    · have h := hT2.add_const L
      rw [zero_add] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : 1 < s := hs
      have hpos : 0 < ∑' n, wt s n :=
        (wt_summable s hs').tsum_pos (wt_nonneg s) 0 (Real.rpow_pos_of_pos (nth_pos 0) _)
      have hne : ((∑' n, wt s n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
      rw [primeZeta, ← wt_tsum]
      field_simp
