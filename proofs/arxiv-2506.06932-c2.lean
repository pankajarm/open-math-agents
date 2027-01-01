import OMAStatements.S_arxiv_2506_06932_c2
import Mathlib

namespace Z5A
open OMA.S_arxiv_2506_06932_c2 Topology

variable {p : ℕ} [hp : Fact p.Prime]

lemma norm_nat (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  have := PadicComplex.norm_extends' p (n : ℚ_[p])
  simpa using this

lemma nat_le (n : ℕ) : ‖(n : ℂ_[p])‖ ≤ 1 := by
  rw [norm_nat]; exact_mod_cast Padic.norm_int_le_one (p := p) (n : ℤ)

lemma np : ‖(p : ℂ_[p])‖ < 1 ∧ 0 < ‖(p : ℂ_[p])‖ := by
  rw [norm_nat]
  exact ⟨Padic.norm_p_lt_one, norm_pos_iff.2 (by exact_mod_cast hp.1.ne_zero)⟩

lemma prime_ge {q : ℕ} (hq : q.Prime) : ‖(p : ℂ_[p])‖ ≤ ‖(q : ℂ_[p])‖ := by
  by_cases h : p = q
  · subst h; exact le_rfl
  · have : ‖(q : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.1 hq).2 h)
    rw [norm_nat q, this]; exact np.1.le

lemma bin {z : ℂ_[p]} (hz : ‖z‖ ≤ 1) (m : ℕ) : ∃ c : ℂ_[p], ‖c‖ ≤ 1 ∧ (1 + z) ^ m = 1 + m * z + z ^ 2 * c := by
  induction m with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨m + c * (1 + z), ?_, by rw [pow_succ, h]; push_cast; ring⟩
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (nat_le m) ?_)
    rw [norm_mul]
    refine mul_le_one₀ hc (norm_nonneg _) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) hz))

lemma key (m : ℕ) : ∀ z : ℂ_[p], ‖z‖ ≤ ‖(p : ℂ_[p])‖ ^ 2 → ‖(1 + z) ^ m - 1‖ = ‖(m : ℂ_[p])‖ * ‖z‖ := by
  have h1 := (np (p := p)).1
  have h0 := (np (p := p)).2
  induction m using Nat.recOnMul with
  | zero => intro z _; simp
  | one => intro z _; simp
  | prime q hq =>
    intro z hz
    by_cases z0 : z = 0
    · simp [z0]
    have zp : 0 < ‖z‖ := norm_pos_iff.2 z0
    obtain ⟨c, hc, h⟩ := bin (hz.trans (by nlinarith)) q
    have e : (1 + z) ^ q - 1 = z ^ 2 * c + q * z := by rw [h]; ring
    have l : ‖z ^ 2 * c‖ < ‖(q : ℂ_[p]) * z‖ := by
      rw [norm_mul, norm_mul, norm_pow]
      calc ‖z‖ ^ 2 * ‖c‖ ≤ ‖z‖ ^ 2 * 1 := by gcongr
        _ = ‖z‖ * ‖z‖ := by ring
        _ < ‖(q : ℂ_[p])‖ * ‖z‖ := by
          gcongr
          have := prime_ge (p := p) hq
          nlinarith
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne, max_eq_right l.le, norm_mul]
  | mul a b ha hb =>
    intro z hz
    have e := ha z hz
    have := hb ((1 + z) ^ a - 1) (by
      rw [e]; exact (mul_le_of_le_one_left (norm_nonneg _) (nat_le a)).trans hz)
    rw [pow_mul, Nat.cast_mul, norm_mul, mul_comm ‖(a : ℂ_[p])‖, mul_assoc, ← e, ← this]
    congr 2; ring

lemma pow_ratio {x y : ℂ_[p]} {a b c d : ℕ} (hx : x ∈ disc p) (h : ‖x‖ ^ a = ‖y‖ ^ b) (h' : ‖x‖ ^ c = ‖y‖ ^ d) :
    a * d = c * b := by
  have : ‖x‖ ^ (a * d) = ‖x‖ ^ (c * b) := by rw [pow_mul, h, pow_mul, h', ← pow_mul, ← pow_mul, mul_comm]
  exact (pow_right_strictAnti₀ hx.1 hx.2).injective this

/-- Points near `(x, y (1 + p^n))` are not isogenous when `x` and `y` are. -/
lemma avoid {x y : ℂ_[p]} (hx : x ∈ disc p) (hy : y ∈ disc p) (h : Isog x y) {n : ℕ} (hn : 2 ≤ n) :
    ∃ ε > 0, ∀ u v : ℂ_[p], ‖u - x‖ < ε → ‖v - y * (1 + (p : ℂ_[p]) ^ n)‖ < ε → ¬ Isog u v := by
  obtain ⟨c, d, hc, hd, e⟩ := h
  have h1 := (np (p := p)).1
  have h0 := (np (p := p)).2
  have hx0 : x ≠ 0 := norm_pos_iff.1 hx.1
  have hy0 : y ≠ 0 := norm_pos_iff.1 hy.1
  have hd0 : 0 < ‖(d : ℂ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast hd.ne')
  set P := ‖(p : ℂ_[p])‖ with hP
  have hPn : P ^ n ≤ P ^ 2 := pow_le_pow_of_le_one h0.le h1.le hn
  have hPn0 : 0 < P ^ n := by positivity
  have hP2 : P ^ 2 < 1 := by nlinarith
  refine ⟨min (P ^ n * ‖y‖) (‖(d : ℂ_[p])‖ * P ^ n * ‖x‖),
    lt_min (mul_pos hPn0 hy.1) (mul_pos (mul_pos hd0 hPn0) hx.1), ?_⟩
  rintro u v hu hv ⟨a, b, ha, hb, e'⟩
  obtain ⟨s, rfl⟩ : ∃ s, u = x * (1 + s) := ⟨(u - x) / x, by field_simp; ring⟩
  obtain ⟨r, rfl⟩ : ∃ r, v = y * (1 + r) := ⟨(v - y) / y, by field_simp; ring⟩
  have hs : ‖s‖ < ‖(d : ℂ_[p])‖ * P ^ n := by
    have := hu.trans_le (min_le_right _ _)
    rw [show x * (1 + s) - x = s * x by ring, norm_mul] at this
    exact lt_of_mul_lt_mul_right this hx.1.le
  have hr : ‖r‖ = P ^ n := by
    have := hv.trans_le (min_le_left _ _)
    rw [show y * (1 + r) - y * (1 + (p : ℂ_[p]) ^ n) = (r - (p : ℂ_[p]) ^ n) * y by ring, norm_mul] at this
    have := lt_of_mul_lt_mul_right this hy.1.le
    have e1 : ‖(p : ℂ_[p]) ^ n‖ = P ^ n := by rw [norm_pow]
    have e2 : r = (r - (p : ℂ_[p]) ^ n) + (p : ℂ_[p]) ^ n := by ring
    rw [e2, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [e1]; exact this.ne), e1, max_eq_right this.le]
  have hs' : ‖s‖ < P ^ n := hs.trans_le (mul_le_of_le_one_left hPn0.le (nat_le d))
  have one (t : ℂ_[p]) (ht : ‖t‖ < 1) : ‖1 + t‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact ht.ne'), norm_one, max_eq_left ht.le]
  have n1 : ‖x‖ ^ a = ‖y‖ ^ b := by
    have := congrArg norm e'
    rwa [norm_pow, norm_pow, norm_mul, norm_mul, one s (by linarith), one r (by linarith), mul_one, mul_one] at this
  have n2 : ‖x‖ ^ c = ‖y‖ ^ d := by rw [← norm_pow, ← norm_pow, e]
  have q := pow_ratio hx n1 n2
  have q1 : (1 + s) ^ (a * d) = (1 + r) ^ (b * d) := by
    have h2 : (x * (1 + s)) ^ (a * d) = (y * (1 + r)) ^ (b * d) := by rw [pow_mul, e', ← pow_mul]
    have h3 : x ^ (a * d) = y ^ (b * d) := by rw [q, pow_mul, e, ← pow_mul, mul_comm]
    rw [mul_pow, mul_pow, h3] at h2
    exact mul_left_cancel₀ (pow_ne_zero _ hy0) h2
  have k1 := key (a * d) s (hs'.le.trans hPn)
  have k2 := key (b * d) r (hr.le.trans hPn)
  rw [q1, k2, hr] at k1
  have hb0 : 0 < ‖(b : ℂ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast hb.ne')
  have q2 : ‖(a : ℂ_[p])‖ * ‖(d : ℂ_[p])‖ = ‖(c : ℂ_[p])‖ * ‖(b : ℂ_[p])‖ := by
    rw [← norm_mul, ← norm_mul]; exact_mod_cast congrArg (fun n : ℕ => ‖(n : ℂ_[p])‖) q
  rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, q2] at k1
  have hc1 := nat_le (p := p) c
  have : ‖(c : ℂ_[p])‖ * ‖(b : ℂ_[p])‖ * ‖s‖ ≤ ‖(b : ℂ_[p])‖ * ‖s‖ := by
    rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) hc1
  have : ‖(b : ℂ_[p])‖ * ‖s‖ < ‖(b : ℂ_[p])‖ * (‖(d : ℂ_[p])‖ * P ^ n) := by gcongr
  linarith

lemma Isog.symm {x y : ℂ_[p]} (h : Isog x y) : Isog y x := by
  obtain ⟨a, b, ha, hb, e⟩ := h; exact ⟨b, a, hb, ha, e.symm⟩

lemma tend (y : ℂ_[p]) : Filter.Tendsto (fun n : ℕ => y * (1 + (p : ℂ_[p]) ^ n)) Filter.atTop (𝓝 y) := by
  have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (np (p := p)).1).const_add 1 |>.const_mul y
  simpa using this

lemma nd {X : Type*} [TopologicalSpace X] {S : Set X}
    (H : ∀ z ∈ S, ∀ U ∈ 𝓝 z, ∃ w ∈ U, ∃ V ∈ 𝓝 w, ∀ t ∈ V, t ∉ S) : IsNowhereDense S := by
  rw [IsNowhereDense, Set.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨z', h1, h2⟩ := mem_closure_iff_nhds.1 (interior_subset hz) _ (isOpen_interior.mem_nhds hz)
  obtain ⟨w, hw, V, hV, h⟩ := H z' h2 _ (isOpen_interior.mem_nhds h1)
  obtain ⟨t, h3, h4⟩ := mem_closure_iff_nhds.1 (interior_subset hw) V hV
  exact h t h3 h4

end Z5A

open Z5A OMA.S_arxiv_2506_06932_c2 Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_06932_c2.main := by
  intro p _
  refine ⟨nd ?_, fun x hx => nd ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, hy, h⟩ U hU
    have t : Filter.Tendsto (fun n : ℕ => (x, y * (1 + (p : ℂ_[p]) ^ n))) Filter.atTop (𝓝 (x, y)) :=
      tendsto_const_nhds.prodMk_nhds (tend y)
    obtain ⟨n, h1, h2⟩ := ((t.eventually hU).and (Filter.eventually_ge_atTop 2)).exists
    obtain ⟨ε, h0, H⟩ := avoid hx hy h h2
    refine ⟨_, h1, Metric.ball _ ε, Metric.ball_mem_nhds _ h0, ?_⟩
    rintro ⟨u, v⟩ ht ⟨-, -, h3⟩
    rw [← ball_prod_same] at ht
    exact H u v (by simpa [dist_eq_norm] using ht.1) (by simpa [dist_eq_norm] using ht.2) h3
  · rintro ⟨y, w⟩ ⟨hy, hw, h⟩ U hU
    have t : Filter.Tendsto (fun n : ℕ => (y * (1 + (p : ℂ_[p]) ^ n), w)) Filter.atTop (𝓝 (y, w)) :=
      (tend y).prodMk_nhds tendsto_const_nhds
    obtain ⟨n, h1, h2⟩ := ((t.eventually hU).and (Filter.eventually_ge_atTop 2)).exists
    obtain ⟨ε, h0, H⟩ := avoid hx hy (Isog.symm h) h2
    refine ⟨_, h1, Metric.ball _ ε, Metric.ball_mem_nhds _ h0, ?_⟩
    rintro ⟨u, v⟩ ht ⟨-, -, h3⟩
    rw [← ball_prod_same] at ht
    exact H x u (by simpa using h0) (by simpa [dist_eq_norm] using ht.1) (Isog.symm h3)
