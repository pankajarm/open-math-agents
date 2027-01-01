import OMAStatements.S_arxiv_2410_04069_c2
import Mathlib

namespace LiYorkePowers

open Filter Topology Uniformity OMA.S_arxiv_2410_04069_c2

variable {X : Type} [MetricSpace X] [CompactSpace X]

lemma coe_pow (T : X ≃ₜ X) (k : ℕ) : ⇑(T ^ k) = T^[k] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Function.iterate_succ, ← ih]; rfl

lemma symm_pow (T : X ≃ₜ X) (k : ℕ) : (T ^ k).symm = T.symm ^ k := (inv_pow T k).symm

/-- finitely many iterates are uniformly continuous together -/
lemma unif (T : X ≃ₜ X) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ j ≤ k, dist (T^[j] x) (T^[j] y) < ε := by
  have hT : UniformContinuous T := CompactSpace.uniformContinuous_of_continuous T.continuous
  have h := Dynamics.dynEntourage_mem_uniformity hT (Metric.dist_mem_uniformity hε) (k + 1)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_uniformity_dist.1 h
  refine ⟨δ, hδ, fun x y hxy j hj => ?_⟩
  exact Dynamics.mem_dynEntourage.1 (h2 hxy) j (by omega)

lemma prox_iff (T : X ≃ₜ X) (k : ℕ) (hk : 1 ≤ k) (x y : X) :
    (∀ ε > 0, ∃ᶠ n : ℕ in atTop, dist (T^[n] x) (T^[n] y) < ε) ↔
      ∀ ε > 0, ∃ᶠ n : ℕ in atTop, dist (T^[k * n] x) (T^[k * n] y) < ε := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hu⟩ := unif T k hε
    rw [frequently_atTop]
    intro N
    obtain ⟨m, hm, hd⟩ := frequently_atTop.1 (h δ hδ) (k * N)
    have hj : m % k < k := Nat.mod_lt _ hk
    have hdm := Nat.div_add_mod m k
    refine ⟨m / k + 1, ?_, ?_⟩
    · have : N ≤ m / k := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hm)
      omega
    · have e : k * (m / k + 1) = (k - m % k) + m := by rw [mul_add, mul_one]; omega
      rw [e, Function.iterate_add_apply, Function.iterate_add_apply]
      exact hu _ _ hd _ (by omega)
  · intro h ε hε
    rw [frequently_atTop]
    intro N
    obtain ⟨m, hm, hd⟩ := frequently_atTop.1 (h ε hε) N
    exact ⟨k * m, hm.trans (Nat.le_mul_of_pos_left m hk), hd⟩

lemma asym_iff (T : X ≃ₜ X) (k : ℕ) (hk : 1 ≤ k) (x y : X) :
    Tendsto (fun n : ℕ => dist (T^[n] x) (T^[n] y)) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => dist (T^[k * n] x) (T^[k * n] y)) atTop (𝓝 0) := by
  constructor
  · intro h
    exact h.comp (tendsto_id.const_mul_atTop' (by omega))
  · intro h
    rw [Metric.tendsto_atTop] at h ⊢
    intro ε hε
    obtain ⟨δ, hδ, hu⟩ := unif T k hε
    obtain ⟨N, hN⟩ := h δ hδ
    refine ⟨k * N, fun m hm => ?_⟩
    have hj : m % k < k := Nat.mod_lt _ hk
    have hdm := Nat.div_add_mod m k
    have h1 : N ≤ m / k := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hm)
    have h2 := hN _ h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h2 ⊢
    have e : m = m % k + k * (m / k) := by omega
    rw [e, Function.iterate_add_apply, Function.iterate_add_apply]
    exact hu _ _ h2 _ hj.le

lemma posLiYorke_pow (T : X ≃ₜ X) (k : ℕ) (hk : 1 ≤ k) (x y : X) :
    PosLiYorke T x y ↔ PosLiYorke (T ^ k) x y := by
  unfold PosLiYorke
  simp only [coe_pow, ← Function.iterate_mul]
  rw [prox_iff T k hk, asym_iff T k hk]

lemma completely_pow (T : X ≃ₜ X) (k : ℕ) (hk : 1 ≤ k) :
    CompletelyLiYorke T ↔ CompletelyLiYorke (T ^ k) := by
  unfold CompletelyLiYorke
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ => ?_
  rw [symm_pow, ← posLiYorke_pow T k hk, ← posLiYorke_pow T.symm k hk]

open Dynamics in
/-- orbits of length `n` of `T ^ k`, seen through the first `k` steps, are orbits of length `k n` -/
lemma dyn_pow (T : X ≃ₜ X) (k : ℕ) (hk : 1 ≤ k) (U : SetRel X X) (n : ℕ) :
    dynEntourage (T ^ k : X ≃ₜ X) (dynEntourage T U k) n = dynEntourage T U (k * n) := by
  ext ⟨x, y⟩
  simp only [mem_dynEntourage, coe_pow, ← Function.iterate_mul, ← Function.iterate_add_apply]
  constructor
  · intro h m hm
    have hq : m / k < n := Nat.div_lt_of_lt_mul hm
    have := h _ hq _ (Nat.mod_lt m hk)
    rwa [show m % k + k * (m / k) = m by have := Nat.div_add_mod m k; omega] at this
  · intro h i hi j hj
    refine h _ ?_
    calc j + k * i < k + k * i := by omega
      _ = k * (i + 1) := by ring
      _ ≤ k * n := Nat.mul_le_mul_left _ hi

open Dynamics in
lemma dyn_pow_sub (T : X ≃ₜ X) (k : ℕ) (hk : 1 ≤ k) (U : SetRel X X) (n : ℕ) :
    dynEntourage T U (k * n) ⊆ dynEntourage (T ^ k : X ≃ₜ X) U n := by
  rintro ⟨x, y⟩ h
  simp only [mem_dynEntourage, coe_pow, ← Function.iterate_mul] at h ⊢
  exact fun i hi => h _ (Nat.mul_lt_mul_of_pos_left hi hk)

open Dynamics ExpGrowth in
lemma ent_mul (T : X ≃ₜ X) (k : ℕ) (hk : 1 ≤ k) (U : SetRel X X) :
    expGrowthSup (fun n : ℕ => ((coverMincard T Set.univ U (k * n) : ℕ∞) : ENNReal)) =
      k * coverEntropyEntourage T Set.univ U := by
  have hm : Monotone fun n : ℕ => ((coverMincard T Set.univ U n : ℕ∞) : ENNReal) :=
    fun _ _ h => ENat.toENNReal_mono (coverMincard_monotone_time T _ U h)
  exact hm.expGrowthSup_comp_mul (by omega)

open Dynamics ExpGrowth in
lemma entropy_pow (T : X ≃ₜ X) (k : ℕ) (hk : 1 ≤ k) : entropy (T ^ k) = k * entropy T := by
  have hT : UniformContinuous T := CompactSpace.uniformContinuous_of_continuous T.continuous
  have hk0 : (0 : EReal) < k := by exact_mod_cast hk
  have hktop : (k : EReal) ≠ ⊤ := EReal.natCast_ne_top k
  unfold entropy
  apply le_antisymm
  · refine iSup₂_le fun U hU => ?_
    have h1 : coverEntropyEntourage (T ^ k : X ≃ₜ X) Set.univ U ≤
        k * coverEntropyEntourage T Set.univ U := by
      rw [← ent_mul T k hk U]
      refine expGrowthSup_monotone fun n => ENat.toENNReal_mono ?_
      refine biInf_mono fun s hs => ?_
      exact hs.mono_entourage (dyn_pow_sub T k hk U n)
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (coverEntropyEntourage_le_coverEntropy T Set.univ hU) hk0.le
  · rw [mul_comm, ← EReal.le_div_iff_mul_le hk0 hktop]
    refine iSup₂_le fun U hU => ?_
    rw [EReal.le_div_iff_mul_le hk0 hktop, mul_comm, ← ent_mul T k hk U]
    have hW := dynEntourage_mem_uniformity hT hU k
    refine le_trans ?_ (coverEntropyEntourage_le_coverEntropy (T ^ k : X ≃ₜ X) Set.univ hW)
    refine expGrowthSup_monotone fun n => ENat.toENNReal_mono ?_
    refine biInf_mono fun s hs => ?_
    unfold IsDynCoverOf at hs ⊢
    rwa [dyn_pow T k hk U n] at hs

end LiYorkePowers

open LiYorkePowers OMA.S_arxiv_2410_04069_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_04069_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ _ T k hk
    exact ⟨completely_pow T k hk, entropy_pow T k hk⟩
  · rintro ⟨X, _, _, T, hT, hpos⟩ M
    obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ (c : EReal) ≤ entropy T := by
      obtain ⟨c, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hpos
      exact ⟨c, by exact_mod_cast h1, h2.le⟩
    obtain ⟨k, hk⟩ := exists_nat_ge (M / c)
    refine ⟨X, _, ‹_›, T ^ (k + 1), (completely_pow T (k + 1) (by omega)).1 hT, ?_⟩
    rw [entropy_pow T (k + 1) (by omega)]
    have h1 : M ≤ ((k + 1 : ℕ) : ℝ) * c := by
      rw [div_le_iff₀ hc0] at hk
      push_cast; nlinarith
    calc (M : EReal) ≤ ((((k + 1 : ℕ) : ℝ) * c : ℝ) : EReal) := by exact_mod_cast h1
      _ = ((k + 1 : ℕ) : EReal) * (c : EReal) := by rw [EReal.coe_mul]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  · intro h
    obtain ⟨X, i1, i2, T, hT, hM⟩ := h 1
    exact ⟨X, i1, i2, T, hT, lt_of_lt_of_le (by exact_mod_cast one_pos) hM⟩
