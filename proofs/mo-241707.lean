import OMAStatements.S_mo_241707
import Mathlib
-- Credit: @pankajarm

namespace OMA.X214W6F

universe u v

theorem iter_norm {K : Type u} [NontriviallyNormedField K]
    {M : Type v} [NormedAddCommGroup M] [NormedSpace K M]
    (V : M →L[K] M) (hV : ‖V‖ ≤ 1) (x : M) (n : ℕ) : ‖V^[n] x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc ‖V (V^[n] x)‖ ≤ ‖V‖ * ‖V^[n] x‖ := V.le_opNorm _
      _ ≤ 1 * ‖x‖ := mul_le_mul hV ih (norm_nonneg _) zero_le_one
      _ = ‖x‖ := one_mul _

theorem aux (K : Type u) [NontriviallyNormedField K]
    (M : Type v) [NormedAddCommGroup M] [NormedSpace K M] [CompleteSpace M]
    (U V : M →L[K] M) (hUV : ∀ x : M, U (V x) = x) (hV : ‖V‖ ≤ 1) :
    (∀ (g : M) (μ : K), g ≠ 0 → U g = μ • g → ‖μ‖ < 1 →
        g - μ • V g ≠ 0 ∧ U (g - μ • V g) = 0) ∧
      (∀ (f₀ : M), f₀ ≠ 0 → U f₀ = 0 →
        (∀ c : K, ‖c‖ < 1 →
          let f : M := ∑' n : ℕ, c ^ n • (V^[n] f₀)
          Summable (fun n : ℕ => c ^ n • (V^[n] f₀)) ∧
          f ≠ 0 ∧
          U f = c • f) ∧
        Set.Infinite {c : K | c ≠ 0 ∧ ∃ f : M, f ≠ 0 ∧ U f = c • f}) := by
  constructor
  · intro g μ hg hU hμ
    refine ⟨?_, ?_⟩
    · intro h
      have h1 : g = μ • V g := sub_eq_zero.mp h
      have h2 : ‖g‖ ≤ ‖μ‖ * ‖g‖ := by
        calc ‖g‖ = ‖μ • V g‖ := by rw [← h1]
          _ = ‖μ‖ * ‖V g‖ := norm_smul _ _
          _ ≤ ‖μ‖ * ‖g‖ := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            simpa using iter_norm V hV g 1
      have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
      nlinarith
    · rw [map_sub, map_smul, hUV, hU, sub_self]
  intro f₀ hf₀ hU0
  have part : ∀ c : K, ‖c‖ < 1 →
      let f : M := ∑' n : ℕ, c ^ n • (V^[n] f₀)
      Summable (fun n : ℕ => c ^ n • (V^[n] f₀)) ∧ f ≠ 0 ∧ U f = c • f := by
    intro c hc
    intro f
    have hs : Summable (fun n : ℕ => c ^ n • (V^[n] f₀)) := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (norm_nonneg c) hc).mul_right ‖f₀‖) ?_
      intro n
      rw [norm_smul, norm_pow]
      exact mul_le_mul_of_nonneg_left (iter_norm V hV f₀ n) (pow_nonneg (norm_nonneg _) _)
    have hUf : U f = c • f := by
      have hs' : Summable (fun n : ℕ => U (c ^ n • (V^[n] f₀))) := hs.mapL U
      change U (∑' n : ℕ, c ^ n • (V^[n] f₀)) = c • ∑' n : ℕ, c ^ n • (V^[n] f₀)
      rw [U.map_tsum hs, hs'.tsum_eq_zero_add]
      have h0 : U (c ^ 0 • (V^[0] f₀)) = 0 := by simp [hU0]
      have hn : ∀ n : ℕ, U (c ^ (n + 1) • (V^[n + 1] f₀)) = c • (c ^ n • (V^[n] f₀)) := by
        intro n
        rw [map_smul, Function.iterate_succ_apply', hUV, pow_succ', mul_smul]
      simp only [h0, hn, zero_add]
      exact tsum_const_smul'' c
    have hf0 : f₀ = f - c • V f := by
      have e1 : f = f₀ + ∑' n : ℕ, c ^ (n + 1) • (V^[n + 1] f₀) := by
        change ∑' n : ℕ, c ^ n • (V^[n] f₀) = _
        rw [hs.tsum_eq_zero_add]
        simp
      have e2 : c • V f = ∑' n : ℕ, c ^ (n + 1) • (V^[n + 1] f₀) := by
        change c • V (∑' n : ℕ, c ^ n • (V^[n] f₀)) = _
        rw [V.map_tsum hs, ← tsum_const_smul'' c]
        congr 1
        funext n
        rw [map_smul, Function.iterate_succ_apply', pow_succ', mul_smul]
      rw [e2, e1]
      abel
    refine ⟨hs, ?_, hUf⟩
    intro h
    apply hf₀
    rw [hf0, h]
    simp
  refine ⟨part, ?_⟩
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one K
  have hxne : x ≠ 0 := norm_pos_iff.mp hx0
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => x ^ (n + 1)) ?_ ?_
  · intro a b hab
    have h1 : ‖x‖ ^ (a + 1) = ‖x‖ ^ (b + 1) := by
      rw [← norm_pow, ← norm_pow]
      exact congrArg norm hab
    have := (pow_right_strictAnti₀ hx0 hx1).injective h1
    omega
  · intro n
    have hn : ‖x ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hx1 (Nat.succ_ne_zero n)
    obtain ⟨_, hne, hU⟩ := part (x ^ (n + 1)) hn
    exact ⟨pow_ne_zero _ hxne, _, hne, hU⟩

end OMA.X214W6F

theorem OMA.solution : type_of% @OMA.S_mo_241707.main := OMA.X214W6F.aux
