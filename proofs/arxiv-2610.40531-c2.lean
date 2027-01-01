import OMAStatements.S_arxiv_2610_40531_c2
import Mathlib

namespace Ke0Sbm

open OMA.S_arxiv_2610_40531_c2 Finset

lemma point {n₁ n₂ : ℕ} {p q s t : ℝ} (hp : 0 < p) (h1p : 0 < 1 - p) (hq : 0 < q)
    (h1q : 0 < 1 - q) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hs : s ^ 2 = p * q)
    (ht : t ^ 2 = (1 - p) * (1 - q)) (b₁ b₂ : ℕ) :
    binom n₁ p b₁ * binom n₂ q b₂ * (if T n₁ n₂ p q b₁ b₂ ≤ 0 then 1 else 0) ≤
      (n₁.choose b₁ * s ^ b₁ * t ^ (n₁ - b₁)) * (n₂.choose b₂ * s ^ b₂ * t ^ (n₂ - b₂)) := by
  set L := p ^ b₁ * (1 - p) ^ (n₁ - b₁) * q ^ b₂ * (1 - q) ^ (n₂ - b₂) with hL
  set L' := q ^ b₁ * (1 - q) ^ (n₁ - b₁) * p ^ b₂ * (1 - p) ^ (n₂ - b₂) with hL'
  set M := s ^ b₁ * t ^ (n₁ - b₁) * s ^ b₂ * t ^ (n₂ - b₂) with hM
  have hLpos : 0 < L := by positivity
  have hL'pos : 0 < L' := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hC : (0 : ℝ) ≤ n₁.choose b₁ * n₂.choose b₂ := by positivity
  have hbin : binom n₁ p b₁ * binom n₂ q b₂ = (n₁.choose b₁ * n₂.choose b₂) * L := by
    simp only [binom, hL]; ring
  have hR : (n₁.choose b₁ * s ^ b₁ * t ^ (n₁ - b₁)) * (n₂.choose b₂ * s ^ b₂ * t ^ (n₂ - b₂)) =
      (n₁.choose b₁ * n₂.choose b₂) * M := by
    simp only [hM]; ring
  rw [hbin, hR]
  split_ifs with hT
  · rw [mul_one]
    apply mul_le_mul_of_nonneg_left _ hC
    have hlog : ∀ (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
        Real.log (a ^ b₁ * b ^ (n₁ - b₁) * c ^ b₂ * d ^ (n₂ - b₂)) =
          b₁ * Real.log a + ((n₁ - b₁ : ℕ) : ℝ) * Real.log b + b₂ * Real.log c +
            ((n₂ - b₂ : ℕ) : ℝ) * Real.log d := by
      intro a b c d ha hb hc hd
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_pow]
    have hTeq : T n₁ n₂ p q b₁ b₂ = Real.log L - Real.log L' := by
      rw [hL, hL', hlog p (1 - p) q (1 - q) hp h1p hq h1q, hlog q (1 - q) p (1 - p) hq h1q hp h1p]
      unfold T
      rw [Real.log_div hp.ne' hq.ne', Real.log_div h1p.ne' h1q.ne', Real.log_div hq.ne' hp.ne',
        Real.log_div h1q.ne' h1p.ne']
      ring
    have hLL : L ≤ L' := by
      rw [hTeq] at hT
      exact (Real.log_le_log_iff hLpos hL'pos).1 (by linarith)
    have hMsq : M ^ 2 = L * L' := by
      have : M ^ 2 = (s ^ 2) ^ b₁ * (t ^ 2) ^ (n₁ - b₁) * (s ^ 2) ^ b₂ * (t ^ 2) ^ (n₂ - b₂) := by
        simp only [hM]; ring
      rw [this, hs, ht, hL, hL']
      simp only [mul_pow]; ring
    by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_left hLL hLpos.le]
  · rw [mul_zero]; exact mul_nonneg hC hM0

end Ke0Sbm

open OMA.S_arxiv_2610_40531_c2 Ke0Sbm Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40531_c2.main := by
  intro m p q hm hp hp1 hq hq1
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  set s := Real.sqrt (p * q) with hsdef
  set t := Real.sqrt ((1 - p) * (1 - q)) with htdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hs : s ^ 2 = p * q := Real.sq_sqrt (by positivity)
  have ht : t ^ 2 = (1 - p) * (1 - q) := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_⟩
  · obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
    set S := ∑ b₁ ∈ range (N + 1), ∑ b₂ ∈ range (N + 1 + 1),
      binom N p b₁ * binom (N + 1) q b₂ * (if T N (N + 1) p q b₁ b₂ ≤ 0 then 1 else 0) with hS
    have hstrict : ∑ b₁ ∈ range (N + 1), ∑ b₂ ∈ range (N + 1 + 1),
        binom N p b₁ * binom (N + 1) q b₂ * (if T N (N + 1) p q b₁ b₂ < 0 then 1 else 0) ≤ S := by
      apply sum_le_sum; intro b₁ _; apply sum_le_sum; intro b₂ _
      have hb : 0 ≤ binom N p b₁ * binom (N + 1) q b₂ := by
        unfold binom; have := h1p.le; have := h1q.le; positivity
      apply mul_le_mul_of_nonneg_left _ hb
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd h1.le h2
      · norm_num
      · exact le_rfl
    have hbound : S ≤ (s + t) ^ (2 * (N + 1) - 1) := by
      have e : 2 * (N + 1) - 1 = N + (N + 1) := by omega
      rw [e, pow_add, add_pow, add_pow, sum_mul_sum]
      apply sum_le_sum; intro b₁ _; apply sum_le_sum; intro b₂ _
      have := point (n₁ := N) (n₂ := N + 1) hp h1p hq h1q hs0 ht0 hs ht b₁ b₂
      linarith [this]
    simp only [oracleRisk, Nat.add_sub_cancel]
    linarith
  · intro hpq
    set u := Real.sqrt (p * (1 - q)) with hudef
    set v := Real.sqrt (q * (1 - p)) with hvdef
    have hu : u ^ 2 = p * (1 - q) := Real.sq_sqrt (by positivity)
    have hv : v ^ 2 = q * (1 - p) := Real.sq_sqrt (by positivity)
    have hst : s * t = u * v := by
      rw [hsdef, htdef, hudef, hvdef, ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have huv : u ≠ v := by
      intro h
      have : p * (1 - q) = q * (1 - p) := by rw [← hu, ← hv, h]
      exact hpq (by linarith)
    have hpos : 0 < (u - v) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 huv)))
    nlinarith [hs, ht, hu, hv, hst, hpos, hs0, ht0]
