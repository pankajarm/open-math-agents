import OMAStatements.S_arxiv_2607_24637_c2
import Mathlib

namespace Tasep2607
open OMA.S_arxiv_2607_24637_c2

lemma st21 : states ![2, 1] = {![-2, -1], ![-2, 1], ![-1, -2], ![-1, 2], ![1, -2], ![1, 2], ![2, -1], ![2, 1]} := by
  decide +kernel
lemma st10 : states ![1, 0] = {![-1, 0], ![0, 1], ![0, -1], ![1, 0]} := by decide +kernel
lemma st11 : states ![1, 1] = {![-1, -1], ![1, 1], ![-1, 1], ![1, -1]} := by decide +kernel

lemma rate2 (α β : ℝ) (x y u v : ℤ) : rate α β ![x, y] ![u, v] =
    (if x < 0 ∧ u = -x ∧ v = y then α else 0) + (if 0 < y ∧ u = x ∧ v = -y then β else 0) +
      (if y < x ∧ u = y ∧ v = x then 1 else 0) := by
  have h1 : Function.update ![x, y] 0 (-x) = ![-x, y] := by ext i; fin_cases i <;> simp
  have h2 : Function.update ![x, y] (Fin.last 1) (-y) = ![x, -y] := by ext i; fin_cases i <;> simp [Fin.last]
  have h3 : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by ext i; fin_cases i <;> simp
  have h4 : ∀ a b c d : ℤ, ![a, b] = ![c, d] ↔ a = c ∧ b = d := by
    intro a b c d; simp [Matrix.vecCons_inj]
  have h5 : rate α β ![x, y] ![u, v] = (if x < 0 ∧ ![u, v] = Function.update ![x, y] 0 (-x) then α else 0) +
      (if 0 < y ∧ ![u, v] = Function.update ![x, y] (Fin.last 1) (-y) then β else 0) +
      ∑ i : Fin 1, (if y < x ∧ ![u, v] = ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 then 1 else 0) := by
    unfold rate
    congr 1
  rw [h5]
  simp only [h1, h2, h3, h4, Fin.sum_univ_one]

lemma vec_eq (a b c d : ℤ) : ![a, b] = ![c, d] ↔ a = c ∧ b = d := by simp [Matrix.vecCons_inj]

/-- sum over the eight states -/
lemma sum8 (F : (Fin 2 → ℤ) → ℝ) : ∑ a ∈ states ![2, 1], F a = F ![-2, -1] + F ![-2, 1] + F ![-1, -2] + F ![-1, 2] +
    F ![1, -2] + F ![1, 2] + F ![2, -1] + F ![2, 1] := by
  rw [st21]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

lemma sum4 (F : (Fin 2 → ℤ) → ℝ) : ∑ a ∈ states ![1, 0], F a = F ![-1, 0] + F ![0, 1] + F ![0, -1] + F ![1, 0] := by
  rw [st10]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

lemma sum4' (F : (Fin 2 → ℤ) → ℝ) : ∑ a ∈ states ![1, 1], F a = F ![-1, -1] + F ![1, 1] + F ![-1, 1] + F ![1, -1] := by
  rw [st11]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

/-- the balance equations for `(2,1)` -/
lemma balance (α β : ℝ) (π : (Fin 2 → ℤ) → ℝ) :
    (∀ a ∈ states ![2, 1], ∑ b ∈ states ![2, 1], π b * rate α β b a = π a * ∑ b ∈ states ![2, 1], rate α β a b) ↔
    (π ![-2, 1] * β + π ![-1, -2] = π ![-2, -1] * α ∧ π ![1, -2] = π ![-2, 1] * (α + β) ∧
     π ![-1, 2] * β = π ![-1, -2] * (α + 1) ∧ π ![2, -1] = π ![-1, 2] * (α + β) ∧
     π ![-1, -2] * α + π ![1, 2] * β = π ![1, -2] ∧ π ![-1, 2] * α + π ![2, 1] = π ![1, 2] * β ∧
     π ![-2, -1] * α + π ![2, 1] * β = π ![2, -1] ∧ π ![-2, 1] * α = π ![2, 1] * (β + 1)) := by
  simp only [sum8]
  rw [st21]
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, rate2]
  norm_num
  intro _
  constructor
  · rintro ⟨e2, e3, e4, e5, e6, e7, e8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨e2, e3, e4, e5, e6, e7, e8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma balance10 (α β : ℝ) (π : (Fin 2 → ℤ) → ℝ)
    (h1 : π ![0, -1] = π ![-1, 0] * α) (h2 : π ![1, 0] = π ![0, 1] * β) (h3 : π ![0, 1] * β = π ![0, -1])
    (h4 : π ![-1, 0] * α = π ![1, 0]) :
    ∀ a ∈ states ![1, 0], ∑ b ∈ states ![1, 0], π b * rate α β b a = π a * ∑ b ∈ states ![1, 0], rate α β a b := by
  simp only [sum4]
  rw [st10]
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, rate2]
  norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma balance11 (α β : ℝ) (π : (Fin 2 → ℤ) → ℝ)
    (h1 : π ![-1, 1] * β = π ![-1, -1] * α) (h2 : π ![-1, 1] * α = π ![1, 1] * β)
    (h3 : π ![1, -1] = π ![-1, 1] * (α + β)) (h4 : π ![-1, -1] * α + π ![1, 1] * β = π ![1, -1]) :
    ∀ a ∈ states ![1, 1], ∑ b ∈ states ![1, 1], π b * rate α β b a = π a * ∑ b ∈ states ![1, 1], rate α β a b := by
  simp only [sum4']
  rw [st11]
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, rate2]
  norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma r1 (α β : ℝ) : (∑ q, if p₁ q = ![-1, 0] then w₁ α β q else 0) = β ∧
    (∑ q, if p₁ q = ![0, 1] then w₁ α β q else 0) = α ∧ (∑ q, if p₁ q = ![0, -1] then w₁ α β q else 0) = α * β ∧
    (∑ q, if p₁ q = ![1, 0] then w₁ α β q else 0) = α * β ∧ ∑ q, w₁ α β q = β + α + α * β + α * β := by
  simp [Fin.sum_univ_succ, p₁, w₁]; ring

lemma r2 (α β : ℝ) : (∑ q, if p₂ q = ![-1, -1] then w₂ α β q else 0) = β ^ 2 ∧
    (∑ q, if p₂ q = ![1, 1] then w₂ α β q else 0) = α ^ 2 ∧ (∑ q, if p₂ q = ![-1, 1] then w₂ α β q else 0) = α * β ∧
    (∑ q, if p₂ q = ![1, -1] then w₂ α β q else 0) = α ^ 2 * β + α * β ^ 2 ∧
    ∑ q, w₂ α β q = β ^ 2 + α ^ 2 + α * β + α ^ 2 * β + α * β ^ 2 := by
  simp [Fin.sum_univ_succ, p₂, w₂]; ring

lemma cnt (α β : ℝ) (a : Fin 2 → ℤ) (N : ℝ)
    (h : (∑ q, ∑ r, if proj q r = a then w₁ α β q * w₂ α β r else 0) = N) :
    count α β a = N / ((β + α + α * β + α * β) * (β ^ 2 + α ^ 2 + α * β + α ^ 2 * β + α * β ^ 2)) := by
  unfold count
  rw [h]
  simp [w₁, w₂, Fin.sum_univ_succ]
  ring_nf

lemma cnts (α β : ℝ) :
    (∑ q, ∑ r, if proj q r = ![-2, -1] then w₁ α β q * w₂ α β r else 0) = β ^ 2 * (α * β + α + β) ∧
    (∑ q, ∑ r, if proj q r = ![-2, 1] then w₁ α β q * w₂ α β r else 0) = α ^ 2 * β * (β + 1) ∧
    (∑ q, ∑ r, if proj q r = ![-1, -2] then w₁ α β q * w₂ α β r else 0) = α * β ^ 3 ∧
    (∑ q, ∑ r, if proj q r = ![-1, 2] then w₁ α β q * w₂ α β r else 0) = α * β ^ 2 * (α + 1) ∧
    (∑ q, ∑ r, if proj q r = ![1, -2] then w₁ α β q * w₂ α β r else 0) = α ^ 2 * β * (α + β) * (β + 1) ∧
    (∑ q, ∑ r, if proj q r = ![1, 2] then w₁ α β q * w₂ α β r else 0) = α ^ 2 * (α * β + α + β) ∧
    (∑ q, ∑ r, if proj q r = ![2, -1] then w₁ α β q * w₂ α β r else 0) = α * β ^ 2 * (α + 1) * (α + β) ∧
    (∑ q, ∑ r, if proj q r = ![2, 1] then w₁ α β q * w₂ α β r else 0) = α ^ 3 * β := by
  have hp : ∀ q r, proj q r = (![![![-2, -1], ![1, 2], ![-1, 2], ![2, -1], ![2, -1]],
      ![![-2, -1], ![1, 2], ![-2, 1], ![1, -2], ![1, -2]], ![![-1, -2], ![1, 2], ![-2, 1], ![1, -2], ![1, -2]],
      ![![-2, -1], ![2, 1], ![-1, 2], ![2, -1], ![2, -1]]] : Fin 4 → Fin 5 → Fin 2 → ℤ) q r := by decide +kernel
  simp only [hp]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [vec_eq, w₁, w₂] <;> ring

end Tasep2607

open Tasep2607 OMA.S_arxiv_2607_24637_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_24637_c2.main := by
  intro α β hα hβ
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := cnts α β
  have c1 := cnt _ _ _ _ c1
  have c2 := cnt _ _ _ _ c2
  have c3 := cnt _ _ _ _ c3
  have c4 := cnt _ _ _ _ c4
  have c5 := cnt _ _ _ _ c5
  have c6 := cnt _ _ _ _ c6
  have c7 := cnt _ _ _ _ c7
  have c8 := cnt _ _ _ _ c8
  have hZ : 0 < (β + α + α * β + α * β) * (β ^ 2 + α ^ 2 + α * β + α ^ 2 * β + α * β ^ 2) := by positivity
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [st21]
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, c1, c2, c3, c4, c5, c6, c7, c8]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  · rw [sum8, c1, c2, c3, c4, c5, c6, c7, c8]
    field_simp; ring
  · rw [balance, c1, c2, c3, c4, c5, c6, c7, c8]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  · rintro π ⟨-, hsum, hbal⟩
    rw [balance] at hbal
    rw [sum8] at hsum
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hbal
    obtain ⟨k, hk⟩ : ∃ k, π ![-1, 2] = k * (α * β ^ 2 * (α + 1)) :=
      ⟨π ![-1, 2] / (α * β ^ 2 * (α + 1)), by field_simp⟩
    have k3 : π ![-1, -2] = k * (α * β ^ 3) := by
      rw [hk] at h3
      have : (α + 1) ≠ 0 := by positivity
      apply mul_right_cancel₀ this; rw [← h3]; ring
    have k7 : π ![2, -1] = k * (α * β ^ 2 * (α + 1) * (α + β)) := by rw [h4, hk]; ring
    have k2 : π ![-2, 1] = k * (α ^ 2 * β * (β + 1)) := by
      have hne : β * (α + β + 1) ≠ 0 := by positivity
      apply mul_right_cancel₀ hne
      have e8 : π ![2, 1] * (β + 1) = π ![-2, 1] * α := h8.symm
      have : π ![-2, 1] * (α + β) * (β + 1) = (π ![-1, -2] * α + π ![-1, 2] * α) * (β + 1) + π ![-2, 1] * α := by
        rw [← h2, ← h5, ← h6, ← e8]; ring
      rw [k3, hk] at this
      linear_combination this
    have k8 : π ![2, 1] = k * (α ^ 3 * β) := by
      have : (β + 1) ≠ 0 := by positivity
      apply mul_right_cancel₀ this; rw [← h8, k2]; ring
    have k5 : π ![1, -2] = k * (α ^ 2 * β * (α + β) * (β + 1)) := by rw [h2, k2]; ring
    have k6 : π ![1, 2] = k * (α ^ 2 * (α * β + α + β)) := by
      apply mul_right_cancel₀ hβ.ne'; rw [← h6, hk, k8]; ring
    have k1 : π ![-2, -1] = k * (β ^ 2 * (α * β + α + β)) := by
      apply mul_right_cancel₀ hα.ne'; rw [← h1, k2, k3]; ring
    have kk : k = 1 / ((β + α + α * β + α * β) * (β ^ 2 + α ^ 2 + α * β + α ^ 2 * β + α * β ^ 2)) := by
      rw [eq_div_iff hZ.ne', ← hsum, k1, k2, k3, hk, k5, k6, k7, k8]; ring
    rw [st21]
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, c1, c2, c3, c4, c5, c6, c7, c8,
      k1, k2, k3, hk, k5, k6, k7, k8]
    rw [kk]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · rw [st10]
    obtain ⟨r1, r2, r3, r4, r5⟩ := r1 α β
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, r1, r2, r3, r4, r5]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  · obtain ⟨r1, r2, r3, r4, r5⟩ := r1 α β
    rw [sum4, r1, r2, r3, r4, r5]
    field_simp
  · obtain ⟨r1, r2, r3, r4, r5⟩ := r1 α β
    apply balance10 <;> simp only [r1, r2, r3, r4, r5] <;> field_simp
  · rw [st11]
    obtain ⟨r1, r2, r3, r4, r5⟩ := r2 α β
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, r1, r2, r3, r4, r5]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  · obtain ⟨r1, r2, r3, r4, r5⟩ := r2 α β
    rw [sum4', r1, r2, r3, r4, r5]
    field_simp; ring
  · obtain ⟨r1, r2, r3, r4, r5⟩ := r2 α β
    apply balance11 <;> simp only [r1, r2, r3, r4, r5] <;> field_simp <;> ring
