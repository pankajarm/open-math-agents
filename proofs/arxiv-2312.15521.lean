import OMAStatements.S_arxiv_2312_15521
import Mathlib

namespace OMA.W236

open OMA.S_arxiv_2312_15521

theorem key {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (q : Vec n) (hard : Set (Vec n))
    (G : Matrix (Fin m) (Fin n) ℝ) (g : Vec m) (x₀ : Vec n) (lam : Vec m) (c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hlam : ∀ i, 0 ≤ lam i)
    (hdual : ∀ x ∈ hard, cost Q q x₀ ≤ cost Q q x + ∑ i, lam i * ((G.mulVec x) i - g i))
    (y : Vec n) (t : Vec m) (hyt : (y, t) ∈ relaxed hard G g) :
    cost Q q x₀ + ∑ i, (c₂ - lam i) * t i ≤ cost Q q y + penalty c₁ c₂ t := by
  obtain ⟨hy, ht⟩ := hyt
  have h1 := hdual y hy
  have h2 : ∑ i, lam i * ((G.mulVec y) i - g i) ≤ ∑ i, lam i * t i := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hlam i)
    linarith [(ht i).2]
  have h3 : 0 ≤ c₁ * ∑ i, t i ^ 2 :=
    mul_nonneg hc₁.le (Finset.sum_nonneg (fun i _ => sq_nonneg (t i)))
  have h4 : ∑ i, |t i| = ∑ i, t i := by
    apply Finset.sum_congr rfl
    intro i _
    exact abs_of_nonneg (ht i).1
  have h5 : ∑ i, (c₂ - lam i) * t i = c₂ * ∑ i, t i - ∑ i, lam i * t i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold penalty
  rw [h4, h5]
  linarith

theorem pen0 {m : ℕ} (c₁ c₂ : ℝ) : penalty c₁ c₂ (0 : Vec m) = 0 := by
  simp [penalty]

end OMA.W236

open OMA.S_arxiv_2312_15521 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15521.main := by
  intro n m e i Q q F φ H h G g hard x₀ lam c₁ c₂ hc₁ hc₂ hbound hx₀ hlam hdual x s
  have hrel0 : ∀ y, y ∈ feasible hard G g → (y, (0 : Vec m)) ∈ relaxed hard G g := by
    intro y hy
    refine ⟨hy.1, fun j => ⟨le_refl _, ?_⟩⟩
    simpa using hy.2 j
  have hpos : ∀ j, 0 < c₂ - lam j := fun j => by
    have := hbound j
    rw [abs_of_nonneg (hlam j)] at this
    linarith
  constructor
  · rintro ⟨hxs, hmin⟩
    have hk := OMA.W236.key Q q hard G g x₀ lam c₁ c₂ hc₁ hlam hdual x s hxs
    have hm : cost Q q x + penalty c₁ c₂ s ≤ cost Q q x₀ + penalty c₁ c₂ 0 :=
      hmin (hrel0 x₀ hx₀)
    rw [OMA.W236.pen0, add_zero] at hm
    have hsum : ∑ j, (c₂ - lam j) * s j ≤ 0 := by linarith
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ (c₂ - lam j) * s j := fun j _ =>
      mul_nonneg (hpos j).le (hxs.2 j).1
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hsum
      (Finset.sum_nonneg hnn))
    have hs : s = 0 := by
      funext j
      have := hz j (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' (hpos j).ne'
      · exact h'
    subst hs
    have hxf : x ∈ feasible hard G g := ⟨hxs.1, fun j => by simpa using (hxs.2 j).2⟩
    refine ⟨hxf, ?_, rfl⟩
    intro y hy
    have h' : cost Q q x + penalty c₁ c₂ 0 ≤ cost Q q y + penalty c₁ c₂ 0 :=
      hmin (hrel0 y hy)
    rw [OMA.W236.pen0, add_zero, add_zero] at h'
    exact h'
  · rintro ⟨hxf, hmin, rfl⟩
    refine ⟨hrel0 x hxf, ?_⟩
    rintro ⟨y, t⟩ hyt
    have hk := OMA.W236.key Q q hard G g x₀ lam c₁ c₂ hc₁ hlam hdual y t hyt
    have h1 : cost Q q x ≤ cost Q q x₀ := hmin hx₀
    have hnn : 0 ≤ ∑ j, (c₂ - lam j) * t j :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hpos j).le (hyt.2 j).1)
    show cost Q q x + penalty c₁ c₂ 0 ≤ cost Q q y + penalty c₁ c₂ t
    rw [OMA.W236.pen0]
    linarith
