import OMAStatements.S_mo_366831_c2
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Padics.PadicNumbers

open OMA.S_mo_366831_c2
variable {n p : ℕ} [Fact p.Prime] {G H : Type} [Group G] [Group H]

private theorem entry (a : ℚ_[p]ˣ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (P a σ).val i j = if j = σ⁻¹ i then a.val else 0 := by
  change (Matrix.scalar (Fin n) a.val * (σ⁻¹.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℚ_[p])) i j = _
  rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, Matrix.smul_apply,
    PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
  split <;> simp

private theorem close {A C D : GLp p n} {r : ℝ} (h : A ∈ ball C r)
    (k : C ∈ ball D r) : A ∈ ball D r := by
  intro i j
  rw [← sub_add_sub_cancel (A.val i j) (C.val i j) (D.val i j)]
  exact (Padic.nonarchimedean _ _).trans (max_le (h i j) (k i j))

private theorem pair {A C D : GLp p n} {r : ℝ} (h : A ∈ ball C r)
    (k : D ∈ ball C r) : A ∈ ball D r :=
  close h (by intro i j; rw [norm_sub_rev]; exact k i j)

private theorem permDist {a b : ℚ_[p]ˣ} (ha : ‖a.val‖ = 1) (hb : ‖b.val‖ = 1)
    (σ τ : Equiv.Perm (Fin n)) : P a σ ∈ ball (P b τ) 1 := by
  intro i j
  rw [entry, entry, sub_eq_add_neg]
  apply (Padic.nonarchimedean _ _).trans
  apply max_le
  · split <;> simp [ha]
  · rw [norm_neg]
    split <;> simp [hb]

private theorem separates {σ τ : Equiv.Perm (Fin n)} {a b : ℚ_[p]ˣ}
    (ha : ‖a.val‖ = 1) (hne : σ ≠ τ) {r : ℝ} (h : P a σ ∈ ball (P b τ) r) :
    1 ≤ r := by
  have hi : ∃ i, σ⁻¹ i ≠ τ⁻¹ i := by
    by_contra! he
    exact hne (inv_injective (Equiv.ext he))
  obtain ⟨i, hi⟩ := hi
  have he := h i (σ⁻¹ i)
  rw [entry, entry, if_pos rfl, if_neg hi, sub_zero, ha] at he
  exact he

variable {π : G →* H} {x : H} {χ : G →* ℚ_[p]ˣ} {a : ℚ_[p]ˣ} {r : ℝ}

private theorem centreUnit (d : ScalarData π x χ a r) : ‖a.val‖ = 1 := by
  obtain ⟨g, _, rfl⟩ := d.centre
  exact d.unit g

private theorem varies (d : ScalarData π x χ a r) (ρ : G →* Equiv.Perm (Fin n))
    (g k : G) (hg : π g = x) (hk : π k = x)
    (hne : ρ g ≠ ρ k) : Answer ρ π x χ (ball (P a 1) 1) := by
  refine ⟨⟨_, _, zero_le_one, rfl⟩, fun t _ => permDist (d.unit t) (centreUnit d) _ _, ?_⟩
  intro C R _ h A hA
  have hR := separates (d.unit g) hne (pair (h g hg) (h k hk))
  apply close _ (h g hg)
  intro i j
  exact (close hA (permDist (centreUnit d) (d.unit g) _ (ρ g)) i j).trans hR

private theorem fixed [NeZero n] (d : ScalarData π x χ a r)
    (ρ : G →* Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin n))
    (hf : ∀ k, π k = x → ρ k = σ) : Answer ρ π x χ (ball (P a σ) r) := by
  obtain ⟨g, hg, hcg⟩ := d.centre
  obtain ⟨k, hk, hck⟩ := d.attains
  have hr := (norm_nonneg _).trans (d.bound g hg)
  refine ⟨⟨_, _, hr, rfl⟩, ?_, ?_⟩
  · intro t ht i j
    rw [hf t ht, entry, entry]
    split
    · exact d.bound t ht
    · simpa using hr
  · intro C R _ h A hA
    have hc := h g hg
    rw [hcg, hf g hg] at hc
    have he := pair (h k hk) hc 0 (σ⁻¹ 0)
    rw [hf k hk, entry, entry, if_pos rfl, if_pos rfl, hck] at he
    exact close (fun i j => (hA i j).trans he) hc

private theorem contained (ρ : G →* Equiv.Perm (Fin n)) {A B : Set (GLp p n)}
    (h : Answer ρ π x χ A) (k : Answer ρ π x χ B) : A ⊆ B := by
  obtain ⟨⟨C, R, hR, rfl⟩, hB, _⟩ := k
  exact h.2.2 C R hR hB

theorem OMA.solution : type_of% @OMA.S_mo_366831_c2.main := by
  classical
  intro p q n _ _ _ G H _ _ _ ρ π x χ ψ a b r s d e hr
  obtain ⟨g, hg, hcg⟩ := d.centre
  by_cases h : ∀ k, π k = x → ρ k = ρ g
  · have hfix := fixed d ρ (ρ g) h
    refine ⟨⟨_, hfix⟩, ?_⟩
    intro B hb
    have he : ∀ σ, P a σ ∈ B → σ = ρ g := by
      intro σ hσ
      by_contra hne
      exact hr.not_ge (separates (centreUnit d) hne (contained ρ hb hfix hσ))
    have ht : transfer a b s B = ball (P b (ρ g)) s := by
      unfold transfer
      rw [if_neg]
      · ext A
        constructor
        · rintro ⟨σ, hσ, hA⟩
          rwa [he σ hσ] at hA
        · intro ha
          exact ⟨ρ g, hcg ▸ hb.2.1 g hg, ha⟩
      · rintro ⟨σ, τ, hne, hσ, hτ⟩
        exact hne ((he _ hσ).trans (he _ hτ).symm)
    rw [ht]
    exact fixed e ρ (ρ g) h
  · push Not at h
    obtain ⟨k, hk, hne⟩ := h
    have hvar := varies d ρ k g hk hg hne
    refine ⟨⟨_, hvar⟩, ?_⟩
    intro B hb
    have hall : ∀ σ, P a σ ∈ B := fun σ =>
      contained ρ hvar hb (permDist (centreUnit d) (centreUnit d) σ 1)
    unfold transfer
    rw [if_pos ⟨ρ k, ρ g, hne, hall _, hall _⟩]
    exact varies e ρ k g hk hg hne
