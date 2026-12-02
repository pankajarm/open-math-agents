import OMAStatements.S_mo_458470
import Mathlib

namespace OMA.W273c

theorem two_trans (n : ℕ) (i j i' j' : Fin n) (h : i ≠ j) (h' : i' ≠ j') :
    ∃ σ : Equiv.Perm (Fin n), σ i = i' ∧ σ j = j' := by
  refine ⟨Equiv.swap (Equiv.swap i i' j) j' * Equiv.swap i i', ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h1
      have : Equiv.swap i i' i = Equiv.swap i i' j := by rw [Equiv.swap_apply_left]; exact h1
      exact h ((Equiv.swap i i').injective this)
    · exact h'
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

theorem perm_commutant (k : Type*) [Field k] (n : ℕ)
    (T : (Fin n → k) →ₗ[k] (Fin n → k))
    (hT : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → k), T (x ∘ σ) = T x ∘ σ) :
    ∃ a b : k, ∀ x : Fin n → k, T x = a • x + b • (fun _ => ∑ i, x i) := by
  set M : Fin n → Fin n → k := fun i j => T (fun j' => if j = j' then 1 else 0) i with hM
  have hsym : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n), M (σ i) (σ j) = M i j := by
    intro σ i j
    have h1 := congrFun (hT σ (fun j' => if σ j = j' then 1 else 0)) i
    have h2 : ((fun j' => if σ j = j' then (1 : k) else 0) ∘ σ) =
        (fun j' => if j = j' then (1 : k) else 0) := by
      funext j'
      simp [σ.injective.eq_iff]
    rw [h2] at h1
    simp only [hM]
    exact h1.symm
  have hexp : ∀ (x : Fin n → k) (i : Fin n), T x i = ∑ j, x j * M i j := by
    intro x i
    rw [LinearMap.pi_apply_eq_sum_univ T x]
    simp [hM, Finset.sum_apply]
  rcases n with _ | n
  · refine ⟨0, 0, fun x => ?_⟩
    funext i
    exact i.elim0
  · by_cases hex : ∃ i j : Fin (n + 1), i ≠ j
    · obtain ⟨i0, j0, h0⟩ := hex
      have hoff : ∀ i j : Fin (n + 1), i ≠ j → M i j = M i0 j0 := by
        intro i j hij
        obtain ⟨σ, h1, h2⟩ := two_trans (n + 1) i0 j0 i j h0 hij
        rw [← h1, ← h2, hsym]
      have hdiag : ∀ i : Fin (n + 1), M i i = M 0 0 := by
        intro i
        have := hsym (Equiv.swap 0 i) 0 0
        rw [Equiv.swap_apply_left] at this
        exact this
      refine ⟨M 0 0 - M i0 j0, M i0 j0, fun x => ?_⟩
      funext i
      rw [hexp]
      have : ∀ j, x j * M i j = (if j = i then x j * (M 0 0 - M i0 j0) else 0) + M i0 j0 * x j := by
        intro j
        by_cases hji : j = i
        · subst hji
          rw [hdiag]; simp; ring
        · rw [hoff i j (Ne.symm hji)]; simp [hji]; ring
      rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
      ring
    · have hall : ∀ i : Fin (n + 1), i = 0 := by
        intro i
        by_contra h
        exact hex ⟨i, 0, h⟩
      refine ⟨M 0 0, 0, fun x => ?_⟩
      funext i
      rw [hexp]
      have : ∀ j, x j * M i j = if j = i then x j * M 0 0 else 0 := by
        intro j
        rw [hall i, hall j]; simp
      rw [Finset.sum_congr rfl (fun j _ => this j)]
      simp
      ring

/-- Matrices of the form `v ↦ b v + c (∑ v) 1` are equivariant. -/
theorem equiv_of_formula {k : Type} [Field k] {n : ℕ} (M : Matrix (Fin n) (Fin n) k) (b c : k)
    (h : ∀ v : Fin n → k, M.mulVec v = fun i => b * v i + c * ∑ j, v j) :
    ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ := by
  intro σ v
  rw [h, h]
  funext i
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ v]

theorem formula {k : Type} [Field k] {n : ℕ} (hn : (n : k) ≠ 0) (M : Matrix (Fin n) (Fin n) k)
    (a b : k) (h1 : M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)))
    (h2 : ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v) :
    ∀ v : Fin n → k, M.mulVec v = fun i => b * v i + ((a - b) / n) * ∑ j, v j := by
  intro v
  set s := ∑ j, v j with hs
  set u : Fin n → k := fun i => v i - s / n with hudef
  have hu : ∑ i, u i = 0 := by
    simp only [hudef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← hs]
    field_simp
    ring
  have hv : v = u + (s / n) • (fun _ => (1 : k)) := by
    funext i
    simp [hudef]
  rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, h2 _ hu, h1, ← hv]
  funext i
  simp only [hudef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  field_simp
  ring

end OMA.W273c

open OMA.W273c in
theorem OMA.solution : type_of% @OMA.S_mo_458470.main := by
  intro k _ n hn2 hn
  refine ⟨fun M => ⟨fun hM => ?_, fun ⟨a, b, h1, h2⟩ => ?_⟩, fun a b => ?_⟩
  · obtain ⟨α, β, h⟩ := perm_commutant k n M.mulVecLin (fun σ x => hM σ x)
    refine ⟨α + n * β, α, ?_, fun v hv => ?_⟩
    · have := h (fun _ => (1 : k))
      simp only [Matrix.mulVecLin_apply] at this
      rw [this]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    · have := h v
      simp only [Matrix.mulVecLin_apply] at this
      rw [this, hv]
      funext i
      simp
  · exact equiv_of_formula M b _ (formula hn M a b h1 h2)
  · set M : Matrix (Fin n) (Fin n) k :=
      b • (1 : Matrix (Fin n) (Fin n) k) + ((a - b) / n) • Matrix.of (fun _ _ => (1 : k)) with hMdef
    have hf : ∀ v : Fin n → k, M.mulVec v = fun i => b * v i + ((a - b) / n) * ∑ j, v j := by
      intro v
      funext i
      rw [hMdef, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine ⟨M, equiv_of_formula M b _ hf, ?_, fun v hv => ?_⟩
    · rw [hf]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    · rw [hf, hv]
      funext i
      simp

