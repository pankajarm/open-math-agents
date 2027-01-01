import OMAStatements.S_mo_406009_c2
import Mathlib

namespace EvenPerm
open Equiv OMA.S_mo_406009_c2

private lemma sign_block {n m : ℕ} (σ : Perm (Fin n)) (τ : Perm (Fin m)) :
    Perm.sign (blockSum σ τ) = Perm.sign σ * Perm.sign τ := by
  rw [blockSum, Perm.sign_permCongr, Perm.sign_sumCongr]

/-- `A_n` has no nontrivial homomorphism to a commutative group when `n ≥ 5`. -/
private lemma alt_trivial {M : Type} [CommGroup M] {n : ℕ} (hn : 5 ≤ n) (f : alternatingGroup (Fin n) →* M) : f = 1 := by
  have h3 : ∀ g : alternatingGroup (Fin n), (g : Perm (Fin n)).IsThreeCycle → f g = 1 := by
    intro g hg
    have hc : IsConj g g⁻¹ := alternatingGroup.isThreeCycle_isConj (by simpa using hn) hg (by simpa using hg.inv)
    have h1 : f g = (f g)⁻¹ := by
      rw [← map_inv]; exact isConj_iff_eq.1 (f.map_isConj hc)
    have h2 : g ^ 3 = 1 := by
      apply Subtype.ext
      have := pow_orderOf_eq_one (g : Perm (Fin n))
      rw [hg.orderOf] at this
      simpa using this
    have h4 : f g ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [h1]; simp
    have h5 : f g ^ 3 = 1 := by rw [← map_pow, h2, map_one]
    rwa [pow_succ, h4, one_mul] at h5
  refine MonoidHom.eq_of_eqOn_dense (alternatingGroup.closure_isThreeCycles_eq_top (α := Fin n)) ?_
  intro g hg
  exact h3 g hg

private lemma even_trivial {M : Type} [CommGroup M] (ψ : ∀ n : ℕ, alternatingGroup (Fin (2 * n)) →* M)
    (h : EvenStable ψ) : ∀ k n, 3 ≤ n + k → ∀ σ, ψ n σ = 1 := by
  intro k
  induction k with
  | zero => intro n hn σ; rw [alt_trivial (by omega) (ψ n)]; rfl
  | succ k ih =>
    intro n hn σ
    have hs : blockSum (σ : Perm (Fin (2 * n))) (1 : Perm (Fin 2)) ∈ alternatingGroup (Fin (2 * n + 2)) := by
      rw [Perm.mem_alternatingGroup, sign_block, Perm.mem_alternatingGroup.1 σ.2]; simp
    rw [← h n σ ⟨_, hs⟩ rfl]
    exact ih (n + 1) (by omega) _

private lemma swap_val {M : Type} [CommGroup M] (φ : ∀ n : ℕ, Perm (Fin n) →* M) (h : Stable φ) :
    ∀ n, ∀ i j : Fin (n + 2), i ≠ j → φ (n + 2) (swap i j) = φ 2 (swap 0 1) := by
  intro n
  induction n with
  | zero => intro i j hij; exact isConj_iff_eq.1 ((φ 2).map_isConj (Perm.isConj_swap hij (by decide)))
  | succ n ih =>
    intro i j hij
    have h1 := h (n + 2) (swap 0 1)
    rw [ih 0 1 (by simp)] at h1
    have h2 : blockSum (swap (0 : Fin (n + 2)) 1) (1 : Perm (Fin 1)) =
        swap (finSumFinEquiv (Sum.inl 0)) (finSumFinEquiv (Sum.inl 1)) := by
      rw [blockSum, Perm.sumCongr_swap_one]
      ext x
      simp [Equiv.permCongr_apply, Equiv.swap_apply_def, Equiv.symm_apply_eq]
      split_ifs <;> simp_all
    rw [← h1, h2]
    refine isConj_iff_eq.1 ((φ (n + 2 + 1)).map_isConj (Perm.isConj_swap hij ?_))
    intro h3
    have := finSumFinEquiv.injective h3
    simp at this

private lemma sym {M : Type} [CommGroup M] (φ : ∀ n : ℕ, Perm (Fin n) →* M) (h : Stable φ) (n : ℕ) (σ : Perm (Fin n)) :
    φ n σ = if Perm.sign σ = 1 then 1 else φ 2 (swap 0 1) := by
  have hc : φ 2 (swap 0 1) * φ 2 (swap 0 1) = 1 := by rw [← map_mul]; simp
  match n, σ with
  | 0, σ => rw [Subsingleton.elim σ 1]; simp
  | 1, σ => rw [Subsingleton.elim σ 1]; simp
  | n + 2, σ =>
    induction σ using Perm.swap_induction_on with
    | one => simp
    | swap_mul f x y hxy ih =>
      rw [map_mul, ih, swap_val φ h n x y hxy, Perm.sign_mul, Perm.sign_swap hxy]
      rcases Int.units_eq_one_or (Perm.sign f) with hf | hf <;> simp [hf, hc]

private def signHom {M : Type} [CommGroup M] (c : M) (hc : c ^ 2 = 1) : ℤˣ →* M where
  toFun u := if u = 1 then 1 else c
  map_one' := by simp
  map_mul' a b := by
    rw [pow_two] at hc
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;> simp [hc]

end EvenPerm

open EvenPerm OMA.S_mo_406009_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_406009_c2.main := by
  intro M _
  refine ⟨fun ψ h n σ => even_trivial ψ h 3 n (by omega) σ, fun φ h n σ => sym φ h n σ, fun c hc => ?_⟩
  refine ⟨fun n => (EvenPerm.signHom c hc).comp Equiv.Perm.sign, fun n σ => ?_, ?_⟩
  · simp [sign_block]
  · simp [EvenPerm.signHom]
