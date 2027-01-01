import OMAStatements.S_mo_397494_c2
import Mathlib

namespace X5_397494
open OMA.S_mo_397494_c2

lemma lip (n : ℕ) (hn : 0 < n) : ∀ (k : ℕ) (σ τ : Equiv.Perm (Fin n)), ReachableIn k σ τ →
    posZero hn σ ≤ posZero hn τ + k ∧ posZero hn τ ≤ posZero hn σ + k := by
  intro k σ τ ⟨w, hl, hg, he⟩
  subst he
  induction w generalizing k σ with
  | nil => simp
  | cons g w ih =>
    have hg' := hg g (by simp)
    obtain ⟨h1, h2⟩ := ih (k - 1) (σ * g) (by simp at hl; omega) (fun x hx => hg x (by simp [hx]))
    have hp : posZero hn (σ * g) = (g (σ⁻¹ ⟨0, hn⟩)).1 := by
      have hinv : g⁻¹ = g := by
        rw [inv_eq_iff_mul_eq_one]; ext i; simp [Equiv.Perm.mul_apply, hg'.1 i]
      simp [posZero, mul_inv_rev, hinv]
    have hb := hg'.2 (σ⁻¹ ⟨0, hn⟩)
    rw [List.prod_cons, ← mul_assoc]
    simp only [List.length_cons] at hl
    unfold posZero at hp h1 h2 ⊢
    omega

lemma fiber (n : ℕ) (hn : 0 < n) (j j' : Fin n) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ⁻¹ ⟨0, hn⟩ = j)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ⁻¹ ⟨0, hn⟩ = j')).card := by
  refine Finset.card_nbij' (fun σ => σ * Equiv.swap j j') (fun σ => σ * Equiv.swap j j') ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [Finset.mem_coe, Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, hσ.2, Equiv.swap_apply_left]
  · intro σ hσ
    rw [Finset.mem_coe, Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, hσ.2, Equiv.swap_apply_right]
  · intro σ _; simp [mul_assoc]
  · intro σ _; simp [mul_assoc]

lemma conv (n : ℕ) (hn : 0 < n) (j : Fin n) :
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => posZero hn σ = j.1) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ⁻¹ ⟨0, hn⟩ = j) :=
  Finset.filter_congr fun σ _ => by simp [posZero, Fin.ext_iff]

lemma unif (n : ℕ) (hn : 0 < n) (j : Fin n) :
    n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => posZero hn σ = j.1)).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => σ⁻¹ ⟨0, hn⟩)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at h
  rw [h, Finset.sum_congr rfl fun b _ => fiber n hn b j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, conv]

lemma far (n : ℕ) (hn : 0 < n) (h4 : 4 ≤ n) (m : ℕ) :
    Fintype.card (Equiv.Perm (Fin n)) ≤
      4 * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        m + n / 4 < posZero hn σ ∨ posZero hn σ + n / 4 < m)).card := by
  set P : ℕ → Prop := fun x => m + n / 4 < x ∨ x + n / 4 < m
  let F : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => P j.1)
  let c := (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => posZero hn σ = 0)).card
  have hfib : ∀ j : Fin n, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ⁻¹ ⟨0, hn⟩ = j)).card = c := by
    intro j
    rw [show c = (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => posZero hn σ = (⟨0, hn⟩ : Fin n).1)).card
      from rfl, conv, fiber n hn j ⟨0, hn⟩]
  have hS : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => P (posZero hn σ))).card = F.card * c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => σ⁻¹ ⟨0, hn⟩) (t := F)]
    · rw [Finset.sum_congr rfl fun b _ => ?_, Finset.sum_const, smul_eq_mul]
      rw [Finset.filter_filter, ← hfib b]
      have hb : P b.1 := (Finset.mem_filter.1 ‹b ∈ F›).2
      rw [Finset.filter_congr fun σ _ => show (P (posZero hn σ) ∧ σ⁻¹ ⟨0, hn⟩ = b) ↔ σ⁻¹ ⟨0, hn⟩ = b from
        ⟨fun h => h.2, fun h => ⟨by unfold posZero; rw [h]; exact hb, h⟩⟩]
    · intro σ hσ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩
  have hc : n * c = Fintype.card (Equiv.Perm (Fin n)) := unif n hn ⟨0, hn⟩
  -- count the near points
  have hnear : (Finset.univ.filter (fun j : Fin n => ¬ P j.1)).card ≤ 2 * (n / 4) + 1 := by
    have : (Finset.univ.filter (fun j : Fin n => ¬ P j.1)).map Fin.valEmbedding ⊆
        Finset.Icc (m - n / 4) (m + n / 4) := by
      intro x hx
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, P] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [Finset.mem_Icc]; omega
    have := Finset.card_le_card this
    rw [Finset.card_map, Nat.card_Icc] at this
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun j : Fin n => P j.1)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have hF : n ≤ 4 * F.card := by
    have : F.card + (Finset.univ.filter (fun j : Fin n => ¬ P j.1)).card = n := hsplit
    omega
  change Fintype.card (Equiv.Perm (Fin n)) ≤
    4 * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => P (posZero hn σ))).card
  rw [hS, ← hc, ← mul_assoc]
  exact Nat.mul_le_mul_right c hF

lemma diam (n : ℕ) (hn : 0 < n) : ∃ σ τ : Equiv.Perm (Fin n), ∀ k, ReachableIn k σ τ → n - 1 ≤ k := by
  refine ⟨1, Equiv.swap ⟨0, hn⟩ ⟨n - 1, by omega⟩, fun k hk => ?_⟩
  have := (lip n hn k _ _ hk).2
  simp [posZero, Equiv.swap_inv] at this
  omega

end X5_397494

theorem OMA.solution : type_of% @OMA.S_mo_397494_c2.main :=
  ⟨X5_397494.lip, X5_397494.diam, X5_397494.unif, X5_397494.far⟩
