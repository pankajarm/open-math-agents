import OMAStatements.S_mo_406152_c2
import Mathlib

namespace W4g406152
open Equiv OMA.S_mo_406152_c2

variable {n : ℕ}

abbrev G (n : ℕ) := Perm (Fin (n + 1))
abbrev Mt (n : ℕ) := Matrix (G n) (G n) ℂ

theorem left_eq (j : Fin n) (σ : G n) : left j σ = (right j σ⁻¹)⁻¹ := by
  unfold left right
  simp only [Perm.inv_def]
  split_ifs with h
  · change _ = (σ⁻¹ * swap _ _)⁻¹
    rw [mul_inv_rev, inv_inv, swap_inv]
  · rfl

/-- Order of two values changes under an adjacent swap only for that very pair. -/
theorem swap_lt (j : Fin n) (a b : Fin (n + 1)) (hab : a < b)
    (h : ¬ (a = j.castSucc ∧ b = j.succ)) : swap j.castSucc j.succ a < swap j.castSucc j.succ b := by
  rw [swap_apply_def, swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

theorem swap_lt_iff (j : Fin n) (a b : Fin (n + 1))
    (h : ¬ (a = j.castSucc ∧ b = j.succ)) (h' : ¬ (b = j.castSucc ∧ a = j.succ)) :
    swap j.castSucc j.succ a < swap j.castSucc j.succ b ↔ a < b := by
  constructor
  · intro hl
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact h1
    · subst h1; exact absurd hl (lt_irrefl _)
    · exact absurd hl (swap_lt j b a h1 h').asymm
  · intro hl; exact swap_lt j a b hl h

theorem comm (i j : Fin n) (σ : G n) : left j (right i σ) = right i (left j σ) := by
  have hij : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hjj : j.castSucc < j.succ := Fin.castSucc_lt_succ
  by_cases h1 : σ i.castSucc = j.castSucc ∧ σ i.succ = j.succ
  · obtain ⟨h1, h2⟩ := h1
    have s1 : σ.symm j.castSucc = i.castSucc := by rw [← h1]; simp
    have s2 : σ.symm j.succ = i.succ := by rw [← h2]; simp
    have hr : right i σ = σ * swap i.castSucc i.succ := by unfold right; rw [if_pos]; rw [h1, h2]; exact hjj
    have hl : left j σ = swap j.castSucc j.succ * σ := by unfold left; rw [if_pos]; rw [s1, s2]; exact hij
    have he : σ * swap i.castSucc i.succ = swap j.castSucc j.succ * σ := by
      rw [← h1, ← h2, swap_apply_apply]; group
    have e1 : left j (σ * swap i.castSucc i.succ) = σ * swap i.castSucc i.succ := by
      unfold left; rw [if_neg]
      have a1 : (σ * swap i.castSucc i.succ).symm j.castSucc = i.succ := by
        rw [Equiv.symm_apply_eq]; simp [h1]
      have a2 : (σ * swap i.castSucc i.succ).symm j.succ = i.castSucc := by
        rw [Equiv.symm_apply_eq]; simp [h2]
      rw [a1, a2]; exact hij.asymm
    have e2 : right i (swap j.castSucc j.succ * σ) = swap j.castSucc j.succ * σ := by
      unfold right; rw [if_neg]
      simp only [Perm.mul_apply, h1, h2, swap_apply_left, swap_apply_right]; exact hjj.asymm
    rw [hr, hl, e1, e2, he]
  by_cases h2 : σ i.succ = j.castSucc ∧ σ i.castSucc = j.succ
  · obtain ⟨h1, h2⟩ := h2
    have s1 : σ.symm j.castSucc = i.succ := by rw [← h1]; simp
    have s2 : σ.symm j.succ = i.castSucc := by rw [← h2]; simp
    have hr : right i σ = σ := by unfold right; rw [if_neg]; rw [h1, h2]; exact hjj.asymm
    have hl : left j σ = σ := by unfold left; rw [if_neg]; rw [s1, s2]; exact hij.asymm
    rw [hr, hl, hr]
  · -- the two comparisons do not interact
    have c1 : ∀ ρ : G n, ρ = swap j.castSucc j.succ * σ →
        (ρ i.castSucc < ρ i.succ ↔ σ i.castSucc < σ i.succ) := by
      rintro ρ rfl
      exact swap_lt_iff j _ _ h1 h2
    have c2 : ∀ ρ : G n, ρ = σ * swap i.castSucc i.succ →
        (ρ.symm j.castSucc < ρ.symm j.succ ↔ σ.symm j.castSucc < σ.symm j.succ) := by
      rintro ρ rfl
      have : ∀ x, (σ * swap i.castSucc i.succ).symm x = swap i.castSucc i.succ (σ.symm x) := by
        intro x; rw [Equiv.symm_apply_eq]; simp
      rw [this, this]
      apply swap_lt_iff
      · rintro ⟨a, b⟩
        exact h1 ⟨by rw [← a]; simp, by rw [← b]; simp⟩
      · rintro ⟨a, b⟩
        exact h2 ⟨by rw [← b]; simp, by rw [← a]; simp⟩
    unfold right left
    by_cases a : σ i.castSucc < σ i.succ <;> by_cases b : σ.symm j.castSucc < σ.symm j.succ
    · rw [if_pos a, if_pos b, if_pos ((c2 _ rfl).2 b), if_pos ((c1 _ rfl).2 a), mul_assoc]
    · rw [if_pos a, if_neg b, if_neg (fun h => b ((c2 _ rfl).1 h)), if_pos a]
    · rw [if_neg a, if_pos b, if_neg (fun h => a ((c1 _ rfl).1 h))]
    · rw [if_neg a, if_neg b, if_neg a]

/-- Every permutation is reached from the identity by anti-sorting moves. -/
theorem reach (S : Set (G n)) (h1 : 1 ∈ S) (hS : ∀ σ ∈ S, ∀ i, right i σ ∈ S) (σ : G n) : σ ∈ S := by
  -- induct on a weight that drops when a descent is removed
  let w : G n → ℕ := fun σ => ∑ i : Fin (n + 1), (i : ℕ) * (n - (σ i : ℕ))
  induction hk : w σ using Nat.strong_induction_on generalizing σ with
  | _ k ih =>
    by_cases hd : ∃ i : Fin n, σ i.succ < σ i.castSucc
    · obtain ⟨i, hi⟩ := hd
      let τ := σ * swap i.castSucc i.succ
      have hτ : right i τ = σ := by
        unfold right
        rw [if_pos (by simpa [τ] using hi)]
        simp [τ, mul_assoc]
      rw [← hτ]
      refine hS _ (ih (w τ) ?_ τ rfl) i
      rw [← hk]
      have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
      have split : ∀ f : Fin (n + 1) → ℕ, ∑ x, f x = f i.castSucc + f i.succ +
          ∑ x ∈ (Finset.univ.erase i.castSucc).erase i.succ, f x := by
        intro f
        rw [← Finset.add_sum_erase _ f (Finset.mem_univ i.castSucc),
          ← Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i.succ⟩), add_assoc]
      show ∑ x : Fin (n + 1), (x : ℕ) * (n - (τ x : ℕ)) < ∑ x : Fin (n + 1), (x : ℕ) * (n - (σ x : ℕ))
      rw [split, split (fun x => (x : ℕ) * (n - (σ x : ℕ)))]
      have hr : ∑ x ∈ (Finset.univ.erase i.castSucc).erase i.succ, (x : ℕ) * (n - (τ x : ℕ)) =
          ∑ x ∈ (Finset.univ.erase i.castSucc).erase i.succ, (x : ℕ) * (n - (σ x : ℕ)) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
        simp [τ, swap_apply_of_ne_of_ne hx.2 hx.1]
      rw [hr]
      have t1 : τ i.castSucc = σ i.succ := by simp [τ]
      have t2 : τ i.succ = σ i.castSucc := by simp [τ]
      rw [t1, t2]
      have hlt : (σ i.succ : ℕ) < σ i.castSucc := hi
      have hle : (σ i.castSucc : ℕ) ≤ n := Nat.lt_succ_iff.1 (σ i.castSucc).2
      have v1 : (i.castSucc : ℕ) = i := rfl
      have v2 : (i.succ : ℕ) = i + 1 := rfl
      rw [v1, v2]
      have hsub : n - (σ i.castSucc : ℕ) < n - (σ i.succ : ℕ) := by omega
      nlinarith
    · push Not at hd
      have hm : StrictMono σ := by
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        exact lt_of_le_of_ne (hd i) (fun h => Fin.castSucc_lt_succ.ne (σ.injective h))
      have hr : Set.range (σ : Fin (n + 1) → Fin (n + 1)) = Set.range id := by
        simp [σ.surjective.range_eq]
      have h2 := (StrictMono.range_inj hm strictMono_id).1 hr
      have : σ = 1 := Equiv.ext fun x => congrFun h2 x
      rw [this]; exact h1

theorem reachL (S : Set (G n)) (h1 : 1 ∈ S) (hS : ∀ σ ∈ S, ∀ i, left i σ ∈ S) (σ : G n) :
    σ ∈ S := by
  have := reach {τ | τ⁻¹ ∈ S} (by simpa using h1) (fun τ hτ i => by
    have := hS _ hτ i
    rw [left_eq, inv_inv] at this
    exact this) σ⁻¹
  simpa using this

theorem op_mul_apply (f : G n → G n) (A : Mt n) (τ σ : G n) :
    (A * op f) τ σ = A τ (f σ) := by
  simp [Matrix.mul_apply, op]

theorem op_mul_op (f g : G n → G n) : op f * op g = op (f ∘ g) := by
  ext τ σ
  rw [op_mul_apply]; rfl

section abs
variable (R L : Fin n → G n → G n) (hc : ∀ i j σ, L j (R i σ) = R i (L j σ))
  (hR : ∀ S : Set (G n), 1 ∈ S → (∀ σ ∈ S, ∀ i, R i σ ∈ S) → ∀ σ, σ ∈ S)
  (hL : ∀ S : Set (G n), 1 ∈ S → (∀ σ ∈ S, ∀ i, L i σ ∈ S) → ∀ σ, σ ∈ S)
include hR in
theorem uniq (A B : Mt n) (hA : ∀ i, A * op (R i) = op (R i) * A)
    (hB : ∀ i, B * op (R i) = op (R i) * B) (h : ∀ τ, A τ 1 = B τ 1) : A = B := by
  have := hR {σ | ∀ τ, A τ σ = B τ σ} h (fun σ hσ i τ => by
    show A τ (R i σ) = B τ (R i σ)
    rw [← op_mul_apply (R i) A τ σ, ← op_mul_apply (R i) B τ σ, hA, hB, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun ρ _ => by rw [hσ ρ])
  ext τ σ
  exact this σ τ

include hL in
theorem exE (σ : G n) : ∃ E ∈ Algebra.adjoin ℂ (Set.range fun j => op (L j)),
    ∀ τ, E τ 1 = if τ = σ then 1 else 0 := by
  refine hL {σ | ∃ E ∈ Algebra.adjoin ℂ (Set.range fun j => op (L j)),
    ∀ τ, E τ 1 = if τ = σ then 1 else 0} ⟨1, one_mem _, fun τ => Matrix.one_apply⟩ ?_ σ
  rintro σ ⟨E, hE, h⟩ j
  refine ⟨op (L j) * E, mul_mem (Algebra.subset_adjoin ⟨j, rfl⟩) hE, fun τ => ?_⟩
  rw [Matrix.mul_apply]
  simp [h, op]

include hc in
theorem adj_comm (A : Mt n) (hA : A ∈ Algebra.adjoin ℂ (Set.range fun j => op (L j))) (i : Fin n) :
    A * op (R i) = op (R i) * A := by
  have hle : Algebra.adjoin ℂ (Set.range fun j => op (L j)) ≤
      Subalgebra.centralizer ℂ (Set.range fun i => op (R i)) := by
    apply Algebra.adjoin_le
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨i, rfl⟩
    show op (R i) * op (L j) = op (L j) * op (R i)
    rw [op_mul_op, op_mul_op]
    congr 1; funext σ; exact (hc i j σ).symm
  exact ((Subalgebra.mem_centralizer_iff ℂ).1 (hle hA) _ ⟨i, rfl⟩).symm

include hL in
theorem exX (x : G n → ℂ) : ∃ A ∈ Algebra.adjoin ℂ (Set.range fun j => op (L j)),
    ∀ τ, A τ 1 = x τ := by
  choose E hE h using exE L hL
  refine ⟨∑ σ, x σ • E σ, sum_mem fun σ _ => Subalgebra.smul_mem _ (hE σ) _, fun τ => ?_⟩
  simp [Matrix.sum_apply, h]

include hc hR hL in
theorem central : Subalgebra.centralizer ℂ (Set.range fun i => op (R i)) =
    Algebra.adjoin ℂ (Set.range fun j => op (L j)) := by
  ext A
  constructor
  · intro hA
    obtain ⟨B, hB, h⟩ := exX L hL (fun τ => A τ 1)
    have : A = B := uniq R hR A B
      (fun i => ((Subalgebra.mem_centralizer_iff ℂ).1 hA _ ⟨i, rfl⟩).symm)
      (adj_comm R L hc B hB) (fun τ => (h τ).symm)
    rw [this]; exact hB
  · intro hA
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨i, rfl⟩
    exact (adj_comm R L hc A hA i).symm
end abs

end W4g406152

open W4g406152 OMA.S_mo_406152_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_406152_c2.main := by
  intro n
  have h3 : ∀ x : Equiv.Perm (Fin (n + 1)) → ℂ,
      ∃! A : Matrix (Equiv.Perm (Fin (n + 1))) (Equiv.Perm (Fin (n + 1))) ℂ,
        (∀ i : Fin n, A * op (right i) = op (right i) * A) ∧ ∀ τ, A τ 1 = x τ := by
    intro x
    obtain ⟨A, hA, h⟩ := exX (left (n := n)) reachL x
    refine ⟨A, ⟨adj_comm right left comm A hA, h⟩, ?_⟩
    rintro B ⟨hB, h'⟩
    exact uniq right reach B A hB (adj_comm right left comm A hA) (fun τ => by rw [h, h'])
  refine ⟨central right left comm reach reachL,
    central left right (fun i j σ => (comm j i σ).symm) reachL reach, h3, ?_⟩
  let T : Subalgebra.centralizer ℂ (Set.range fun i : Fin n => op (right i)) →ₗ[ℂ]
      (Equiv.Perm (Fin (n + 1)) → ℂ) :=
    { toFun := fun A τ => A.1 τ 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hT : Function.Bijective T := by
    constructor
    · intro A B h
      apply Subtype.ext
      exact uniq right reach A.1 B.1
        (fun i => ((Subalgebra.mem_centralizer_iff ℂ).1 A.2 _ ⟨i, rfl⟩).symm)
        (fun i => ((Subalgebra.mem_centralizer_iff ℂ).1 B.2 _ ⟨i, rfl⟩).symm) (fun τ => congrFun h τ)
    · intro x
      obtain ⟨A, ⟨hA, h⟩, -⟩ := h3 x
      refine ⟨⟨A, (Subalgebra.mem_centralizer_iff ℂ).2 ?_⟩, funext h⟩
      rintro _ ⟨i, rfl⟩
      exact (hA i).symm
  rw [(LinearEquiv.ofBijective T hT).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_perm, Fintype.card_fin]
