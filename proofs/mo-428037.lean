import OMAStatements.S_mo_428037
import Mathlib

namespace OMA.P428037

open OMA.S_mo_428037

lemma f_pos (σ : ℕ → Bool) (k : ℕ) : 1 ≤ f σ k := by
  unfold f
  rw [Nat.one_le_iff_ne_zero]
  intro h
  rw [Set.ncard_eq_zero (Set.toFinite _)] at h
  have : (fun i : Fin k => σ (0 + i)) ∈
      {w : Fin k → Bool | ∃ n : ℕ, ∀ i : Fin k, w i = σ (n + i)} := ⟨0, fun i => rfl⟩
  rw [h] at this
  exact this

lemma f_mul (σ : ℕ → Bool) (m n : ℕ) : f σ (m + n) ≤ f σ m * f σ n := by
  unfold f
  rw [← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn
    (fun w : Fin (m + n) → Bool => ((fun i : Fin m => w (Fin.castAdd n i)),
      (fun j : Fin n => w (Fin.natAdd m j)))) ?_ ?_ (Set.toFinite _)
  · rintro w ⟨n0, hn0⟩
    refine ⟨⟨n0, fun i => ?_⟩, ⟨n0 + m, fun j => ?_⟩⟩
    · simp [hn0]
    · simp [hn0, Nat.add_assoc]
  · intro w1 _ w2 _ h
    simp only [Prod.mk.injEq] at h
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · exact congrFun h.1 i
    · exact congrFun h.2 j

end OMA.P428037

theorem OMA.solution : type_of% @OMA.S_mo_428037.main := by
  intro σ
  have hsub : Subadditive (fun k => Real.logb 2 (OMA.S_mo_428037.f σ k)) := by
    intro m n
    have h1 := OMA.P428037.f_pos σ m
    have h2 := OMA.P428037.f_pos σ n
    have h3 := OMA.P428037.f_pos σ (m + n)
    have h4 := OMA.P428037.f_mul σ m n
    simp only
    rw [← Real.logb_mul (by positivity) (by positivity)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast h4
  refine ⟨hsub.lim, hsub.tendsto_lim ⟨0, ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  have h1 := OMA.P428037.f_pos σ k
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast h1
