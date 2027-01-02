import OMAStatements.S_mo_19486_c2
import Mathlib

namespace W30D
open OMA.S_mo_19486_c2 Finset

variable {m k : ℕ}

/-- Injections that agree with `f` on `t` are injections of the complements. -/
noncomputable def agree (f : Fin m ↪ Fin k) (t : Finset (Fin m)) :
    {g : Fin m ↪ Fin k // ∀ i ∈ t, g i = f i} ≃ ({i // i ∉ t} ↪ {y // y ∉ t.map f}) where
  toFun g := ⟨fun i => ⟨g.1 i.1, fun h => by
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 h
      rw [← g.2 j hj] at hji
      exact i.2 (g.1.injective hji ▸ hj)⟩,
    fun i j h => Subtype.ext (g.1.injective (congrArg Subtype.val h))⟩
  invFun h := ⟨⟨fun i => if hi : i ∈ t then f i else (h ⟨i, hi⟩).1, fun i j hij => by
      change (if hi : i ∈ t then f i else (h ⟨i, hi⟩).1) = (if hj : j ∈ t then f j else (h ⟨j, hj⟩).1) at hij
      by_cases hi : i ∈ t <;> by_cases hj : j ∈ t
      · rw [dif_pos hi, dif_pos hj] at hij
        exact f.injective hij
      · rw [dif_pos hi, dif_neg hj] at hij
        exact absurd (Finset.mem_map.2 ⟨i, hi, hij⟩) (h ⟨j, hj⟩).2
      · rw [dif_neg hi, dif_pos hj] at hij
        exact absurd (Finset.mem_map.2 ⟨j, hj, hij.symm⟩) (h ⟨i, hi⟩).2
      · rw [dif_neg hi, dif_neg hj] at hij
        exact congrArg Subtype.val (h.injective (Subtype.ext hij))⟩,
    fun i hi => dif_pos hi⟩
  left_inv g := by
    refine Subtype.ext (Function.Embedding.ext fun i => ?_)
    change (if hi : i ∈ t then f i else g.1 i) = g.1 i
    by_cases hi : i ∈ t
    · rw [dif_pos hi, g.2 i hi]
    · rw [dif_neg hi]
  right_inv h := by
    refine Function.Embedding.ext fun i => Subtype.ext ?_
    change (if hi : i.1 ∈ t then f i.1 else (h ⟨i.1, hi⟩).1) = (h i).1
    rw [dif_neg i.2]

lemma card_agree (f : Fin m ↪ Fin k) (t : Finset (Fin m)) :
    #{g : Fin m ↪ Fin k | ∀ i ∈ t, g i = f i} = (k - #t).descFactorial (m - #t) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (agree f t), Fintype.card_embedding_eq]
  have h : ∀ (n : ℕ) (u : Finset (Fin n)), Fintype.card {i // i ∉ u} = n - #u := fun n u => by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  rw [h, h, Finset.card_map]

/-- Inclusion-exclusion over the columns where the second row repeats the first. -/
lemma card_second (f : Fin m ↪ Fin k) :
    (#{g : Fin m ↪ Fin k | ∀ i, g i ≠ f i} : ℤ) =
      ∑ j ∈ range (m + 1), (-1) ^ j * (m.choose j : ℤ) * ((k - j).descFactorial (m - j) : ℤ) := by
  have h := Finset.inclusion_exclusion_card_inf_compl (univ : Finset (Fin m))
    (fun i => ({g | g i = f i} : Finset (Fin m ↪ Fin k)))
  have h1 : (univ : Finset (Fin m)).inf (fun i => ({g | g i = f i} : Finset (Fin m ↪ Fin k))ᶜ) =
      ({g | ∀ i, g i ≠ f i} : Finset (Fin m ↪ Fin k)) := by
    ext g; simp [Finset.mem_inf]
  have h2 : ∀ t : Finset (Fin m), t.inf (fun i => ({g | g i = f i} : Finset (Fin m ↪ Fin k))) =
      ({g | ∀ i ∈ t, g i = f i} : Finset (Fin m ↪ Fin k)) := by
    intro t; ext g; simp [Finset.mem_inf]
  rw [h1] at h
  rw [h]
  simp only [h2, card_agree]
  rw [Finset.sum_powerset_apply_card (fun j => (-1 : ℤ) ^ j * ((k - j).descFactorial (m - j) : ℤ))]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A colouring is a pair of injective rows that differ in every column. -/
noncomputable def rows : (rookGraph 2 m).Coloring (Fin k) ≃
    Σ f : Fin m ↪ Fin k, {g : Fin m ↪ Fin k // ∀ i, g i ≠ f i} where
  toFun c := ⟨⟨fun i => c (0, i), fun i j h => by
      by_contra hij
      exact c.valid (v := (0, i)) (w := (0, j)) (by simp [rookGraph, hij]) h⟩,
    ⟨⟨fun i => c (1, i), fun i j h => by
      by_contra hij
      exact c.valid (v := (1, i)) (w := (1, j)) (by simp [rookGraph, hij]) h⟩,
    fun i h => c.valid (v := (1, i)) (w := (0, i)) (by simp [rookGraph]) h⟩⟩
  invFun p := SimpleGraph.Coloring.mk (fun v => if v.1 = 0 then p.1 v.2 else p.2.1 v.2) (by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    simp only [rookGraph, SimpleGraph.boxProd_adj, SimpleGraph.top_adj] at h
    obtain ⟨f, g, hg⟩ := p
    fin_cases a <;> fin_cases b <;> simp at h ⊢
    · exact h
    · subst h; exact (hg i).symm
    · subst h; exact hg i
    · exact h)
  left_inv c := by
    ext ⟨a, i⟩
    fin_cases a <;> rfl
  right_inv p := rfl

lemma card_col (m k : ℕ) : (Nat.card ((rookGraph 2 m).Coloring (Fin k)) : ℤ) =
    (k.descFactorial m : ℤ) *
      ∑ j ∈ range (m + 1), (-1) ^ j * (m.choose j : ℤ) * ((k - j).descFactorial (m - j) : ℤ) := by
  rw [Nat.card_congr rows, Nat.card_eq_fintype_card, Fintype.card_sigma]
  push_cast
  have : ∀ f : Fin m ↪ Fin k, (Fintype.card {g : Fin m ↪ Fin k // ∀ i, g i ≠ f i} : ℤ) =
      ∑ j ∈ range (m + 1), (-1) ^ j * (m.choose j : ℤ) * ((k - j).descFactorial (m - j) : ℤ) := fun f => by
    rw [Fintype.card_subtype, card_second f]
  rw [Finset.sum_congr rfl fun f _ => this f, sum_const, card_univ, Fintype.card_embedding_eq]
  simp

lemma eval_chi (m k : ℕ) : (chi m).eval (k : ℤ) = (Nat.card ((rookGraph 2 m).Coloring (Fin k)) : ℤ) := by
  rw [card_col, chi, Polynomial.eval_mul, descPochhammer_eval_eq_descFactorial]
  rcases lt_or_ge k m with h | h
  · rw [Nat.descFactorial_of_lt h]; simp
  · congr 1
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := (Nat.lt_succ_iff.1 (mem_range.1 hj)).trans h
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, ← Nat.cast_sub hjk, descPochhammer_eval_eq_descFactorial]

end W30D

open OMA.S_mo_19486_c2 W30D in
theorem OMA.solution : type_of% @OMA.S_mo_19486_c2.main := by
  intro m P
  constructor
  · intro h
    refine Polynomial.eq_of_infinite_eval_eq P (chi m) ?_
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono ?_
    rintro _ ⟨k, rfl⟩
    exact (h k).trans (eval_chi m k).symm
  · rintro rfl k
    exact eval_chi m k
