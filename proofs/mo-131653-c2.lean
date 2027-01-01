import OMAStatements.S_mo_131653_c2
import Mathlib

namespace P131653
open OMA.S_mo_131653_c2 PowerSeries

def H (i : ZMod 8) (g : PowerSeries (ZMod 2)) : Prop := ∀ m : ℕ, coeff m g ≠ 0 → (m : ZMod 8) = i

lemma H_zero (i) : H i 0 := by intro m h; simp at h

lemma H_add {i} {f g} (hf : H i f) (hg : H i g) : H i (f + g) := by
  intro m h
  by_cases h1 : coeff m f = 0
  · exact hg m (by simpa [h1] using h)
  · exact hf m h1

lemma H_sum {ι : Type} (s : Finset ι) {i} {f : ι → PowerSeries (ZMod 2)} (h : ∀ a ∈ s, H i (f a)) :
    H i (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using H_zero i
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact H_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

lemma H_mul {i j} {f g} (hf : H i f) (hg : H j g) : H (i + j) (f * g) := by
  intro m h
  rw [coeff_mul] at h
  obtain ⟨p, hp, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  replace hp : p.1 + p.2 = m := by simpa using hp
  rw [← hp, Nat.cast_add, hf _ (left_ne_zero_of_mul h2), hg _ (right_ne_zero_of_mul h2)]

lemma H_F (d : ℕ) : H (d : ZMod 8) (F d) := by
  intro m h
  simp only [F, coeff_mk, ne_eq, ite_eq_right_iff, not_forall] at h
  obtain ⟨⟨j, rfl⟩, -⟩ := h
  push_cast
  have : ∀ x : ZMod 8, (2 * x + 1) ^ 2 = 1 := by decide
  rw [this, mul_one]

def Dec (N : ℕ) (g : PowerSeries (ZMod 2)) : Prop :=
  ∃ c : ZMod 8 → PowerSeries (ZMod 2), (∀ i, c i ∈ A N ∧ H i (c i)) ∧ g = ∑ i, c i

lemma dec_hom {N} {i} {g} (hg : g ∈ A N) (h : H i g) : Dec N g := by
  refine ⟨fun j => if j = i then g else 0, fun j => ?_, by simp⟩
  by_cases hj : j = i
  · subst hj; simpa using ⟨hg, h⟩
  · simp only [if_neg hj]; exact ⟨Subalgebra.zero_mem _, H_zero j⟩

lemma dec_add {N} {f g} (hf : Dec N f) (hg : Dec N g) : Dec N (f + g) := by
  obtain ⟨c, hc, rfl⟩ := hf
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨fun i => c i + e i, fun i => ⟨add_mem (hc i).1 (he i).1, H_add (hc i).2 (he i).2⟩,
    Finset.sum_add_distrib.symm⟩

lemma dec_sum {N} {ι : Type} (s : Finset ι) (f : ι → PowerSeries (ZMod 2))
    (h : ∀ a ∈ s, Dec N (f a)) : Dec N (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dec_hom (Subalgebra.zero_mem _) (H_zero 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact dec_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

lemma dec_mul {N} {f g} (hf : Dec N f) (hg : Dec N g) : Dec N (f * g) := by
  obtain ⟨c, hc, rfl⟩ := hf
  obtain ⟨e, he, rfl⟩ := hg
  rw [Finset.sum_mul_sum]
  refine dec_sum _ _ fun i _ => dec_sum _ _ fun j _ => ?_
  exact dec_hom (mul_mem (hc i).1 (he j).1) (H_mul (hc i).2 (he j).2)

lemma dec_all {N} {g} (hg : g ∈ A N) : Dec N g := by
  refine Algebra.adjoin_induction (p := fun g _ => Dec N g) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨d, hd, rfl⟩
    exact dec_hom (Algebra.subset_adjoin ⟨d, hd, rfl⟩) (H_F d)
  · intro r
    refine dec_hom (i := 0) (Subalgebra.algebraMap_mem _ r) ?_
    intro m h
    have h' : coeff m (PowerSeries.C r) ≠ 0 := h
    rw [coeff_C] at h'
    have : m = 0 := by by_contra hm; simp [hm] at h'
    simp [this]
  · intro f g _ _ h1 h2; exact dec_add h1 h2
  · intro f g _ _ h1 h2; exact dec_mul h1 h2

lemma cast_iff (m : ℕ) (i : Fin 4) : (m : ZMod 8) = ((2 * (i : ℕ) + 1 : ℕ) : ZMod 8) ↔ m % 8 = 2 * i + 1 := by
  rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq]
  have := i.2
  rw [Nat.mod_eq_of_lt (a := 2 * (i : ℕ) + 1) (by omega)]

lemma coeff_sum_of {c : Fin 4 → PowerSeries (ZMod 2)} (h : ∀ i : Fin 4, ExpMod 8 (2 * (i : ℕ) + 1) (c i))
    (i : Fin 4) (m : ℕ) (hm : m % 8 = 2 * i + 1) : coeff m (∑ i, c i) = coeff m (c i) := by
  rw [map_sum]
  apply Finset.sum_eq_single i
  · intro j _ hj
    by_contra h0
    have := h j m h0
    exact hj (Fin.ext (by omega))
  · simp

end P131653

open P131653 OMA.S_mo_131653_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_131653_c2.main := by
  intro N _ g hg hodd
  obtain ⟨c, hc, hgc⟩ := dec_all hg
  have hmod : ∀ i : Fin 4, ExpMod 8 (2 * i + 1) (c ((2 * (i : ℕ) + 1 : ℕ) : ZMod 8)) := fun i m hm =>
    (cast_iff m i).1 ((hc _).2 m hm)
  refine ⟨fun i => c ((2 * (i : ℕ) + 1 : ℕ) : ZMod 8), ⟨fun i => ⟨(hc _).1, hmod i⟩, ?_⟩, ?_⟩
  · ext m
    have key : coeff m g = coeff m (c (m : ZMod 8)) := by
      rw [hgc, map_sum]
      apply Finset.sum_eq_single
      · intro j _ hj
        by_contra h0
        exact hj ((hc j).2 m h0).symm
      · simp
    by_cases hm : m % 2 = 1
    · have hi : m % 8 = 2 * ((⟨m % 8 / 2, by omega⟩ : Fin 4) : ℕ) + 1 := by simp only; omega
      rw [coeff_sum_of hmod _ m hi, key, (cast_iff m _).2 hi]
    · have h0 : coeff m g = 0 := by
        by_contra h; exact hm (hodd m h)
      rw [h0, map_sum]
      symm
      apply Finset.sum_eq_zero
      intro i _
      by_contra h
      have := hmod i m h
      omega
  · rintro e ⟨he, heg⟩
    funext i
    ext m
    by_cases hm : m % 8 = 2 * i + 1
    · rw [← coeff_sum_of (fun i : Fin 4 => (he i).2) i m hm, ← heg, hgc, map_sum]
      change _ = coeff m (c ((2 * (i : ℕ) + 1 : ℕ) : ZMod 8))
      rw [← (cast_iff m i).2 hm]
      apply Finset.sum_eq_single
      · intro j _ hj
        by_contra h0
        exact hj ((hc j).2 m h0).symm
      · simp
    · have h1 : coeff m (e i) = 0 := by by_contra h; exact hm ((he i).2 m h)
      have h2 : coeff m (c ((2 * (i : ℕ) + 1 : ℕ) : ZMod 8)) = 0 := by
        by_contra h; exact hm (hmod i m h)
      exact h1.trans h2.symm
