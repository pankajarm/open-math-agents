import OMAStatements.S_mo_222508_c2
import Mathlib

namespace DZ3

open OMA.S_mo_222508_c2

theorem key {n l : ℕ} {μ : Fin l → ℕ} (T : Cell μ ≃ Fin n) (hT : ColumnStrict T)
    (σ : Equiv.Perm (Cell μ)) (hσ : ∀ c, (σ c).1.2 = c.1.2) :
    Below (rowOf (σ.symm.trans T)) (rowOf T) := by
  classical
  by_cases he : rowOf (σ.symm.trans T) = rowOf T
  · exact Or.inl he
  right
  have hr : ∀ k, rowOf (σ.symm.trans T) k = (σ (T.symm k)).1.1 := by
    intro k; simp [rowOf]
  have hex : ∃ k, rowOf (σ.symm.trans T) k ≠ rowOf T k := by
    by_contra h; push Not at h; exact he (funext h)
  let k := Finset.min' (Finset.univ.filter fun k => rowOf (σ.symm.trans T) k ≠ rowOf T k)
    (by obtain ⟨j, hj⟩ := hex; exact ⟨j, by simp [hj]⟩)
  have hk : rowOf (σ.symm.trans T) k ≠ rowOf T k := by
    have := Finset.min'_mem (Finset.univ.filter fun k => rowOf (σ.symm.trans T) k ≠ rowOf T k)
      (by obtain ⟨j, hj⟩ := hex; exact ⟨j, by simp [hj]⟩)
    exact (Finset.mem_filter.1 this).2
  have hlt : ∀ i, i < k → rowOf (σ.symm.trans T) i = rowOf T i := by
    intro i hi
    by_contra hne
    have := Finset.min'_le (Finset.univ.filter fun k => rowOf (σ.symm.trans T) k ≠ rowOf T k) i
      (by simp [hne])
    exact absurd hi (not_lt.2 this)
  refine ⟨k, hlt, ?_⟩
  rcases lt_or_gt_of_ne hk with h | h
  · exfalso
    set c := T.symm k with hc
    have hcol : (σ c).1.2 = c.1.2 := hσ c
    rw [hr] at h
    let d : Cell μ := ⟨((σ c).1.1, c.1.2), by rw [← hcol]; exact (σ c).2⟩
    have hdc : T d < T c := hT d c rfl h
    have hTc : T c = k := by simp [hc]
    have hdk : T d < k := hTc ▸ hdc
    have hrow := hlt (T d) hdk
    rw [hr] at hrow
    simp only [rowOf, Equiv.symm_apply_apply] at hrow
    have hσd : σ d = σ c := by
      apply Subtype.ext
      apply Prod.ext
      · exact hrow
      · rw [hσ d, hcol]
    have : d = c := σ.injective hσd
    have h1 : d.1.1 = c.1.1 := by rw [this]
    have h2 : d.1.1 = (σ c).1.1 := rfl
    have h3 : (σ c).1.1 < c.1.1 := h
    rw [← h2, h1] at h3
    exact lt_irrefl _ h3
  · exact h

theorem antisymm' {n l : ℕ} (f g : Fin n → Fin l) (h1 : Below f g) (h2 : Below g f) : f = g := by
  rcases h1 with h1 | ⟨k1, hk1, hlt1⟩
  · exact h1
  rcases h2 with h2 | ⟨k2, hk2, hlt2⟩
  · exact h2.symm
  exfalso
  rcases lt_trichotomy k1 k2 with h | h | h
  · have := hk2 k1 h
    rw [this] at hlt1
    exact lt_irrefl _ hlt1
  · subst h
    exact lt_asymm hlt1 hlt2
  · have := hk1 k2 h
    rw [this] at hlt2
    exact lt_irrefl _ hlt2

theorem trans' {n l : ℕ} (f g h : Fin n → Fin l) (h1 : Below f g) (h2 : Below g h) :
    Below f h := by
  rcases h1 with h1 | ⟨k1, hk1, hlt1⟩
  · subst h1; exact h2
  rcases h2 with h2 | ⟨k2, hk2, hlt2⟩
  · subst h2; exact Or.inr ⟨k1, hk1, hlt1⟩
  right
  rcases lt_trichotomy k1 k2 with hk | hk | hk
  · refine ⟨k1, fun i hi => (hk1 i hi).trans (hk2 i (hi.trans hk)), ?_⟩
    rw [← hk2 k1 hk]
    exact hlt1
  · subst hk
    exact ⟨k1, fun i hi => (hk1 i hi).trans (hk2 i hi), hlt2.trans hlt1⟩
  · refine ⟨k2, fun i hi => (hk1 i (hi.trans hk)).trans (hk2 i hi), ?_⟩
    rw [hk1 k2 hk]
    exact hlt2

theorem total' {n l : ℕ} (f g : Fin n → Fin l) : Below f g ∨ Below g f := by
  classical
  by_cases he : f = g
  · exact Or.inl (Or.inl he)
  have hex : ∃ k, f k ≠ g k := by
    by_contra h; push Not at h; exact he (funext h)
  have hne : (Finset.univ.filter fun k => f k ≠ g k).Nonempty := by
    obtain ⟨j, hj⟩ := hex; exact ⟨j, by simp [hj]⟩
  let k := Finset.min' (Finset.univ.filter fun k => f k ≠ g k) hne
  have hk : f k ≠ g k := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  have hlt : ∀ i, i < k → f i = g i := by
    intro i hi
    by_contra hi'
    have := Finset.min'_le (Finset.univ.filter fun k => f k ≠ g k) i (by simp [hi'])
    exact absurd hi (not_lt.2 this)
  rcases lt_or_gt_of_ne hk with h | h
  · exact Or.inr (Or.inr ⟨k, fun i hi => (hlt i hi).symm, h⟩)
  · exact Or.inl (Or.inr ⟨k, hlt, h⟩)

end DZ3

theorem OMA.solution : type_of% @OMA.S_mo_222508_c2.main := by
  intro n l μ _ _
  exact ⟨DZ3.antisymm', DZ3.trans', DZ3.total', fun T hT σ hσ => DZ3.key T hT σ hσ⟩
