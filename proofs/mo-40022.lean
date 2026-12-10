import OMAStatements.S_mo_40022
import Mathlib

namespace OMA.P40022

open OMA.S_mo_40022

theorem tables_eq {n : ℕ} (t s : Tables n) (ht : IsDioid t) (hs : IsDioid s)
    (ha : t.add = s.add) (hm : t.mul = s.mul) (ho : t.one = s.one) : t = s := by
  have hz : t.zero = s.zero := by
    have h1 := (ht.2.2.1 s.zero).1
    have h2 := (hs.2.2.1 t.zero).1
    rw [ha] at h1
    rw [← h1, hs.2.1, h2]
  cases t
  cases s
  simp_all

theorem part1 (n : ℕ) : Nat.card {t : Tables n // IsDioid t} ≤ (n ^ (n * n)) ^ 2 * n := by
  let f : {t : Tables n // IsDioid t} → (Fin n × Fin n → Fin n) × (Fin n × Fin n → Fin n) × Fin n :=
    fun t => (t.1.add, t.1.mul, t.1.one)
  have hf : Function.Injective f := by
    rintro ⟨t, ht⟩ ⟨s, hs⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Subtype.ext (tables_eq t s ht hs h.1 h.2.1 h.2.2)
  refine (Nat.card_le_card_of_injective f hf).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_prod, Fintype.card_fin]
  ring

theorem part2 (n : ℕ) : Nat.card {t : Tables n // IsDioid t ∧ IsMaxAddition t} ≤
    n.factorial * (n ^ (n * n)) * n := by
  classical
  let f : {t : Tables n // IsDioid t ∧ IsMaxAddition t} →
      Equiv.Perm (Fin n) × (Fin n × Fin n → Fin n) × Fin n :=
    fun t => (t.2.2.choose, t.1.mul, t.1.one)
  have hf : Function.Injective f := by
    rintro ⟨t, ht⟩ ⟨s, hs⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨he, hm, ho⟩ := h
    have h1 := ht.2.choose_spec
    have h2 := hs.2.choose_spec
    refine Subtype.ext (tables_eq t s ht.1 hs.1 ?_ hm ho)
    funext ⟨x, y⟩
    rw [h1 x y, h2 x y, he]
  refine (Nat.card_le_card_of_injective f hf).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_perm]
  ring

end OMA.P40022

theorem OMA.solution : type_of% @OMA.S_mo_40022.main := by
  intro n
  exact ⟨OMA.P40022.part1 n, OMA.P40022.part2 n⟩
