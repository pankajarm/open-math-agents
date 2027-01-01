import OMAStatements.S_mo_193957_c2
import Mathlib

namespace MO193957C2

open Equiv

variable {G : Type} [Group G]

lemma conj_pow (s c : G) (hs : s * s = 1) (hc : s * c * s = c⁻¹) (k : ℤ) :
    s * c ^ k = c ^ (-k) * s := by
  have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have h1 : s * c * s⁻¹ = c⁻¹ := by rw [hs']; exact hc
  have h2 : s * c ^ k * s⁻¹ = (c⁻¹) ^ k := by
    rw [← h1, ← conj_zpow]
  rw [zpow_neg, ← inv_zpow, ← h2]; group

/-- The dihedral set `{c^k} ∪ {c^k s}` as a subgroup. -/
def dih (s c : G) (hs : s * s = 1) (hc : s * c * s = c⁻¹) : Subgroup G where
  carrier := {x | ∃ k : ℤ, x = c ^ k ∨ x = c ^ k * s}
  one_mem' := ⟨0, Or.inl (by simp)⟩
  mul_mem' := by
    rintro x y ⟨a, rfl | rfl⟩ ⟨b, rfl | rfl⟩
    · exact ⟨a + b, Or.inl (zpow_add c a b).symm⟩
    · exact ⟨a + b, Or.inr (by rw [zpow_add, mul_assoc])⟩
    · refine ⟨a - b, Or.inr ?_⟩
      rw [mul_assoc, conj_pow s c hs hc b, ← mul_assoc, ← zpow_add, sub_eq_add_neg]
    · refine ⟨a - b, Or.inl ?_⟩
      rw [mul_assoc, ← mul_assoc s, conj_pow s c hs hc b, mul_assoc, hs, mul_one,
        ← zpow_add, sub_eq_add_neg]
  inv_mem' := by
    rintro x ⟨a, rfl | rfl⟩
    · exact ⟨-a, Or.inl (zpow_neg c a).symm⟩
    · refine ⟨a, Or.inr ?_⟩
      have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
      rw [mul_inv_rev, hs', ← zpow_neg, conj_pow s c hs hc (-a), neg_neg]

lemma sq_mem (s t : G) (hs : s * s = 1) (ht : t * t = 1)
    (htop : Subgroup.closure ({s, t} : Set G) = ⊤) (x : G) :
    ∃ k : ℤ, x ^ 2 = (s * t) ^ k := by
  set c := s * t with hcdef
  have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have ht' : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hc : s * c * s = c⁻¹ := by
    rw [hcdef, mul_inv_rev, hs', ht', ← mul_assoc, hs, one_mul]
  have hle : Subgroup.closure ({s, t} : Set G) ≤ dih s c hs hc := by
    rw [Subgroup.closure_le]
    intro y hy
    rcases hy with rfl | rfl
    · exact ⟨0, Or.inr (by simp)⟩
    · refine ⟨-1, Or.inr ?_⟩
      rw [zpow_neg, zpow_one, hcdef, mul_inv_rev, hs', ht', mul_assoc, hs, mul_one]
  have hx : x ∈ dih s c hs hc := hle (htop ▸ Subgroup.mem_top x)
  obtain ⟨k, rfl | rfl⟩ := hx
  · exact ⟨2 * k, by rw [← zpow_natCast, ← zpow_mul, mul_comm]; rfl⟩
  · refine ⟨0, ?_⟩
    rw [sq, mul_assoc, ← mul_assoc s, conj_pow s c hs hc k, mul_assoc, hs, mul_one,
      ← zpow_add]
    simp

lemma witness : ∃ x y : Perm (Fin 4), x ^ 2 * y ^ 2 ≠ y ^ 2 * x ^ 2 :=
  ⟨swap 0 1 * swap 1 2, swap 1 2 * swap 2 3, by decide⟩

end MO193957C2

open Equiv in
theorem OMA.solution : type_of% @OMA.S_mo_193957_c2.main := by
  intro n hn s t hs ht htop
  obtain ⟨x, y, hxy⟩ := MO193957C2.witness
  let φ := Perm.viaEmbeddingHom (Fin.castLEEmb hn)
  have hφ : Function.Injective φ := Perm.viaEmbeddingHom_injective _
  obtain ⟨a, ha⟩ := MO193957C2.sq_mem s t hs ht htop (φ x)
  obtain ⟨b, hb⟩ := MO193957C2.sq_mem s t hs ht htop (φ y)
  apply hxy
  apply hφ
  rw [map_mul, map_mul, map_pow, map_pow, ha, hb]
  exact (Commute.zpow_zpow_self (s * t) a b).eq
