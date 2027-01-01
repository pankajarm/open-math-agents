import OMAStatements.S_mo_90912_c2
import Mathlib

namespace W14_mo_90912

open Equiv OMA.S_mo_90912_c2

theorem nielsen_congr {n : ℕ} (g g' : Tup n)
    (hp : g'.1 * g'.2.1 * g'.2.2.1 * g'.2.2.2 = g.1 * g.2.1 * g.2.2.1 * g.2.2.2)
    (hn : (g'.1 ≠ 1 ∧ g'.2.1 ≠ 1 ∧ g'.2.2.1 ≠ 1 ∧ g'.2.2.2 ≠ 1) ↔
      (g.1 ≠ 1 ∧ g.2.1 ≠ 1 ∧ g.2.2.1 ≠ 1 ∧ g.2.2.2 ≠ 1))
    (hc : Subgroup.closure (gens g') = Subgroup.closure (gens g)) :
    IsNielsen n g' ↔ IsNielsen n g := by
  unfold IsNielsen; rw [hp, hc, hn]

theorem conj_ne_one {n : ℕ} (a b : Perm (Fin n)) : a * b * a⁻¹ ≠ 1 ↔ b ≠ 1 := by
  rw [not_iff_not]
  constructor
  · intro h
    have : b = a⁻¹ * (a * b * a⁻¹) * a := by group
    rw [this, h]; group
  · rintro rfl; group

theorem clos {G : Type*} [Group G] (S T : Set G) (h1 : S ⊆ Subgroup.closure T)
    (h2 : T ⊆ Subgroup.closure S) : Subgroup.closure S = Subgroup.closure T :=
  le_antisymm (Subgroup.closure_le _ |>.2 h1) (Subgroup.closure_le _ |>.2 h2)

theorem ins {G : Type*} [Group G] (T : Set G) (a b c d : G) (ha : a ∈ Subgroup.closure T)
    (hb : b ∈ Subgroup.closure T) (hc : c ∈ Subgroup.closure T) (hd : d ∈ Subgroup.closure T) :
    ({a, b, c, d} : Set G) ⊆ Subgroup.closure T := by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

theorem mem4 {G : Type*} [Group G] (a b c d : G) :
    a ∈ Subgroup.closure ({a, b, c, d} : Set G) ∧ b ∈ Subgroup.closure ({a, b, c, d} : Set G) ∧
    c ∈ Subgroup.closure ({a, b, c, d} : Set G) ∧ d ∈ Subgroup.closure ({a, b, c, d} : Set G) :=
  ⟨Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp),
    Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp)⟩

theorem conj_mem {G : Type*} [Group G] (H : Subgroup G) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    a * b * a⁻¹ ∈ H := H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)

theorem unconj_mem {G : Type*} [Group G] (H : Subgroup G) {a b : G} (ha : a ∈ H)
    (hb : a * b * a⁻¹ ∈ H) : b ∈ H := by
  have : b = a⁻¹ * (a * b * a⁻¹) * a := by group
  rw [this]; exact H.mul_mem (H.mul_mem (H.inv_mem ha) hb) ha

theorem bij₁ (n : ℕ) : Function.Bijective (σ₁ (n := n)) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun g => (g.2.1, g.2.1⁻¹ * g.1 * g.2.1, g.2.2.1, g.2.2.2), ?_, ?_⟩
  · rintro ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [σ₁] <;> group
  · rintro ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [σ₁] <;> group

theorem bij₂ (n : ℕ) : Function.Bijective (σ₂ (n := n)) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun g => (g.1, g.2.2.1, g.2.2.1⁻¹ * g.2.1 * g.2.2.1, g.2.2.2), ?_, ?_⟩
  · rintro ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [σ₂] <;> group
  · rintro ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [σ₂] <;> group

theorem bij₃ (n : ℕ) : Function.Bijective (σ₃ (n := n)) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun g => (g.1, g.2.1, g.2.2.2, g.2.2.2⁻¹ * g.2.2.1 * g.2.2.2), ?_, ?_⟩
  · rintro ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [σ₃] <;> group
  · rintro ⟨a, b, c, d⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [σ₃] <;> group

theorem pres (n : ℕ) (g : Tup n) : (IsNielsen n (σ₁ g) ↔ IsNielsen n g) ∧
    (IsNielsen n (σ₂ g) ↔ IsNielsen n g) ∧ (IsNielsen n (σ₃ g) ↔ IsNielsen n g) := by
  obtain ⟨a, b, c, d⟩ := g
  refine ⟨?_, ?_, ?_⟩
  · apply nielsen_congr
    · simp only [σ₁]; group
    · simp only [σ₁, conj_ne_one]; tauto
    · obtain ⟨ma, mb, mc, md⟩ := mem4 a b c d
      obtain ⟨na, nb, nc, nd⟩ := mem4 (a * b * a⁻¹) a c d
      exact clos _ _ (ins _ _ _ _ _ (conj_mem _ ma mb) ma mc md)
        (ins _ _ _ _ _ nb (unconj_mem _ nb na) nc nd)
  · apply nielsen_congr
    · simp only [σ₂]; group
    · simp only [σ₂, conj_ne_one]; tauto
    · obtain ⟨ma, mb, mc, md⟩ := mem4 a b c d
      obtain ⟨na, nb, nc, nd⟩ := mem4 a (b * c * b⁻¹) b d
      exact clos _ _ (ins _ _ _ _ _ ma (conj_mem _ mb mc) mb md)
        (ins _ _ _ _ _ na nc (unconj_mem _ nc nb) nd)
  · apply nielsen_congr
    · simp only [σ₃]; group
    · simp only [σ₃, conj_ne_one]; tauto
    · obtain ⟨ma, mb, mc, md⟩ := mem4 a b c d
      obtain ⟨na, nb, nc, nd⟩ := mem4 a b (c * d * c⁻¹) c
      exact clos _ _ (ins _ _ _ _ _ ma mb (conj_mem _ mc md) mc)
        (ins _ _ _ _ _ na nb nd (unconj_mem _ nd nc))

theorem deg2 : IsNielsen 2 (swap 0 1, swap 0 1, swap 0 1, swap 0 1) := by
  refine ⟨by decide, by decide, ?_⟩
  have hm : (swap (0 : Fin 2) 1) ∈ Subgroup.closure
      (gens ((swap 0 1, swap 0 1, swap 0 1, swap 0 1) : Tup 2)) :=
    Subgroup.subset_closure (by simp [gens])
  intro x y
  by_cases hxy : x = y
  · exact ⟨1, Subgroup.one_mem _, by simp [hxy]⟩
  · refine ⟨swap 0 1, hm, ?_⟩
    revert x y; decide

end W14_mo_90912

open W14_mo_90912 in
theorem OMA.solution : type_of% @OMA.S_mo_90912_c2.main :=
  ⟨fun n => ⟨Set.toFinite _, bij₁ n, bij₂ n, bij₃ n, pres n⟩, ⟨_, deg2⟩⟩
