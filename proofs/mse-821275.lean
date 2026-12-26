import OMAStatements.S_mse_821275
import Mathlib

universe u

namespace OMA_H_S

theorem coding : OMA.S_mse_821275.OrdinalCoding.{u} := by
  classical
  have : Infinite Ordinal.{u} := Infinite.of_injective (fun n : ℕ => (n : Ordinal.{u})) Nat.cast_injective
  have hp : Nonempty (OMA.S_mse_821275.Pairing.{u}) := by
    apply Cardinal.eq.1
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk _)]
  obtain ⟨p⟩ := hp
  have ex : ∀ (α : Type u) (r : α → α → Prop), IsPartialOrder α r →
      ∃ C, Nonempty (r ≃r OMA.S_mse_821275.readOrder p C) := by
    intro α r h
    obtain ⟨g⟩ : Nonempty (α ↪ Cardinal.{u}) := ⟨embeddingToCardinal⟩
    let f : α → Ordinal.{u} := fun a => (g a).ord
    have hf : Function.Injective f := fun a b e => g.injective (Cardinal.ord_injective e)
    let C : Set Ordinal.{u} := {o | ∃ a b, r a b ∧ o = p (f a, f b)}
    have mem : ∀ x y, p (x, y) ∈ C ↔ ∃ a b, r a b ∧ x = f a ∧ y = f b := by
      intro x y
      constructor
      · rintro ⟨a, b, hab, e⟩
        have := p.injective e
        exact ⟨a, b, hab, (Prod.ext_iff.1 this).1, (Prod.ext_iff.1 this).2⟩
      · rintro ⟨a, b, hab, rfl, rfl⟩
        exact ⟨a, b, hab, rfl⟩
    have hc : ∀ a, p (f a, f a) ∈ C := fun a => (mem _ _).2 ⟨a, a, h.refl a, rfl, rfl⟩
    let F : α → OMA.S_mse_821275.carrier p C := fun a => ⟨f a, hc a⟩
    have hF : Function.Bijective F := by
      refine ⟨fun a b e => hf (congrArg Subtype.val e), ?_⟩
      rintro ⟨x, hx⟩
      obtain ⟨a, b, _, e, _⟩ := (mem _ _).1 hx
      exact ⟨a, Subtype.ext e.symm⟩
    refine ⟨C, ⟨⟨Equiv.ofBijective F hF, ?_⟩⟩⟩
    intro a b
    change p (f a, f b) ∈ C ↔ r a b
    rw [mem]
    constructor
    · rintro ⟨c, d, hcd, e1, e2⟩
      rw [hf e1, hf e2]; exact hcd
    · intro hab
      exact ⟨a, b, hab, rfl, rfl⟩
  refine ⟨p, fun α r _ => Classical.epsilon (fun C => Nonempty (r ≃r OMA.S_mse_821275.readOrder p C)), ?_, ?_⟩
  · intro α r h
    exact Classical.epsilon_spec (ex α r h)
  · intro α r h β s k
    constructor
    · intro e
      obtain ⟨a⟩ := Classical.epsilon_spec (ex α r h)
      obtain ⟨b⟩ := Classical.epsilon_spec (ex β s k)
      simp only at e
      rw [e] at a
      exact ⟨a.trans b.symm⟩
    · rintro ⟨e⟩
      have : (fun C => Nonempty (r ≃r OMA.S_mse_821275.readOrder p C)) =
          (fun C => Nonempty (s ≃r OMA.S_mse_821275.readOrder p C)) := by
        funext C
        exact propext ⟨fun ⟨a⟩ => ⟨e.symm.trans a⟩, fun ⟨a⟩ => ⟨e.trans a⟩⟩
      exact congrArg Classical.epsilon this

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mse_821275.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro n
    let R : Fin n → (Fin n × Fin 3) → (Fin n × Fin 3) → Prop := fun i x y =>
      x = y ∨ (x.1 = y.1 ∧ if x.1.val < i.val then (x.2 ≠ 1 ∧ y.2 = 1) else (x.2 = 1 ∧ y.2 ≠ 1))
    have hcomp : ∀ i x y, (R i x y ∨ R i y x) ↔ (x = y ∨ (x.1 = y.1 ∧ ((x.2 ≠ 1 ∧ y.2 = 1) ∨ (x.2 = 1 ∧ y.2 ≠ 1)))) := by
      intro i x y
      constructor
      · rintro ((h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩))
        · exact Or.inl h
        · split_ifs at h2
          · exact Or.inr ⟨h1, Or.inl h2⟩
          · exact Or.inr ⟨h1, Or.inr h2⟩
        · exact Or.inl h.symm
        · split_ifs at h2
          · exact Or.inr ⟨h1.symm, Or.inr ⟨h2.2, h2.1⟩⟩
          · exact Or.inr ⟨h1.symm, Or.inl ⟨h2.2, h2.1⟩⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hi : x.1.val < i.val
          · have hi' : y.1.val < i.val := h1 ▸ hi
            rcases h2 with h2 | h2
            · exact Or.inl (Or.inr ⟨h1, by rw [if_pos hi]; exact h2⟩)
            · exact Or.inr (Or.inr ⟨h1.symm, by rw [if_pos hi']; exact ⟨h2.2, h2.1⟩⟩)
          · have hi' : ¬ y.1.val < i.val := h1 ▸ hi
            rcases h2 with h2 | h2
            · exact Or.inr (Or.inr ⟨h1.symm, by rw [if_neg hi']; exact ⟨h2.2, h2.1⟩⟩)
            · exact Or.inl (Or.inr ⟨h1, by rw [if_neg hi]; exact h2⟩)
    have hpo : ∀ i, IsPartialOrder _ (R i) := by
      intro i
      have key : ∀ x y, R i x y → x ≠ y → x.1 = y.1 ∧ (if x.1.val < i.val then (x.2 ≠ 1 ∧ y.2 = 1) else (x.2 = 1 ∧ y.2 ≠ 1)) := by
        intro x y h hne
        exact h.resolve_left hne
      have two : ∀ x y z, R i x y → x ≠ y → R i y z → y ≠ z → False := by
        intro x y z h hne h' hne'
        obtain ⟨a, b⟩ := key x y h hne
        obtain ⟨_, d⟩ := key y z h' hne'
        rw [← a] at d
        split_ifs at b d
        · exact d.1 b.2
        · exact b.2 d.1
      exact
        { refl := fun x => Or.inl rfl
          trans := fun x y z h h' => by
            by_cases e : x = y
            · subst e; exact h'
            by_cases e' : y = z
            · subst e'; exact h
            exact (two x y z h e h' e').elim
          antisymm := fun x y h h' => by
            by_contra e
            exact two x y x h e h' (Ne.symm e) }
    let T : Fin n → Finset (Fin n × Fin 3) := fun i =>
      Finset.univ.filter (fun x => ∃ y z, y ≠ z ∧ y ≠ x ∧ z ≠ x ∧ R i y x ∧ R i z x)
    have hT : ∀ i, T i = (Finset.Iio i).image (fun j => (j, (1 : Fin 3))) := by
      intro i
      ext x
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Iio]
      constructor
      · rintro ⟨y, z, hyz, hyx, hzx, hy, hz⟩
        obtain ⟨a, b⟩ := hy.resolve_left hyx
        obtain ⟨c, d⟩ := hz.resolve_left hzx
        by_cases hi : x.1.val < i.val
        · rw [if_pos (a ▸ hi)] at b
          exact ⟨x.1, hi, Prod.ext rfl b.2.symm⟩
        · rw [if_neg (a ▸ hi)] at b
          rw [if_neg (c ▸ hi)] at d
          exact (hyz (Prod.ext (a.trans c.symm) (b.1.trans d.1.symm))).elim
      · rintro ⟨j, hj, rfl⟩
        have hj' : j.val < i.val := hj
        refine ⟨(j, 0), (j, 2), by simp, by simp, by simp, ?_, ?_⟩
        · exact Or.inr ⟨rfl, by simp [hj']⟩
        · refine Or.inr ⟨rfl, ?_⟩
          simp only [if_pos hj']
          exact ⟨by decide, trivial⟩
    have hcard : ∀ i, (T i).card = i.val := by
      intro i
      rw [hT, Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).1), Fin.card_Iio]
    refine ⟨R, hpo, ?_, ?_⟩
    · intro i j S
      simp only [OMA.S_mse_821275.ChainSubset, hcomp]
    · rintro i j ⟨e⟩
      have hmap : ∀ i j (e : R i ≃r R j), (T i).card ≤ (T j).card := by
        intro i j e
        refine Finset.card_le_card_of_injOn e (fun x hx => ?_) e.injective.injOn
        simp only [T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
        obtain ⟨y, z, h1, h2, h3, h4, h5⟩ := hx
        exact ⟨e y, e z, e.injective.ne h1, e.injective.ne h2, e.injective.ne h3,
          e.map_rel_iff.2 h4, e.map_rel_iff.2 h5⟩
      have a := hmap i j e
      have b := hmap j i e.symm
      rw [hcard, hcard] at a b
      exact Fin.ext (le_antisymm a b)
  · exact OMA_H_S.coding
