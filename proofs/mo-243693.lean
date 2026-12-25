import OMAStatements.S_mo_243693

namespace OMA.S_mo_243693.Sol3

open FirstOrder FirstOrder.Language Set

theorem inv {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M] (j : M ↪ₑ[L] M)
    {α : Type} {s : Set (α → M)} (h : (∅ : Set M).Definable L s) (v : α → M) :
    j ∘ v ∈ s ↔ v ∈ s := by
  obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.mp h
  exact j.map_formula φ v

theorem part1 {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M] (j : M ↪ₑ[L] M)
    (D : Set M) (R : Set (M × M))
    (hD : (∅ : Set M).Definable₁ L D) (hR : (∅ : Set M).Definable₂ L R)
    (htri : ∀ x ∈ D, ∀ y ∈ D, (x, y) ∈ R ∨ x = y ∨ (y, x) ∈ R)
    (a : M) (ha : a ∈ D) (hmin : ∀ y ∈ D, (y, a) ∉ R) : j a = a := by
  -- the set of minimal elements is definable
  have h1 : (∅ : Set M).Definable L {v : Fin 2 → M | v 1 ∈ D} :=
    hD.preimage_comp (fun _ : Fin 1 => (1 : Fin 2))
  have h2 : (∅ : Set M).Definable L {v : Fin 2 → M | (v 1, v 0) ∈ R} :=
    hR.preimage_comp (fun i : Fin 2 => if i = 0 then (1 : Fin 2) else 0)
  have h3 := (h1.inter h2).image_comp (fun _ : Fin 1 => (0 : Fin 2))
  have hset : (fun g : Fin 2 → M => g ∘ fun _ : Fin 1 => (0 : Fin 2)) ''
      ({v : Fin 2 → M | v 1 ∈ D} ∩ {v : Fin 2 → M | (v 1, v 0) ∈ R}) =
      {w : Fin 1 → M | ∃ y ∈ D, (y, w 0) ∈ R} := by
    ext w
    constructor
    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
      exact ⟨v 1, hv1, hv2⟩
    · rintro ⟨y, hy, hyR⟩
      refine ⟨![w 0, y], ⟨by simpa using hy, by simpa using hyR⟩, ?_⟩
      funext i
      fin_cases i
      rfl
  rw [hset] at h3
  have hmin_def := hD.inter h3.compl
  have key := (inv j hmin_def (fun _ => a)).mpr
  have hm : (fun _ : Fin 1 => a) ∈ {x : Fin 1 → M | x 0 ∈ D} ∩ {w : Fin 1 → M | ∃ y ∈ D, (y, w 0) ∈ R}ᶜ := by
    refine ⟨ha, ?_⟩
    rintro ⟨y, hy, hyR⟩
    exact hmin y hy hyR
  obtain ⟨hjD, hjmin⟩ := key hm
  simp only [mem_ofPred_eq, Function.comp_apply, mem_compl_iff, not_exists, not_and] at hjD hjmin
  rcases htri _ hjD a ha with h | h | h
  · exact absurd h (hmin _ hjD)
  · exact h
  · exact absurd h (hjmin a ha)

end OMA.S_mo_243693.Sol3

open OMA.S_mo_243693.Sol3 in
theorem OMA.solution : type_of% @OMA.S_mo_243693.main := by
  refine ⟨fun L M _ j D R hD hR htri a ha hmin => part1 j D R hD hR htri a ha hmin, ?_⟩
  intro L M _ j D R hD hR hG htri ⟨a, ha, hja, hmin⟩
  have hS : (∅ : Set M).Definable₁ L {x | x ∈ D ∧ j x ≠ x} := by
    have h1 : (∅ : Set M).Definable L {v : Fin 1 → M | j (v 0) = v 0} :=
      hG.preimage_comp (fun _ : Fin 2 => (0 : Fin 1))
    have := hD.inter h1.compl
    unfold Set.Definable₁
    convert this using 1
    ext x
    simp
  exact hja (part1 j {x | x ∈ D ∧ j x ≠ x} R hS hR
    (fun x hx y hy => htri x hx.1 y hy.1) a ⟨ha, hja⟩ (fun y hy => hmin y hy.1 hy.2))
