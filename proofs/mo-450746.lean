import OMAStatements.S_mo_450746
import Mathlib

namespace OMA.W3007

open FirstOrder

universe u

theorem realize_graph {ι : ℕ → Type} (ops : OMA.S_mo_450746.Operations.{u} ι) (n : ℕ)
    (r : ι n) (xs : Fin (n + 1) → Ordinal.{u}) (w : Fin 1 → Ordinal.{u}) :
    (letI := OMA.S_mo_450746.graphStructure ops
     (OMA.S_mo_450746.graphFormula n r).Realize xs w) ↔ ops n r xs = some (w 0) := by
  let _ := OMA.S_mo_450746.graphStructure ops
  unfold OMA.S_mo_450746.graphFormula
  simp only [Language.BoundedFormula.Realize]
  have key : ∀ v : Fin (n + 2) → Ordinal.{u},
      Language.Structure.RelMap (L := OMA.S_mo_450746.graphLanguage ι)
        (show (OMA.S_mo_450746.graphLanguage ι).Relations (n + 2) from r) v ↔
        ops n r (Fin.init v) = some (v (Fin.last (n + 1))) := fun v => Iff.rfl
  rw [key]
  have h1 : (Fin.init fun i => Language.Term.realize (Sum.elim xs w)
      (Fin.lastCases (Language.Term.var (Sum.inr 0))
        (fun i => Language.Term.var (Sum.inl i)) i :
        (OMA.S_mo_450746.graphLanguage ι).Term (Fin (n + 1) ⊕ Fin 1))) = xs := by
    funext i
    simp [Fin.init]
  rw [h1]
  simp

theorem aux.{v} : ∀ (ι : ℕ → Type) (ops : OMA.S_mo_450746.Operations.{v} ι),
    letI := OMA.S_mo_450746.graphStructure ops
    ∃ f : ∀ n, ι n → (Fin (n + 1) → Ordinal.{v}) → Ordinal.{v},
      (∀ n r xs y,
        (OMA.S_mo_450746.graphFormula n r).Realize xs (fun _ => y) ↔ ops n r xs = some y) ∧
      (∀ n r xs,
        (OMA.S_mo_450746.graphFormula n r).ex.Realize xs Fin.elim0 →
          (OMA.S_mo_450746.graphFormula n r).Realize xs (fun _ => f n r xs)) ∧
      (∀ S : Set Ordinal.{v}, OMA.S_mo_450746.OpClosed ops S ↔
        ∀ n r xs, (∀ i, xs i ∈ S) → f n r xs ∈ S) ∧
      (∀ A : Set Ordinal.{v}, OMA.S_mo_450746.hull (OMA.S_mo_450746.OpClosed ops) A =
        OMA.S_mo_450746.hull (fun S => ∀ n r xs, (∀ i, xs i ∈ S) → f n r xs ∈ S) A) := by
  intro ι ops
  let _ := OMA.S_mo_450746.graphStructure ops
  have hclosed : ∀ S : Set Ordinal.{v}, OMA.S_mo_450746.OpClosed ops S ↔
      ∀ n r xs, (∀ i, xs i ∈ S) → (ops n r xs).getD (xs 0) ∈ S := by
    intro S
    constructor
    · intro h n r xs hxs
      cases hop : ops n r xs with
      | none => simpa using hxs 0
      | some y => simpa using h n r xs y hxs hop
    · intro h n r xs y hxs hop
      have := h n r xs hxs
      rw [hop] at this
      simpa using this
  refine ⟨fun n r xs => (ops n r xs).getD (xs 0), ?_, ?_, hclosed, ?_⟩
  · intro n r xs y
    exact realize_graph ops n r xs (fun _ => y)
  · intro n r xs hex
    rw [Language.BoundedFormula.realize_ex] at hex
    obtain ⟨a, ha⟩ := hex
    rw [realize_graph] at ha ⊢
    simp only [Fin.snoc] at ha
    simp at ha
    simp [ha]
  · intro A
    unfold OMA.S_mo_450746.hull
    congr 1
    ext S
    simp only [Set.mem_ofPred_eq]
    rw [hclosed S]

end OMA.W3007

theorem OMA.solution : type_of% @OMA.S_mo_450746.main := OMA.W3007.aux
