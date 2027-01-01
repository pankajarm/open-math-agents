import OMAStatements.S_arxiv_2111_01213_c2
import Mathlib

namespace RelFRP
open OMA.S_arxiv_2111_01213_c2

/-- It is enough to represent over any finite base. -/
private theorem of_fintype {α : Type} {sig : Set Op} {A : Set (Rel α)} (closed : Closed sig A)
    (β : Type) [Finite β] (f : A → Rel β) (hf : Function.Injective f)
    (h : ∀ (op : Op) (h : op ∈ sig) (R S : A),
      f ⟨applyOp op R.val S.val, closed op h R.val R.property S.val S.property⟩ =
        applyOp op (f R) (f S)) : HasFiniteRepresentation sig A closed := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  let T : Rel β → Rel (Fin n) := fun R => {p | (e.symm p.1, e.symm p.2) ∈ R}
  have hT : Function.Injective T := by
    intro R S hRS
    ext ⟨a, b⟩
    have : ((e a, e b) ∈ T R) ↔ ((e a, e b) ∈ T S) := by rw [hRS]
    simpa [T] using this
  refine ⟨n, ⟨fun R => T (f R), fun R S hRS => hf (hT hRS)⟩, ?_⟩
  intro op hop R S
  change T (f _) = applyOp op (T (f R)) (T (f S))
  rw [h op hop R S]
  cases op <;> ext ⟨a, b⟩ <;> simp [T, applyOp]
  · exact ⟨fun ⟨y, h1, h2⟩ => ⟨e y, by simpa using h1, by simpa using h2⟩,
      fun ⟨y, h1, h2⟩ => ⟨e.symm y, h1, h2⟩⟩

private theorem noComp (sig : Set Op) (hs : Op.comp ∉ sig) : FRP sig := by
  intro α A closed hA
  classical
  have hfin : Finite A := hA
  let I := {q : A × A // q.1.1 ≠ q.2.1}
  have hsep : ∀ q : I, ∃ p : α × α, ¬ (p ∈ q.1.1.1 ↔ p ∈ q.1.2.1) := by
    intro q
    by_contra h
    push Not at h
    exact q.2 (Set.ext h)
  choose p hp using hsep
  let B : Set α := Set.range (fun q => (p q).1) ∪ Set.range (fun q => (p q).2)
  have hB : Finite B := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  refine of_fintype closed B (fun R => {x | (x.1.1, x.2.1) ∈ R.1}) ?_ ?_
  · intro R S hRS
    by_contra hne
    let q : I := ⟨(R, S), fun e => hne (Subtype.ext e)⟩
    refine hp q ?_
    have h1 : (p q).1 ∈ B := Or.inl ⟨q, rfl⟩
    have h2 : (p q).2 ∈ B := Or.inr ⟨q, rfl⟩
    exact Set.ext_iff.1 hRS (⟨_, h1⟩, ⟨_, h2⟩)
  · intro op hop R S
    cases op with
    | comp => exact absurd hop hs
    | identity => ext ⟨a, b⟩; simp [applyOp, Subtype.ext_iff]
    | _ => ext ⟨a, b⟩; simp [applyOp]

private def cmp {α : Type} (R S : Rel α) : Rel α := {p | ∃ y, (p.1, y) ∈ R ∧ (y, p.2) ∈ S}
private def diag (α : Type) : Rel α := {p | p.1 = p.2}

private theorem cmp_assoc {α : Type} (R S T : Rel α) : cmp (cmp R S) T = cmp R (cmp S T) := by
  ext ⟨a, b⟩
  exact ⟨fun ⟨y, ⟨z, h1, h2⟩, h3⟩ => ⟨z, h1, y, h2, h3⟩, fun ⟨z, h1, y, h2, h3⟩ => ⟨y, ⟨z, h1, h2⟩, h3⟩⟩

private theorem cmp_diag {α : Type} (R : Rel α) : cmp R (diag α) = R := by
  ext ⟨a, b⟩
  exact ⟨fun ⟨y, h1, (h2 : y = b)⟩ => h2 ▸ h1, fun h => ⟨b, h, rfl⟩⟩

private theorem diag_cmp {α : Type} (R : Rel α) : cmp (diag α) R = R := by
  ext ⟨a, b⟩
  exact ⟨fun ⟨y, (h1 : a = y), h2⟩ => h1 ▸ h2, fun h => ⟨a, rfl, h⟩⟩

private theorem cmp_empty {α : Type} (R : Rel α) : cmp R ∅ = ∅ := by
  ext ⟨a, b⟩
  exact ⟨fun ⟨_, _, h⟩ => h.elim, fun h => h.elim⟩

private theorem empty_cmp {α : Type} (R : Rel α) : cmp ∅ R = ∅ := by
  ext ⟨a, b⟩
  exact ⟨fun ⟨_, h, _⟩ => h.elim, fun h => h.elim⟩

private theorem compOnly (sig : Set Op) (hs : sig ⊆ {Op.comp, Op.identity, Op.empty}) : FRP sig := by
  intro α A closed hA
  let β := {r : Rel α // r ∈ insert (diag α) A ∧ r ≠ ∅}
  have hβ : Finite β := ((hA.insert (diag α)).subset fun r hr => hr.1).to_subtype
  let f : A → Rel β := fun s => {x | x.2.1 = cmp x.1.1 s.1}
  have key : ∀ s t : A, s.1 ≠ ∅ → f s = f t → s = t := by
    intro s t hne h
    have hd : diag α ≠ ∅ := by
      obtain ⟨⟨x, y⟩, _⟩ := Set.nonempty_iff_ne_empty.2 hne
      exact Set.nonempty_iff_ne_empty.1 ⟨(x, x), rfl⟩
    have h1 : ((⟨diag α, Or.inl rfl, hd⟩, ⟨s.1, Or.inr s.2, hne⟩) : β × β) ∈ f s := (diag_cmp s.1).symm
    rw [h] at h1
    exact Subtype.ext (h1.trans (diag_cmp t.1))
  refine of_fintype closed β f ?_ ?_
  · intro s t h
    by_cases hne : s.1 = ∅
    · by_cases hne' : t.1 = ∅
      · exact Subtype.ext (hne.trans hne'.symm)
      · exact (key t s hne' h.symm).symm
    · exact key s t hne h
  · intro op hop R S
    rcases hs hop with h | h | h
    · subst h
      ext ⟨a, c⟩
      change c.1 = cmp a.1 (cmp R.1 S.1) ↔ ∃ b : β, b.1 = cmp a.1 R.1 ∧ c.1 = cmp b.1 S.1
      constructor
      · intro h
        rw [← cmp_assoc] at h
        refine ⟨⟨cmp a.1 R.1, ?_, fun e => c.2.2 (by rw [h, e, empty_cmp])⟩, rfl, h⟩
        rcases a.2.1 with ha | ha
        · rw [ha, diag_cmp]; exact Or.inr R.2
        · exact Or.inr (closed Op.comp hop _ ha _ R.2)
      · rintro ⟨b, h1, h2⟩
        rw [h2, h1, cmp_assoc]
    · subst h
      ext ⟨a, b⟩
      change b.1 = cmp a.1 (diag α) ↔ a = b
      rw [cmp_diag, Subtype.ext_iff, eq_comm]
    · rw [Set.mem_singleton_iff] at h
      subst h
      ext ⟨a, b⟩
      change b.1 = cmp a.1 ∅ ↔ False
      rw [cmp_empty]
      exact iff_false_intro b.2.2

end RelFRP

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01213_c2.main :=
  fun sig => ⟨RelFRP.noComp sig, RelFRP.compOnly sig⟩
