import OMAStatements.S_mo_431034_c2
import Mathlib.Topology.Defs.Basic

open OMA.S_mo_431034_c2

theorem OMA.solution : type_of% @OMA.S_mo_431034_c2.main := by
  intro R U _ r u hj sep closed
  have axis : ∀ p : R × U, p ∈ compAt (r,u) ↔ p.2 = u := by
    intro p
    constructor
    · rintro ⟨S, conn, he, hp⟩
      by_contra h
      obtain ⟨D, hu, hv, hc, ho⟩ := sep p.2 h
      let V := {q : R × U | q.2 ∈ D}
      obtain ⟨z, _, hz, hn⟩ := conn V Vᶜ ho hc.isOpen_compl
        (fun z _ => Classical.em (z ∈ V)) (r,u) he p hp hu hv
      exact hn hz
    · intro hp
      exact ⟨_, hj, rfl, hp⟩
  refine ⟨axis, ?_⟩
  intro p
  constructor
  · rintro ⟨h₁, h₂⟩
    have hr : p.1 = r := h₂ _ ⟨closed, fun _ hx => hx⟩
    refine Prod.ext hr ?_
    change p.2 = u
    by_contra h
    obtain ⟨D, hu, hv, hc, _⟩ := sep p.2 h
    apply hv
    apply h₁ {q : R × U | q.2 ∈ D}
    refine ⟨hc, ?_⟩
    intro q hq
    change q.2 ∈ D
    rw [(axis q).mp hq]
    exact hu
  · rintro rfl
    exact ⟨fun _ ht => ht.2 ((axis _).mpr rfl), fun _ ht => ht.2 rfl⟩
