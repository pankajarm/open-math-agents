import OMAStatements.S_mo_330332

namespace OMA.S_mo_330332.Sol6

open Nat.Partrec

theorem one (P : Code → Prop) (hP : REPred P)
    (hs : ∀ c, P c → ¬ (Code.eval c 0).Dom) :
    ∃ c, ¬ (Code.eval c 0).Dom ∧ ¬ P c := by
  by_contra h
  push Not at h
  apply ComputablePred.halting_problem_not_re 0
  exact hP.of_eq (fun c => ⟨hs c, h c⟩)

theorem proj (P : ℕ → Code → Prop)
    (hP : REPred (fun p : ℕ × Code => P p.1 p.2)) :
    REPred (fun c => ∃ n, P n c) := by
  have h0 := hP
  unfold REPred Partrec at h0
  obtain ⟨e, he⟩ := Code.exists_code.1 h0
  have key : ∀ p : ℕ × Code, (Code.eval e (Encodable.encode p)).Dom ↔ P p.1 p.2 := by
    intro p
    rw [he]
    simp only [Encodable.encodek, Part.coe_some, Part.bind_some, Part.map_Dom]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩
  have hg : Computable₂ (fun (c : Code) (m : ℕ) =>
      Code.evaln m.unpair.1 e (Encodable.encode (m.unpair.2, c))) := by
    have := Code.primrec_evaln
    refine Primrec₂.to_comp ?_
    show Primrec (fun q : Code × ℕ => Code.evaln q.2.unpair.1 e (Encodable.encode (q.2.unpair.2, q.1)))
    refine this.comp (g := fun q : Code × ℕ => ((q.2.unpair.1, e), Encodable.encode (q.2.unpair.2, q.1))) ?_
    refine Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.const e)) ?_
    exact Primrec.encode.comp (Primrec.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
      Primrec.fst)
  have hr := (Partrec.rfindOpt hg).dom_re
  refine hr.of_eq (fun c => ?_)
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨m, x, hx⟩
    refine ⟨m.unpair.2, ?_⟩
    have := (key (m.unpair.2, c)).1 (Part.dom_iff_mem.2 ⟨x, Code.evaln_sound hx⟩)
    exact this
  · rintro ⟨n, hn⟩
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 ((key (n, c)).2 hn)
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 hx
    exact ⟨Nat.pair k n, x, by simpa using hk⟩

end OMA.S_mo_330332.Sol6

open OMA.S_mo_330332.Sol6

theorem OMA.solution : type_of% @OMA.S_mo_330332.main := by
  refine ⟨one, ?_⟩
  intro P hP hs
  obtain ⟨c, h1, h2⟩ := one (fun c => ∃ n, P n c) (proj P hP)
    (fun c ⟨n, hn⟩ => hs n c hn)
  exact ⟨c, h1, fun n hn => h2 ⟨n, hn⟩⟩
