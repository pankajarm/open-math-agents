import OMAStatements.S_mo_132679
import Mathlib

open Nat.Partrec in
theorem OMA.solution : type_of% @OMA.S_mo_132679.main := by
  classical
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro v φ
    refine ⟨?_, ?_⟩
    · show _ ∨ ¬ _
      exact Classical.em _
    · show _ → _ ∧ _
      exact fun h => ⟨h, h⟩
  · refine ⟨fun n => ((Denumerable.ofNat Code n).eval n).Dom, fun n => Classical.em _, ?_⟩
    rintro f ⟨hf, h⟩
    have h2 : ComputablePred (fun c : Code => (c.eval (Encodable.encode c)).Dom) := by
      refine ⟨fun c => Classical.propDecidable _, ?_⟩
      refine Computable.of_eq (hf.comp Computable.encode) (fun c => ?_)
      have := h (Encodable.encode c)
      simp only [Denumerable.ofNat_encode] at this
      cases hb : f (Encodable.encode c)
      · simp [this.2 hb]
      · simp [this.1 hb]
    have h3 : REPred (fun c : Code => ¬ (c.eval (Encodable.encode c)).Dom) :=
      (ComputablePred.computable_iff_re_compl_re'.1 h2).2
    obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1
      (show Partrec (fun n : ℕ => (Part.assert (¬ ((Denumerable.ofNat Code n).eval (Encodable.encode (Denumerable.ofNat Code n))).Dom) fun _ => Part.some ()).map (fun _ => 0)) from
        (Partrec.map (h3.comp (Computable.ofNat Code)) (Computable.const 0).to₂)))
    have := congrFun hc (Encodable.encode c)
    have key : (c.eval (Encodable.encode c)).Dom ↔ ¬ (c.eval (Encodable.encode c)).Dom := by
      conv_lhs => rw [this]
      simp [Part.assert]
    exact (iff_not_self key)
  · refine ⟨fun e => e, fun P Q e => ?_⟩
    exact (Classical.em _).symm
  · intro σ h
    have h1 := h True False
    have h2 := h False True
    unfold OMA.S_mo_132679.WinsChoiceContraction at h1 h2
    have a := h1 true false
    have b := h2 true false
    cases hs : σ true false <;> simp [hs] at a b
  · rintro Prov ⟨g, hg, hP⟩ hsound
    have hg' : Partrec g := Partrec.nat_iff.2 hg
    obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1
      (show Partrec (fun n : ℕ => g n) from hg'))
    have he : c.eval (Encodable.encode c) = g (Encodable.encode c) := congrFun hc _
    have hn : ¬ (c.eval (Encodable.encode c)).Dom := by
      intro hd
      have : Prov (Encodable.encode c) := (hP _).2 (he ▸ hd)
      exact hsound c this hd
    exact ⟨c, hn, fun hp => hn (he.symm ▸ (hP _).1 hp)⟩
