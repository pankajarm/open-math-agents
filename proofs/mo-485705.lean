import OMAStatements.S_mo_485705
import Mathlib
-- Credit: @pankajarm

open Set

namespace OMA.S_mo_485705

universe v

lemma pre_iff' {L : Type v} [Order.Frame L] (F : Set L) (hF : frameFilter F) (a : L) :
    prenucleus F a = a ↔ ∀ c ∈ F, c ⇨ a = a := by
  constructor
  · intro h c hc
    apply le_antisymm _ le_himp
    calc c ⇨ a ≤ prenucleus F a := le_sSup ⟨c, hc, by rw [inf_comm]; exact inf_himp_le⟩
      _ = a := h
  · intro h
    apply le_antisymm
    · apply sSup_le
      rintro b ⟨c, hc, hb⟩
      rw [← h c hc]
      exact le_himp_iff.mpr hb
    · exact le_sSup ⟨⊤, hF.1, inf_le_left⟩

lemma open_le' {L : Type v} [Order.Frame L] (j : Nucleus L) (c : L) (hc : j c = ⊤) :
    openNucleus c ≤ j := by
  intro a
  show c ⇨ a ≤ j a
  calc c ⇨ a ≤ j (c ⇨ a) := Nucleus.le_apply
    _ = j (c ⇨ a) ⊓ j c := by rw [hc, inf_top_eq]
    _ = j ((c ⇨ a) ⊓ c) := (Nucleus.map_inf).symm
    _ ≤ j a := j.monotone (by rw [inf_comm]; exact inf_himp_le)

lemma open_apply' {L : Type v} [Order.Frame L] (c a : L) : openNucleus c a = c ⇨ a := rfl

end OMA.S_mo_485705

open OMA.S_mo_485705 in
theorem OMA.solution : type_of% @OMA.S_mo_485705.main := by
  intro L _ j
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨F, hF, hj⟩
      have hj' : ∀ a, j a = a ↔ ∀ c ∈ F, c ⇨ a = a := fun a => (hj a).trans (pre_iff' F hF a)
      apply le_antisymm
      · intro a
        set k := ⨆ c : {c : L // j c = ⊤}, openNucleus c.val
        have hFk : ∀ c ∈ F, openNucleus c ≤ k := by
          intro c hc
          have h1 : j c = ⊤ := by
            have := (hj' (j c)).mp (j.idempotent c) c hc
            rw [← this]
            exact himp_eq_top_iff.mpr Nucleus.le_apply
          exact le_iSup (fun c : {c : L // j c = ⊤} => openNucleus c.val) ⟨c, h1⟩
        have hka : j (k a) = k a := by
          rw [hj']
          intro c hc
          apply le_antisymm _ le_himp
          calc c ⇨ k a = openNucleus c (k a) := rfl
            _ ≤ k (k a) := hFk c hc (k a)
            _ = k a := k.idempotent a
        calc j a ≤ j (k a) := j.monotone Nucleus.le_apply
          _ = k a := hka
      · exact iSup_le fun c => open_le' j c.val c.2
    · intro hjk
      set k := ⨆ c : {c : L // j c = ⊤}, openNucleus c.val
      have hF : frameFilter {c | j c = ⊤} := by
        refine ⟨map_top j, ?_, ?_⟩
        · intro a b ha hab
          exact top_le_iff.mp (ha ▸ j.monotone hab)
        · intro a b ha hb
          show j (a ⊓ b) = ⊤
          rw [Nucleus.map_inf]
          rw [show j a = ⊤ from ha, show j b = ⊤ from hb, inf_top_eq]
      refine ⟨{c | j c = ⊤}, hF, fun a => ?_⟩
      rw [pre_iff' _ hF a]
      constructor
      · intro ha c hc
        apply le_antisymm _ le_himp
        have : openNucleus c ≤ k :=
          le_iSup (fun c : {c : L // j c = ⊤} => openNucleus c.val) ⟨c, hc⟩
        calc c ⇨ a = openNucleus c a := rfl
          _ ≤ k a := this a
          _ = j a := by rw [← hjk]
          _ = a := ha
      · intro ha
        let S : Sublocale L :=
          { carrier := {y | ∀ c, j c = ⊤ → c ⇨ y = y}
            sInf_mem' := by
              intro s hs c hc
              apply le_antisymm _ le_himp
              apply le_sInf
              intro y hy
              calc c ⇨ sInf s ≤ c ⇨ y := himp_le_himp_left (sInf_le hy)
                _ = y := hs hy c hc
            himp_mem' := by
              intro a' b hb c hc
              rw [himp_left_comm, hb c hc] }
        have hkm : k ≤ S.toNucleus := by
          apply iSup_le
          intro c
          rw [← Nucleus.range_subset_range, Sublocale.range_toNucleus]
          intro y hy
          rw [Nucleus.mem_range]
          exact hy c.val c.2
        have haS : a ∈ S := ha
        have hma : S.toNucleus a = a := by
          rw [← Nucleus.mem_range, Sublocale.range_toNucleus]
          exact haS
        apply le_antisymm _ Nucleus.le_apply
        calc j a = k a := by rw [hjk]
          _ ≤ S.toNucleus a := hkm a
          _ = a := hma
  · intro F hF hj
    rw [hj, pre_iff' F hF]
