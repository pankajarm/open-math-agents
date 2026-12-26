import OMAStatements.S_mo_485705
import Mathlib

namespace OMA_H_S
open OMA.S_mo_485705
universe u
variable {L : Type u} [Order.Frame L]

lemma pre_iff (F : Set L) (hF : frameFilter F) (a : L) :
    prenucleus F a = a ↔ ∀ c ∈ F, c ⇨ a = a := by
  constructor
  · intro h c hc
    refine le_antisymm ?_ le_himp
    refine le_trans ?_ h.le
    exact le_sSup ⟨c, hc, himp_inf_le⟩
  · intro h
    apply le_antisymm
    · apply sSup_le
      rintro b ⟨c, hc, hb⟩
      rw [← h c hc]
      exact le_himp_iff.2 hb
    · exact le_sSup ⟨⊤, hF.1, inf_le_left⟩

lemma open_le (j : Nucleus L) (c : L) (h : j c = ⊤) : openNucleus c ≤ j := by
  intro a
  show c ⇨ a ≤ j a
  have h1 : c ⇨ a ≤ j (c ⇨ a) := Nucleus.le_apply
  refine le_trans h1 ?_
  have h2 : j ((c ⇨ a) ⊓ c) ≤ j a := j.monotone himp_inf_le
  rw [j.map_inf, h, inf_top_eq] at h2
  exact h2

end OMA_H_S

open OMA.S_mo_485705 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_485705.main := by
  intro L _ j
  constructor
  swap
  · intro F hF h
    rw [h ⊥, pre_iff F hF]
  constructor
  · rintro ⟨F, hF, h⟩
    apply le_antisymm
    swap
    · exact iSup_le fun c => open_le j c.1 c.2
    intro a
    set k := ⨆ c : {c : L // j c = ⊤}, openNucleus c.val with hk
    have hF1 : ∀ c ∈ F, j c = ⊤ := by
      intro c hc
      have h1 : j (j c) = j c := j.idempotent c
      have h2 := (pre_iff F hF _).1 ((h _).1 h1) c hc
      rw [← h2]
      exact himp_eq_top_iff.2 Nucleus.le_apply
    have h3 : j (k a) = k a := by
      rw [h, pre_iff F hF]
      intro c hc
      refine le_antisymm ?_ le_himp
      have h4 : openNucleus c ≤ k := by
        rw [hk]
        exact le_iSup (fun c : {c : L // j c = ⊤} => openNucleus c.val) ⟨c, hF1 c hc⟩
      have h5 : c ⇨ (k a) ≤ k (k a) := h4 (k a)
      exact le_trans h5 (k.idempotent a).le
    show j a ≤ k a
    rw [← h3]
    exact j.monotone Nucleus.le_apply
  · intro hj
    have hF : frameFilter {c : L | j c = ⊤} := by
      refine ⟨?_, ?_, ?_⟩
      · exact top_le_iff.1 Nucleus.le_apply
      · intro a b ha hab
        exact top_le_iff.1 (le_trans (le_of_eq (Eq.symm ha)) (j.monotone hab))
      · intro a b ha hb
        show j (a ⊓ b) = ⊤
        rw [j.map_inf, show j a = ⊤ from ha, show j b = ⊤ from hb, inf_top_eq]
    refine ⟨_, hF, fun a => ?_⟩
    rw [pre_iff _ hF]
    constructor
    · intro ha c hc
      refine le_antisymm ?_ le_himp
      exact le_trans (open_le j c hc a) ha.le
    · intro ha
      let S : Set L := {s | ∀ c, j c = ⊤ → c ⇨ s = s}
      have hInf : ∀ T ⊆ S, sInf T ∈ S := by
        intro T hT c hc
        refine le_antisymm (le_sInf fun t ht => ?_) le_himp
        rw [← hT ht c hc]
        exact himp_le_himp_left (sInf_le ht)
      have himpS : ∀ x, ∀ s ∈ S, x ⇨ s ∈ S := by
        intro x s hs c hc
        rw [himp_left_comm, hs c hc]
      let f : L → L := fun a => sInf {s | s ∈ S ∧ a ≤ s}
      have fS : ∀ a, f a ∈ S := fun a => hInf _ fun s hs => hs.1
      have fle : ∀ a, a ≤ f a := fun a => le_sInf fun s hs => hs.2
      have fmin : ∀ a s, s ∈ S → a ≤ s → f a ≤ s := fun a s h1 h2 => sInf_le ⟨h1, h2⟩
      have fmono : ∀ a b, a ≤ b → f a ≤ f b := fun a b h =>
        fmin a _ (fS b) (le_trans h (fle b))
      let m : Nucleus L :=
        { toFun := f
          map_inf' := by
            intro x y
            apply le_antisymm
            · exact le_inf (fmono _ _ inf_le_left) (fmono _ _ inf_le_right)
            · have h1 : f x ≤ y ⇨ f (x ⊓ y) :=
                fmin _ _ (himpS _ _ (fS _)) (le_himp_iff.2 (fle _))
              have h2 : f y ≤ f x ⇨ f (x ⊓ y) := by
                refine fmin _ _ (himpS _ _ (fS _)) (le_himp_iff.2 ?_)
                rw [inf_comm]
                exact le_himp_iff.1 h1
              rw [inf_comm]
              exact le_himp_iff.1 h2
          idempotent' := fun x => fmin _ _ (fS x) le_rfl
          le_apply' := fle }
      have hjm : j ≤ m := by
        conv_lhs => rw [hj]
        refine iSup_le fun c => ?_
        intro x
        show c.1 ⇨ x ≤ f x
        rw [← fS x c.1 c.2]
        exact himp_le_himp_left (fle x)
      refine le_antisymm ?_ Nucleus.le_apply
      exact le_trans (hjm a) (fmin a a ha le_rfl)
