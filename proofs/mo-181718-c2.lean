import OMAStatements.S_mo_181718_c2
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_181718_c2

theorem OMA.solution : type_of% @OMA.S_mo_181718_c2.main := by
  classical
  intro R S ra sb π onto
  constructor
  · intro f hf
    constructor
    · simp [graph, hf.zero]
    · rintro a b c d ⟨ha, hb⟩ ⟨hc, hd⟩
      exact ⟨by simp [ha, hc], by rw [hf.sub a c ha hc, hb, hd, map_sub]⟩
    · rintro r s a b ⟨ha, hb⟩
      exact ⟨by simp [ha], by simp [hf.linear r a ha, hb, ha]⟩
    · intro a
      constructor
      · rintro ⟨b, ha, _⟩
        exact ha
      · intro ha
        obtain ⟨b, hb⟩ := onto (f a)
        exact ⟨b, ha, hb.symm⟩
    · intro b
      simp [graph, hf.zero, eq_comm]
  intro J h
  let lift (a : R) (ha : π a = 0) := Classical.choose ((h.projection a).mpr ha)
  have lifted (a : R) (ha : π a = 0) : J a (lift a ha) :=
    Classical.choose_spec ((h.projection a).mpr ha)
  let f (a : R) := if ha : π a = 0 then π (lift a ha) else 0
  have coord (a b : R) (hab : J a b) : f a = π b := by
    have ha := (h.projection a).mp ⟨b, hab⟩
    have hv := h.sub _ _ _ _ (lifted a ha) hab
    rw [sub_self] at hv
    have eq := (h.vertical _).mp hv
    rw [map_sub, sub_eq_zero] at eq
    simpa [f, ha] using eq
  have lin : Tangent π f := by
    constructor
    · rw [coord 0 0 h.zero, map_zero]
    · intro a ha
      simp [f, ha]
    · intro a c ha hc
      have hs := h.sub _ _ _ _ (lifted a ha) (lifted c hc)
      rw [coord _ _ hs, map_sub, coord _ _ (lifted a ha), coord _ _ (lifted c hc)]
    · intro r a ha
      have hm := h.mul r 0 _ _ (lifted a ha)
      rw [coord _ _ hm, coord _ _ (lifted a ha)]
      simp
  refine ⟨f, ⟨lin, ?_⟩, ?_⟩
  · funext a b
    apply propext
    constructor
    · intro hab
      exact ⟨(h.projection a).mp ⟨b, hab⟩, coord a b hab⟩
    · rintro ⟨ha, hb⟩
      have hv : J 0 (lift a ha - b) := by
        apply (h.vertical _).mpr
        rw [map_sub, ← coord _ _ (lifted a ha), hb, sub_self]
      simpa using h.sub _ _ _ _ (lifted a ha) hv
  · rintro g ⟨hg, eq⟩
    funext a
    by_cases ha : π a = 0
    · have hm := lifted a ha
      rw [eq] at hm
      exact hm.2.trans (coord _ _ (lifted a ha)).symm
    · rw [hg.outside _ ha, lin.outside _ ha]
