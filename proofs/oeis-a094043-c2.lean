import OMAStatements.S_oeis_a094043_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a094043_c2

private theorem initial (a : Nat → Nat) (h : greedy a) :
    a 1 = 3 ∧ a 2 = 9 := by
  have h1 : cat a 1 = 1 := by simp [cat,h.1]
  have h3 : opportunity a 1 3 := by
    unfold opportunity
    rw [h1]
    decide +kernel
  have h3le := (h.2 1).2.2 3 h3 (by
    intro j hj
    rw [show j = 0 by omega,h.1]
    decide)
  have hp := ((h.2 1).1.2.1).mpr rfl
  have h2le := hp.two_le
  have he : a 1 = 3 := by
    by_cases h2 : a 1 = 2
    · have hf := (h.2 1).1.2.2.resolve_left (by decide)
      rw [h1,h2] at hf
      exact False.elim ((by decide +kernel : ¬Nat.Prime (1 * 10^digits 2 + 2)) hf)
    · omega
  have h13 : cat a 2 = 13 := by rw [cat,h1,he]; decide +kernel
  have h9 : opportunity a 2 9 := by
    unfold opportunity
    rw [h13]
    decide +kernel
  have ha0 := h.1
  have h9le := (h.2 2).2.2 9 h9 (by
    intro j hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl <;> omega)
  refine ⟨he,?_⟩
  by_cases hlt : a 2 < 9
  · have test : ∀ d : Fin 9, 0 < d.val → ¬d.val.Prime → d.val ≠ 1 →
        ¬Nat.Prime (13 * 10^digits d.val + d.val) := by decide +kernel
    have hf := (h.2 2).1.2.2.resolve_left (by decide)
    rw [h13] at hf
    have hn := (h.2 2).2.1 0 (by decide)
    rw [h.1] at hn
    exact False.elim (test ⟨_,hlt⟩ (h.2 2).1.1
      (fun t => (by decide : ¬2%2 = 1) ((h.2 2).1.2.1.mp t)) (Ne.symm hn) hf)
  · omega

theorem OMA.solution : type_of% @OMA.S_oeis_a094043_c2.main := by
  intro a h
  obtain ⟨h1,h2⟩ := initial a h
  refine ⟨h1,h2,?_,?_⟩
  · intro m
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,(h.2 i).1,Nat.le_refl _⟩
    · rintro ⟨i,hi,hle⟩
      by_cases hh : ∃ j, a j = m
      · exact hh
      have he := (h.2 i).2.2 m hi (fun j _ e => hh ⟨j,e⟩)
      exact ⟨i,by omega⟩
  · intro m hm L hL ht
    have hd : (L.map a).Nodup := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp ?_ hL
      intro i j hij
      have he : i ≠ j := hij
      by_cases hi : i < j
      · exact (h.2 j).2.1 i hi
      exact Ne.symm ((h.2 i).2.1 j (by omega))
    have hs : L.map a ⊆ smaller m := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      have hal := ht i hi
      have hle := (h.2 i).2.2 m hal (fun j _ => hm j)
      have hn := hm i
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true
        ⟨(h.2 i).1.1,(h.2 i).1.2.1.trans hal.2.1.symm⟩⟩
    simpa only [List.length_map] using hd.length_le_of_subset hs
