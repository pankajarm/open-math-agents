import OMAStatements.S_mo_222439_c2

open OMA.S_mo_222439_c2

theorem OMA.solution : type_of% @OMA.S_mo_222439_c2.main := by
  intro a b c m n ha hb
  constructor
  · rintro ⟨x, y⟩ ht
    simp only [SStd] at ht
    have hs : min (a - x) y + x = min a n := by omega
    have hc : c ≤ min (a - x) y := by omega
    have hm : min (a - x) y ≤ m := by omega
    simp only [splitTab, joinTab, Output, Latt, SStd, Prod.mk.injEq]
    refine ⟨⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
    · omega
    · omega
    · intro i hi
      omega
    · intro j hj
      omega
    · omega
  · rintro ⟨k, ⟨u, v⟩, ⟨s, t⟩⟩ hp
    simp only [Output, Latt, SStd] at hp
    obtain ⟨h₁, h₂, h₃, hs, hl, ht, hb'⟩ := hp
    have htop := ht s (by omega)
    have hbot := hb' t (by omega)
    have hzero : s = 0 := by omega
    have hv : v = k := by omega
    have hn : u + v = n := by omega
    have hmin : k ≤ min a n := by omega
    simp only [joinTab, splitTab, Prod.mk.injEq, SStd]
    constructor
    · omega
    · omega
