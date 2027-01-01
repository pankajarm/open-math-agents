import OMAStatements.S_mo_122356_c2
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_122356_c2.main := by
  constructor
  · intro T A _ _ s sur
    have criterion : (∀ a, ∃ n, s (n,0) = a) ↔ ∀ y, ∃ n, s (n,y) = 0 := by
      constructor
      · intro h y
        obtain ⟨n,hn⟩ := h (-s (0,y))
        refine ⟨n, ?_⟩
        rw [show (n,y) = (n,0) + ((0 : ℤ),y) by simp, map_add, hn, neg_add_cancel]
      · intro h a
        obtain ⟨⟨n,y⟩, rfl⟩ := sur a
        obtain ⟨m,hm⟩ := h y
        refine ⟨n-m, ?_⟩
        rw [show (n-m,(0 : T)) = (n,y) - (m,y) by simp, map_sub, hm, sub_zero]
    refine ⟨criterion, ?_⟩
    intro t kernel
    rw [criterion]
    constructor
    · intro h y
      obtain ⟨n,hn⟩ := h y
      obtain ⟨k,hk⟩ := (kernel _).1 hn
      exact ⟨k, congrArg Prod.snd hk⟩
    · intro h y
      obtain ⟨k,rfl⟩ := h y
      exact ⟨k • (2 : ℤ), (kernel _).2 ⟨k,rfl⟩⟩
  · let mult (a : ZMod 24) : ℤ →+ ZMod 24 := {
      toFun := fun z => z • a
      map_zero' := zero_zsmul _
      map_add' := fun m n => add_zsmul a m n }
    let f : ZMod 12 →+ ZMod 24 := ZMod.lift 12 ⟨mult 2, by decide⟩
    have fc (n : ℤ) : f n = n • (2 : ZMod 24) := ZMod.lift_coe _ _ _
    let s := (mult 3).coprod f
    have ev (m n : ℤ) : s (m,n) = (m : ZMod 24) * 3 + (n : ZMod 24) * 2 := by
      change m • (3 : ZMod 24) + f n = _
      rw [fc,zsmul_eq_mul,zsmul_eq_mul]
    have h0 (n : ℤ) : s (n,0) = (n : ZMod 24) * 3 := by simpa using ev n 0
    refine ⟨s, ?_, by simpa using h0 1, by simpa using ev 0 1, ?_⟩
    · intro x
      obtain ⟨n,rfl⟩ := ZMod.intCast_surjective x
      exact ⟨(n,((-n : ℤ) : ZMod 12)), by rw [ev,Int.cast_neg]; ring⟩
    · rintro ⟨n,hn⟩
      have h : ((↑(n*3-1 : ℤ)) : ZMod 24) = 0 := by
        push_cast
        rw [← h0,hn,sub_self]
      obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).1 h
      omega
