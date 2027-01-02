import OMAStatements.S_mo_197952_c2
import Mathlib.Algebra.Group.Hom.Basic

open OMA.S_mo_197952_c2

theorem OMA.solution : type_of% @OMA.S_mo_197952_c2.main := by
  intro Z1 Z2 A0 A1 A2 U0 U1 U2 _ _ _ _ _ _ _ _
    z a d u v j J e E F sur0 sur1 inj ker1 ker2 jmap exp0 exp1 hodge
  have principal (x : A1) (dx : d x = 0) : ∃ b, u b = E x := by
    obtain ⟨b,rfl⟩ := (hodge x).mp dx
    exact ⟨e b, (exp0 b).symm⟩
  have diff (x : A1) (c : Z2) (dx : d x = J c) :
      (∃ b, u b = E x) ↔ ∃ n, z n = c := by
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨w,rfl⟩ := sur0 b
      have t : E (x-a w) = 0 := by rw [map_sub,exp0,hb,sub_self]
      obtain ⟨n,hn⟩ := (ker1 _).mp t
      have zero := (hodge (a w)).mpr ⟨w,rfl⟩
      refine ⟨n, inj ?_⟩
      rw [← jmap,hn,map_sub,dx,zero,sub_zero]
    · rintro ⟨n,rfl⟩
      have t : d (x-j n) = 0 := by rw [map_sub,dx,jmap,sub_self]
      have zero := (ker1 (j n)).mpr ⟨n,rfl⟩
      simpa only [map_sub,zero,sub_zero] using principal _ t
  refine ⟨?_, ?_, ?_⟩
  · intro g
    constructor
    · intro coc
      obtain ⟨x,rfl⟩ := sur1 g
      obtain ⟨c,hc⟩ := (ker2 (d x)).mp ((exp1 x).trans coc)
      exact ⟨c,x,rfl,hc.symm⟩
    · rintro ⟨c,x,rfl,dx⟩
      rw [← exp1,dx]
      exact (ker2 _).mpr ⟨c,rfl⟩
  · rintro g h c k ⟨x,rfl,dx⟩ ⟨y,rfl,dy⟩
    rw [← map_sub]
    exact diff _ _ (by rw [map_sub,dx,dy,map_sub])
  · rintro g ⟨x,rfl,dx⟩
    exact principal x (by rw [dx,map_zero])
