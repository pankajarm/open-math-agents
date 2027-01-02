import OMAStatements.S_mo_385284_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_385284_c2

private theorem undo (g h : H) : between (prod g h) h = g := by
  rcases g with ⟨x,y,z⟩
  dsimp [prod,between]
  simp only [add_sub_cancel_right, Prod.mk.injEq]
  refine ⟨trivial,trivial,?_⟩
  ring

theorem OMA.solution : type_of% @OMA.S_mo_385284_c2.main := by
  intro D J S closed right left a b c ha hb hc γ Γ
  obtain ⟨hA,A0,dA⟩ := right a ha
  obtain ⟨hB,B0,dB⟩ := right b hb
  obtain ⟨hC,C0,dC⟩ := right _ (closed c _ b hc hA hb)
  constructor
  · rintro ⟨⟨identity,comp⟩,x,y,z,sx,sy,sz,fiber,dx,dy,dz⟩
    have h0 := (fiber origin).symm.trans (identity origin)
    simp only [Prod.mk.injEq] at h0
    have ex : J a = x := by rw [← dx]; exact left _ sx h0.1
    have ey : J b = y := by rw [← dy]; exact left _ sy h0.2.1
    have aux : (fun t => c t + J a t * b t) = D z := by
      funext t
      rw [ex,← dy,← dz t]
      ring
    have eg (v) : Γ v origin = γ v := by
      dsimp [γ,primitive]
      rw [fiber,aux,left _ sz h0.2.2,ex,ey]
    intro t u
    rw [← eg,← eg,← comp t u origin,undo]
  intro e
  refine ⟨⟨?_,?_⟩,J a,J b,J (fun t => c t + J a t * b t),hA,hB,hC,?_,dA,dB,?_⟩
  · intro t
    rw [e]
    simp [between]
  · intro r s t
    rw [e,e,e]
    simp only [prod,between,Prod.mk.injEq]
    constructor
    · ring
    constructor <;> ring
  · intro t
    rw [e]
    simp [between,γ,primitive,A0,B0,C0]
  · intro t
    rw [dC,dB]
    ring
