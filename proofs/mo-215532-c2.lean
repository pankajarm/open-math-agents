import OMAStatements.S_mo_215532_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_215532_c2

theorem OMA.solution : type_of% @OMA.S_mo_215532_c2.main := by
  intro K _ two d₀ d₁ di
  let c := 1-d₀
  let a := (c-d₁-di)/2
  let b := a+di
  have ha : 2*a = c-d₁-di := mul_div_cancel₀ _ two
  have hb : c-a-b = d₁ := by
    calc
      c-a-b = c-(2*a)-di := by unfold b; ring
      _ = d₁ := by rw [ha]; ring
  have hc : 1-c = d₀ := by unfold c; ring
  refine ⟨(a,b,c), ?_, ?_⟩
  · refine ⟨hc, hb, ?_, ?_⟩
    · change b-a = di
      unfold b
      ring
    · intro r
      change r*(r-1) + c*r = r*(r-d₀) ∧
        r*(r-1) + (a+b+1-c)*r = r*(r-d₁) ∧
        r*(r+1) - (a+b+1)*r + a*b = (r-a)*(r-b)
      rw [← hc, ← hb]
      exact ⟨by ring, by ring, by ring⟩
  · rintro ⟨u,v,w⟩ h
    change 1-w = d₀ ∧ w-u-v = d₁ ∧ v-u = di ∧ _ at h
    obtain ⟨hw, hv, hu, _⟩ := h
    have weq : w = c := by unfold c; rw [← hw]; ring
    have ueq : u = a := by
      apply mul_left_cancel₀ two
      calc
        2*u = w-(w-u-v)-(v-u) := by ring
        _ = 2*a := by rw [hv, hu, weq, ha]
    have veq : v = b := by
      calc
        v = u+(v-u) := by ring
        _ = b := by rw [hu, ueq]
    rw [weq, ueq, veq]
