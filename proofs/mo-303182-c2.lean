import OMAStatements.S_mo_303182_c2
import Mathlib

namespace MO303182C2

open OMA.S_mo_303182_c2

theorem sq_eq {A : Type} [Ring A] (S T ε : A) (hεε : ε * ε = 1) (hεS : ε * S = -(S * ε))
    (hεT : ε * T = T * ε) (hST : S * T = T * S) :
    sharp S T ε * sharp S T ε = S * S + T * T := by
  unfold sharp
  calc (S + ε * T) * (S + ε * T)
      = S * S + S * (ε * T) + ε * (T * S) + ε * (T * ε) * T := by noncomm_ring
    _ = S * S + S * (ε * T) + ε * (S * T) + ε * (ε * T) * T := by rw [hST, hεT]
    _ = S * S + S * (ε * T) + (ε * S) * T + (ε * ε) * (T * T) := by noncomm_ring
    _ = S * S + T * T := by rw [hεS, hεε]; noncomm_ring

/-- Left and right parametrices of the same element agree modulo `J`. -/
theorem left_right {A : Type} [Ring A] (J : TwoSidedIdeal A) (D Ql Qr : A)
    (hl : 1 - Ql * D ∈ J) (hr : 1 - D * Qr ∈ J) : Ql - Qr ∈ J := by
  have h : Ql - Qr = Ql * (1 - D * Qr) - (1 - Ql * D) * Qr := by noncomm_ring
  rw [h]
  exact J.sub_mem (J.mul_mem_left _ _ hr) (J.mul_mem_right _ _ hl)

end MO303182C2

open OMA.S_mo_303182_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_303182_c2.main := by
  intro A _ J S T ε P hεε hεS hεT hST hPl hPr
  set D := sharp S T ε with hD
  set L := S * S + T * T with hL
  have hsq : D * D = L := MO303182C2.sq_eq S T ε hεε hεS hεT hST
  have hDL : D * L = L * D := by rw [← hsq, mul_assoc]
  -- right parametrix
  have hright : 1 - D * (D * P) ∈ J := by
    rw [← mul_assoc, hsq]; exact hPr
  -- `P` commutes with `D` modulo `J`
  have hcomm : P * D - D * P ∈ J := by
    have h : P * D - D * P = P * D * (1 - L * P) - (1 - P * L) * D * P +
        (P * (D * L) * P - P * (L * D) * P) := by noncomm_ring
    have h0 : P * (D * L) * P - P * (L * D) * P = 0 := by rw [hDL]; noncomm_ring
    rw [h, h0, add_zero]
    exact J.sub_mem (J.mul_mem_left _ _ hPr) (J.mul_mem_right _ _ (J.mul_mem_right _ _ hPl))
  have hleft : 1 - (D * P) * D ∈ J := by
    have h : 1 - (D * P) * D = (1 - L * P) - D * (P * D - D * P) := by
      rw [← hsq]; noncomm_ring
    rw [h]
    exact J.sub_mem hPr (J.mul_mem_left _ _ hcomm)
  refine ⟨hsq, hleft, hright, ?_⟩
  rintro Q' (hQ | hQ)
  · exact MO303182C2.left_right J D Q' (D * P) hQ hright
  · have := MO303182C2.left_right J D (D * P) Q' hleft hQ
    have h2 : Q' - D * P = -((D * P) - Q') := by noncomm_ring
    rw [h2]; exact J.neg_mem this
