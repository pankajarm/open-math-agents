import OMAStatements.S_mo_237837_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_237837_c2

private theorem identityOne (ρ : ℝ) (hρ : 0 < ρ) (f : ℝ → ℝ)
    (a : ℕ → ℝ) (h : expansion f a) (hf : ∀ t, 0 < t → t < ρ → f t = 0) :
    f 1 = 0 := by
  have hz (n : ℕ) : ∀ t, poly a t n = 0 := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      have ha : a n = 0 := by
        by_contra hbad
        obtain ⟨C,δ,hC,hδ,hbound⟩ := h.1 n
        have hc : 0 < C + 1 := by linarith
        have hp := div_pos (abs_pos.mpr hbad) hc
        obtain ⟨t,ht,hu⟩ := exists_between (lt_min hρ (lt_min hδ hp))
        obtain ⟨htρ,htδ,htm⟩ := (show t < ρ ∧ t < δ ∧ t < |a n|/(C+1) by
          simpa only [lt_min_iff] using hu)
        have h1 := hbound t ht htδ
        rw [hf t ht htρ,poly,ih t,zero_add,zero_sub,abs_neg,abs_mul,
          abs_of_pos (pow_pos ht n),pow_succ,mul_comm (t^n) t,← mul_assoc] at h1
        have h2 := le_of_mul_le_mul_right h1 (pow_pos ht n)
        linarith [(lt_div_iff₀ hc).mp htm]
      intro t
      simp [poly,ih,ha]
  by_contra hn
  have hpos := abs_pos.mpr hn
  obtain ⟨n,hh⟩ := h.2 (|f 1|/2) (by linarith)
  rw [hz n,sub_zero] at hh
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_237837_c2.main := by
  intro E _ d r ρ hr hρ hd htri hfp F v obs a hi hc ho hv he hloc
  by_contra hbad
  have hzero (t : ℝ) (ht : 0 < t) (htu : t < ρ) : obs (F t 0) = 0 := by
    let S := fun x => F 0 x - F t x
    obtain ⟨hs,hl⟩ := hloc t ht htu
    have hm (x : E) (hx : d x 0 ≤ r) : d (S x) 0 ≤ r := by
      apply le_trans (htri (S x) (S 0) 0)
      have h₁ : d (S x) (S 0) ≤ d x 0 / 2 := hl x 0 hx (by rw [hd]; exact hr.le)
      have h₂ : d (S 0) 0 ≤ r/2 := hs
      linarith
    obtain ⟨x,_,hx⟩ := hfp S hm hl
    change F 0 x - F t x = x at hx
    rw [hi,sub_eq_self] at hx
    have hx0 : x = 0 := by
      by_contra hn
      exact hbad ⟨t,x,hn,hx⟩
    rw [hx0] at hx
    rw [hx,ho]
  have h := identityOne ρ hρ _ a he hzero
  simp only [Complex.ofReal_one, hc] at h
  exact hv h
