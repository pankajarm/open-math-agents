import OMAStatements.S_mo_140287_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_140287_c2

theorem OMA.solution : type_of% @OMA.S_mo_140287_c2.main := by
  intro r A B z φ m P Q test hr ha _ hφ hm ht hp hq hs
  rintro ⟨f,hf,hn,hy⟩ ⟨C,hc⟩
  have keep (g : Packet) (h : nearCurve r g) : nearCurve r (shrink g) := by
    intro x y hne
    obtain ⟨hx,hy',hs'⟩ := h (2*x) (4*y) hne
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hx
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at hy'
    exact ⟨by linarith,by linarith,by linarith⟩
  have scale (g : Packet) (h : nearCurve r g) :
      symbol φ m (shrink g) = fun x y => z * shrink (symbol φ m g) x y := by
    funext x y
    by_cases hne : g (2*x) (4*y) = 0
    · simp [shrink,symbol,hne]
    obtain ⟨hx,hy',_⟩ := h (2*x) (4*y) hne
    obtain ⟨hu,hv,hw⟩ := keep g h x y hne
    simp only [shrink,symbol,hφ _ _ hx hy',hφ _ _ hu hv,one_mul]
    rw [hm _ hw,show 4*(y-x^2) = 4*y-(2*x)^2 by ring, mul_assoc]
  let D := Complex.normSq z * B
  have packet (n : ℕ) : ∃ g, test g ∧ nearCurve r g ∧
      P g = A^n * P f ∧ Q (symbol φ m g) = D^n * Q (symbol φ m f) := by
    induction n with
    | zero => exact ⟨f,hf,hn,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨g,hg,hl,hgp,hgq⟩ := ih
      refine ⟨shrink g,ht _ hg,keep _ hl,?_,?_⟩
      · rw [hp _ hg,hgp,pow_succ]
        ring
      · rw [scale _ hl,hq,hs,hgq,pow_succ]
        unfold D
        ring
  by_contra! hbad
  have hd : 1 < D/A := (one_lt_div ha).mpr hbad
  obtain ⟨n,hbig⟩ := pow_unbounded_of_one_lt (C * P f / Q (symbol φ m f)) hd
  rw [div_pow] at hbig
  have hgt := (div_lt_div_iff₀ hy (pow_pos ha n)).mp hbig
  obtain ⟨g,hg,hl,hgp,hgq⟩ := packet n
  have he := hc g hg hl
  rw [hgp,hgq] at he
  linarith
