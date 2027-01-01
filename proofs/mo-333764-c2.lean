import OMAStatements.S_mo_333764_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_333764_c2

private theorem proportional (a b c x y z : Int) (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : a^3+b^3+c^3 = 0) (h₂ : a^2*x+b^2*y+c^2*z = 0)
    (h₃ : a*x^2+b*y^2+c*z^2 = 0) : a^3*y^3 = b^3*x^3 := by
  have hzero : a*b*(a*y-b*x)^2 = 0 := by
    calc
      _ = (a^3+b^3+c^3)*(a*x^2+b*y^2) -
        (a^2*x+b^2*y+c^2*z)*(a^2*x+b^2*y-c^2*z) -
        c^3*(a*x^2+b*y^2+c*z^2) := by ring
      _ = 0 := by rw [h₁,h₂,h₃]; ring
  have hz := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hzero).resolve_left (mul_ne_zero ha hb))
  rw [← mul_pow,← mul_pow,sub_eq_zero.mp hz]

private theorem anchored (n a b c x y z : Int) (ha : a ≠ 0)
    (h : ∀ d : Int, (a*d+x)^3+(b*d+y)^3+(c*d+z)^3=n) : ∃ k : Int, n=k^3 := by
  have h0 := h 0
  have hp := h 1
  have hm := h (-1)
  have ht := h 2
  ring_nf at h0 hp hm ht
  have he : x^3+y^3+z^3=n := by linarith only [h0]
  have h₁ : a^3+b^3+c^3 = 0 := by linarith only [h0,hp,hm,ht]
  have h₂ : a^2*x+b^2*y+c^2*z = 0 := by linarith only [h0,hp,hm]
  have h₃ : a*x^2+b*y^2+c*z^2 = 0 := by linarith only [h0,hp,hm,ht]
  have hax := congrArg (fun t : Int => t*x^3) h₁
  have hn := congrArg (fun t : Int => a^3*t) he
  have hb (h' : b ≠ 0) := proportional a b c x y z ha h' h₁ h₂ h₃
  have hc (h' : c ≠ 0) := proportional a c b x z y ha h'
    (by linarith only [h₁]) (by linarith only [h₂]) (by linarith only [h₃])
  have hne : a^3 ≠ 0 := pow_ne_zero 3 ha
  by_cases bol : b = 0
  · have col : c ≠ 0 := by
      intro e
      rw [bol,e] at h₁
      simp [hne] at h₁
    refine ⟨y,mul_left_cancel₀ hne ?_⟩
    rw [bol] at hax
    linarith only [hax,hn,hc col]
  by_cases col : c = 0
  · refine ⟨z,mul_left_cancel₀ hne ?_⟩
    rw [col] at hax
    linarith only [hax,hn,hb bol]
  · refine ⟨0,mul_left_cancel₀ hne ?_⟩
    linarith only [hax,hn,hb bol,hc col]

private theorem criterion (n : Int) : family n ↔ ∃ k : Int, n=k^3 := by
  constructor
  · rintro ⟨a,b,c,x,y,z,ha|hb|hc,h⟩
    · exact anchored n a b c x y z ha h
    · exact anchored n b a c y x z hb (fun d => by rw [add_comm ((b*d+y)^3)]; exact h d)
    · exact anchored n c a b z x y hc (fun d => by
        rw [← h d]
        ring)
  · rintro ⟨k,rfl⟩
    exact ⟨1,-1,0,0,0,k,Or.inl (by decide),fun d => by ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_333764_c2.main := by
  refine ⟨criterion,?_⟩
  intro h
  obtain ⟨k,hk⟩ := (criterion 3).mp h
  by_cases he : k ≤ 1
  · have ht : 0 ≤ k^2+k+1 := by nlinarith [sq_nonneg (2*k+1)]
    nlinarith [mul_nonneg (show 0 ≤ 1-k by omega) ht]
  · have ht : 0 ≤ k^2+2*k+4 := by nlinarith [sq_nonneg (k+1)]
    nlinarith [mul_nonneg (show 0 ≤ k-2 by omega) ht]
