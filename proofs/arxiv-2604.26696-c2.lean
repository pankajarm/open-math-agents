import OMAStatements.S_arxiv_2604_26696_c2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_arxiv_2604_26696_c2 Filter
open scoped Topology

private lemma prescribed {l s u t v w : ℝ} (hl : l ≠ 0) (hs : s ≠ 0)
    (h : directional l s u t v w) :
    l*u^2 = -64*s^4 ∧ l^2*t = -4*s^2*(l^2+20*s^2) ∧
      l^2*(u*v) = 4*s^3*(l^2-12*s^2) := by
  obtain ⟨d,e,f,g⟩ := h
  have h₁ : (l^2+12*s^2)*u^2 + 128*l*s^4 - 16*l*s*u*v = 0 := by
    apply mul_left_cancel₀ (show -8*l*s ≠ 0 by positivity)
    linear_combination (2*s+l)*d - (2*s-l)*e
  have h₂ : (3*l^2-12*s^2)*u^2 + 128*l*s^4 + 16*l*s*u*v = 0 := by
    apply mul_left_cancel₀ (show 8*l*s ≠ 0 by positivity)
    linear_combination (2*s-l)*f - (2*s+l)*g
  have hu : l*u^2 = -64*s^4 := by
    apply mul_left_cancel₀ (show 4*l ≠ 0 by positivity)
    linear_combination h₁ + h₂
  refine ⟨hu, ?_, ?_⟩
  · apply mul_left_cancel₀ (show 128*s^3 ≠ 0 by positivity)
    linear_combination l*d + l*e + 8*s*(l^2+20*s^2)*hu
  · apply mul_left_cancel₀ (show -16*s ≠ 0 by positivity)
    linear_combination l*h₁ - (l^2+12*s^2)*hu

private lemma multiply {f g : ℝ → ℝ} {a b c : ℝ} (hf : slope f a b) (hg : slope g a c) :
    slope (fun x => f x*g x) a (b*g a + f a*c) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  apply ((hf.2.mul hg.1).add (hg.2.const_mul (f a))).congr'
  apply Eventually.of_forall
  intro x
  ring

private lemma forced {l s u : ℝ → ℝ} {a t v : ℝ}
    (hl : slope l a (u a)) (hu : slope u a t) (hs : slope s a v)
    (h : ∀ᶠ x in 𝓝 a, l x * u x^2 = -64*s x^4) :
    u a * (u a ^ 2 + 2 * l a * t) + 256 * s a ^ 3 * v = 0 := by
  have h₁ := (multiply hl (multiply hu hu)).2
  have h₂ := (multiply (multiply hs hs) (multiply hs hs)).2.const_mul (-64)
  have hz : l a * u a^2 = -64*s a^4 := h.self_of_nhds
  have he : (fun x => (l x * (u x * u x) - l a * (u a * u a))/(x-a)) =ᶠ[𝓝[≠] a]
      fun x => -64 * ((s x*s x*(s x*s x)-s a*s a*(s a*s a))/(x-a)) := by
    apply (h.filter_mono nhdsWithin_le_nhds).mono
    intro x hx
    dsimp only
    rw [← sq (u x), ← sq (u a), hx, hz]
    ring
  have eq := tendsto_nhds_unique (h₁.congr' he) h₂
  linear_combination eq

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26696_c2.main := by
  intro l s u t v w a hl hu hs h
  by_contra hn
  have ln := left_ne_zero_of_mul hn
  have sn := right_ne_zero_of_mul hn
  obtain ⟨e₁,e₂,e₃⟩ := prescribed ln sn h.self_of_nhds
  have hnear : ∀ᶠ x in 𝓝[≠] a, l x * u x^2 = -64*s x^4 := by
    refine ((h.filter_mono nhdsWithin_le_nhds).and ((hl.1.eventually_ne ln).and
      (hs.1.eventually_ne sn))).mono ?_
    rintro x ⟨hx,lx,sx⟩
    exact (prescribed lx sx hx).1
  have hall : ∀ᶠ x in 𝓝 a, l x * u x^2 = -64*s x^4 := by
    exact eventually_nhdsWithin_iff.mp hnear |>.mono fun x hx => by
      by_cases hxa : x = a
      · exact hxa ▸ e₁
      · exact hx hxa
  have he := forced hl hu hs hall
  have hz : l a^2 * u a * (u a * (u a ^ 2 + 2 * l a * t a) +
      256 * s a ^ 3 * v a) = 0 := by rw [he,mul_zero]
  have hh : 512*s a^6*(3*l a^2 + 4*s a^2) = 0 := by
    linear_combination hz -
      (l a*u a^2 + 2*l a^2*t a - 64*s a^4)*e₁ +
      128*s a^4*e₂ - 256*s a^3*e₃
  exact (show 512*s a^6*(3*l a^2 + 4*s a^2) ≠ 0 by positivity) hh
