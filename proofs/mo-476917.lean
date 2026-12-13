import OMAStatements.S_mo_476917
import Mathlib
-- Credit: @pankajarm

namespace OMA.X224W4A
open OMA.S_mo_476917

theorem bplus_ext {K : Type} [Field K] (g h : BPlus K) (h1 : g.a = h.a) (h2 : g.b = h.b) :
    g = h := by
  cases g; cases h; simp_all

theorem part1 {G W : Type} [Group G] [AddCommGroup W] (R : AdjointRep G W) (r : W) :
    IsGroupCocycle R (sklyaninCoboundary R r) := by
  intro g₁ g₂
  simp only [sklyaninCoboundary, sub_eq_add_neg, R.ad_mul, R.ad_add, R.ad_neg]
  abel

theorem part2 {G W : Type} [Group G] [AddCommGroup W] (R : AdjointRep G W) (c : G → W)
    (hc : IsGroupCocycle R c) : c 1 = 0 ∧ ∀ g : G, c g⁻¹ = -R.Ad g⁻¹ (c g) := by
  have h1 : c 1 = 0 := by
    have := hc 1 1
    rw [mul_one, R.ad_one] at this
    have h2 : c 1 + c 1 - c 1 = c 1 - c 1 := by rw [← this]
    simpa using h2
  refine ⟨h1, fun g => ?_⟩
  have := hc g⁻¹ g
  rw [inv_mul_cancel, h1] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem part3 {K : Type} [Field K] (u v w : K × K) :
      bBracket u u = (0, 0) ∧
      bBracket u v = (-((bBracket v u).1), -((bBracket v u).2)) ∧
      ((bBracket u (bBracket v w)).1 + (bBracket v (bBracket w u)).1 +
        (bBracket w (bBracket u v)).1,
       (bBracket u (bBracket v w)).2 + (bBracket v (bBracket w u)).2 +
        (bBracket w (bBracket u v)).2) = (0, 0) ∧
      bDelta ((1, 0) : K × K) = 0 ∧
      bDelta ((0, 1) : K × K) = bWedge ((0, 1) : K × K) ((1, 0) : K × K) ∧
      bDelta (bBracket u v) = bAdLie u (bDelta v) - bAdLie v (bDelta u) := by
  simp only [bBracket, bDelta, bWedge, bAdLie, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> first | trivial | ring

theorem part4 {K : Type} [Field K] : ¬ ∃ r : K, ∀ u : K × K, bDelta u = bAdLie u r := by
  rintro ⟨r, hr⟩
  have := hr (0, 1)
  simp [bDelta, bAdLie] at this

theorem part5 {K : Type} [Field K] (g₁ g₂ g₃ : BPlus K) (u v : K × K) (w : K) :
      bMul (bMul g₁ g₂) g₃ = bMul g₁ (bMul g₂ g₃) ∧
      bMul bOne g₁ = g₁ ∧ bMul g₁ bOne = g₁ ∧
      bMul g₁ (bInv g₁) = bOne ∧ bMul (bInv g₁) g₁ = bOne ∧
      bAd g₁ (bBracket u v) = bBracket (bAd g₁ u) (bAd g₁ v) ∧
      bWedge (bAd g₁ u) (bAd g₁ v) = bAdWedge g₁ (bWedge u v) ∧
      bAdWedge (bMul g₁ g₂) w = bAdWedge g₁ (bAdWedge g₂ w) ∧
      bCocycle (bMul g₁ g₂) = bCocycle g₁ + bAdWedge g₁ (bCocycle g₂) := by
  have h1 := g₁.ha
  have h2 := g₂.ha
  have h3 := g₃.ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply bplus_ext <;> simp only [bMul]
    · ring
    · rw [mul_inv]; ring
  · apply bplus_ext <;> simp [bMul, bOne]
  · apply bplus_ext <;> simp [bMul, bOne]
  · apply bplus_ext <;> simp [bMul, bOne, bInv, h1]
  · apply bplus_ext <;> simp [bMul, bOne, bInv, h1]
  · simp only [bAd, bBracket, Prod.mk.injEq]; constructor <;> first | trivial | ring
  · simp only [bAd, bWedge, bAdWedge]; ring
  · simp only [bMul, bAdWedge]; ring
  · simp only [bMul, bAdWedge, bCocycle]; field_simp; ring

theorem part6 {K : Type} [Field K] (φ : BPlus K → K)
      (hφ : ∀ g₁ g₂ : BPlus K, φ (bMul g₁ g₂) = φ g₁ + bAdWedge g₁ (φ g₂))
      (h0 : ∀ (a : K) (ha : a ≠ 0), φ ⟨a, 0, ha⟩ = 0)
      (h1 : ∀ b : K, φ ⟨1, b, one_ne_zero⟩ = b) :
      ∀ g : BPlus K, φ g = bCocycle g := by
  intro g
  have ha := g.ha
  have e : g = bMul ⟨g.a, 0, ha⟩ ⟨1, g.b / g.a, one_ne_zero⟩ := by
    apply bplus_ext <;> simp [bMul]; field_simp
  rw [e, hφ, h0, h1]
  simp [bAdWedge, bCocycle, bMul]
  field_simp

theorem part7 {K : Type} [Field K] (a b : K) (f g h : Jet2 K) (s t : K) :
      poissonB a b ⟨f.fa, f.fb⟩ ⟨g.fa, g.fb⟩ = -poissonB a b ⟨g.fa, g.fb⟩ ⟨f.fa, f.fb⟩ ∧
      poissonB a b ⟨s * f.fa + t * g.fa, s * f.fb + t * g.fb⟩ ⟨h.fa, h.fb⟩ =
        s * poissonB a b ⟨f.fa, f.fb⟩ ⟨h.fa, h.fb⟩ +
        t * poissonB a b ⟨g.fa, g.fb⟩ ⟨h.fa, h.fb⟩ ∧
      poissonB a b ⟨f.fa, f.fb⟩ (poissonJet1 a b g h) +
      poissonB a b ⟨g.fa, g.fb⟩ (poissonJet1 a b h f) +
      poissonB a b ⟨h.fa, h.fb⟩ (poissonJet1 a b f g) = 0 := by
  simp only [poissonB, poissonJet1]
  refine ⟨by ring, by ring, by ring⟩

theorem part8 {K : Type} [Field K] (g₁ g₂ : BPlus K) (f h : Jet1 K) :
      let m := bMul g₁ g₂
      poissonProd g₁.a g₁.b g₂.a g₂.b
        (g₂.a * f.fa + g₂.b * f.fb) (g₂.a⁻¹ * f.fb)
        (g₁.a * f.fa - (g₂.a * g₂.a)⁻¹ * g₁.b * f.fb) (g₁.a * f.fb)
        (g₂.a * h.fa + g₂.b * h.fb) (g₂.a⁻¹ * h.fb)
        (g₁.a * h.fa - (g₂.a * g₂.a)⁻¹ * g₁.b * h.fb) (g₁.a * h.fb) =
      poissonB m.a m.b f h := by
  have h1 := g₁.ha
  have h2 := g₂.ha
  simp only [poissonProd, poissonB, bMul]
  field_simp
  ring

end OMA.X224W4A

open OMA.X224W4A in
theorem OMA.solution : type_of% @OMA.S_mo_476917.main :=
  ⟨fun R r => part1 R r, fun R c hc => part2 R c hc, fun u v w => part3 u v w,
   fun _ => part4, fun g₁ g₂ g₃ u v w => part5 g₁ g₂ g₃ u v w,
   fun φ hφ h0 h1 => part6 φ hφ h0 h1, fun a b f g h s t => part7 a b f g h s t,
   fun g₁ g₂ f h => part8 g₁ g₂ f h,
   fun a b => by simp [OMA.S_mo_476917.poissonB]⟩
