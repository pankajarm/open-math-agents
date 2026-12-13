import OMAStatements.S_mo_289577
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_289577

theorem x289_cc {I : Type*} (f : I → I → I → ℤ) (i₀ i₁ i₂ i₃ i₄ : I) :
    cech3 (cech2 f) i₀ i₁ i₂ i₃ i₄ = 0 := by
  unfold cech3 cech2
  ring

theorem OMA.solution : type_of% @OMA.S_mo_289577.main := by
  intro I c cLift rLift hc hcl hr
  choose m hm using hr
  have hdvd : ∀ i j k l, (2 : ℤ) ∣ cech2 cLift i j k l := by
    intro i j k l
    rw [show (2:ℤ) = ((2:ℕ):ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := hc i j k l
    unfold cech2 at this ⊢
    push_cast
    rw [hcl, hcl, hcl, hcl]
    exact this
  have hev : ∀ i j k, (2 : ℤ) ∣ cLift i j k - ((ZMod.val (c i j k) : ℕ) : ℤ) := by
    intro i j k
    rw [show (2:ℤ) = ((2:ℕ):ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hcl, ZMod.natCast_zmod_val, sub_self]
  choose e he using hev
  set β : I → I → I → I → ℤ := fun i j k l => cech2 cLift i j k l / 2 with hβdef
  have hβ : ∀ i j k l, 2 * β i j k l = cech2 cLift i j k l := fun i j k l =>
    Int.mul_ediv_cancel' (hdvd i j k l)
  have hβ3 : ∀ i₀ i₁ i₂ i₃ i₄ : I, cech3 β i₀ i₁ i₂ i₃ i₄ = 0 := by
    intro i₀ i₁ i₂ i₃ i₄
    have h := x289_cc cLift i₀ i₁ i₂ i₃ i₄
    have h2 : 2 * cech3 β i₀ i₁ i₂ i₃ i₄ = cech3 (cech2 cLift) i₀ i₁ i₂ i₃ i₄ := by
      unfold cech3
      rw [← hβ, ← hβ, ← hβ, ← hβ, ← hβ]
      ring
    rw [h] at h2
    omega
  refine ⟨β, fun i j k l => β i j k l - cech2 e i j k l + cech2 m i j k l, hβ, hβ3, ?_, ?_, ?_⟩
  · intro i j k l
    have hR : ∀ i j k, rLift i j k = ((cLift i j k : ℝ) - 2 * (e i j k : ℝ)) / 2 + (m i j k : ℝ) := by
      intro i j k
      have h1 : rLift i j k - ((ZMod.val (c i j k) : ℕ) : ℝ) / 2 = m i j k := hm i j k
      have h2 : ((cLift i j k - ((ZMod.val (c i j k) : ℕ) : ℤ) : ℤ) : ℝ) = ((2 * e i j k : ℤ) : ℝ) := by
        rw [he i j k]
      push_cast at h2
      linarith
    have hb : ((2 * β i j k l : ℤ) : ℝ) = ((cech2 cLift i j k l : ℤ) : ℝ) := by rw [hβ]
    unfold cech2 at hb ⊢
    push_cast at hb ⊢
    rw [hR, hR, hR, hR]
    linarith
  · intro i₀ i₁ i₂ i₃ i₄
    have h1 := hβ3 i₀ i₁ i₂ i₃ i₄
    have h2 := x289_cc e i₀ i₁ i₂ i₃ i₄
    have h3 := x289_cc m i₀ i₁ i₂ i₃ i₄
    unfold cech3 at h1 h2 h3 ⊢
    linarith
  · refine ⟨fun i j k => m i j k - e i j k, ?_⟩
    intro i j k l
    unfold cech2
    ring
