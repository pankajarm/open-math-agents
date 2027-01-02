import OMAStatements.S_mo_393712_c2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_393712_c2

theorem OMA.solution : type_of% @OMA.S_mo_393712_c2.main := by
  classical
  intro G _ v _ hv hc
  have nz (g h) : v g h ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have pn (g x) : ‖phase v g x‖ = 1 := by
    rw [phase, norm_div, hv, hv, div_one]
  have cn (g h x : G) : conjBy (g*h) x = conjBy g (conjBy h x) := by
    unfold conjBy
    group
  have fixed (g x : G) : conjBy g x = x ↔ g*x = x*g := by
    rw [conjBy, mul_inv_eq_iff_eq_mul]
  have comp (g h x : G) :
      phase v (g*h) x = phase v g (conjBy h x) * phase v h x := by
    let y := conjBy h x
    let t := conjBy g y
    have h₁ := hc g h x
    have h₂ := hc g y h
    have h₃ := hc t g h
    rw [show y*h = h*x by simp [y, conjBy, mul_assoc]] at h₂
    rw [show t*g = g*y by simp [t, conjBy, mul_assoc]] at h₃
    unfold phase
    rw [cn, div_mul_div_comm, div_eq_div_iff (nz _ _) (mul_ne_zero (nz _ _) (nz _ _))]
    apply mul_left_cancel₀ (nz g h)
    change v g h * (v (g*h) x * (v t g * v y h)) =
      v g h * (v g y * v h x * v t (g*h))
    linear_combination (v t g * v y h) * h₁ - (v h x * v t g) * h₂ + (v g y * v h x) * h₃
  constructor
  · intro hs x hf hr
    let orb := Set.range (fun g => conjBy g x)
    have same (g k : G) (he : conjBy g x = conjBy k x) : phase v g x = phase v k x := by
      have eq : conjBy (k⁻¹*g) x = x := by
        rw [cn, he, ← cn, inv_mul_cancel]
        simp [conjBy]
      have one : phase v (k⁻¹*g) x = 1 := by
        rw [phase, eq, hr _ ((fixed _ _).mp eq), div_self (nz _ _)]
      have e := comp k (k⁻¹*g) x
      rwa [mul_inv_cancel_left, eq, one, mul_one] at e
    let a := fun y => if h : y ∈ orb then phase v h.choose x else (0 : ℂ)
    have atg (g : G) : a (conjBy g x) = phase v g x := by
      have hm : conjBy g x ∈ orb := ⟨g, rfl⟩
      dsimp only [a]
      rw [dif_pos hm]
      exact same _ _ hm.choose_spec
    have off (y : G) (hy : y ∉ orb) : a y = 0 := dif_neg hy
    apply hs a
    · intro r hr'
      apply hf.subset
      intro y hy
      by_contra hn
      change r ≤ ‖a y‖ at hy
      rw [off y hn, norm_zero] at hy
      exact hr'.not_ge hy
    · intro g y
      by_cases hy : y ∈ orb
      · obtain ⟨k,rfl⟩ := hy
        rw [← cn, atg, atg, comp]
      · have hn : conjBy g y ∉ orb := by
          rintro ⟨k,hk⟩
          apply hy
          refine ⟨g⁻¹*k, ?_⟩
          change conjBy (g⁻¹*k) x = y
          rw [cn, show conjBy k x = conjBy g y from hk, ← cn, inv_mul_cancel]
          simp [conjBy]
        rw [off _ hn, off _ hy, mul_zero]
    · have e := atg 1
      rw [show conjBy 1 x = x by simp [conjBy]] at e
      rw [e]
      exact norm_ne_zero_iff.mp (by rw [pn]; exact one_ne_zero)
  · intro hk a hd ha x hx
    apply hk x
    · apply (hd ‖a x‖ (norm_pos_iff.mpr hx)).subset
      rintro _ ⟨g,rfl⟩
      change ‖a x‖ ≤ ‖a (conjBy g x)‖
      rw [ha, norm_mul, pn, one_mul]
    · intro g hg
      have e := ha g x
      rw [(fixed g x).mpr hg] at e
      have he : phase v g x = 1 := mul_right_cancel₀ hx (e.symm.trans (one_mul _).symm)
      rw [phase, (fixed g x).mpr hg] at he
      exact (div_eq_one_iff_eq (nz _ _)).mp he
