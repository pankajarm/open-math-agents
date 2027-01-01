import OMAStatements.S_mo_445499_c2
import Mathlib.Algebra.Group.Conj

theorem OMA.solution : type_of% @OMA.S_mo_445499_c2.main := by
  intro G V E _ _ _ x ξ a w d r sym tri iso rad cover axis equiv ktrans hw btrans K B μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g n
    constructor
    · intro hn
      obtain ⟨η,hη⟩ := cover (g • x)
      obtain ⟨k,hk,hkξ⟩ := ktrans η
      change d x (g • x) = n at hn
      rw [hn] at hη
      have e : (k * a ^ n) • x = g • x := by
        rw [mul_smul, axis, equiv k hk, hkξ, hη]
      refine ⟨k, (k * a ^ n)⁻¹ * g, hk, ?_, (mul_inv_cancel_left _ _).symm⟩
      change ((k * a ^ n)⁻¹ * g) • x = x
      rw [mul_smul, ← e, inv_smul_smul]
    · rintro ⟨k,l,hk,hl,rfl⟩
      change k • x = x at hk
      change l • x = x at hl
      change d x ((k * a ^ n * l) • x) = n
      rw [mul_smul, hl, mul_smul, axis]
      exact ((congrArg (fun y => d y (k • r ξ n)) hk).symm.trans
        (iso k x (r ξ n))).trans (rad ξ n)
  · intro g
    obtain ⟨k,hk,hkξ⟩ := ktrans (g • ξ)
    refine ⟨k, k⁻¹ * g, hk, ?_, (mul_inv_cancel_left _ _).symm⟩
    change (k⁻¹ * g) • ξ = ξ
    rw [mul_smul, ← hkξ, inv_smul_smul]
  · intro g
    constructor
    · intro hg
      obtain ⟨b,hb,he⟩ := btrans (g • ξ) hg
      refine ⟨b, (b * w)⁻¹ * g, hb, ?_, (mul_inv_cancel_left _ _).symm⟩
      change ((b * w)⁻¹ * g) • ξ = ξ
      rw [mul_smul, ← he, ← mul_smul b w ξ, inv_smul_smul]
    · rintro ⟨b,c,hb,hc,rfl⟩ hg
      change c • ξ = ξ at hc
      change (b * w * c) • ξ = ξ at hg
      rw [mul_smul, hc, mul_smul] at hg
      exact hw ((MulAction.toPerm b).injective (hg.trans (Eq.symm (show b • ξ = ξ from hb))))
  · intro g c u m hg hcomm hu n
    have hfix : u ^ n • x = x := by
      induction n with
      | zero => rw [pow_zero, one_smul]
      | succ n ih =>
        rw [pow_succ', mul_smul, ih]
        exact hu
    have move : d (c • x) (g ^ n • (c • x)) = m * n := by
      rw [hg, conj_pow, hcomm.mul_pow, ← pow_mul, mul_smul, inv_smul_smul,
        mul_smul, mul_smul, hfix, iso, axis, rad]
    have bound (y z : V) (h : G) : d y (h • y) ≤ d z (h • z) + 2 * d y z := by
      have h1 := tri y z (h • y)
      have h2 := tri z (h • z) (h • y)
      rw [iso, sym z y] at h2
      omega
    change d x (g ^ n • x) ≤ m * n + 2 * d x (c • x) ∧
      m * n ≤ d x (g ^ n • x) + 2 * d x (c • x)
    rw [← move]
    refine ⟨bound _ _ _, ?_⟩
    rw [sym x (c • x)]
    exact bound _ _ _
