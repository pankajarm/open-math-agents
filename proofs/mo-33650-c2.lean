import OMAStatements.S_mo_33650_c2
import Mathlib

namespace W4_mo_33650

open OMA.S_mo_33650_c2
open scoped MatrixGroups

theorem fix_eq (g : SL(2, ℤ)) (z : UpperHalfPlane) (h : g • z = z) :
    ((g 0 0 : ℤ) : ℂ) * z + (g 0 1 : ℤ) = z * ((g 1 0 : ℤ) * z + (g 1 1 : ℤ)) := by
  have h1 := congrArg (fun w : UpperHalfPlane => (w : ℂ)) h
  simp only [UpperHalfPlane.specialLinearGroup_apply] at h1
  have hd : ((g 1 0 : ℤ) : ℂ) * z + (g 1 1 : ℤ) ≠ 0 := by
    intro h0
    simp only [UpperHalfPlane.coe_specialLinearGroup_apply, eq_intCast,
      Complex.ofReal_intCast, h0, div_zero] at h1
    have := z.im_pos
    have h2 : (z : ℂ).im = 0 := by rw [← h1]; rfl
    exact this.ne' h2
  simp only [UpperHalfPlane.coe_specialLinearGroup_apply, eq_intCast,
    Complex.ofReal_intCast] at h1
  rw [div_eq_iff hd] at h1
  exact h1

theorem fix_real (g : SL(2, ℤ)) (z : UpperHalfPlane) (h : g • z = z) :
    (g 1 0 = 0 ∧ g 0 0 = g 1 1 ∧ g 0 1 = 0) ∨ (g 0 0 + g 1 1) ^ 2 < 4 := by
  have e := fix_eq g z h
  have hy : 0 < (z : ℂ).im := z.im_pos
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe; rwa [Matrix.det_fin_two] at this
  generalize g 0 0 = a at *
  generalize g 0 1 = b at *
  generalize g 1 0 = c at *
  generalize g 1 1 = d at *
  have er := congrArg Complex.re e
  have ei := congrArg Complex.im e
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im] at er ei
  set x := (z : ℂ).re
  set y := (z : ℂ).im
  have h1 : (a : ℝ) - d = 2 * c * x := by
    have : y * ((a : ℝ) - d - 2 * c * x) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hy.ne'
    · linarith
  have h2 : (b : ℝ) = -(c * (x ^ 2 + y ^ 2)) := by
    have : (b : ℝ) = x * (c * x + d) - c * y * y - a * x := by linarith
    rw [this]; linear_combination (-x) * h1
  by_cases hc : c = 0
  · left
    subst hc
    refine ⟨rfl, ?_, ?_⟩
    · have : (a : ℝ) = d := by push_cast at h1; linarith
      exact_mod_cast this
    · have : (b : ℝ) = 0 := by push_cast at h2; linarith
      exact_mod_cast this
  · right
    have hdr : (a : ℝ) * d - b * c = 1 := by exact_mod_cast hdet
    have hcr : 0 < (c : ℝ) ^ 2 := by
      have : (c : ℝ) ≠ 0 := by exact_mod_cast hc
      positivity
    have : ((a : ℝ) + d) ^ 2 < 4 := by
      have e1 : ((a : ℝ) + d) ^ 2 = 4 - 4 * (c : ℝ) ^ 2 * y ^ 2 := by
        have : ((a : ℝ) + d) ^ 2 = (a - d) ^ 2 + 4 * (1 + b * c) := by rw [← hdr]; ring
        rw [this, h1, h2]; ring
      have : 0 < (c : ℝ) ^ 2 * y ^ 2 := by positivity
      linarith
    exact_mod_cast this

theorem scalar_case (g : SL(2, ℤ)) (h : g 1 0 = 0 ∧ g 0 0 = g 1 1 ∧ g 0 1 = 0) :
    g = 1 ∨ g = -1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe; rwa [Matrix.det_fin_two] at this
  rw [h1, h2] at hdet
  have h4 : g 1 1 = 1 ∨ g 1 1 = -1 := by
    have : (g 1 1 - 1) * (g 1 1 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases h4 with h4 | h4
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]

theorem trivial_sl : trivialPart SL(2, ℤ) UpperHalfPlane = {1, -1} := by
  ext g
  simp only [trivialPart, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have e1 := fix_eq g UpperHalfPlane.I (h _)
    have e2 := fix_eq g ⟨2 * Complex.I, by simp⟩ (h _)
    apply scalar_case
    simp only [UpperHalfPlane.coe_I] at e1
    change ((g 0 0 : ℤ) : ℂ) * (2 * Complex.I) + (g 0 1 : ℤ) =
      (2 * Complex.I) * ((g 1 0 : ℤ) * (2 * Complex.I) + (g 1 1 : ℤ)) at e2
    have a1 := congrArg Complex.re e1
    have a2 := congrArg Complex.im e1
    have b1 := congrArg Complex.re e2
    simp at a1 a2 b1
    have a1' : (g 0 1 : ℝ) = -(g 1 0 : ℝ) := by exact_mod_cast a1
    have a2' : g 0 0 = g 1 1 := by exact_mod_cast a2
    have c0 : (g 1 0 : ℝ) = 0 := by linarith [b1]
    refine ⟨by exact_mod_cast c0, a2', ?_⟩
    rw [c0, neg_zero] at a1'
    exact_mod_cast a1'
  · rintro (rfl | rfl) x
    · exact one_smul _ _
    · ext
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp

theorem gamma_free : IsFreeOn (CongruenceSubgroup.Gamma 3) UpperHalfPlane := by
  intro g hg z hz
  rw [CongruenceSubgroup.Gamma_mem] at hg
  obtain ⟨h1, h2, h3, h4⟩ := hg
  have f1 : ((g 0 0 - 1 : ℤ) : ZMod 3) = 0 := by push_cast; rw [h1]; simp
  have f4 : ((g 1 1 - 1 : ℤ) : ZMod 3) = 0 := by push_cast; rw [h4]; simp
  obtain ⟨p, hp⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp f1
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp f4
  obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h2
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h3
  rcases fix_real g z hz with h | h
  · rcases scalar_case g h with h | h
    · exact h
    · rw [h] at hp
      simp at hp
      omega
  · exfalso
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.det_coe; rwa [Matrix.det_fin_two] at this
    have ep : g 0 0 = 1 + 3 * p := by push_cast at hp; linarith
    have eq : g 1 1 = 1 + 3 * q := by push_cast at hq; linarith
    push_cast at hr hs
    rw [ep, eq, hr, hs] at hdet
    have tr : g 0 0 + g 1 1 = 2 + 9 * (r * s - p * q) := by rw [ep, eq]; linarith
    rw [tr] at h
    generalize r * s - p * q = k at h
    have l1 : 2 + 9 * k < 2 := by nlinarith
    have l2 : -2 < 2 + 9 * k := by nlinarith
    omega

variable {G X : Type} [Group G] [MulAction G X]

theorem fwd [Nonempty X] (G' : Subgroup G) (hf : G'.FiniteIndex) (h : IsFreeOn G' X) :
    EffectivelyFree G X := by
  have hN : (MulAction.toPermHom G X).ker.Normal := inferInstance
  have hm : ∀ g, g ∈ (MulAction.toPermHom G X).ker ↔ g ∈ trivialPart G X := by
    intro g
    rw [MonoidHom.mem_ker]
    constructor
    · intro e x
      have := congrArg (fun σ : Equiv.Perm X => σ x) e
      simpa using this
    · intro e
      ext x
      simpa using e x
  refine ⟨G' ⊔ (MulAction.toPermHom G X).ker, Subgroup.finiteIndex_of_le le_sup_left,
    fun g hg => (le_sup_right : _ ≤ G' ⊔ _) ((hm g).mpr hg), ?_⟩
  intro g hg x hx
  rw [Subgroup.mem_sup_of_normal_right] at hg
  obtain ⟨a, ha, b, hb, rfl⟩ := hg
  have hb' := (hm b).mp hb
  have : a = 1 := h a ha x (by
    have h1 : (a * b) • x = x := hx
    rwa [mul_smul, hb' x] at h1)
  subst this
  simpa using hb'

theorem bwd (L K : Subgroup G) (hL : L.FiniteIndex) (hK : K.FiniteIndex)
    (h1 : ∀ g ∈ L, ∀ x : X, g • x = x → g ∈ trivialPart G X)
    (h2 : ∀ g ∈ K, g ∈ trivialPart G X → g = 1) :
    ∃ G' : Subgroup G, G'.FiniteIndex ∧ IsFreeOn G' X :=
  ⟨L ⊓ K, inferInstance, fun g hg x hx => h2 g hg.2 (h1 g hg.1 x hx)⟩

theorem exK (hfin : (trivialPart G X).Finite)
    (hr : ∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.FiniteIndex ∧ g ∉ N) :
    ∃ K : Subgroup G, K.FiniteIndex ∧ ∀ g ∈ K, g ∈ trivialPart G X → g = 1 := by
  choose N hN hN' using hr
  have := hfin.to_subtype
  let f : {g : trivialPart G X // (g : G) ≠ 1} → Subgroup G := fun g => N g.1 g.2
  refine ⟨⨅ i, f i, Subgroup.finiteIndex_iInf (fun i => hN _ _), ?_⟩
  intro g hg ht
  by_contra hne
  have := (Subgroup.mem_iInf.mp hg) ⟨⟨g, ht⟩, hne⟩
  exact hN' g hne this

end W4_mo_33650

theorem OMA.solution : type_of% @OMA.S_mo_33650_c2.main := by
  refine ⟨⟨W4_mo_33650.trivial_sl, ?_, inferInstance, W4_mo_33650.gamma_free⟩, ?_, ?_⟩
  · intro h
    have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℤ => g 0 0) h
    simp at this
  · intro G X _ _ _
    constructor
    · rintro ⟨G', hf, h⟩
      obtain ⟨x⟩ := (inferInstance : Nonempty X)
      exact ⟨W4_mo_33650.fwd G' hf h, G', hf, fun g hg ht => h g hg x (ht x)⟩
    · rintro ⟨⟨L, hL, -, h1⟩, K, hK, h2⟩
      exact W4_mo_33650.bwd L K hL hK h1 h2
  · intro G X _ _ _ hfin hr
    constructor
    · rintro ⟨G', hf, h⟩
      exact W4_mo_33650.fwd G' hf h
    · rintro ⟨L, hL, -, h1⟩
      obtain ⟨K, hK, h2⟩ := W4_mo_33650.exK hfin hr
      exact W4_mo_33650.bwd L K hL hK h1 h2
