import OMAStatements.S_mo_254698_c2
import Mathlib.Tactic

namespace OMAWB254698
open OMA.S_mo_254698_c2

structure Cl (P : ℤ → ℤ → ℤ → Prop) : Prop where
  hS : ∀ x y z, P x y z → P y x (-z)
  hT : ∀ x y z, P x y z → P (x + y + 2 * z) y (y + z)
  hT' : ∀ x y z, P x y z → P (x + y - 2 * z) y (z - y)

lemma Tpow {P : ℤ → ℤ → ℤ → Prop} (h : Cl P) (x y z : ℤ) (hp : P x y z) (k : ℤ) :
    P (x + k ^ 2 * y + 2 * k * z) y (z + k * y) := by
  induction k using Int.induction_on with
  | zero => simpa using hp
  | succ i ih =>
    have := h.hT _ _ _ ih
    convert this using 1 <;> ring
  | pred i ih =>
    have := h.hT' _ _ _ ih
    convert this using 1 <;> ring

lemma y0 {P : ℤ → ℤ → ℤ → Prop} (h : Cl P) (x z : ℤ) (hz : z ^ 2 = 1) (hp : P x 0 z) :
    (Even x ∧ P 0 0 1) ∨ (¬ Even x ∧ P 1 0 1) := by
  have hz' : z = 1 ∨ z = -1 := by
    have : (z - 1) * (z + 1) = 0 := by linear_combination hz
    rcases mul_eq_zero.1 this with r | r
    · left; linarith
    · right; linarith
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' x
  · have h1 := Tpow h x 0 z hp (-m * z)
    have e : x + (-m * z) ^ 2 * 0 + 2 * (-m * z) * z = 0 := by
      rw [hm]; linear_combination (-2 * m) * hz
    rw [e] at h1
    simp only [mul_zero, add_zero] at h1
    left
    refine ⟨⟨m, by rw [hm]; ring⟩, ?_⟩
    rcases hz' with rfl | rfl
    · exact h1
    · simpa using h.hS _ _ _ h1
  · have h1 := Tpow h x 0 z hp (-m * z)
    have e : x + (-m * z) ^ 2 * 0 + 2 * (-m * z) * z = 1 := by
      rw [hm]; linear_combination (-2 * m) * hz
    rw [e] at h1
    simp only [mul_zero, add_zero] at h1
    right
    refine ⟨by rw [Int.not_even_iff_odd]; exact ⟨m, hm⟩, ?_⟩
    rcases hz' with rfl | rfl
    · exact h1
    · have h2 := h.hS _ _ _ h1
      have h3 := Tpow h _ _ _ h2 (-2)
      have h4 := h.hS _ _ _ h3
      norm_num at h4
      exact h4

lemma red (y z : ℤ) (hy : y ≠ 0) : ∃ k : ℤ, 2 * |z + k * y| ≤ |y| := by
  have hd := Int.emod_add_mul_ediv z y
  have h0 := Int.emod_nonneg z hy
  have h1 := Int.emod_lt_abs z hy
  set r := z % y with hr
  set q := z / y with hq
  by_cases h2 : 2 * r ≤ |y|
  · refine ⟨-q, ?_⟩
    have : z + -q * y = r := by linear_combination hd.symm
    rw [this, abs_of_nonneg h0]; exact h2
  · rcases lt_or_gt_of_ne hy with hneg | hpos
    · rw [abs_of_neg hneg] at h1 h2 ⊢
      refine ⟨-q + 1, ?_⟩
      have : z + (-q + 1) * y = r + y := by linear_combination hd.symm
      rw [this, abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos hpos] at h1 h2 ⊢
      refine ⟨-q - 1, ?_⟩
      have : z + (-q - 1) * y = r - y := by linear_combination hd.symm
      rw [this, abs_of_nonpos (by linarith)]; linarith

def Res (P : ℤ → ℤ → ℤ → Prop) (x y : ℤ) : Prop :=
  (Even x ∧ Even y ∧ P 0 0 1) ∨ (¬ (Even x ∧ Even y) ∧ P 1 0 1)

lemma desc {P : ℤ → ℤ → ℤ → Prop} (h : Cl P) : ∀ n : ℕ, ∀ x y z : ℤ,
    x * y - z ^ 2 + 1 = 0 → |y| ≤ (n : ℤ) → P x y z → Res P x y := by
  have base : ∀ x z : ℤ, z ^ 2 = 1 → P x 0 z → Res P x 0 := by
    intro x z hz hp
    rcases y0 h x z hz hp with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, by simp, b⟩
    · exact Or.inr ⟨fun c => a c.1, b⟩
  intro n
  induction n with
  | zero =>
    intro x y z he hy hp
    have hy0 : y = 0 := by simpa using hy
    subst hy0
    exact base x z (by linear_combination -he) hp
  | succ n ih =>
    intro x y z he hy hp
    by_cases hy0 : y = 0
    · subst hy0
      exact base x z (by linear_combination -he) hp
    obtain ⟨k, hk⟩ := red y z hy0
    have hp' := Tpow h x y z hp k
    set x' := x + k ^ 2 * y + 2 * k * z with hx'
    set z' := z + k * y with hz'
    have he' : x' * y - z' ^ 2 + 1 = 0 := by
      rw [hx', hz']; linear_combination he
    have hpar : (Even y ∧ Even x') ↔ (Even x ∧ Even y) := by
      rw [hx']
      by_cases hye : Even y
      · have : Even (k ^ 2 * y + 2 * k * z) := by
          apply Even.add (hye.mul_left _)
          rw [mul_assoc]; exact even_two_mul _
        rw [add_assoc, Int.even_add]
        simp [hye, this]
      · simp [hye]
    have hS := h.hS _ _ _ hp'
    have fin : Res P y x' → Res P x y := by
      rintro (⟨a, b, c⟩ | ⟨a, c⟩)
      · exact Or.inl ⟨(hpar.1 ⟨a, b⟩).1, a, c⟩
      · exact Or.inr ⟨fun d => a (hpar.2 d), c⟩
    by_cases hz0 : z' = 0
    · rw [hz0] at he' hp'
      have hxy : x' * y = -1 := by linear_combination he'
      have hodd : ¬ (Even x ∧ Even y) := by
        rintro ⟨-, ⟨t, ht⟩⟩
        have : x' * y % 2 = 0 := by rw [ht]; ring_nf; omega
        rw [hxy] at this; omega
      have hye : y = 1 ∨ y = -1 :=
        Int.isUnit_iff.mp (IsUnit.of_mul_eq_one (-x') (by linear_combination -hxy) : IsUnit y)
      have hysq : y ^ 2 = 1 := by rcases hye with r | r <;> rw [r] <;> norm_num
      have hxe : x' + y + 2 * 0 = 0 := by linear_combination y * hxy - x' * hysq
      have h2 := h.hS _ _ _ (h.hT _ _ _ hp')
      rw [hxe] at h2
      have h3 := y0 h _ _ (by linear_combination hysq) h2
      rcases h3 with ⟨a, b⟩ | ⟨a, b⟩
      · exfalso
        rcases hye with r | r <;> rw [r] at a <;> revert a <;> decide
      · exact Or.inr ⟨hodd, b⟩
    · apply fin
      apply ih y x' (-z') (by linear_combination he') _ hS
      have hlt : |x'| < |y| := by
        by_contra hc
        push_neg at hc
        have hzp : 1 ≤ |z'| := Int.one_le_abs hz0
        have e1 : |x'| * |y| = |z'| ^ 2 - 1 := by
          rw [← abs_mul, sq_abs]
          have : x' * y = z' ^ 2 - 1 := by linear_combination he'
          rw [this, abs_of_nonneg]
          have : 1 ≤ |z'| ^ 2 := by nlinarith
          rw [sq_abs] at this; linarith
        have hb0 : 0 < |y| := abs_pos.mpr hy0
        nlinarith [mul_le_mul_of_nonneg_left hc hb0.le]
      push_cast at hy
      linarith

/-! group part -/

def e1 : G := Monoid.Coprod.inl ⟨g1, Subgroup.mem_zpowers g1⟩
def e2 : G := Monoid.Coprod.inr ⟨g2, Subgroup.mem_zpowers g2⟩

lemma smul_def' (g : G) (q : V) :
    g • q = (Monoid.Coprod.lift (Subgroup.zpowers g1).subtype (Subgroup.zpowers g2).subtype g) q :=
  rfl

lemma e1_smul (q : V) : e1 • q = g1 q := by
  rw [smul_def', e1, Monoid.Coprod.lift_apply_inl]; rfl

lemma e2_smul (q : V) : e2 • q = g2 q := by
  rw [smul_def', e2, Monoid.Coprod.lift_apply_inr]; rfl

lemma e2i_smul (q : V) : e2⁻¹ • q = g2.symm q := by
  rw [inv_smul_eq_iff, e2_smul]; simp

lemma cl_orbit (p : V) : Cl (fun x y z => ∃ hh : (x, y, z) ∈ V, (⟨(x, y, z), hh⟩ : V) ∈ MulAction.orbit G p) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x y z ⟨hh, g, hg⟩
    replace hg : g • p = ⟨(x, y, z), hh⟩ := hg
    have : (e1 * g) • p = g1 ⟨(x, y, z), hh⟩ := by rw [mul_smul, hg, e1_smul]
    exact ⟨(g1 ⟨(x, y, z), hh⟩).2, _, this⟩
  · rintro x y z ⟨hh, g, hg⟩
    replace hg : g • p = ⟨(x, y, z), hh⟩ := hg
    have : (e1 * e2 * g) • p = g1 (g2 ⟨(x, y, z), hh⟩) := by
      rw [mul_smul, mul_smul, hg, e1_smul, e2_smul]
    have e : g1 (g2 ⟨(x, y, z), hh⟩) = ⟨(x + y + 2 * z, y, y + z), by
        have := (g1 (g2 ⟨(x, y, z), hh⟩)).2
        simp only [g1, g2, Equiv.coe_fn_mk] at this
        convert this using 2; ring⟩ := by
      apply Subtype.ext
      simp only [g1, g2, Equiv.coe_fn_mk]
      ext <;> simp <;> ring
    rw [e] at this
    exact ⟨_, _, this⟩
  · rintro x y z ⟨hh, g, hg⟩
    replace hg : g • p = ⟨(x, y, z), hh⟩ := hg
    have : (e2⁻¹ * e1 * g) • p = g2.symm (g1 ⟨(x, y, z), hh⟩) := by
      rw [mul_smul, mul_smul, hg, e1_smul, e2i_smul]
    have e : g2.symm (g1 ⟨(x, y, z), hh⟩) = ⟨(x + y - 2 * z, y, z - y), by
        have := (g2.symm (g1 ⟨(x, y, z), hh⟩)).2
        simp only [g1, g2, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at this
        convert this using 2
        · ring
        · simp; ring⟩ := by
      apply Subtype.ext
      simp only [g1, g2, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      ext <;> simp <;> ring
    rw [e] at this
    exact ⟨_, _, this⟩

def K : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ q, σ q ∈ evenPart ↔ q ∈ evenPart}
  mul_mem' := by
    intro a b ha hb q
    rw [Equiv.Perm.mul_apply, ha, hb]
  one_mem' := by intro q; rfl
  inv_mem' := by
    intro a ha q
    rw [← ha (a⁻¹ q)]; simp

lemma g1K : g1 ∈ K := by
  intro q
  simp only [evenPart, g1, Equiv.coe_fn_mk, Set.mem_setOf_eq]
  tauto

lemma g2K : g2 ∈ K := by
  intro q
  simp only [evenPart, g2, Equiv.coe_fn_mk, Set.mem_setOf_eq]
  simp only [Int.even_add, Int.even_mul]
  simp
  tauto

lemma inv_par (g : G) : ∀ q : V, g • q ∈ evenPart ↔ q ∈ evenPart := by
  induction g using Monoid.Coprod.induction_on with
  | inl m =>
    intro q
    rw [smul_def', Monoid.Coprod.lift_apply_inl]
    exact ((Subgroup.zpowers_le (H := K)).2 g1K m.2) q
  | inr m =>
    intro q
    rw [smul_def', Monoid.Coprod.lift_apply_inr]
    exact ((Subgroup.zpowers_le (H := K)).2 g2K m.2) q
  | mul a b ha hb =>
    intro q
    rw [mul_smul, ha, hb]

lemma odd_iff (q : V) : q ∈ oddPart ↔ q ∉ evenPart := by
  simp only [oddPart, evenPart, Set.mem_setOf_eq]
  rw [← Int.not_even_iff_odd, ← Int.not_even_iff_odd]
  tauto

lemma keyA (p : V) (h0 : (0, 0, 1) ∈ V) (h1 : (1, 0, 1) ∈ V) :
    (p ∈ evenPart ∧ (⟨(0, 0, 1), h0⟩ : V) ∈ MulAction.orbit G p) ∨
    (p ∉ evenPart ∧ (⟨(1, 0, 1), h1⟩ : V) ∈ MulAction.orbit G p) := by
  obtain ⟨⟨x, y, z⟩, hp⟩ := p
  have := desc (cl_orbit ⟨(x, y, z), hp⟩) (|y|).toNat x y z hp (by simp)
    ⟨hp, MulAction.mem_orbit_self _⟩
  rcases this with ⟨a, b, _, c⟩ | ⟨a, _, c⟩
  · exact Or.inl ⟨⟨a, b⟩, c⟩
  · exact Or.inr ⟨a, c⟩

lemma orb0 (h0 : (0, 0, 1) ∈ V) (h1 : (1, 0, 1) ∈ V) (p : V) (hp : p ∈ evenPart) :
    MulAction.orbit G p = evenPart := by
  ext q
  constructor
  · rintro ⟨g, rfl⟩
    exact (inv_par g p).2 hp
  · intro hq
    have a : (⟨(0, 0, 1), h0⟩ : V) ∈ MulAction.orbit G p := by
      rcases keyA p h0 h1 with ⟨_, c⟩ | ⟨c, _⟩
      · exact c
      · exact absurd hp c
    have b : (⟨(0, 0, 1), h0⟩ : V) ∈ MulAction.orbit G q := by
      rcases keyA q h0 h1 with ⟨_, c⟩ | ⟨c, _⟩
      · exact c
      · exact absurd hq c
    rw [← MulAction.orbit_eq_iff.2 a, MulAction.orbit_eq_iff.2 b]
    exact MulAction.mem_orbit_self _

lemma orb1 (h0 : (0, 0, 1) ∈ V) (h1 : (1, 0, 1) ∈ V) (p : V) (hp : p ∉ evenPart) :
    MulAction.orbit G p = oddPart := by
  ext q
  rw [odd_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact fun hh => hp ((inv_par g p).1 hh)
  · intro hq
    have a : (⟨(1, 0, 1), h1⟩ : V) ∈ MulAction.orbit G p := by
      rcases keyA p h0 h1 with ⟨c, _⟩ | ⟨_, c⟩
      · exact absurd c hp
      · exact c
    have b : (⟨(1, 0, 1), h1⟩ : V) ∈ MulAction.orbit G q := by
      rcases keyA q h0 h1 with ⟨c, _⟩ | ⟨_, c⟩
      · exact absurd c hq
      · exact c
    rw [← MulAction.orbit_eq_iff.2 a, MulAction.orbit_eq_iff.2 b]
    exact MulAction.mem_orbit_self _

end OMAWB254698

open OMA.S_mo_254698_c2 OMAWB254698 in
theorem OMA.solution : type_of% @OMA.S_mo_254698_c2.main := by
  have h0 : ((0 : ℤ), (0 : ℤ), (1 : ℤ)) ∈ V := by simp [V]
  have h1 : ((1 : ℤ), (0 : ℤ), (1 : ℤ)) ∈ V := by simp [V]
  have r0 : (⟨(0, 0, 1), h0⟩ : V) ∈ evenPart := by simp [evenPart]
  have r1 : (⟨(1, 0, 1), h1⟩ : V) ∉ evenPart := by simp [evenPart]
  refine ⟨?_, ?_, orb0 h0 h1 _ r0, orb1 h0 h1 _ r1⟩
  · ext s
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl⟩
      by_cases hp : p ∈ evenPart
      · exact Or.inl (orb0 h0 h1 p hp)
      · exact Or.inr (orb1 h0 h1 p hp)
    · rintro (rfl | rfl)
      · exact ⟨_, orb0 h0 h1 _ r0⟩
      · exact ⟨_, orb1 h0 h1 _ r1⟩
  · intro he
    have : (⟨(0, 0, 1), h0⟩ : V) ∈ oddPart := he ▸ r0
    exact (odd_iff _).1 this r0
