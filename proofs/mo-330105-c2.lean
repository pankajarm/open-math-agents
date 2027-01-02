import OMAStatements.S_mo_330105_c2
import Mathlib.Algebra.Ring.Parity
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic

open OMA.S_mo_330105_c2

namespace ProjectiveLine

private lemma d_at (f : Laurent) (i : ℤ) : d f i = (i : ℚ) * f i := rfl

private lemma global (f : Laurent) (h : f ∈ Ozero) (k : f ∈ Oinf) :
    f = Finsupp.single 0 (f 0) ∧ d f = 0 := by
  have outside (i : ℤ) (hi : i ≠ 0) : f i = 0 :=
    (lt_or_gt_of_ne hi).elim (h i) (k i)
  constructor
  · apply Finsupp.ext
    intro i
    by_cases hi : i = 0
    · subst i
      exact (Finsupp.single_eq_same ..).symm
    rw [outside i hi, Finsupp.single_eq_of_ne hi]
  · apply Finsupp.ext
    intro i
    rw [d_at]
    by_cases hi : i = 0
    · rw [hi, Int.cast_zero, zero_mul]; rfl
    rw [outside i hi, mul_zero]; rfl

private lemma noGlobalForm (w : Laurent) (h : w ∈ Ωzero) (k : w ∈ Ωinf) : w = 0 := by
  apply Finsupp.ext
  intro i
  exact (le_total i 0).elim (h i) (k i)

private lemma splitFunctions (g : Laurent) : ∃ a ∈ Ozero, ∃ b ∈ Oinf, g = a - b := by
  let a := g.filter (fun i => 0 ≤ i)
  refine ⟨a, ?_, a - g, ?_, (sub_sub_cancel a g).symm⟩
  · intro i hi
    exact Finsupp.filter_apply_neg _ _ (not_le.mpr hi)
  · intro i hi
    rw [Finsupp.sub_apply, show a i = g i from Finsupp.filter_apply_pos _ _ hi.le, sub_self]

private lemma exactTriple (u v g : Laurent) (hu : u ∈ Ωzero) (hv : v ∈ Ωinf)
    (h : u - v = d g) :
    ∃ a ∈ Ozero, ∃ b ∈ Oinf, g = a - b ∧ u = d a ∧ v = d b := by
  obtain ⟨a, ha, b, hb, rfl⟩ := splitFunctions g
  rw [map_sub] at h
  have he : u = d a := by
    apply Finsupp.ext
    intro i
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · rw [hu i hi.le, d_at, ha i hi, mul_zero]
    · rw [hu 0 le_rfl, d_at, Int.cast_zero, zero_mul]
    · have e := DFunLike.congr_fun h i
      rw [Finsupp.sub_apply, Finsupp.sub_apply, hv i hi.le, d_at b, hb i hi,
        mul_zero, sub_zero, sub_zero] at e
      exact e
  rw [he] at h
  exact ⟨a, ha, b, hb, rfl, he, sub_right_inj.mp h⟩

-- The residue is the only obstruction on the overlap. Exact differentials have no residue.
private lemma byResidue (cyclic : Bool) (w : Laurent) : w ∈ boundaries cyclic ↔ w 0 = 0 := by
  constructor
  · intro hw
    obtain ⟨z, hz, g, hg, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    have h : g 0 = 0 := by
      cases cyclic
      · have hg' : g = 0 := (Submodule.mem_bot ℚ).mp hg
        rw [hg']; rfl
      · obtain ⟨f, rfl⟩ := (show g ∈ LinearMap.range d from hg)
        rw [d_at, Int.cast_zero, zero_mul]
    rw [Finsupp.add_apply, Finsupp.add_apply, ha 0 le_rfl, hb 0 le_rfl, h, add_zero, add_zero]
  · intro hw
    let a := w.filter (fun i => 0 < i)
    have ha : a ∈ Ωzero := fun i hi => Finsupp.filter_apply_neg _ _ (not_lt.mpr hi)
    have hb : w - a ∈ Ωinf := by
      intro i hi
      rcases hi.eq_or_lt with rfl | hi
      · rw [Finsupp.sub_apply, hw, ha 0 le_rfl, sub_zero]
      rw [Finsupp.sub_apply, show a i = w i from Finsupp.filter_apply_pos _ _ hi, sub_self]
    apply (show Ωzero ⊔ Ωinf ≤ boundaries cyclic from le_sup_left)
    exact Submodule.mem_sup.mpr ⟨a, ha, w - a, hb, add_sub_cancel _ _⟩

variable {n : ℕ}

private lemma coeff (hn : 0 < n) (f : Laurent) (i : ℤ) :
    pull n f ((n : ℤ) * i) = f i := by
  have hin : Function.Injective (fun j : ℤ => (n : ℤ) * j) :=
    fun _ _ h => mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hn.ne') h
  exact Finsupp.mapDomain_apply hin f i

private lemma off (f : Laurent) {i : ℤ} (hi : i ∉ Set.range (fun j : ℤ => (n : ℤ) * j)) :
    pull n f i = 0 := Finsupp.mapDomain_of_notMem_range f i hi

private lemma preserve (hn : 0 < n) (P : ℤ → Prop) (h : ∀ j, P ((n : ℤ) * j) → P j)
    (f : Laurent) (hf : f ∈ vanish P) : pull n f ∈ vanish P := by
  intro i hi
  by_cases e : i ∈ Set.range (fun j : ℤ => (n : ℤ) * j)
  · obtain ⟨j, rfl⟩ := e
    exact (coeff hn f j).trans (hf j (h j hi))
  exact off f e

private lemma commutes (hn : 0 < n) (f : Laurent) :
    d (pull n f) = pullForm n (d f) := by
  apply Finsupp.ext
  intro i
  change (i : ℚ) * (pull n f i) = (n : ℚ) * pull n (d f) i
  by_cases e : i ∈ Set.range (fun j : ℤ => (n : ℤ) * j)
  · obtain ⟨j, rfl⟩ := e
    rw [coeff hn, coeff hn, d_at, Int.cast_mul, Int.cast_natCast, mul_assoc]
  rw [off f e, off (d f) e, mul_zero, mul_zero]

private lemma onQuotient (hn : 0 < n) (cyclic : Bool) :
    ∃ Φ : degreeZero cyclic ≃ₗ[ℚ] degreeZero cyclic,
      ∀ (c : ℚ) (w : Laurent),
        Φ (c, Submodule.Quotient.mk w) = (c, Submodule.Quotient.mk (pullForm n w)) := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let q := boundaries cyclic
  let e := LinearEquiv.smulOfNeZero ℚ (Laurent ⧸ q) (n : ℚ) hn'
  refine ⟨(LinearEquiv.refl ℚ ℚ).prodCongr e, ?_⟩
  intro c w
  refine Prod.ext ?_ ?_
  · rfl
  change (Submodule.Quotient.mk ((n : ℚ) • w) : Laurent ⧸ boundaries cyclic) =
    Submodule.Quotient.mk (pullForm n w)
  apply (Submodule.Quotient.eq _).mpr
  apply (byResidue cyclic _).mpr
  have hw : pull n w 0 = w 0 := by simpa only [mul_zero] using coeff hn w 0
  change (n : ℚ) * w 0 - (n : ℚ) * pull n w 0 = 0
  rw [hw, sub_self]

end ProjectiveLine

open ProjectiveLine

theorem OMA.solution : type_of% @OMA.S_mo_330105_c2.main := by
  refine ⟨global, noGlobalForm, splitFunctions, exactTriple, byResidue, ?_⟩
  intro n hn
  refine ⟨?_, ?_, ?_, onQuotient hn⟩
  · intro he hi
    have h : onPoints n (some (-1)) = onPoints n (some 1) := congrArg some (he.neg_pow (1 : ℚ))
    exact (by decide : (-1 : ℚ) ≠ 1) (Option.some.inj (hi h))
  · intro f
    have h : 0 < (n : ℤ) := Nat.cast_pos.mpr hn
    refine ⟨commutes hn f, ?_, ?_, ?_, ?_⟩
    · exact preserve hn (fun i => i < 0) (fun _ hj => lt_of_not_ge fun h' => not_lt.mpr (mul_nonneg h.le h') hj) f
    · exact preserve hn (fun i => 0 < i) (fun _ hj => lt_of_not_ge fun h' => not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos h.le h') hj) f
    · intro hf
      apply Ωzero.smul_mem
      exact preserve hn (fun i => i ≤ 0) (fun _ hj => le_of_not_gt fun h' => not_le.mpr (mul_pos h h') hj) f hf
    · intro hf
      apply Ωinf.smul_mem
      exact preserve hn (fun i => 0 ≤ i) (fun _ hj => le_of_not_gt fun h' => not_le.mpr (mul_neg_of_pos_of_neg h h') hj) f hf
  · intro c
    simp only [pull, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, mul_zero]
