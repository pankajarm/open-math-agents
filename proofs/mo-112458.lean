import OMAStatements.S_mo_112458
import Mathlib

namespace OMA.W223

open Polynomial OMA.S_mo_112458

theorem ninth_root (w : ℚ_[2]) (hw0 : w ≠ 0) (hw : w.valuation = 0) : ∃ b : ℚ_[2], b ^ 9 = w := by
  have hn : ‖w‖ = 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation hw0, hw]; simp
  set w' : ℤ_[2] := ⟨w, le_of_eq hn⟩ with hw'
  have hw'n : ‖w'‖ = 1 := hn
  have hunit : IsUnit w' := PadicInt.isUnit_iff.mpr hw'n
  have hz1 : PadicInt.toZMod w' = 1 := by
    have hu := hunit.map (PadicInt.toZMod (p := 2))
    have key : ∀ x : ZMod 2, IsUnit x → x = 1 := by decide
    exact key _ hu
  have hlt : ‖(1 : ℤ_[2]) - w'‖ < 1 := by
    have hk : (1 : ℤ_[2]) - w' ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := by
      rw [RingHom.mem_ker, map_sub, map_one, hz1, sub_self]
    rw [PadicInt.ker_toZMod] at hk
    exact PadicInt.mem_nonunits.mp hk
  have h9 : ‖(9 : ℤ_[2])‖ = 1 := by
    have h1 : ¬ ‖((9 : ℤ) : ℤ_[2])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; decide
    have h2 : ‖((9 : ℤ) : ℤ_[2])‖ ≤ 1 := PadicInt.norm_le_one _
    have : ((9 : ℤ) : ℤ_[2]) = 9 := by norm_num
    rw [this] at h1 h2
    exact le_antisymm h2 (not_lt.mp h1)
  set F : Polynomial ℤ_[2] := X ^ 9 - C w' with hF
  have hF1 : F.aeval (1 : ℤ_[2]) = 1 - w' := by simp [hF]
  have hF2 : F.derivative.aeval (1 : ℤ_[2]) = 9 := by
    simp [hF]
    norm_num
  have hnorm : ‖F.aeval (1 : ℤ_[2])‖ < ‖F.derivative.aeval (1 : ℤ_[2])‖ ^ 2 := by
    rw [hF1, hF2, h9]; simpa using hlt
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  refine ⟨(z : ℚ_[2]), ?_⟩
  have : z ^ 9 = w' := by
    have := hz
    simp [hF, sub_eq_zero] at this
    exact this
  have := congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) this
  simp at this
  exact this

noncomputable def P (j d : ℕ) : ℚ_[2][X] := C ((2 : ℚ_[2]) ^ j) * X ^ d

open Classical in
noncomputable def Cv : Finset ℚ_[2][X] := {P 0 3, P 1 3, P 2 9, P 5 9, P 8 9}

theorem evalP (j d : ℕ) (x : ℚ_[2]) : (P j d).eval x = 2 ^ j * x ^ d := by
  simp [P]

theorem val2 : (2 : ℚ_[2]).valuation = 1 := by
  have := Padic.valuation_p (p := 2)
  exact_mod_cast this

theorem valeq (i j d : ℕ) (hd : 0 < d) (x : ℚ_[2]) (h : (2 : ℚ_[2]) ^ j * x ^ d = 2 ^ i) :
    (i : ℤ) = j + d * x.valuation := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), mul_zero] at h
    exact (pow_ne_zero i two_ne_zero) h.symm
  have := congrArg Padic.valuation h
  rw [Padic.valuation_mul (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ hx),
    Padic.valuation_pow, Padic.valuation_pow, Padic.valuation_pow, val2] at this
  linarith

theorem pow_split (q : ℤ) (r : ℕ) : (2 : ℚ_[2]) ^ (9 * q + r) = ((2 : ℚ_[2]) ^ q) ^ 9 * 2 ^ r := by
  rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_comm (9 : ℤ) q, zpow_mul]
  norm_num

theorem cover : IsCover ℚ_[2] Cv := by
  intro y
  by_cases hy : y = 0
  · exact ⟨P 0 3, by simp [Cv], 0, by simp [evalP, hy]⟩
  set k := y.valuation with hk
  set w := y * (2 : ℚ_[2]) ^ (-k) with hwdef
  have h2k : (2 : ℚ_[2]) ^ (-k) ≠ 0 := zpow_ne_zero _ two_ne_zero
  have hw0 : w ≠ 0 := mul_ne_zero hy h2k
  have hwv : w.valuation = 0 := by
    rw [hwdef, Padic.valuation_mul hy h2k, Padic.valuation_zpow, val2]; ring
  obtain ⟨b, hb⟩ := ninth_root w hw0 hwv
  have hyw : y = w * (2 : ℚ_[2]) ^ k := by
    rw [hwdef, mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, mul_one]
  set q := k / 9 with hq
  set r := (k % 9).toNat with hr
  have hr0 : 0 ≤ k % 9 := Int.emod_nonneg _ (by norm_num)
  have hr9 : k % 9 < 9 := Int.emod_lt_of_pos _ (by norm_num)
  have hkqr : k = 9 * q + (r : ℤ) := by
    rw [hr, Int.toNat_of_nonneg hr0]; rw [hq]; omega
  have hr9' : r < 9 := by omega
  set t := (2 : ℚ_[2]) ^ q
  have hy' : y = b ^ 9 * t ^ 9 * 2 ^ r := by
    rw [hyw, hkqr, pow_split, ← hb]; ring
  have m0 : P 0 3 ∈ Cv := by simp [Cv]
  have m1 : P 1 3 ∈ Cv := by simp [Cv]
  have m2 : P 2 9 ∈ Cv := by simp [Cv]
  have m5 : P 5 9 ∈ Cv := by simp [Cv]
  have m8 : P 8 9 ∈ Cv := by simp [Cv]
  interval_cases r
  · exact ⟨P 0 3, m0, b ^ 3 * t ^ 3, by rw [evalP, hy']; ring⟩
  · exact ⟨P 1 3, m1, b ^ 3 * t ^ 3, by rw [evalP, hy']; ring⟩
  · exact ⟨P 2 9, m2, b * t, by rw [evalP, hy']; ring⟩
  · exact ⟨P 0 3, m0, b ^ 3 * t ^ 3 * 2, by rw [evalP, hy']; ring⟩
  · exact ⟨P 1 3, m1, b ^ 3 * t ^ 3 * 2, by rw [evalP, hy']; ring⟩
  · exact ⟨P 5 9, m5, b * t, by rw [evalP, hy']; ring⟩
  · exact ⟨P 0 3, m0, b ^ 3 * t ^ 3 * 4, by rw [evalP, hy']; ring⟩
  · exact ⟨P 1 3, m1, b ^ 3 * t ^ 3 * 4, by rw [evalP, hy']; ring⟩
  · exact ⟨P 8 9, m8, b * t, by rw [evalP, hy']; ring⟩

theorem minimal : IsMinimalCover ℚ_[2] Cv := by
  refine ⟨cover, ?_⟩
  intro D hD hcov
  obtain ⟨g, hgC, hgD⟩ := Finset.exists_of_ssubset hD
  have hsub : D ⊆ Cv := hD.subset
  simp only [Cv, Finset.mem_insert, Finset.mem_singleton] at hgC
  rcases hgC with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨f, hfD, x, hx⟩ := hcov (2 ^ 0)
    have hfC := hsub hfD
    simp only [Cv, Finset.mem_insert, Finset.mem_singleton] at hfC
    rcases hfC with rfl | rfl | rfl | rfl | rfl <;> first
      | (rw [evalP] at hx; have := valeq _ _ _ (by norm_num) x hx; push_cast at this; omega)
      | exact hgD hfD
  · obtain ⟨f, hfD, x, hx⟩ := hcov (2 ^ 1)
    have hfC := hsub hfD
    simp only [Cv, Finset.mem_insert, Finset.mem_singleton] at hfC
    rcases hfC with rfl | rfl | rfl | rfl | rfl <;> first
      | (rw [evalP] at hx; have := valeq _ _ _ (by norm_num) x hx; push_cast at this; omega)
      | exact hgD hfD
  · obtain ⟨f, hfD, x, hx⟩ := hcov (2 ^ 2)
    have hfC := hsub hfD
    simp only [Cv, Finset.mem_insert, Finset.mem_singleton] at hfC
    rcases hfC with rfl | rfl | rfl | rfl | rfl <;> first
      | (rw [evalP] at hx; have := valeq _ _ _ (by norm_num) x hx; push_cast at this; omega)
      | exact hgD hfD
  · obtain ⟨f, hfD, x, hx⟩ := hcov (2 ^ 5)
    have hfC := hsub hfD
    simp only [Cv, Finset.mem_insert, Finset.mem_singleton] at hfC
    rcases hfC with rfl | rfl | rfl | rfl | rfl <;> first
      | (rw [evalP] at hx; have := valeq _ _ _ (by norm_num) x hx; push_cast at this; omega)
      | exact hgD hfD
  · obtain ⟨f, hfD, x, hx⟩ := hcov (2 ^ 8)
    have hfC := hsub hfD
    simp only [Cv, Finset.mem_insert, Finset.mem_singleton] at hfC
    rcases hfC with rfl | rfl | rfl | rfl | rfl <;> first
      | (rw [evalP] at hx; have := valeq _ _ _ (by norm_num) x hx; push_cast at this; omega)
      | exact hgD hfD

theorem degchange (n : ℕ) (s α β γ δ : ℚ_[2]) (hs : s ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    (C γ * (C s * X ^ n).comp (C α * X + C β) + C δ).natDegree = n := by
  rw [natDegree_add_C, natDegree_C_mul hγ, natDegree_comp, natDegree_C_mul_X_pow n s hs,
    natDegree_linear hα, mul_one]

theorem natDegP (j d : ℕ) : (P j d).natDegree = d :=
  natDegree_C_mul_X_pow d _ (pow_ne_zero _ two_ne_zero)

end OMA.W223

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_112458.main) := by
  intro h
  obtain ⟨n, -, S, hS, h1, -⟩ := h 2 OMA.W223.Cv OMA.W223.minimal
  have deg : ∀ j d, OMA.W223.P j d ∈ OMA.W223.Cv → d = n := by
    intro j d hm
    obtain ⟨s, hsS, α, β, γ, δ, hα, hγ, he⟩ := h1 _ hm
    have := congrArg Polynomial.natDegree he
    rw [OMA.W223.natDegP, OMA.W223.degchange n s α β γ δ (hS.1 s hsS) hα hγ] at this
    exact this
  have a := deg 0 3 (by simp [OMA.W223.Cv])
  have b := deg 2 9 (by simp [OMA.W223.Cv])
  omega
