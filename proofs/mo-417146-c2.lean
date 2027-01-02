import OMAStatements.S_mo_417146_c2
import Mathlib

namespace K67w7_417146
open OMA.S_mo_417146_c2

variable {n : ℕ}

private noncomputable def bump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨1 / 4, 1 / 3, by norm_num, by norm_num⟩

private noncomputable def pt {m : ℕ} (j : Fin n → Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => ((j i : ℕ) : ℝ)

private lemma pt_sep {m : ℕ} {i j : Fin n → Fin m} (h : i ≠ j) : 1 ≤ ‖pt i - pt j‖ := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h
  refine le_trans ?_ (PiLp.norm_apply_le (pt i - pt j) l)
  have h1 : ((i l : ℕ) : ℤ) - ((j l : ℕ) : ℤ) ≠ 0 := by
    intro h0; exact hl (Fin.ext (by omega))
  have h2 := Int.one_le_abs h1
  have h3 : (1 : ℝ) ≤ |((((i l : ℕ) : ℤ) - ((j l : ℕ) : ℤ) : ℤ) : ℝ)| := by exact_mod_cast h2
  simpa [pt, Real.norm_eq_abs] using h3

private noncomputable def fam (a : ℝ) {m : ℕ} (S : Finset (Fin n → Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j ∈ S, a • bump n ((m : ℝ) • x - pt j)

private lemma piece_smooth (a : ℝ) {m : ℕ} (j : Fin n → Fin m) (N : ℕ∞) :
    ContDiff ℝ N (fun x => a • bump n ((m : ℝ) • x - pt j)) := by
  have h : ContDiff ℝ N (bump n) := (bump n).contDiff
  exact (h.comp ((contDiff_const_smul _).sub contDiff_const)).const_smul a

private lemma piece_deriv (a : ℝ) {m : ℕ} (j : Fin n → Fin m) (i : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ i (fun x => a • bump n ((m : ℝ) • x - pt j)) x =
      a • ((m : ℝ) ^ i • iteratedFDeriv ℝ i (bump n) ((m : ℝ) • x - pt j)) := by
  have h : ContDiff ℝ i (bump n) := (bump n).contDiff
  have h1 : ContDiff ℝ i (fun y => bump n (y - pt j)) := h.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ i (fun x => bump n ((m : ℝ) • x - pt j)) :=
    h.comp ((contDiff_const_smul _).sub contDiff_const)
  rw [iteratedFDeriv_const_smul_apply' h2.contDiffAt]
  congr 1
  have h3 := congrFun (iteratedFDeriv_comp_const_smul (m : ℝ) h1) x
  rw [h3, iteratedFDeriv_comp_sub]

private lemma fam_bound (k : ℕ) {M a : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hb : ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i (bump n) x‖ ≤ M) {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin n → Fin m)) (i : ℕ) (hi : i ≤ k + 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ i (fam a S) x‖ ≤ a * ((m : ℝ) ^ (k + 1) * M) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hE : iteratedFDeriv ℝ i (fam a S) x =
      ∑ j ∈ S, a • ((m : ℝ) ^ i • iteratedFDeriv ℝ i (bump n) ((m : ℝ) • x - pt j)) := by
    rw [show fam a S = fun x => ∑ j ∈ S, a • bump n ((m : ℝ) • x - pt j) from rfl,
      iteratedFDeriv_fun_sum_apply fun j _ => (piece_smooth a j i).contDiffAt]
    exact Finset.sum_congr rfl fun j _ => piece_deriv a j i x
  have hz : ∀ j : Fin n → Fin m, iteratedFDeriv ℝ i (bump n) ((m : ℝ) • x - pt j) ≠ 0 →
      ‖(m : ℝ) • x - pt j‖ ≤ 1 / 3 := by
    intro j hj
    have := support_iteratedFDeriv_subset i hj
    rw [(bump n).tsupport_eq] at this
    simpa [bump] using this
  have hR : 0 ≤ a * ((m : ℝ) ^ (k + 1) * M) := by positivity
  rw [hE]
  by_cases h : ∃ j ∈ S, iteratedFDeriv ℝ i (bump n) ((m : ℝ) • x - pt j) ≠ 0
  · obtain ⟨j, hjS, hj⟩ := h
    rw [Finset.sum_eq_single_of_mem j hjS]
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg (by positivity)]
      gcongr
      exact hb i hi _
    · intro l _ hl
      by_contra h0
      have h1 : iteratedFDeriv ℝ i (bump n) ((m : ℝ) • x - pt l) ≠ 0 := by
        intro h; exact h0 (by rw [h, smul_zero, smul_zero])
      have h2 := pt_sep hl
      have h3 : pt l - pt j = ((m : ℝ) • x - pt j) - ((m : ℝ) • x - pt l) := by abel
      rw [h3] at h2
      have := (norm_sub_le ((m : ℝ) • x - pt j) ((m : ℝ) • x - pt l)).trans (add_le_add (hz j hj) (hz l h1))
      linarith
  · push Not at h
    rw [Finset.sum_eq_zero fun j hj => by rw [h j hj, smul_zero, smul_zero], norm_zero]
    exact hR

private lemma fam_mem (k : ℕ) {M a : ℝ} (L : NNReal) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hb : ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i (bump n) x‖ ≤ M) {m : ℕ} (hm : 1 ≤ m)
    (hL : a * ((m : ℝ) ^ (k + 1) * M) ≤ L) (S : Finset (Fin n → Fin m)) :
    fam a S ∈ smoothBall n k L := by
  have hs : ∀ N : ℕ∞, ContDiff ℝ N (fam (n := n) a S) := fun N =>
    ContDiff.sum fun j _ => piece_smooth a j N
  refine ⟨hs k, fun i hi x => (fam_bound k ha hM hb hm S i (by omega) x).trans hL, ?_⟩
  refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) ?_ ?_
  · exact (hs ((k + 1 : ℕ) : ℕ∞)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  · intro x
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_fderiv_iteratedFDeriv]
    exact (fam_bound k ha hM hb hm S (k + 1) le_rfl x).trans hL

private lemma fam_pt (a : ℝ) {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin n → Fin m)) (j : Fin n → Fin m) :
    fam a S ((m : ℝ)⁻¹ • pt j) = if j ∈ S then a else 0 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hval : ∀ l, a • bump n ((m : ℝ) • (m : ℝ)⁻¹ • pt j - pt l) = if j = l then a else 0 := by
    intro l
    rw [smul_inv_smul₀ hm']
    split_ifs with h
    · subst h
      rw [sub_self, (bump n).one_of_mem_closedBall (by simp [bump])]; simp
    · rw [(bump n).zero_of_le_dist, smul_zero]
      rw [dist_zero_right]
      exact le_trans (by norm_num [bump]) (pt_sep h)
  rw [fam, Finset.sum_congr rfl fun l _ => hval l, Finset.sum_ite_eq]

private lemma bump_bound (n k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i (bump n) x‖ ≤ M := by
  have h : ∀ i : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i (bump n) x‖ ≤ C := fun i => by
    have hc : ContDiff ℝ i (bump n) := (bump n).contDiff
    exact (hc.continuous_iteratedFDeriv le_rfl).bounded_above_of_compact_support
      ((bump n).hasCompactSupport.iteratedFDeriv i)
  choose C hC using h
  refine ⟨1 + ∑ i ∈ Finset.range (k + 2), |C i|, by positivity, fun i hi x => (hC i x).trans ?_⟩
  have := Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _)
    (Finset.mem_range.2 (show i < k + 2 by omega))
  have h2 := le_abs_self (C i)
  linarith

private lemma count (k : ℕ) {M a ε : ℝ} (L : NNReal) (ha : 2 * ε < a) (hε : 0 < ε) (hM : 0 ≤ M)
    (hb : ∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i (bump n) x‖ ≤ M) {m : ℕ} (hm : 1 ≤ m)
    (hL : a * ((m : ℝ) ^ (k + 1) * M) ≤ L) (T : Finset (EuclideanSpace ℝ (Fin n) → ℝ))
    (hT : IsNetOnCube (smoothBall n k L) ε T) : 2 ^ (m ^ n) ≤ T.card := by
  have ha0 : 0 ≤ a := by linarith
  have h := fun S : Finset (Fin n → Fin m) => hT _ (fam_mem k L ha0 hM hb hm hL S)
  choose G hG hGd using h
  have hinj : Function.Injective G := by
    intro S S' hSS
    ext j
    have hx : ∀ i, ((m : ℝ)⁻¹ • pt j) i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      have h1 : ((j i : ℕ) : ℝ) ≤ m := by exact_mod_cast (j i).2.le
      have h2 : (0 : ℝ) < m := by exact_mod_cast hm
      have h3 : ((m : ℝ)⁻¹ • pt j) i = (j i : ℕ) / (m : ℝ) := by simp [pt, div_eq_inv_mul]
      rw [h3]
      exact ⟨by positivity, (div_le_one h2).2 h1⟩
    have h1 := hGd S _ hx
    have h2 := hGd S' _ hx
    rw [← hSS] at h2
    rw [fam_pt a hm] at h1 h2
    rw [abs_le] at h1 h2
    by_cases hj : j ∈ S <;> by_cases hj' : j ∈ S' <;> simp only [hj, hj', if_true, if_false] at h1 h2 ⊢
    · linarith
    · linarith
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := T) G (fun S _ => hG S) hinj.injOn
  simpa using this

end K67w7_417146

open OMA.S_mo_417146_c2 K67w7_417146 in
theorem OMA.solution : type_of% @OMA.S_mo_417146_c2.main := by
  intro n k L hL
  obtain ⟨M, hM, hb⟩ := bump_bound n k
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hk : (0 : ℝ) < k + 1 := by positivity
  set A : ℝ := L / (4 * M) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨(A ^ (1 / ((k : ℝ) + 1)) / 2) ^ n, A, by positivity, hA0, ?_⟩
  intro ε hε hεA T hT
  set y : ℝ := (A / ε) ^ (1 / ((k : ℝ) + 1)) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow ((one_le_div hε).2 hεA.le) (by positivity)
  have hyk : y ^ (k + 1) = A / ε := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    rw [one_div_mul_cancel hk.ne', Real.rpow_one]
  set m := ⌊y⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.one_le_floor_iff _ |>.2 hy1
  have hmy : (m : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hmy2 : y / 2 ≤ m := by
    have := Nat.lt_floor_add_one y
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    rw [← hm] at this
    linarith
  have hmp : (0 : ℝ) < (m : ℝ) ^ (k + 1) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    positivity
  have hcard := count (a := L / ((m : ℝ) ^ (k + 1) * M)) k L (by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : (m : ℝ) ^ (k + 1) ≤ A / ε := by
        rw [← hyk]; exact pow_le_pow_left₀ (by positivity) hmy _
      calc 2 * ε * ((m : ℝ) ^ (k + 1) * M) ≤ 2 * ε * (A / ε * M) := by gcongr
        _ = L / 2 := by rw [hA]; field_simp; ring
        _ < L := by linarith) hε hM.le hb hm1
    (by rw [div_mul_cancel₀ _ (by positivity)]) T hT
  have hexp : (A ^ (1 / ((k : ℝ) + 1)) / 2) ^ n * ε ^ (-(n : ℝ) / (k + 1)) = (y / 2) ^ n := by
    have h1 : ε ^ (-(n : ℝ) / (k + 1)) = ((ε ^ (1 / ((k : ℝ) + 1)))⁻¹) ^ n := by
      rw [← Real.rpow_neg hε.le, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
      congr 1; ring
    rw [h1, ← mul_pow, hy, Real.div_rpow hA0.le hε.le]
    congr 1; ring
  rw [hexp]
  calc (2 : ℝ) ^ ((y / 2) ^ n) ≤ (2 : ℝ) ^ ((m : ℝ) ^ n) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact pow_le_pow_left₀ (by positivity) hmy2 _
    _ = ((2 ^ (m ^ n) : ℕ) : ℝ) := by
        rw [← Nat.cast_pow, Real.rpow_natCast]; push_cast; rfl
    _ ≤ T.card := by exact_mod_cast hcard
