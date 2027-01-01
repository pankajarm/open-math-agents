import OMAStatements.S_mo_128653_c2
import Mathlib

namespace RI128653

open OMA.S_mo_128653_c2

/-- Small real numbers that are linearly independent over the rationals, indexed by the integers. -/
lemma exists_small : ∃ c : ℤ → ℝ, LinearIndependent ℚ c ∧ ∀ m, |c m| ≤ 1 / 2 := by
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex ℚ ℝ) := by
    rw [Cardinal.infinite_iff, B.mk_eq_rank'', Real.rank_rat_real]
    exact Cardinal.aleph0_le_continuum
  let j : ℤ ↪ Module.Basis.ofVectorSpaceIndex ℚ ℝ :=
    (Equiv.intEquivNat.toEmbedding).trans (Infinite.natEmbedding _)
  have hv : LinearIndependent ℚ (fun m => B (j m)) := B.linearIndependent.comp j j.injective
  have hN : ∀ m, ∃ N : ℕ, 2 * |B (j m)| + 1 < N := fun m => exists_nat_gt _
  choose N hN using hN
  have hp : ∀ m, (0 : ℝ) < N m := fun m => by linarith [hN m, abs_nonneg (B (j m))]
  have hq : ∀ m, ((N m : ℚ)⁻¹) ≠ 0 := fun m => inv_ne_zero (by
    have := hp m; exact_mod_cast this.ne')
  refine ⟨_, hv.units_smul (fun m => Units.mk0 _ (hq m)), fun m => ?_⟩
  show |((N m : ℚ)⁻¹) • B (j m)| ≤ 1 / 2
  rw [Rat.smul_def, abs_mul]
  push_cast
  rw [abs_of_pos (inv_pos.2 (hp m)), inv_mul_le_iff₀ (hp m)]
  linarith [hN m]

lemma reach {V : Set Plane} (G : SimpleGraph V) {u v : V} (h : G.Reachable u v) :
    (v : Plane) 0 - (u : Plane) 0 ∈ Submodule.span ℚ ((fun d : Plane => d 0) '' edgeVectors G) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => simp
  | @cons a b c hab _ ih =>
    have h1 : (b : Plane) 0 - (a : Plane) 0 ∈
        Submodule.span ℚ ((fun d : Plane => d 0) '' edgeVectors G) :=
      Submodule.subset_span ⟨(b : Plane) - a, ⟨a, b, hab, rfl⟩, by simp⟩
    have := add_mem ih h1
    simpa using this

lemma abs_le_dist (x y : Plane) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) i

end RI128653

open RI128653 OMA.S_mo_128653_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_128653_c2.main := by
  obtain ⟨c, hc, hs⟩ := exists_small
  let P : ℤ → ℤ → Plane := fun m n => !₂[2 * (m : ℝ) + c m, 2 * (n : ℝ)]
  refine ⟨{x | ∃ m n, x = P m n}, ⟨?_, 4, fun x => ?_⟩, fun V G hG hV hfin => ?_⟩
  · rintro _ ⟨m, n, rfl⟩ _ ⟨m', n', rfl⟩ hne
    by_cases hn : n = n'
    · have hm : m ≠ m' := fun h => hne (by rw [h, hn])
      refine le_trans ?_ (abs_le_dist _ _ 0)
      have h1 : (1 : ℝ) ≤ |(m : ℝ) - m'| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hm)
      have h2 := abs_le.1 (hs m); have h3 := abs_le.1 (hs m')
      simp only [P, PiLp.toLp_apply, Matrix.cons_val_zero]
      rcases le_abs'.1 h1 with h | h
      · rw [le_abs']; left; linarith [h2.2, h3.1]
      · rw [le_abs']; right; linarith [h2.1, h3.2]
    · refine le_trans ?_ (abs_le_dist _ _ 1)
      have h1 : (1 : ℝ) ≤ |(n : ℝ) - n'| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hn)
      show 1 ≤ |2 * (n : ℝ) - 2 * (n' : ℝ)|
      rw [← mul_sub, abs_mul, abs_two]; linarith
  · refine ⟨P ⌊x 0 / 2⌋ ⌊x 1 / 2⌋, ⟨_, _, rfl⟩, ?_⟩
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_left (by norm_num)]
    have a1 := Int.floor_le (x 0 / 2); have a2 := Int.lt_floor_add_one (x 0 / 2)
    have b1 := Int.floor_le (x 1 / 2); have b2 := Int.lt_floor_add_one (x 1 / 2)
    have h2 := abs_le.1 (hs ⌊x 0 / 2⌋)
    simp only [Fin.sum_univ_two, P, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs]
    have e1 : (x 0 - (2 * (⌊x 0 / 2⌋ : ℝ) + c ⌊x 0 / 2⌋)) ^ 2 ≤ (5 / 2) ^ 2 :=
      sq_le_sq' (by linarith [h2.2]) (by linarith [h2.1])
    have e2 : (x 1 - 2 * (⌊x 1 / 2⌋ : ℝ)) ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith) (by linarith)
    linarith
  · let F : Set ℝ := (fun d : Plane => d 0) '' edgeVectors G ∪ {1, c 0}
    have hF : F.Finite := (hfin.image _).union (Set.toFinite _)
    have hsub : Set.range c ⊆ Submodule.span ℚ F := by
      rintro _ ⟨m, rfl⟩
      have h1 := Submodule.span_mono (Set.subset_union_left (t := {1, c 0}))
        (reach G (hG.preconnected ⟨P 0 0, hV ⟨0, 0, rfl⟩⟩ ⟨P m 0, hV ⟨m, 0, rfl⟩⟩))
      have h2 : (1 : ℝ) ∈ Submodule.span ℚ F := Submodule.subset_span (Or.inr (by simp))
      have h3 : c 0 ∈ Submodule.span ℚ F := Submodule.subset_span (Or.inr (by simp))
      have h4 := sub_mem (add_mem h1 h3) (Submodule.smul_mem _ (2 * (m : ℚ)) h2)
      have e : c m = (P m 0) 0 - (P 0 0) 0 + c 0 - (2 * (m : ℚ)) • (1 : ℝ) := by
        simp [P, Rat.smul_def]
      rw [e]; exact h4
    have : Finite F := hF
    have := LinearIndependent.finite_of_le_span_finite c hc F hsub
    exact not_finite ℤ
