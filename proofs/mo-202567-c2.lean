import OMAStatements.S_mo_202567_c2
import Mathlib

namespace P5_202567

open OMA.S_mo_202567_c2
open Complex

theorem w2 : w ^ 2 = w - 1 := by
  have h : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  unfold w; push_cast
  linear_combination (I ^ 2 / 4) * h + (3 / 4) * I_sq
theorem sw : star w = 1 - w := by
  apply Complex.ext <;> simp [w] <;> norm_num
theorem nw : ‖w‖ = 1 := by
  have : w * star w = 1 := by rw [sw]; linear_combination -w2
  have h : ((‖w‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← this]; push_cast; exact (Complex.mul_conj' w).symm
  have h2 : ‖w‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg w]

def phases {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  Set.range fun p : Fin n × Fin n × Fin n × Fin n =>
    H p.1 p.2.1 * star (H p.1 p.2.2.1) * H p.2.2.2 p.2.2.1 * star (H p.2.2.2 p.2.1)

theorem uu {z : ℂ} (h : ‖z‖ = 1) : z * star z = 1 := by
  have := Complex.mul_conj' z
  rw [h] at this; simpa using this

theorem phases_eq {n : ℕ} {H H' : Matrix (Fin n) (Fin n) ℂ} (h : Equivalent H H') :
    phases H' ⊆ phases H := by
  obtain ⟨σ, τ, c, d, hc, hd, e⟩ := h
  rintro _ ⟨⟨i, j, l, k⟩, rfl⟩
  refine ⟨⟨σ i, τ j, τ l, σ k⟩, ?_⟩
  simp only [e, star_mul']
  have h1 := uu (hc i)
  have h2 := uu (hc k)
  have h3 := uu (hd j)
  have h4 := uu (hd l)
  calc _ = (c i * star (c i)) * (c k * star (c k)) * (d j * star (d j)) * (d l * star (d l)) *
      (H (σ i) (τ j) * star (H (σ i) (τ l)) * H (σ k) (τ l) * star (H (σ k) (τ j))) := by
        rw [h1, h2, h3, h4]; ring
    _ = _ := by ring

theorem had (a : ℂ) (ha : ‖a‖ = 1) : IsHadamard (petrescu a) := by
  have hs : ‖star a‖ = 1 := by rw [norm_star, ha]
  have e1 : a * star a = 1 := uu ha
  have w3 : w ^ 3 = -1 := by linear_combination (w + 1) * w2
  have w4 : w ^ 4 = -w := by linear_combination w * w3
  have w5 : w ^ 5 = 1 - w := by linear_combination w ^ 2 * w3 - w2
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [petrescu, nw, ha]
  · ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [petrescu, Fin.sum_univ_seven, Matrix.conjTranspose_apply, w3, w4, w5,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, star_mul', star_star, star_neg, star_sub, star_one, sw,
        smul_eq_mul, if_true, if_false, Fin.reduceEq, Nat.cast_ofNat, mul_one, one_mul, mul_zero] <;>
      ring_nf <;> simp only [w2] <;> ring_nf
    all_goals first
      | linear_combination 2 * e1
      | linear_combination (-2) * e1

theorem symm' {n : ℕ} {H H' : Matrix (Fin n) (Fin n) ℂ} (h : Equivalent H H') : Equivalent H' H := by
  obtain ⟨σ, τ, c, d, hc, hd, e⟩ := h
  refine ⟨σ⁻¹, τ⁻¹, fun i => star (c (σ⁻¹ i)), fun j => star (d (τ⁻¹ j)), fun i => by simp [hc],
    fun j => by simp [hd], fun i j => ?_⟩
  have s1 : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
  have s2 : τ (τ⁻¹ j) = j := τ.apply_symm_apply j
  rw [e, s1, s2]
  simp only
  linear_combination (-H i j * (d (τ⁻¹ j) * star (d (τ⁻¹ j)))) * uu (hc (σ⁻¹ i)) - H i j * uu (hd (τ⁻¹ j))

theorem finAux (a : ℂ) : {b : ℂ | ‖b‖ = 1 ∧ Equivalent (petrescu a) (petrescu b)}.Finite := by
  have hf : (phases (petrescu a)).Finite := Set.finite_range _
  have hw : w ≠ 0 := fun h => by have := nw; rw [h] at this; simp at this
  refine (hf.preimage (f := fun b => w * b) (mul_right_injective₀ hw).injOn).subset fun b hb => ?_
  refine phases_eq hb.2 ⟨⟨1, 1, 0, 0⟩, ?_⟩
  simp [petrescu]

theorem final :
    (∀ a : ℂ, ‖a‖ = 1 → IsHadamard (petrescu a)) ∧
    (∀ a : ℂ, {b : ℂ | ‖b‖ = 1 ∧ Equivalent (petrescu a) (petrescu b)}.Finite) ∧
    ∃ s : ℕ → ℂ, (∀ n, ‖s n‖ = 1) ∧ ∀ i j, i ≠ j → ¬ Equivalent (petrescu (s i)) (petrescu (s j)) := by
  have fin : ∀ a : ℂ, {b : ℂ | ‖b‖ = 1 ∧ Equivalent (petrescu a) (petrescu b)}.Finite := finAux
  refine ⟨had, fin, ?_⟩
  have inf : {b : ℂ | ‖b‖ = 1}.Infinite := by
    have : Infinite (Set.Icc (0:ℝ) 1) := (Set.Icc_infinite zero_lt_one).to_subtype
    refine Set.infinite_of_injective_forall_mem (f := fun t : Set.Icc (0:ℝ) 1 =>
      ((t : ℝ) : ℂ) + (√(1 - (t:ℝ) ^ 2) : ℝ) * I) (fun s t h => ?_) fun t => ?_
    · have := congrArg Complex.re h
      simpa [Subtype.ext_iff] using this
    · have h1 : 0 ≤ 1 - (t:ℝ) ^ 2 := by nlinarith [t.2.1, t.2.2]
      simp only [Set.mem_ofPred_eq]
      rw [Complex.norm_add_mul_I, Real.sq_sqrt h1]; simp
  obtain ⟨s, h1, h2⟩ := exists_seq_of_forall_finset_exists (fun a : ℂ => ‖a‖ = 1)
    (fun a b => ¬ Equivalent (petrescu a) (petrescu b)) (by
      intro S _
      obtain ⟨b, hb, hb'⟩ := (inf.sdiff (S.finite_toSet.biUnion fun a _ => fin a)).nonempty
      refine ⟨b, hb, fun a ha h => hb' ?_⟩
      exact Set.mem_biUnion ha ⟨hb, h⟩)
  refine ⟨s, h1, fun i j hij h => ?_⟩
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact h2 _ _ h' h
  · exact h2 _ _ h' (symm' h)

end P5_202567

theorem OMA.solution : type_of% @OMA.S_mo_202567_c2.main := P5_202567.final
