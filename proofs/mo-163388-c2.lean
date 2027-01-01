import OMAStatements.S_mo_163388_c2
import Mathlib

namespace W163388
open MeasureTheory OMA.S_mo_163388_c2

lemma herm {n : ℕ} (v : ZMod n → ℝ) : (hamiltonian v).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h; simp [hamiltonian]
  · simp [hamiltonian, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h), add_comm]

lemma act {n : ℕ} [NeZero n] (v w : ZMod n → ℝ) (i : ZMod n) :
    (hamiltonian v).mulVec w i = w (i + 1) + w (i - 1) + v i * w i := by
  rw [hamiltonian, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
  simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib,
      show ∀ j : ZMod n, j + 1 = i ↔ j = i - 1 from fun j => eq_sub_iff_add_eq.symm]

lemma uniq {n : ℕ} [NeZero n] (v w : ZMod n → ℝ) (c : ℝ) (h : (hamiltonian v).mulVec w = c • w)
    (h0 : w 0 = 0) (h1 : w 1 = 0) : w = 0 := by
  have key : ∀ k : ℕ, w (k : ZMod n) = 0 ∧ w ((k : ZMod n) + 1) = 0 := by
    intro k
    induction k with
    | zero => simp [h0, h1]
    | succ k ih =>
      have e := congrFun h ((k : ZMod n) + 1)
      rw [act] at e
      simp only [add_sub_cancel_right, ih.1, ih.2, Pi.smul_apply, smul_zero, mul_zero, add_zero] at e
      push_cast
      exact ⟨ih.2, e⟩
  ext i
  have := (key i.val).1
  rwa [ZMod.natCast_zmod_val] at this

lemma mult {n : ℕ} [NeZero n] (v : ZMod n → ℝ) (c : ℝ) :
    (hamiltonian v).charpoly.roots.count c ≤ 2 := by
  classical
  have hA := herm v
  have e : (hamiltonian v).charpoly.roots.count c
      = Fintype.card {i // hA.eigenvalues i = c} := by
    rw [hA.roots_charpoly_eq_eigenvalues, Multiset.count_map, Fintype.card_subtype, Finset.card_def,
      Finset.filter_val]
    congr 1
    apply Multiset.filter_congr
    intro i _
    simp [eq_comm]
  rw [e]
  let b := hA.eigenvectorBasis
  let t : {i // hA.eigenvalues i = c} → ℝ × ℝ := fun i => (b i 0, b i 1)
  have li : LinearIndependent ℝ t := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hb : LinearIndependent ℝ (fun i : {i // hA.eigenvalues i = c} => b i) :=
      b.orthonormal.linearIndependent.comp _ Subtype.val_injective
    refine Fintype.linearIndependent_iff.1 hb g ?_
    set w := ∑ i, g i • b i.1 with hw
    have hwj : ∀ j, w j = ∑ i, g i * b i.1 j := by intro j; simp [hw]
    have h0 := congrArg Prod.fst hg
    have h1 := congrArg Prod.snd hg
    simp only [t, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h0 h1
    have hf : (hamiltonian v).mulVec (fun j => w j) = c • (fun j => w j) := by
      have hz : (fun j => w j) = ∑ i : {i // hA.eigenvalues i = c}, g i • (fun j => b i.1 j) := by
        ext j; simp [hwj]
      rw [hz, Matrix.mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hA.mulVec_eigenvectorBasis i.1
      rw [i.2] at this
      rw [Matrix.mulVec_smul, smul_comm c]
      exact congrArg (g i • ·) this
    have := uniq v (fun j => w j) c hf (by rw [hwj]; exact h0) (by rw [hwj]; exact h1)
    ext j; exact congrFun this j
  simpa using li.fintype_card_le_finrank

lemma bound (n : ℕ+) (v : ZMod (n : ℕ) → ℝ) (E : ℝ) (K : Set ℝ) :
    count n v E K ≤ 2 * (window n v E K).toFinset.card := by
  classical
  rw [count, ← Multiset.toFinset_sum_count_eq, mul_comm]
  apply Finset.sum_le_card_nsmul
  intro x _
  refine le_trans ?_ (mult v x)
  exact Multiset.count_le_of_le _ (Multiset.filter_le _ _)

lemma bound2 (n : ℕ+) (v : ZMod (n : ℕ) → ℝ) (E : ℝ) (K : Set ℝ) (hK : K.Finite) :
    count n v E K ≤ 2 * K.ncard := by
  classical
  refine (bound n v E K).trans (Nat.mul_le_mul_left 2 ?_)
  rw [Set.ncard_eq_toFinset_card K hK]
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  apply Finset.card_le_card_of_injOn (fun x => ((n : ℕ) : ℝ) * (x - E))
  · intro x hx
    simp only [window, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_filter] at hx
    simpa using hx.2
  · intro x _ y _ h
    have := mul_left_cancel₀ hn h
    linarith

lemma cp : (hamiltonian (n := 3) (fun _ => 0)).charpoly
    = (Polynomial.X - Polynomial.C (-1)) ^ 2 * (Polynomial.X - Polynomial.C 2) := by
  have h : hamiltonian (n := 3) (fun _ => 0) = (!![0, 1, 1; 1, 0, 1; 1, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    have h3 : ∀ i j : ZMod 3, (if i + 1 = j then (1 : ℕ) else 0) + (if j + 1 = i then 1 else 0)
        = (!![0, 1, 1; 1, 0, 1; 1, 1, 0] : Matrix (Fin 3) (Fin 3) ℕ) i j := by
      change ∀ i j : Fin 3, (if i + 1 = j then (1 : ℕ) else 0) + (if j + 1 = i then 1 else 0)
        = (!![0, 1, 1; 1, 0, 1; 1, 1, 0] : Matrix (Fin 3) (Fin 3) ℕ) i j
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    have h4 := congrArg (Nat.cast : ℕ → ℝ) (h3 i j)
    have h5 : hamiltonian (n := 3) (fun _ => 0) i j
      = (if i + 1 = j then (1 : ℝ) else 0) + (if j + 1 = i then (1 : ℝ) else 0) := by
      simp [hamiltonian]
    rw [h5]
    push_cast at h4
    rw [h4]
    clear h3 h4 h5
    change Fin 3 at i j
    fin_cases i <;> fin_cases j <;> simp
  have h' : (!![0, 1, 1; 1, 0, 1; 1, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ).charpoly
    = (Polynomial.X - Polynomial.C (-1)) ^ 2 * (Polynomial.X - Polynomial.C 2) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp
    have : (Polynomial.C (2:ℝ)) = 2 := rfl
    rw [this]
    ring
  exact (congrArg Matrix.charpoly h).trans h'

lemma sharp : count 3 (fun _ => 0) (-1) {0} = 2 := by
  classical
  have hr : (hamiltonian (n := ((3 : ℕ+) : ℕ)) (fun _ => 0)).charpoly.roots = {-1, -1, 2} := by
    refine (congrArg Polynomial.roots cp).trans ?_
    rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]
    rfl
  rw [count, window, hr]
  norm_num [Multiset.filter_cons, Multiset.filter_singleton]

end W163388

open W163388 MeasureTheory OMA.S_mo_163388_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_163388_c2.main := by
  refine ⟨bound, bound2, ?_, sharp⟩
  intro Ω _ μ _ V K hK p hp n E
  have h : ∀ ω, (OMA.S_mo_163388_c2.count n (fun i => V n i ω) E K : ℝ) ^ p ≤ (2 * (K.ncard : ℝ)) ^ p := fun ω =>
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast bound2 n _ E K hK) hp.le
  calc _ ≤ ∫ _ω, (2 * (K.ncard : ℝ)) ^ p ∂μ :=
        integral_mono_of_nonneg (.of_forall fun ω => by positivity) (integrable_const _) (.of_forall h)
    _ = _ := by simp
