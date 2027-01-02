import OMAStatements.S_mo_284277_c2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring

open OMA.S_mo_284277_c2 ComplexConjugate

namespace ProjectiveFrames

variable {n r : ℕ}

private lemma rotated (u : ℂ) (hu : Complex.normSq u = 1)
    (X Y : ArrayC n r) (i j : Fin r) :
    pairing (phase u X i) (phase u Y j) = pairing (X i) (Y j) := by
  unfold pairing phase
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [map_mul, show conj u * conj (X i k) * (u * Y j k) =
    (conj u * u) * (conj (X i k) * Y j k) by ring,
    ← Complex.normSq_eq_conj_mul_self, hu, Complex.ofReal_one, one_mul]

private lemma sym (X Y : ArrayC n r) : eucl X Y = eucl Y X := by
  simp only [eucl, pairing, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma add (X Y Z : ArrayC n r) :
    eucl (X + Y) Z = eucl X Z + eucl Y Z := by
  simp only [eucl, pairing, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib,
    Complex.add_re]

private lemma scale (a : ℝ) (X Y : ArrayC n r) :
    eucl (phase a X) Y = a * eucl X Y := by
  simp only [eucl, pairing, phase, Complex.re_sum, Finset.mul_sum, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma squares (X : ArrayC n r) :
    eucl X X = ∑ i, ∑ j, Complex.normSq (X i j) := by
  simp only [eucl, pairing, Complex.re_sum, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re]

private lemma positive (X : ArrayC n r) (h : X ≠ 0) : 0 < eucl X X := by
  have hw : ∃ i j, X i j ≠ 0 := by
    by_contra hn
    apply h
    funext i j
    exact Classical.byContradiction fun hne => hn ⟨i, j, hne⟩
  obtain ⟨i, j, hw⟩ := hw
  rw [squares]
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ =>
    Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨j, Finset.mem_univ _, Complex.normSq_pos.mpr hw⟩

end ProjectiveFrames

open ProjectiveFrames

theorem OMA.solution : type_of% @OMA.S_mo_284277_c2.main := by
  intro n r J hJ F hF
  obtain ⟨ha, hs, h⟩ := hJ F hF
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y
    unfold metric
    rw [sym X Y, sym (J F X) (J F Y)]
  · intro X Y Z
    unfold metric
    rw [ha, ProjectiveFrames.add, ProjectiveFrames.add]
    ring
  · intro a X Y
    unfold metric
    rw [hs, scale, scale, mul_add]
  · intro X hX
    refine add_pos_of_pos_of_nonneg (positive X hX) ?_
    rw [squares]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  · intro X Y hX hY
    constructor
    · unfold metric
      rw [(h X hX).2.1, (h Y hY).2.1,
        show eucl (-X) (-Y) = eucl X Y by simp [eucl, pairing], add_comm]
    · intro u hu
      refine ⟨fun i j => (rotated u hu F F i j).trans (hF i j), ?_, ?_⟩
      · simpa only [horizontal, rotated u hu] using hX
      · unfold metric
        rw [(h X hX).2.2 u hu, (h Y hY).2.2 u hu]
        simp only [eucl, rotated u hu]
