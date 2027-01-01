import OMAStatements.S_mo_44799_c2
import Mathlib

namespace W12b
open OMA.S_mo_44799_c2

variable {k : Type} [Field k]

lemma std_eq_alt {r n : ℕ} (x : Fin r → Matrix (Fin n) (Fin n) k) :
    stdPoly x = (MultilinearMap.mkPiAlgebraFin k r (Matrix (Fin n) (Fin n) k)).alternatization x := by
  rw [MultilinearMap.alternatization_apply]
  unfold stdPoly
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply, Units.smul_def]

lemma std_big {r : ℕ} (hr : 4 < r) (x : Fin r → Matrix (Fin 2) (Fin 2) k) : stdPoly x = 0 := by
  rw [std_eq_alt]
  apply AlternatingMap.map_linearDependent
  intro h
  have := h.fintype_card_le_finrank
  simp [Module.finrank_matrix] at this
  omega

lemma sum_perm {M : Type} [AddCommMonoid M] {n : ℕ} (F : Equiv.Perm (Fin (n + 1)) → M) :
    ∑ σ, F σ = ∑ p : Fin (n + 1), ∑ e : Equiv.Perm (Fin n), F (Equiv.Perm.decomposeFin.symm (p, e)) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]

lemma std_two {R : Type} [Ring R] (x : Fin 2 → R) : stdPoly x = x 0 * x 1 - x 1 * x 0 := by
  unfold stdPoly
  simp [sum_perm, Fin.sum_univ_succ, List.ofFn_succ, Equiv.Perm.decomposeFin.symm_sign, sub_eq_add_neg]

set_option maxRecDepth 20000 in
lemma std_four (x : Fin 4 → Matrix (Fin 2) (Fin 2) k) : stdPoly x = 0 := by
  unfold stdPoly
  have d2 (p : Fin 4) (e : Equiv.Perm (Fin 3)) :
      Equiv.Perm.decomposeFin.symm (p, e) (2 : Fin 4) = Equiv.swap 0 p (e 1).succ :=
    Equiv.Perm.decomposeFin_symm_apply_succ e p 1
  have d3 (p : Fin 4) (e : Equiv.Perm (Fin 3)) :
      Equiv.Perm.decomposeFin.symm (p, e) (3 : Fin 4) = Equiv.swap 0 p (e 2).succ :=
    Equiv.Perm.decomposeFin_symm_apply_succ e p 2
  have d4 (p : Fin 3) (e : Equiv.Perm (Fin 2)) :
      Equiv.Perm.decomposeFin.symm (p, e) (2 : Fin 3) = Equiv.swap 0 p (e 1).succ :=
    Equiv.Perm.decomposeFin_symm_apply_succ e p 1
  have s7 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have s8 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have e2 : (Fin.succ 1 : Fin 4) = 2 := rfl
  have e3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  have s1 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have s2 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  have s3 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
  have s4 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
  have s5 : Equiv.swap (0 : Fin 4) 3 1 = 1 := by decide
  have s6 : Equiv.swap (0 : Fin 4) 3 2 = 2 := by decide
  simp [sum_perm, Fin.sum_univ_succ, List.ofFn_succ, Equiv.Perm.decomposeFin.symm_sign,
    d2, d3, d4, s7, s8, e2, e3, s1, s2, s3, s4, s5, s6]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> ring

lemma cross (a b c : k) : ∃ p q x r s y : k, p * s - q * r = a ∧ x * r - y * p = b ∧ q * y - s * x = c := by
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · exact ⟨1, 0, 0, 0, a, 0, by simp, by simp [hb], by simp [hc]⟩
    · exact ⟨-b, c, 0, -a / c, 0, 1, by field_simp; ring, by ring, by ring⟩
  · exact ⟨-b, c, 0, 0, -a / b, 1, by field_simp; ring, by ring, by ring⟩

lemma image_one : image k 2 1 = {M | M.trace = 0} := by
  ext M
  constructor
  · rintro ⟨x, rfl⟩
    change (stdPoly x).trace = 0
    rw [std_two (x : Fin 2 → _), Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  · intro h
    have h : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace_fin_two] using h
    obtain ⟨p, q, x, r, s, y, h1, h2, h3⟩ := cross (M 0 0) (M 0 1) (M 1 0)
    refine ⟨![!![x, p; q, 0], !![y, r; s, 0]], ?_⟩
    change stdPoly (r := 2) _ = M
    rw [std_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination -h1 - h

lemma image_two {p : ℕ} (hp : 2 ≤ p) : image k 2 p = {0} := by
  have hz : ∀ x : Fin (2 * p) → Matrix (Fin 2) (Fin 2) k, stdPoly x = 0 := by
    rcases hp.eq_or_lt with h | h
    · subst h; exact std_four
    · exact std_big (by omega)
  unfold image
  simp only [hz, Set.range_const]

end W12b

open OMA.S_mo_44799_c2 W12b in
theorem OMA.solution : type_of% @OMA.S_mo_44799_c2.main := by
  intro k _
  refine ⟨image_one, fun p hp => image_two hp, fun p hp => ?_⟩
  rw [image_two (by omega : 2 ≤ p + 1)]
  rcases hp.eq_or_lt with h | h
  · subst h; rw [image_one]; simp
  · rw [image_two h]
