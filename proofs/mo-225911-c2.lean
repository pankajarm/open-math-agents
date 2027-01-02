import OMAStatements.S_mo_225911_c2
import Mathlib

namespace LovaszTensor225911

open OMA.S_mo_225911_c2

/-- Tensor power of a family of vectors. -/
noncomputable def tens {V : Type} {n k : ℕ} (u : V → EuclideanSpace ℝ (Fin n)) (p : Fin k → V) :
    EuclideanSpace ℝ (Fin k → Fin n) :=
  WithLp.toLp 2 (fun a => ∏ t, u (p t) (a t))

lemma inner_tens {V : Type} {n k : ℕ} (u : V → EuclideanSpace ℝ (Fin n)) (p q : Fin k → V) :
    inner ℝ (tens u p) (tens u q) = ∏ t, inner ℝ (u (p t)) (u (q t)) := by
  simp only [tens, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.prod_mul_distrib]

lemma inner_tens_single {n k : ℕ} (c : EuclideanSpace ℝ (Fin n)) (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    inner ℝ (WithLp.toLp 2 (fun a : Fin k → Fin n => ∏ t, c (a t)) : EuclideanSpace ℝ (Fin k → Fin n))
      (WithLp.toLp 2 (fun a => ∏ t, v t (a t))) = ∏ t, inner ℝ c (v t) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.prod_mul_distrib]

end LovaszTensor225911

open OMA.S_mo_225911_c2 LovaszTensor225911 in
theorem OMA.solution : type_of% @OMA.S_mo_225911_c2.main := by
  intro V G n u c hu hc k
  -- the tensor power representation
  have hrep : IsOrthoRep (strongPow G k) (tens (k := k) u) := by
    refine ⟨fun p => ?_, fun p q hpq hadj => ?_⟩
    · have h := inner_tens u p p
      simp only [real_inner_self_eq_norm_sq, hu.1, one_pow, Finset.prod_const_one] at h
      nlinarith [norm_nonneg (tens (k := k) u p)]
    · rw [inner_tens]
      have : ∃ t, p t ≠ q t ∧ ¬ G.Adj (p t) (q t) := by
        by_contra h
        push Not at h
        apply hadj
        show p ≠ q ∧ ∀ t, p t = q t ∨ G.Adj (p t) (q t)
        exact ⟨hpq, fun t => by
          by_cases e : p t = q t
          · exact Or.inl e
          · exact Or.inr (h t e)⟩
      obtain ⟨t, ht, ht'⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ t) (hu.2 _ _ ht ht')
  let d : EuclideanSpace ℝ (Fin k → Fin n) := WithLp.toLp 2 (fun a : Fin k → Fin n => ∏ t, c (a t))
  have hdd : ‖d‖ ^ 2 = 1 := by
    have h := inner_tens_single (k := k) c (fun _ => c)
    simp only [real_inner_self_eq_norm_sq, hc, one_pow, Finset.prod_const_one] at h
    exact h
  have hd : ‖d‖ = 1 := by
    nlinarith [norm_nonneg d]
  have hdw : ∀ p, inner ℝ d (tens u p) = ∏ t, inner ℝ c (u (p t)) := fun p =>
    inner_tens_single c (fun t => u (p t))
  refine ⟨⟨tens u, d, hrep, hd, hdw⟩, ?_⟩
  intro m hm hmu S hS
  -- the vectors on S are orthonormal
  have hon : Orthonormal ℝ (fun x : S => tens (k := k) u x.1) := by
    refine ⟨fun x => hrep.1 _, fun x y hxy => ?_⟩
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    exact hrep.2 _ _ hne (hS _ x.2 _ y.2)
  have hb := hon.sum_inner_products_le (x := d) (s := Finset.univ)
  rw [hd, one_pow] at hb
  have hterm : ∀ x : S, m ^ k ≤ ‖inner ℝ (tens (k := k) u x.1) d‖ ^ 2 := by
    intro x
    rw [real_inner_comm, hdw, Real.norm_eq_abs, sq_abs, ← Finset.prod_pow]
    calc m ^ k = ∏ _t : Fin k, m := by simp
      _ ≤ ∏ t, inner ℝ c (u (x.1 t)) ^ 2 :=
        Finset.prod_le_prod (fun _ _ => hm.le) (fun t _ => hmu _)
  have hsum : (S.card : ℝ) * m ^ k ≤ ∑ x : S, ‖inner ℝ (tens (k := k) u x.1) d‖ ^ 2 := by
    calc (S.card : ℝ) * m ^ k = ∑ _x : S, m ^ k := by simp
      _ ≤ _ := Finset.sum_le_sum fun x _ => hterm x
  linarith
