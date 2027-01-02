import OMAStatements.S_mo_236113_c2
import Mathlib

namespace OMA.W3x236113

open Polynomial

theorem quad_alg {K : Type} [Field K] [CharZero K] (a r1 r2 x1 x2 : K) (ha : a ≠ 0)
    (h1 : 1 + a * ((x1 - r1) + (x1 - r2)) = 0) (h2 : x1 + a * ((x1 - r1) * (x1 - r2)) = r1)
    (h3 : 1 + a * ((x2 - r1) + (x2 - r2)) = 0) (h4 : x2 + a * ((x2 - r1) * (x2 - r2)) = r2) :
    False := by
  by_cases h12 : r1 = r2
  · subst h12
    have hu : x1 - r1 ≠ 0 := by
      intro h
      rw [h] at h1
      simp at h1
    have e1 : (x1 - r1) * (1 + a * (x1 - r1)) = 0 := by linear_combination h2
    have e2 : 1 + a * (x1 - r1) = 0 := (mul_eq_zero.mp e1).resolve_left hu
    have : (1 : K) = 0 := by linear_combination 2 * e2 - h1
    exact one_ne_zero this
  · have hx : x1 = x2 := by
      have e : (2 * a) * (x1 - x2) = 0 := by linear_combination h1 - h3
      have h2a : (2 * a) ≠ 0 := mul_ne_zero two_ne_zero ha
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h2a)
    have h2' := h2
    rw [hx] at h2'
    exact h12 (h2'.symm.trans h4)

theorem triple_alg {K : Type} [Field K] [CharZero K] (a r x : K)
    (h1 : 1 + a * ((x - r) * (x - r) + (x - r) * (x - r) + (x - r) * (x - r)) = 0)
    (h2 : x + a * ((x - r) * ((x - r) * (x - r))) = r) : False := by
  have e : 2 * (x - r) = 0 := by linear_combination 3 * h2 - (x - r) * h1
  have hx : x - r = 0 := by
    rcases mul_eq_zero.mp e with h | h
    · exact absurd h two_ne_zero
    · exact h
  rw [hx] at h1
  simp at h1

theorem double_alg {K : Type} [Field K] [CharZero K] (a r s x y : K) (hrs : r ≠ s)
    (h1 : 1 + a * (2 * (x - r) * (x - s) + (x - r) ^ 2) = 0)
    (h2 : x + a * ((x - r) ^ 2 * (x - s)) = r)
    (h3 : 1 + a * (2 * (y - r) * (y - s) + (y - r) ^ 2) = 0)
    (h4 : y + a * ((y - r) ^ 2 * (y - s)) = s) : False := by
  have hu : x - r ≠ 0 := by
    intro h
    rw [h] at h1
    simp at h1
  have e1 : (x - r) * (1 + a * (x - r) * (x - s)) = 0 := by linear_combination h2
  have e2 : 1 + a * (x - r) * (x - s) = 0 := (mul_eq_zero.mp e1).resolve_left hu
  have e3 : a * (x - r) ^ 2 = 1 := by linear_combination h1 - 2 * e2
  have e4 : a * (x - r) * (s - r) = 2 := by linear_combination e3 - e2
  have e5 : a * (s - r) ^ 2 = 4 := by
    have : a * (a * (x - r) ^ 2) * (s - r) ^ 2 = 4 := by linear_combination (a * (x - r) * (s - r) + 2) * e4
    rw [e3] at this
    linear_combination this
  have e6 : (y - s) * (1 + a * (y - r) ^ 2) = 0 := by linear_combination h4
  have h5 : (5 : K) ≠ 0 := by exact_mod_cast (by norm_num : (5 : ℕ) ≠ 0)
  rcases mul_eq_zero.mp e6 with hy | hy
  · have hys : y = s := sub_eq_zero.mp hy
    subst hys
    apply h5
    linear_combination h3 - e5
  · have e7 : a * (y - r) * (s - r) = -1 := by linear_combination (3 * hy - h3) / 2
    have e8 : (a * (y - r) ^ 2) * (a * (s - r) ^ 2) = 1 := by
      linear_combination (a * (y - r) * (s - r) - 1) * e7
    apply h5
    linear_combination (a * (s - r) ^ 2) * hy - e8 - e5

theorem cubic_alg {K : Type} [Field K] [CharZero K] (a r1 r2 r3 x1 x2 x3 : K) (ha : a ≠ 0)
    (p1 : 1 + a * ((x1 - r2) * (x1 - r3) + (x1 - r1) * (x1 - r3) + (x1 - r1) * (x1 - r2)) = 0)
    (f1 : x1 + a * ((x1 - r1) * ((x1 - r2) * (x1 - r3))) = r1)
    (p2 : 1 + a * ((x2 - r2) * (x2 - r3) + (x2 - r1) * (x2 - r3) + (x2 - r1) * (x2 - r2)) = 0)
    (f2 : x2 + a * ((x2 - r1) * ((x2 - r2) * (x2 - r3))) = r2)
    (p3 : 1 + a * ((x3 - r2) * (x3 - r3) + (x3 - r1) * (x3 - r3) + (x3 - r1) * (x3 - r2)) = 0)
    (f3 : x3 + a * ((x3 - r1) * ((x3 - r2) * (x3 - r3))) = r3) : False := by
  by_cases h12 : r1 = r2
  · subst h12
    by_cases h13 : r1 = r3
    · subst h13
      exact triple_alg a r1 x1 p1 (by linear_combination f1)
    · exact double_alg a r1 r3 x1 x3 h13 (by linear_combination p1) (by linear_combination f1)
        (by linear_combination p3) (by linear_combination f3)
  · by_cases h13 : r1 = r3
    · subst h13
      exact double_alg a r1 r2 x1 x2 h12 (by linear_combination p1) (by linear_combination f1)
        (by linear_combination p2) (by linear_combination f2)
    · by_cases h23 : r2 = r3
      · subst h23
        exact double_alg a r2 r1 x2 x1 (Ne.symm h12) (by linear_combination p2)
          (by linear_combination f2) (by linear_combination p1) (by linear_combination f1)
      · have hx12 : x1 - x2 ≠ 0 := by
          intro h
          rw [sub_eq_zero] at h
          subst h
          exact h12 (f1.symm.trans f2)
        have hx13 : x1 - x3 ≠ 0 := by
          intro h
          rw [sub_eq_zero] at h
          subst h
          exact h13 (f1.symm.trans f3)
        have hx23 : x2 - x3 ≠ 0 := by
          intro h
          rw [sub_eq_zero] at h
          subst h
          exact h23 (f2.symm.trans f3)
        have q12 : (x1 - x2) * (3 * a * (x1 + x2) - 2 * a * (r1 + r2 + r3)) = 0 := by
          linear_combination p1 - p2
        have q13 : (x1 - x3) * (3 * a * (x1 + x3) - 2 * a * (r1 + r2 + r3)) = 0 := by
          linear_combination p1 - p3
        have g12 := (mul_eq_zero.mp q12).resolve_left hx12
        have g13 := (mul_eq_zero.mp q13).resolve_left hx13
        have e : (3 * a) * (x2 - x3) = 0 := by linear_combination g12 - g13
        have h3a : (3 * a) ≠ 0 := mul_ne_zero three_ne_zero ha
        exact hx23 ((mul_eq_zero.mp e).resolve_left h3a)

theorem mainproof : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (f : Polynomial K),
      f.natDegree = 2 ∨ f.natDegree = 3 →
        ∃ z : K, f.eval z = z ∧
          ∀ ξ : K, (Polynomial.derivative f).eval ξ = 0 → f.eval ξ ≠ z := by
  intro K _ _ _ f hdeg
  by_contra hcon
  push Not at hcon
  obtain ⟨g, hg⟩ : ∃ g : Polynomial K, g = f - X := ⟨_, rfl⟩
  have hf : f = X + g := by rw [hg]; ring
  have hgdeg : g.natDegree = f.natDegree := by
    rw [hg]
    apply natDegree_sub_eq_left_of_natDegree_lt
    rw [natDegree_X]
    omega
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hgdeg
    omega
  have hfix : ∀ z ∈ g.roots, f.eval z = z := by
    intro z hz
    have h1 := (mem_roots hg0).mp hz
    rw [IsRoot, hg, eval_sub, eval_X] at h1
    exact sub_eq_zero.mp h1
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := g))
  obtain ⟨a, ha'⟩ : ∃ a : K, a = g.leadingCoeff := ⟨_, rfl⟩
  have ha : a ≠ 0 := by rw [ha']; exact leadingCoeff_ne_zero.mpr hg0
  rw [← ha'] at hprod
  have hcard : Multiset.card g.roots = f.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hgdeg]
  rcases hdeg with h2 | h3
  · obtain ⟨r1, r2, hr⟩ := Multiset.card_eq_two.mp (hcard.trans h2)
    rw [hr] at hprod hfix
    have hfe : ∀ x, f.eval x = x + a * ((x - r1) * (x - r2)) := by
      intro x
      rw [hf, ← hprod]
      simp
    have hfd : ∀ x, (derivative f).eval x = 1 + a * ((x - r1) + (x - r2)) := by
      intro x
      rw [hf, ← hprod]
      simp [derivative_mul]
      left
      ring
    obtain ⟨x1, hx1, hx1'⟩ := hcon r1 (hfix r1 (by simp))
    obtain ⟨x2, hx2, hx2'⟩ := hcon r2 (hfix r2 (by simp))
    rw [hfd] at hx1 hx2
    rw [hfe] at hx1' hx2'
    exact quad_alg _ r1 r2 x1 x2 ha hx1 hx1' hx2 hx2'
  · obtain ⟨r1, r2, r3, hr⟩ := Multiset.card_eq_three.mp (hcard.trans h3)
    rw [hr] at hprod hfix
    have hfe : ∀ x, f.eval x = x + a * ((x - r1) * ((x - r2) * (x - r3))) := by
      intro x
      rw [hf, ← hprod]
      simp
    have hfd : ∀ x, (derivative f).eval x = 1 + a *
        ((x - r2) * (x - r3) + (x - r1) * (x - r3) + (x - r1) * (x - r2)) := by
      intro x
      rw [hf, ← hprod]
      simp [derivative_mul]
      left
      ring
    obtain ⟨x1, hx1, hx1'⟩ := hcon r1 (hfix r1 (by simp))
    obtain ⟨x2, hx2, hx2'⟩ := hcon r2 (hfix r2 (by simp))
    obtain ⟨x3, hx3, hx3'⟩ := hcon r3 (hfix r3 (by simp))
    rw [hfd] at hx1 hx2 hx3
    rw [hfe] at hx1' hx2' hx3'
    exact cubic_alg _ r1 r2 r3 x1 x2 x3 ha hx1 hx1' hx2 hx2' hx3 hx3'

end OMA.W3x236113

theorem OMA.solution : type_of% @OMA.S_mo_236113_c2.main := OMA.W3x236113.mainproof
