import OMAStatements.S_mo_13562_c2
import Mathlib

namespace ShintaniTri13562

open Set

lemma cover (p : ℕ × ℕ) :
    p ∈ range (fun q : ℕ × ℕ => (q.1, q.1 + q.2 + 1)) ∪
      range (fun q : ℕ × ℕ => (q.1 + q.2 + 1, q.1)) ∪ range (fun n : ℕ => (n, n)) := by
  obtain ⟨x, y⟩ := p
  rcases lt_trichotomy x y with h | h | h
  · left; left
    exact ⟨(x, y - x - 1), by simp; omega⟩
  · right; exact ⟨x, by simp [h]⟩
  · left; right
    exact ⟨(y, x - y - 1), by simp; omega⟩

lemma key (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n) (hs : Summable f) :
    ∑' p : ℕ × ℕ, f p.1 * f (p.1 + p.2 + 1) =
      ((∑' n, f n) ^ 2 - ∑' n, f n ^ 2) / 2 := by
  set F : ℕ × ℕ → ℝ := fun p => f p.1 * f p.2 with hFdef
  have hnorm : Summable (fun n => ‖f n‖) := by
    simpa [Real.norm_of_nonneg (h0 _)] using hs
  have hF : Summable F := summable_mul_of_summable_norm (f := f) (g := f) hnorm hnorm
  have hT : ∑' p, F p = (∑' n, f n) ^ 2 := by
    rw [sq, tsum_mul_tsum_of_summable_norm hnorm hnorm]
  set e1 : ℕ × ℕ → ℕ × ℕ := fun q => (q.1, q.1 + q.2 + 1) with he1
  set e2 : ℕ × ℕ → ℕ × ℕ := fun q => (q.1 + q.2 + 1, q.1) with he2
  set e3 : ℕ → ℕ × ℕ := fun n => (n, n) with he3
  have i1 : Function.Injective e1 := by
    intro p q h
    simp only [he1, Prod.mk.injEq] at h
    ext <;> omega
  have i2 : Function.Injective e2 := by
    intro p q h
    simp only [he2, Prod.mk.injEq] at h
    ext <;> omega
  have i3 : Function.Injective e3 := by
    intro p q h
    simp only [he3, Prod.mk.injEq] at h
    exact h.1
  have d12 : Disjoint (range e1) (range e2) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    simp only [he1, he2, Prod.mk.injEq] at hq
    omega
  have d3 : Disjoint (range e1 ∪ range e2) (range e3) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨q, rfl⟩
    rcases hx with ⟨p, hp⟩ | ⟨p, hp⟩
    · simp only [he1, he3, Prod.mk.injEq] at hp; omega
    · simp only [he2, he3, Prod.mk.injEq] at hp; omega
  have huniv : range e1 ∪ range e2 ∪ range e3 = univ := by
    ext p; simp only [mem_univ, iff_true]; exact cover p
  have hsplit : ∑' p, F p =
      ∑' x : range e1, F x + ∑' x : range e2, F x + ∑' x : range e3, F x := by
    rw [← Summable.tsum_union_disjoint d12 (hF.subtype _) (hF.subtype _),
      ← Summable.tsum_union_disjoint d3 (hF.subtype _) (hF.subtype _), huniv, tsum_univ]
  have h1 : ∑' x : range e1, F x = ∑' p : ℕ × ℕ, f p.1 * f (p.1 + p.2 + 1) := by
    rw [tsum_range F i1]
  have h2 : ∑' x : range e2, F x = ∑' p : ℕ × ℕ, f p.1 * f (p.1 + p.2 + 1) := by
    rw [tsum_range F i2]
    refine tsum_congr (fun p => ?_)
    simp only [hFdef, he2]; ring
  have h3 : ∑' x : range e3, F x = ∑' n, f n ^ 2 := by
    rw [tsum_range F i3]
    refine tsum_congr (fun n => ?_)
    simp only [hFdef, he3]; ring
  rw [hsplit, h1, h2, h3] at hT
  linarith

end ShintaniTri13562

open ShintaniTri13562 in
theorem OMA.solution : type_of% @OMA.S_mo_13562_c2.main := by
  intro a b k ha hb hk
  set f : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ (-k) with hf
  have h0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have hs : Summable f := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ)) ^ (-k)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have h2 := (summable_nat_add_iff 1).mpr h1
    refine h2.congr (fun n => ?_)
    simp [hf]
  have hk := key f h0 hs
  have hterm : ∀ p : ℕ × ℕ,
      (a * ((p.1 : ℝ) + 1)) ^ (-k) * (b * (((p.1 : ℝ) + 1) + ((p.2 : ℝ) + 1))) ^ (-k) =
        a ^ (-k) * b ^ (-k) * (f p.1 * f (p.1 + p.2 + 1)) := by
    intro p
    have e : (((p.1 + p.2 + 1 : ℕ) : ℝ) + 1) = ((p.1 : ℝ) + 1) + ((p.2 : ℝ) + 1) := by
      push_cast; ring
    simp only [hf, e]
    rw [Real.mul_rpow ha.le (by positivity), Real.mul_rpow hb.le (by positivity)]
    ring
  have hsq : ∀ n : ℕ, f n ^ 2 = ((n : ℝ) + 1) ^ (-(2 * k)) := by
    intro n
    simp only [hf]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  simp_rw [hterm]
  rw [tsum_mul_left, hk]
  simp_rw [hsq]
