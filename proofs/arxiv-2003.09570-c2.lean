import OMAStatements.S_arxiv_2003_09570_c2
import Mathlib

namespace OdometerK0

open OMA.S_arxiv_2003_09570_c2

section orth
open scoped CStarAlgebra ComplexOrder

/-- Isometries whose range projections sum to one have orthogonal ranges. -/
lemma orth {B : Type} [CStarAlgebra B] {n : ℕ} (w : Fin n → B)
    (hiso : ∀ i, star (w i) * w i = 1) (hsum : ∑ i, w i * star (w i) = 1) (i j : Fin n)
    (hij : i ≠ j) : star (w i) * w j = 0 := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  let _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have h1 : ∑ k, star (star (w k) * w j) * (star (w k) * w j) = 1 := by
    have : ∑ k, star (star (w k) * w j) * (star (w k) * w j)
        = star (w j) * (∑ k, w k * star (w k)) * w j := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [mul_assoc]
    rw [this, hsum, mul_one, hiso]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h1
  simp only [hiso, star_one, one_mul] at h1
  have h2 : ∑ k ∈ Finset.univ.erase j, star (star (w k) * w j) * (star (w k) * w j) = 0 := by
    simpa using h1
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => star_mul_self_nonneg _)).1 h2 i
    (Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩)
  exact CStarRing.star_mul_self_eq_zero_iff _ |>.1 h3

end orth

variable {B : Type} [CStarAlgebra B]

/-- The identity matrix of size `n` as a projection. -/
def one' (B : Type) [CStarAlgebra B] (n : ℕ) : Proj B :=
  ⟨n, 1, IsSelfAdjoint.one _, IsIdempotentElem.one⟩

def cls (p : Proj B) : K0 B := QuotientAddGroup.mk (FreeAbelianGroup.of p)

lemma cls_eq {p q : Proj B} (h : MvN p q) : cls p = cls q := by
  refine (QuotientAddGroup.eq_iff_sub_mem).2 ?_
  exact AddSubgroup.subset_closure (Or.inl ⟨p, q, h, rfl⟩)

lemma cls_add {r p q : Proj B} (h : IsDirectSum r p q) : cls r = cls p + cls q := by
  refine (QuotientAddGroup.eq_iff_sub_mem).2 ?_
  exact AddSubgroup.subset_closure (Or.inr ⟨r, p, q, h, rfl⟩)

lemma sum_one (a b : ℕ) : IsDirectSum (one' B (a + b)) (one' B a) (one' B b) := by
  refine ⟨rfl, ?_⟩
  change (1 : Matrix (Fin (a + b)) (Fin (a + b)) B) = _
  have h : (1 : Matrix (Fin (a + b)) (Fin (a + b)) B) =
      (Matrix.fromBlocks (1 : Matrix (Fin a) (Fin a) B) 0 0 (1 : Matrix (Fin b) (Fin b) B)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [Matrix.fromBlocks_one]
    exact (Matrix.submatrix_one_equiv (finSumFinEquiv.symm)).symm
  exact h

lemma cls_one (n : ℕ) : cls (one' B n) = n • unitClass B := by
  induction n with
  | zero =>
    have h := cls_add (sum_one (B := B) 0 0)
    simpa using h
  | succ n ih =>
    rw [cls_add (sum_one (B := B) n 1), ih, succ_nsmul]
    rfl

lemma key (n : ℕ) (hn : 2 ≤ n) (s : B) (u : unitary B) (hs : star s * s = 1)
    (hsum : ∑ i ∈ Finset.range n, (u : B) ^ i * s * star s * star ((u : B) ^ i) = 1) :
    (n - 1) • unitClass B = 0 := by
  have hu : ∀ i : ℕ, star ((u : B) ^ i) * (u : B) ^ i = 1 := by
    intro i
    have := Unitary.coe_star_mul_self (u ^ i)
    simpa using this
  let w : Fin n → B := fun i => (u : B) ^ (i : ℕ) * s
  have hiso : ∀ i, star (w i) * w i = 1 := by
    intro i
    change star ((u : B) ^ (i : ℕ) * s) * ((u : B) ^ (i : ℕ) * s) = 1
    rw [star_mul, mul_assoc, ← mul_assoc (star ((u : B) ^ (i : ℕ))), hu, one_mul, hs]
  have hsum' : ∑ i, w i * star (w i) = 1 := by
    rw [Finset.sum_range] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [w, mul_assoc]
  let W : Matrix (Fin 1) (Fin n) B := Matrix.of fun _ j => w j
  have hW1 : W * W.conjTranspose = 1 := by
    ext i j
    rw [Subsingleton.elim i j]
    simpa [Matrix.mul_apply, W] using hsum'
  have hW2 : W.conjTranspose * W = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.mul_apply, W] using hiso i
    · simpa [Matrix.mul_apply, W, Matrix.one_apply, hij] using orth w hiso hsum' i j hij
  have hm : MvN (one' B 1) (one' B n) := ⟨W, hW1, hW2⟩
  have h := cls_eq hm
  rw [cls_one, cls_one, one_nsmul] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [succ_nsmul] at h
  simpa using h

end OdometerK0

open OMA.S_arxiv_2003_09570_c2 OdometerK0 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_09570_c2.main := by
  intro S hne h2 B _ s u hiso _ _ hsum g hg
  have hdiv : addOrderOf (unitClass B) ∣ g := by
    rw [hg]
    intro n hn
    exact addOrderOf_dvd_of_nsmul_eq_zero (key n (h2 n hn) (s n) u (hiso n hn) (hsum n hn))
  refine ⟨?_, hdiv⟩
  obtain ⟨n, hn⟩ := hne
  have h3 : addOrderOf (unitClass B) ∣ n - 1 := (hg _).1 hdiv n hn
  have := h2 n hn
  exact Nat.pos_of_dvd_of_pos h3 (by omega)
