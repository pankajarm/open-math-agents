import OMAStatements.S_mo_145793_c2
import Mathlib

open OMA.S_mo_145793_c2

namespace W4b145793

variable {A : Type} [CommRing A] {n : ℕ}

/-- The span of the odd coordinates. -/
abbrev V (A : Type) [CommRing A] (n : ℕ) : Submodule A (Super A n) :=
  LinearMap.range (ExteriorAlgebra.ι A (M := Fin n → A))

theorem V_le : V A n ≤ odd A n := by
  have := le_iSup (fun k : ℕ => V A n ^ (2 * k + 1)) 0
  rw [mul_zero, zero_add, pow_one] at this
  exact this

theorem pow_le (k : ℕ) : V A n ^ (k + 1) ≤ odd A n * odd A n + odd A n := by
  rcases Nat.even_or_odd' k with ⟨j, h | h⟩
  · rw [h]
    exact (le_iSup (fun k : ℕ => V A n ^ (2 * k + 1)) j).trans le_sup_right
  · rw [h, pow_succ]
    exact (mul_le_mul' (le_iSup (fun k : ℕ => V A n ^ (2 * k + 1)) j) V_le).trans
      le_sup_left

/-- Every element is its body plus an element of `O₁² + O₁`. -/
theorem decomp (x : Super A n) :
    ∃ r : A, x - algebraMap A _ r ∈ odd A n * odd A n + odd A n := by
  have hx : x ∈ ⨆ k : ℕ, V A n ^ k := by
    have : (⨆ k : ℕ, V A n ^ k) = ⊤ := CliffordAlgebra.iSup_ι_range_eq_top (Q := (0 : QuadraticForm A (Fin n → A)))
    rw [this]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem k x hx =>
    cases k with
    | zero =>
      rw [pow_zero, Submodule.mem_one] at hx
      obtain ⟨r, rfl⟩ := hx
      exact ⟨r, by rw [sub_self]; exact zero_mem _⟩
    | succ k => exact ⟨0, by rw [map_zero, sub_zero]; exact pow_le k hx⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    refine ⟨r + s, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact add_mem hr hs

theorem body_odd {x : Super A n} (hx : x ∈ odd A n) : ExteriorAlgebra.algebraMapInv x = 0 := by
  have h1 : V A n ≤ LinearMap.ker (ExteriorAlgebra.algebraMapInv (R := A) (M := Fin n → A)).toLinearMap := by
    rintro _ ⟨v, rfl⟩
    simp [ExteriorAlgebra.algebraMapInv]
  have h2 : odd A n ≤ LinearMap.ker (ExteriorAlgebra.algebraMapInv (R := A) (M := Fin n → A)).toLinearMap := by
    refine iSup_le fun k => ?_
    rw [pow_succ, Submodule.mul_le]
    intro a _ b hb
    have := h1 hb
    simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at this ⊢
    rw [map_mul, this, mul_zero]
  exact h2 hx

theorem body_J {x : Super A n} (hx : x ∈ odd A n * odd A n + odd A n) :
    ExteriorAlgebra.algebraMapInv x = 0 := by
  have h : odd A n * odd A n + odd A n ≤
      LinearMap.ker (ExteriorAlgebra.algebraMapInv (R := A) (M := Fin n → A)).toLinearMap := by
    refine sup_le ?_ fun y hy => body_odd hy
    rw [Submodule.mul_le]
    intro a ha b _
    simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply]
    rw [map_mul, body_odd ha, zero_mul]
  exact h hx

/-- High powers of the augmentation ideal vanish. -/
theorem V_pow : V A n ^ (n + 1) = ⊥ := by
  have : V A n ^ (n + 1) = ⋀[A]^(n + 1) (Fin n → A) := rfl
  rw [this, eq_bot_iff, ← ExteriorAlgebra.ιMulti_span_fixedDegree, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  have h0 : ExteriorAlgebra.ιMulti A (n + 1) (M := Fin n → A) = 0 := by
    apply Module.Basis.ext_alternating (Pi.basisFun A (Fin n))
    intro w hw
    have := Fintype.card_le_of_injective w hw
    simp at this
  rw [h0]
  simp

theorem high (k : ℕ) (hk : n + 1 ≤ k) : V A n ^ k = ⊥ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, V_pow, Submodule.bot_mul]

/-- The part of degree at least `k`. -/
def deg (A : Type) [CommRing A] (n k : ℕ) : Submodule A (Super A n) := ⨆ j : ℕ, V A n ^ (k + j)

theorem deg_mul (k l : ℕ) : deg A n k * deg A n l ≤ deg A n (k + l) := by
  unfold deg
  rw [Submodule.iSup_mul]
  refine iSup_le fun i => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => ?_
  rw [← pow_add, show k + i + (l + j) = k + l + (i + j) by ring]
  exact le_iSup (fun j : ℕ => V A n ^ (k + l + j)) (i + j)

theorem odd_le : odd A n ≤ deg A n 1 := iSup_le fun k => by
  rw [add_comm]
  exact le_iSup (fun j : ℕ => V A n ^ (1 + j)) (2 * k)

theorem J_le : odd A n * odd A n + odd A n ≤ deg A n 1 := by
  refine sup_le ((mul_le_mul' odd_le odd_le).trans ((deg_mul 1 1).trans ?_)) odd_le
  refine iSup_le fun j => ?_
  rw [show 1 + 1 + j = 1 + (1 + j) by ring]
  exact le_iSup (fun j : ℕ => V A n ^ (1 + j)) (1 + j)

theorem nil_J {x : Super A n} (hx : x ∈ odd A n * odd A n + odd A n) : IsNilpotent x := by
  refine ⟨n + 1, ?_⟩
  have h (k : ℕ) : x ^ (k + 1) ∈ deg A n (k + 1) := by
    induction k with
    | zero => simpa using J_le hx
    | succ k ih =>
      rw [pow_succ]
      exact deg_mul _ _ (Submodule.mul_mem_mul ih (J_le hx))
  have h0 : deg A n (n + 1) = ⊥ := by
    rw [eq_bot_iff]
    exact iSup_le fun j => (high _ (by omega)).le
  have := h n
  rw [h0] at this
  exact (Submodule.mem_bot A).mp this

theorem J_of_body {x : Super A n} (hx : ExteriorAlgebra.algebraMapInv x = 0) :
    x ∈ odd A n * odd A n + odd A n := by
  obtain ⟨r, hr⟩ := decomp x
  have h := body_J hr
  rw [map_sub, hx, AlgHom.commutes, zero_sub, neg_eq_zero] at h
  have h : r = 0 := h
  rwa [h, map_zero, sub_zero] at hr

theorem body_of_nil [IsReduced A] {x : Super A n} (hx : IsNilpotent x) :
    ExteriorAlgebra.algebraMapInv x = 0 :=
  (hx.map (ExteriorAlgebra.algebraMapInv (R := A) (M := Fin n → A))).eq_zero

theorem mul_sub {y : Super A n} (hy : y ∈ odd A n * odd A n) :
    y ∈ TwoSidedIdeal.span (odd A n : Set (Super A n)) :=
  Submodule.mul_induction_on hy
    (fun _ ha _ _ => TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span ha))
    (fun _ _ ha hb => TwoSidedIdeal.add_mem _ ha hb)

theorem span_iff (x : Super A n) :
    x ∈ TwoSidedIdeal.span (odd A n : Set (Super A n)) ↔ ExteriorAlgebra.algebraMapInv x = 0 := by
  constructor
  · intro h
    have le : TwoSidedIdeal.span (odd A n : Set (Super A n)) ≤
        TwoSidedIdeal.ker (ExteriorAlgebra.algebraMapInv (R := A) (M := Fin n → A)) := by
      rw [TwoSidedIdeal.span_le]
      intro y hy
      exact (TwoSidedIdeal.mem_ker _).mpr (body_odd hy)
    exact (TwoSidedIdeal.mem_ker _).mp (le h)
  · intro h
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (J_of_body h)
    refine TwoSidedIdeal.add_mem _ ?_ (TwoSidedIdeal.subset_span hz)
    exact mul_sub hy

end W4b145793

open W4b145793

theorem OMA.solution : type_of% @OMA.S_mo_145793_c2.main := by
  intro U A n x
  have red : IsReduced A := isReduced_of_injective A.subtype Subtype.val_injective
  have h3 : IsNilpotent x ↔ ExteriorAlgebra.algebraMapInv x = 0 :=
    ⟨body_of_nil, fun h => nil_J (J_of_body h)⟩
  exact ⟨⟨fun h => J_of_body (body_of_nil h), nil_J⟩, h3.trans (span_iff x).symm, h3⟩
