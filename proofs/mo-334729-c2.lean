import OMAStatements.S_mo_334729_c2
import Mathlib

namespace W334729
open Matrix Module OMA.S_mo_334729_c2

variable {K : Type} [Field K] {m : ℕ}

lemma exGL (g : (Fin m → K) ≃ₗ[K] (Fin m → K)) : ∃ P : GL (Fin m) K, ∀ x, P.1 *ᵥ x = g x := by
  refine ⟨⟨LinearMap.toMatrix' g.toLinearMap, LinearMap.toMatrix' g.symm.toLinearMap, ?_, ?_⟩, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]; simp
  · rw [← LinearMap.toMatrix'_comp]; simp
  · intro x
    show LinearMap.toMatrix' g.toLinearMap *ᵥ x = g x
    rw [LinearMap.toMatrix'_mulVec]; rfl

/-- same kernel: equal up to an invertible factor on the left -/
lemma ker_fac (A C : Matrix (Fin m) (Fin m) K) (h : ∀ x, A *ᵥ x = 0 ↔ C *ᵥ x = 0) :
    ∃ P : GL (Fin m) K, C = P.1 * A := by
  have hk : LinearMap.ker A.mulVecLin = LinearMap.ker C.mulVecLin := by
    ext x; simpa using h x
  let e := A.mulVecLin.quotKerEquivRange.symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hk ≪≫ₗ
    C.mulVecLin.quotKerEquivRange
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  obtain ⟨P, hP⟩ := exGL g
  refine ⟨P, ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, hP]
  generalize (Pi.single i 1 : Fin m → K) = x
  have h1 := hg ⟨A.mulVecLin x, LinearMap.mem_range_self _ _⟩
  have h2 : A.mulVecLin.quotKerEquivRange.symm ⟨A.mulVecLin x, LinearMap.mem_range_self _ _⟩ =
      Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  have h3 : ((e ⟨A.mulVecLin x, LinearMap.mem_range_self _ _⟩ : _) : Fin m → K) = C *ᵥ x := by
    simp only [e, LinearEquiv.trans_apply]
    rw [h2]; rfl
  rw [h3] at h1
  exact h1

lemma ker_tr (A : Matrix (Fin m) (Fin m) K) (v : Fin m → K) :
    Aᵀ *ᵥ v = 0 ↔ ∀ y ∈ LinearMap.range A.mulVecLin, v ⬝ᵥ y = 0 := by
  rw [Matrix.mulVec_transpose]
  constructor
  · rintro h _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, h, zero_dotProduct]
  · intro h
    apply dotProduct_eq_zero
    intro x
    rw [← Matrix.dotProduct_mulVec]
    exact h _ ⟨x, rfl⟩

lemma range_fac (A C : Matrix (Fin m) (Fin m) K)
    (h : LinearMap.range A.mulVecLin = LinearMap.range C.mulVecLin) :
    ∃ P : GL (Fin m) K, C = A * P.1 := by
  obtain ⟨P, hP⟩ := ker_fac Aᵀ Cᵀ (fun x => by rw [ker_tr, ker_tr, h])
  have hP' : C = A * P.1ᵀ := by
    rw [← Matrix.transpose_transpose C, hP, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hu : IsUnit (P.1ᵀ) := (Matrix.isUnit_transpose _).2 P.isUnit
  exact ⟨hu.unit, hP'⟩

lemma flag {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (L M L' M' : Submodule K V) (hL : L ≤ M) (hL' : L' ≤ M')
    (h1 : finrank K L = finrank K L') (h2 : finrank K M = finrank K M') :
    ∃ h : V ≃ₗ[K] V, L.map h.toLinearMap = L' ∧ ∀ x, h x ∈ M' ↔ x ∈ M := by
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofFinrankEq M M' h2)
  have hgM : M.map g.toLinearMap = M' := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, hx, rfl⟩
      have := hg ⟨x, hx⟩
      show g x ∈ M'
      rw [← this]; exact Subtype.property _
    · rw [← h2]; exact LinearEquiv.finrank_map_eq g M
  have hgL : L.map g.toLinearMap ≤ M' := hgM ▸ Submodule.map_mono hL
  have hd : finrank K ((L.map g.toLinearMap).comap M'.subtype) =
      finrank K (L'.comap M'.subtype) := by
    rw [(Submodule.comapSubtypeEquivOfLe hgL).finrank_eq,
      (Submodule.comapSubtypeEquivOfLe hL').finrank_eq, ← h1]
    exact LinearEquiv.finrank_map_eq g L
  obtain ⟨k, hk⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofFinrankEq _ _ hd)
  obtain ⟨k', hk'⟩ := Submodule.exists_linearEquiv_restrict_eq k
  refine ⟨g ≪≫ₗ k', ?_, ?_⟩
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, hx, rfl⟩
      have hx1 : g x ∈ L.map g.toLinearMap := ⟨x, hx, rfl⟩
      show k' (g x) ∈ L'
      have h3 := hk' ⟨g x, hgL hx1⟩
      have h4 := hk ⟨⟨g x, hgL hx1⟩, hx1⟩
      rw [← h3, ← h4]
      exact Subtype.property (LinearEquiv.ofFinrankEq _ _ hd _)
    · rw [← h1]; exact LinearEquiv.finrank_map_eq (g ≪≫ₗ k') L
  · have hkM : ∀ y, k' y ∈ M' ↔ y ∈ M' := by
      intro y
      constructor
      · intro hy
        have h3 := hk' (k.symm ⟨k' y, hy⟩)
        rw [LinearEquiv.apply_symm_apply] at h3
        have h4 := k'.injective h3
        rw [h4]; exact Subtype.property _
      · intro hy
        have h3 := hk' ⟨y, hy⟩
        rw [← h3]; exact Subtype.property _
    intro x
    show k' (g x) ∈ M' ↔ _
    rw [hkM, ← hgM]
    constructor
    · rintro ⟨z, hz, hzx⟩
      have : z = x := g.injective hzx
      exact this ▸ hz
    · intro hx; exact ⟨x, hx, rfl⟩

lemma orbit (A B A' B' : Matrix (Fin m) (Fin m) K) (h : A * B = 0) (h' : A' * B' = 0)
    (hA : A.rank = A'.rank) (hB : B.rank = B'.rank) :
    ∃ P Q R : GL (Fin m) K, A' = P.1 * A * (Q⁻¹).1 ∧ B' = Q.1 * B * (R⁻¹).1 := by
  have sub : ∀ A B : Matrix (Fin m) (Fin m) K, A * B = 0 →
      LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro A B h _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h,
      Matrix.zero_mulVec]
  have hk : finrank K (LinearMap.ker A.mulVecLin) = finrank K (LinearMap.ker A'.mulVecLin) := by
    have h1 := A.mulVecLin.finrank_range_add_finrank_ker
    have h2 := A'.mulVecLin.finrank_range_add_finrank_ker
    unfold Matrix.rank at hA
    omega
  obtain ⟨q, hq1, hq2⟩ := flag _ _ _ _ (sub A B h) (sub A' B' h') hB hk
  obtain ⟨Q, hQ⟩ := exGL q
  obtain ⟨P, hP⟩ := ker_fac A (A' * Q.1) (fun x => by
    have := hq2 x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at this
    rw [← Matrix.mulVec_mulVec, hQ]; exact this.symm)
  obtain ⟨R, hR⟩ := range_fac (Q.1 * B) B' (by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, ← hq1]
    congr 1
    exact LinearMap.ext (fun x => hQ x))
  refine ⟨P, Q, R⁻¹, ?_, ?_⟩
  · rw [← hP, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  · rw [inv_inv]; exact hR

lemma cardI (s r : ℕ) (h : s + r ≤ m) :
    Nat.card {i : Fin m // s ≤ i.1 ∧ i.1 < s + r} = r := by
  refine (Nat.card_congr (β := Fin r) ⟨fun i => ⟨i.1.1 - s, by have := i.2; omega⟩,
    fun j => ⟨⟨s + j.1, by have := j.2; omega⟩, by simp⟩, ?_, ?_⟩).trans (Nat.card_fin r)
  · intro i; apply Subtype.ext; apply Fin.ext; have := i.2; simp; omega
  · intro j; apply Fin.ext; simp

/-- the diagonal matrix with ones in the places `s, ..., s + r - 1` -/
def D (K : Type) [Field K] (m s r : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.diagonal (fun i : Fin m => if s ≤ i.1 ∧ i.1 < s + r then (1 : K) else 0)

lemma rk (s r : ℕ) (h : s + r ≤ m) : (D K m s r).rank = r := by
  classical
  unfold D
  rw [Matrix.rank_diagonal, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.subtypeEquivRight (fun i => by simp))).trans (cardI s r h)

lemma real (r s : ℕ) (h : r + s ≤ m) : ∃ p ∈ X K m, p.1.rank = r ∧ p.2.rank = s := by
  refine ⟨(D K m s r, D K m 0 s), ?_, rk s r (by omega), rk 0 s (by omega)⟩
  show D K m s r * D K m 0 s = 0
  unfold D
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1
  funext i
  by_cases h1 : i.1 < s
  · rw [if_neg (by omega), zero_mul]
  · rw [if_neg (c := 0 ≤ i.1 ∧ i.1 < 0 + s) (by omega), mul_zero]

lemma le_m (p) (hp : p ∈ X K m) : p.1.rank + p.2.rank ≤ m := by
  simpa using Matrix.rank_add_rank_le_card_of_mul_eq_zero (show p.1 * p.2 = 0 from hp)

lemma rk_unit (P Q : GL (Fin m) K) (A : Matrix (Fin m) (Fin m) K) :
    (P.1 * A * Q.1).rank = A.rank := by
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 Q.isUnit),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 P.isUnit)]

end W334729

open W334729 OMA.S_mo_334729_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_334729_c2.main := by
  intro K _ m
  refine ⟨fun p hp p' hp' => ⟨?_, fun h => orbit _ _ _ _ hp hp' h.1 h.2⟩,
    fun r s => ⟨?_, real r s⟩, ?_, fun r hr => ?_⟩
  · rintro ⟨P, Q, R, h1, h2⟩
    rw [h1, h2, rk_unit, rk_unit]; exact ⟨rfl, rfl⟩
  · rintro ⟨p, hp, rfl, rfl⟩; exact le_m p hp
  · ext p
    simp only [Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro hp
      have := le_m p hp
      exact ⟨p.1.rank, by omega, hp, le_rfl, by omega⟩
    · rintro ⟨r, _, hp⟩; exact hp.1
  · obtain ⟨p, hp, h1, h2⟩ := real (K := K) (m := m) r (m - r) (by omega)
    refine ⟨p, ⟨hp, h1.le, h2.le⟩, fun r' hr' hne hc => ?_⟩
    have h3 := hc.2.1
    have h4 := hc.2.2
    omega
