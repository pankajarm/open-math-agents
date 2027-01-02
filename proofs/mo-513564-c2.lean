import OMAStatements.S_mo_513564_c2
import Mathlib

namespace P3e
open Ideal OMA.S_mo_513564_c2

variable {A : Type} [CommRing A]

theorem smul_mk (J : Ideal A) (r x : A) : r • Ideal.Quotient.mk J x = Ideal.Quotient.mk J (r * x) := rfl

/-- `deformed` is an ideal -/
def defIdeal (J : Ideal A) (ψ : J →ₗ[A] A ⧸ J) : Ideal (DualNumber A) where
  carrier := deformed J ψ
  zero_mem' := ⟨J.zero_mem, by
    have : (⟨(0 : DualNumber A).fst, J.zero_mem⟩ : J) = 0 := rfl
    rw [this, map_zero]; simp⟩
  add_mem' := by
    rintro z w ⟨h1, e1⟩ ⟨h2, e2⟩
    refine ⟨J.add_mem h1 h2, ?_⟩
    have : (⟨(z + w).fst, J.add_mem h1 h2⟩ : J) = ⟨z.fst, h1⟩ + ⟨w.fst, h2⟩ := rfl
    rw [this, map_add, ← e1, ← e2, TrivSqZeroExt.snd_add, map_add]
  smul_mem' := by
    rintro c z ⟨h1, e1⟩
    refine ⟨J.mul_mem_left c.fst h1, ?_⟩
    have : (⟨(c • z).fst, J.mul_mem_left c.fst h1⟩ : J) = c.fst • ⟨z.fst, h1⟩ := rfl
    rw [this, map_smul, ← e1, smul_mk, Ideal.Quotient.eq]
    have : (c • z).snd - c.fst * z.snd = c.snd * z.fst := by
      simp [mul_comm]
    rw [this]; exact J.mul_mem_left _ h1

theorem exi (I J : Ideal A) (a b : A) (hJ : J = I ⊔ span {a})
    (ha : ∀ r : A, r * a ∈ I → r ∈ I) (φ : I →ₗ[A] A ⧸ I) (hIJ : I ≤ J) (haJ : a ∈ J) :
    ∃ ψ : J →ₗ[A] A ⧸ J, (∀ (i : I) (r : A), ψ (⟨i, hIJ i.2⟩ + r • ⟨a, haJ⟩) =
      Ideal.Quotient.factor hIJ (φ i) + Ideal.Quotient.mk J (r * b)) := by
  let φ' : I →ₗ[A] A ⧸ J :=
    { toFun := fun i => Ideal.Quotient.factor hIJ (φ i)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by
        rw [map_smul]
        obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (φ x)
        rw [← hy]; rfl }
  let g : I × A →ₗ[A] A ⧸ J := φ'.coprod (LinearMap.toSpanSingleton A (A ⧸ J) (Ideal.Quotient.mk J b))
  let p : I × A →ₗ[A] J := (Submodule.inclusion hIJ).coprod (LinearMap.toSpanSingleton A J ⟨a, haJ⟩)
  have hp : Function.Surjective p := by
    rintro ⟨x, hx⟩
    have hx' := hx
    rw [hJ, Submodule.mem_sup] at hx'
    obtain ⟨i, hi, y, hy, rfl⟩ := hx'
    obtain ⟨r, rfl⟩ := mem_span_singleton'.1 hy
    exact ⟨(⟨i, hi⟩, r), by apply Subtype.ext; simp [p]⟩
  have hk : LinearMap.ker p ≤ LinearMap.ker g := by
    rintro ⟨⟨i, hi⟩, r⟩ h
    have h0 : i + r * a = 0 := by
      have := congrArg Subtype.val (LinearMap.mem_ker.1 h)
      simpa [p] using this
    have hr : r ∈ I := ha r (by
      have : r * a = -i := by linear_combination h0
      rw [this]; exact I.neg_mem hi)
    have hi' : (⟨i, hi⟩ : I) = (-a) • ⟨r, hr⟩ := by
      apply Subtype.ext; change i = -a * r; linear_combination h0
    rw [LinearMap.mem_ker]
    change φ' ⟨i, hi⟩ + r • Ideal.Quotient.mk J b = 0
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (φ' ⟨r, hr⟩)
    rw [hi', map_smul, ← hy, smul_mk, smul_mk, ← map_add, Ideal.Quotient.eq_zero_iff_mem]
    exact J.add_mem (J.mul_mem_right _ (J.neg_mem haJ)) (J.mul_mem_right _ (hIJ hr))
  refine ⟨((LinearMap.ker p).liftQ g hk).comp (p.quotKerEquivOfSurjective hp).symm.toLinearMap, ?_⟩
  intro i r
  have e : (⟨i, hIJ i.2⟩ + r • ⟨a, haJ⟩ : J) = p (i, r) := rfl
  have e2 : (p.quotKerEquivOfSurjective hp).symm (p (i, r)) = (LinearMap.ker p).mkQ (i, r) := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  rw [e, LinearMap.comp_apply, LinearEquiv.coe_coe, e2]
  rfl

end P3e

open Ideal OMA.S_mo_513564_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_513564_c2.main := by
  intro A _ I J a b hJ ha φ
  have hIJ : I ≤ J := hJ ▸ le_sup_left
  have haJ : a ∈ J := hJ ▸ mem_sup_right (mem_span_singleton_self a)
  obtain ⟨ψ, hψ⟩ := P3e.exi I J a b hJ ha φ hIJ haJ
  have h1 : ∀ i : I, ψ ⟨i, hIJ i.2⟩ = Ideal.Quotient.factor hIJ (φ i) := by
    intro i; have := hψ i 0; simpa using this
  have h2 : ψ ⟨a, haJ⟩ = Ideal.Quotient.mk J b := by
    have := hψ 0 1
    rw [map_zero, map_zero, one_mul, zero_add, one_smul] at this
    rw [← this]; congr 1; apply Subtype.ext; simp
  have hdec : ∀ x ∈ J, ∃ i : I, ∃ r : A, x = i + r * a := by
    intro x hx
    rw [hJ, Submodule.mem_sup] at hx
    obtain ⟨i, hi, y, hy, rfl⟩ := hx
    obtain ⟨r, rfl⟩ := mem_span_singleton'.1 hy
    exact ⟨⟨i, hi⟩, r, rfl⟩
  refine ⟨ψ, ⟨h1, h2⟩, ?_, ?_⟩
  · intro ψ' k1 k2
    ext ⟨x, hx⟩
    obtain ⟨i, r, rfl⟩ := hdec x hx
    have e : (⟨i + r * a, hx⟩ : J) = ⟨i, hIJ i.2⟩ + r • ⟨a, haJ⟩ := rfl
    rw [e, map_add, map_add, map_smul, map_smul, k2, h2, h1]
    congr 1; exact k1 i
  · have hmem : ∀ z, z ∈ deformed J ψ ↔ z ∈ P3e.defIdeal J ψ := fun z => Iff.rfl
    apply Set.Subset.antisymm
    · intro z hz
      rw [hmem]
      refine (span_le.2 ?_ : span _ ≤ P3e.defIdeal J ψ) hz
      rintro w (⟨h, e⟩ | rfl)
      · refine ⟨hIJ h, ?_⟩
        have := h1 ⟨w.fst, h⟩
        rw [this, ← e]; rfl
      · refine ⟨by simpa using haJ, ?_⟩
        have e : (⟨(TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : DualNumber A).fst, by simpa using haJ⟩ : J) = ⟨a, haJ⟩ := by
          apply Subtype.ext; simp
        rw [e, h2]; simp
    · rintro z ⟨h, e⟩
      obtain ⟨i, r, hir⟩ := hdec _ h
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (φ i)
      have e' : (⟨z.fst, h⟩ : J) = ⟨i, hIJ i.2⟩ + r • ⟨a, haJ⟩ := Subtype.ext hir
      rw [e', hψ, ← hx] at e
      have e3 : z.snd - (x + r * b) ∈ J := by
        rw [← Ideal.Quotient.eq, e, map_add]; rfl
      obtain ⟨i', r', hi'⟩ := hdec _ e3
      obtain ⟨x', hx'⟩ := Ideal.Quotient.mk_surjective (φ i')
      set S := span (deformed I φ ∪ {TrivSqZeroExt.inl a + TrivSqZeroExt.inr b}) with hS
      have m1 : (TrivSqZeroExt.inl (i : A) + TrivSqZeroExt.inr x : DualNumber A) ∈ S := by
        apply subset_span; left
        refine ⟨by simp, ?_⟩
        simp [hx]
      have m2 : (TrivSqZeroExt.inl (i' : A) + TrivSqZeroExt.inr x' : DualNumber A) ∈ S := by
        apply subset_span; left
        refine ⟨by simp, ?_⟩
        simp [hx']
      have m3 : (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : DualNumber A) ∈ S :=
        subset_span (Or.inr rfl)
      have hz : z = (TrivSqZeroExt.inl (i : A) + TrivSqZeroExt.inr x)
          + (TrivSqZeroExt.inl r + TrivSqZeroExt.inr r') * (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b)
          + TrivSqZeroExt.inr 1 * (TrivSqZeroExt.inl (i' : A) + TrivSqZeroExt.inr x') := by
        apply TrivSqZeroExt.ext
        · simp [hir]
        · simp
          linear_combination hi'
      rw [hz]
      exact S.add_mem (S.add_mem m1 (S.mul_mem_left _ m3)) (S.mul_mem_left _ m2)
