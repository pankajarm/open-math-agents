import OMAStatements.S_mo_327372_c2
import Mathlib

namespace P4Mo327372

open OMA.S_mo_327372_c2

theorem commProd_append (c d : List (B3 × B3)) :
    commProd (c ++ d) = commProd c * commProd d := by
  induction c with
  | nil => simp [commProd]
  | cons p c ih => obtain ⟨a, b⟩ := p; simp [commProd, ih, mul_assoc]

theorem commProd_inv (c : List (B3 × B3)) :
    (commProd c)⁻¹ = commProd (c.reverse.map Prod.swap) := by
  induction c with
  | nil => simp [commProd]
  | cons p c ih =>
    obtain ⟨a, b⟩ := p
    simp only [commProd, mul_inv_rev, inv_inv, ih, List.reverse_cons, List.map_append,
      commProd_append, List.map_cons, List.map_nil, Prod.swap_prod_mk]
    simp [mul_assoc]

/-- The subgroup of products of commutators. -/
def CP : Subgroup B3 where
  carrier := {x | ∃ c, commProd c = x}
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c ++ d, commProd_append c d⟩
  inv_mem' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨_, (commProd_inv c).symm⟩

theorem mem_commutator (x : B3) (hx : x ∈ commutator B3) : ∃ c, commProd c = x := by
  have : commutator B3 ≤ CP := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    exact ⟨[(a, b)], by simp [commProd, commutatorElement_def]⟩
  exact this hx

theorem braid : σ₁ * σ₂ * σ₁ = σ₂ * σ₁ * σ₂ := by
  have h : PresentedGroup.mk rels (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (by simp [rels])
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

theorem ab_eq : Abelianization.of σ₂ = Abelianization.of σ₁ := by
  have h := congrArg Abelianization.of braid
  simp only [map_mul] at h
  rw [mul_comm (Abelianization.of σ₂) (Abelianization.of σ₁)] at h
  exact (mul_left_cancel h).symm

theorem ab_zpow (x : B3) : ∃ k : ℤ, Abelianization.of x = (Abelianization.of σ₁) ^ k := by
  let H : Subgroup B3 := (Subgroup.zpowers (Abelianization.of σ₁)).comap Abelianization.of
  have : x ∈ H := by
    apply PresentedGroup.generated_by
    intro j
    fin_cases j
    · exact ⟨1, by simp; rfl⟩
    · refine ⟨1, ?_⟩
      show _ = Abelianization.of σ₂
      rw [ab_eq]; simp
  obtain ⟨k, hk⟩ := this
  exact ⟨k, hk.symm⟩

theorem deg_σ₁ : deg σ₁ = Multiplicative.ofAdd (1 : ℤ) := by
  simp [deg, σ₁, PresentedGroup.toGroup.of]

theorem deg_σ₂ : deg σ₂ = Multiplicative.ofAdd (1 : ℤ) := by
  simp [deg, σ₂, PresentedGroup.toGroup.of]

theorem deg_commProd (c : List (B3 × B3)) : deg (commProd c) = 1 := by
  induction c with
  | nil => simp [commProd]
  | cons p c ih =>
    obtain ⟨a, b⟩ := p
    simp only [commProd, map_mul, map_inv, ih, mul_one]
    rw [mul_comm (deg a) (deg b)]; group

theorem deg_twist (t : B3) (ht : IsPosTwist t) : deg t = Multiplicative.ofAdd (1 : ℤ) := by
  obtain ⟨g, rfl⟩ := ht
  simp only [map_mul, map_inv, deg_σ₁]
  rw [mul_comm (deg g)]; group

theorem deg_prod (ts : List B3) (h : ∀ t ∈ ts, IsPosTwist t) :
    Multiplicative.toAdd (deg ts.prod) = ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [List.prod_cons, map_mul, toAdd_mul, ih h.2, deg_twist t h.1]
    simp; ring

theorem length_eq (φ : B3) (cs : List (B3 × B3)) (ts : List B3) (h : ∀ t ∈ ts, IsPosTwist t)
    (he : φ = commProd cs * ts.prod) : (ts.length : ℤ) = Multiplicative.toAdd (deg φ) := by
  rw [he, map_mul, deg_commProd, one_mul, deg_prod ts h]

theorem char (φ : B3) : IsBoundaryMonodromy φ ↔ 0 ≤ Multiplicative.toAdd (deg φ) := by
  constructor
  · rintro ⟨cs, ts, h, he⟩
    rw [← length_eq φ cs ts h he]; positivity
  · intro hn
    obtain ⟨k, hk⟩ := ab_zpow φ
    have hdk : Multiplicative.toAdd (deg φ) = k := by
      have := congrArg (Abelianization.lift deg) hk
      simp only [Abelianization.lift_apply_of, map_zpow, deg_σ₁] at this
      rw [this]; simp
    have hmem : φ * σ₁ ^ (-k) ∈ commutator B3 := by
      rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, hk, map_zpow, ← zpow_add]
      simp
    obtain ⟨cs, hcs⟩ := mem_commutator _ hmem
    have hk0 : 0 ≤ k := hdk ▸ hn
    refine ⟨cs, List.replicate k.toNat σ₁, ?_, ?_⟩
    · intro t ht
      rw [List.eq_of_mem_replicate ht]
      exact ⟨1, by simp⟩
    · rw [hcs, List.prod_replicate, ← zpow_natCast, Int.toNat_of_nonneg hk0, mul_assoc,
        ← zpow_add]
      simp

end P4Mo327372

theorem OMA.solution : type_of% @OMA.S_mo_327372_c2.main :=
  ⟨by simp [P4Mo327372.deg_σ₁], by simp [P4Mo327372.deg_σ₂], P4Mo327372.char,
    P4Mo327372.length_eq⟩
