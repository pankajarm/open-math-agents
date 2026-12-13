import OMAStatements.S_mo_394677
import Mathlib
-- Credit: @pankajarm

namespace X199w6A

theorem units_trivial {α : Type} (u : (Multiplicative (α →₀ ℕ))ˣ) : u = 1 := by
  have h := congrArg Multiplicative.toAdd u.val_inv
  simp only [toAdd_mul, toAdd_one] at h
  have h2 := (add_eq_zero.mp h).1
  apply Units.ext
  show Multiplicative.toAdd (u : Multiplicative (α →₀ ℕ)) = Multiplicative.toAdd 1
  rw [h2]; rfl

instance instSub {α : Type} : Subsingleton (Multiplicative (α →₀ ℕ))ˣ :=
  ⟨fun u v => by rw [units_trivial u, units_trivial v]⟩

open Classical in
theorem prod_eq {α : Type} (s : Multiset α) :
    (s.map fun a => Multiplicative.ofAdd (Finsupp.single a 1)).prod =
      Multiplicative.ofAdd (Multiset.toFinsupp s) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
    rfl

theorem deg_one {α : Type} (a : α) (y z : Multiplicative (α →₀ ℕ))
    (h : Multiplicative.ofAdd (Finsupp.single a 1) = y * z) : y = 1 ∨ z = 1 := by
  have h2 := congrArg (fun w => Finsupp.degree (Multiplicative.toAdd w)) h
  simp only [toAdd_ofAdd, toAdd_mul, map_add, Finsupp.degree_single] at h2
  rcases Nat.eq_zero_or_pos (Finsupp.degree (Multiplicative.toAdd y)) with hy | hy
  · left
    rw [Finsupp.degree_eq_zero_iff] at hy
    apply_fun Multiplicative.toAdd
    simpa using hy
  · right
    have hz : Finsupp.degree (Multiplicative.toAdd z) = 0 := by omega
    rw [Finsupp.degree_eq_zero_iff] at hz
    apply_fun Multiplicative.toAdd
    simpa using hz

theorem irr_iff {α : Type} (x : Multiplicative (α →₀ ℕ)) :
    Irreducible x ↔ ∃ a : α, x = Multiplicative.ofAdd (Finsupp.single a 1) := by
  constructor
  · intro hx
    have hne : Multiplicative.toAdd x ≠ 0 := by
      intro h0
      apply hx.not_isUnit
      have : x = 1 := by
        apply_fun Multiplicative.toAdd
        simpa using h0
      rw [this]; exact isUnit_one
    obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp hne
    have hle : Finsupp.single a 1 ≤ Multiplicative.toAdd x := by
      rw [Finsupp.single_le_iff]
      simp only [Finsupp.coe_zero, Pi.zero_apply] at ha
      omega
    have hdec : x = Multiplicative.ofAdd (Finsupp.single a 1) *
        Multiplicative.ofAdd (Multiplicative.toAdd x - Finsupp.single a 1) := by
      apply_fun Multiplicative.toAdd
      simp only [toAdd_mul, toAdd_ofAdd]
      exact (add_tsub_cancel_of_le hle).symm
    rcases hx.isUnit_or_isUnit hdec with hu | hu
    · exfalso
      rw [isUnit_iff_eq_one] at hu
      have := congrArg (fun w : Multiplicative (α →₀ ℕ) => (Multiplicative.toAdd w : α →₀ ℕ) a) hu
      simp at this
    · rw [isUnit_iff_eq_one] at hu
      refine ⟨a, ?_⟩
      rw [hdec, hu, mul_one]
  · rintro ⟨a, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [isUnit_iff_eq_one]
      intro h
      have := congrArg (fun w : Multiplicative (α →₀ ℕ) => (Multiplicative.toAdd w : α →₀ ℕ) a) h
      simp at this
    · intro y z h
      rcases deg_one a y z h with h1 | h1
      · left; rw [h1]; exact isUnit_one
      · right; rw [h1]; exact isUnit_one

end X199w6A

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_394677.main := by
  intro α
  refine ⟨inferInstance, X199w6A.units_trivial, X199w6A.irr_iff, ?_⟩
  intro x
  refine ⟨Finsupp.toMultiset (Multiplicative.toAdd x), ?_, ?_⟩
  · simp only
    rw [X199w6A.prod_eq]
    apply_fun Multiplicative.toAdd
    simp
  · intro s hs
    rw [X199w6A.prod_eq] at hs
    apply Multiset.toFinsupp.injective
    rw [hs]
    simp
