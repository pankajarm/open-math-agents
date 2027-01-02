import OMAStatements.S_mo_30176_c2
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

open OMA.S_mo_30176_c2 MvPolynomial
open scoped IsMulCommutative

private theorem rtt_iff {A : Type} [Ring A] (t : ℕ → A) :
    RTT t ↔ ∀ i j, t i * t j = t j * t i := by
  constructor
  · intro ht
    have hz : ∀ r s, bracket t r s = 0 := by
      intro r
      induction r with
      | zero => intro s; simp [bracket, mode]
      | succ r ih =>
        intro s
        have e := ht r s
        rw [ih, ih, sub_zero] at e
        exact e
    intro i j
    exact sub_eq_zero.mp (hz (i+1) (j+1))
  · intro hc
    have hz : ∀ r s, bracket t r s = 0 := by
      intro r s
      cases r <;> cases s <;> simp [bracket, mode, hc]
    intro r s
    rw [hz, hz, hz, sub_zero]

theorem OMA.solution : type_of% @OMA.S_mo_30176_c2.main := by
  intro K _
  refine ⟨(rtt_iff _).mpr (fun i j => mul_comm _ _), ?_⟩
  intro A _ _ t
  refine ⟨rtt_iff t, ?_⟩
  rw [rtt_iff]
  constructor
  · intro hc
    have hcomm : ∀ x ∈ Set.range t, ∀ y ∈ Set.range t, x * y = y * x := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact hc i j
    let S := Algebra.adjoin K (Set.range t)
    letI : IsMulCommutative S := Algebra.isMulCommutative_adjoin K hcomm
    let g : ℕ → S := fun i => ⟨t i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
    let φ : MvPolynomial ℕ K →ₐ[K] A := S.val.comp (aeval g)
    have hφ : ∀ i, φ (X i) = t i := by
      intro i
      change S.val (aeval g (X i)) = _
      rw [aeval_X]
      rfl
    exact ⟨φ, hφ, fun ψ hψ => MvPolynomial.algHom_ext (fun i => (hψ i).trans (hφ i).symm)⟩
  · rintro ⟨φ,hφ,_⟩ i j
    rw [← hφ i, ← hφ j, ← map_mul, ← map_mul, mul_comm]
