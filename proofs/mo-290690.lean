import OMAStatements.S_mo_290690
import Mathlib

namespace OMA.W3004.D290690

open OMA.S_mo_290690

theorem base_good : (![0, 0, 1] : Coordinates) ∈ goodCycles := by
  rintro ⟨p, _, hp⟩
  have h := hp (Set.mem_range_self 0)
  simp only [support, divisor, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  obtain ⟨h1, h2⟩ := h
  simp [h2] at h1

theorem near_bad (ε : ℂ) (hε : ε ≠ 0) : (![ε, 0, 1] : Coordinates) ∉ goodCycles := by
  intro h
  apply h
  refine ⟨![![0, 1 / ε, 0], ![0, 1 / ε, 1]], ?_, ?_⟩
  · apply affineIndependent_of_ne
    intro heq
    have := congrFun heq 2
    simp at this
  · rintro x ⟨i, rfl⟩
    fin_cases i <;>
      simp [support, divisor, hε]

theorem not_open : ¬ IsOpen goodCycles := by
  intro hO
  let f : ℂ → Coordinates := fun ε => ![ε, 0, 1]
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have hU : IsOpen (f ⁻¹' goodCycles) := hO.preimage hf
  have h0 : (0 : ℂ) ∈ f ⁻¹' goodCycles := base_good
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  have hmem : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hne : ((r / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    linarith
  exact near_bad _ hne (hball hmem)

theorem result : ¬ IsZariskiOpen goodCycles := by
  rintro ⟨E, hE⟩
  apply not_open
  have hC : IsClosed goodCyclesᶜ := by
    rw [hE]
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval f) continuous_const
  simpa using hC.isOpen_compl

end OMA.W3004.D290690

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290690.main) := OMA.W3004.D290690.result
