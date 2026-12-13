import OMAStatements.S_mo_368381
import Mathlib
-- Credit: @pankajarm

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_368381.main := by
  intro U hU
  have hU' : (U : Filter ℕ) ≤ atTop := hU.trans_eq Nat.cofinite_eq_atTop
  let embed : ℝ →+* Filter.Germ (U : Filter ℕ) ℝ :=
    (Filter.Germ.coeRingHom (U : Filter ℕ)).comp (Pi.constRingHom ℕ ℝ)
  have hemb : ∀ r : ℝ, embed r = ((fun _ : ℕ => r : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ) :=
    fun r => rfl
  have hω : ∀ r : ℝ, embed r < ((fun n : ℕ => (n : ℝ) : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ) := by
    intro r
    rw [hemb, Filter.Germ.coe_lt]
    exact (tendsto_natCast_atTop_atTop.eventually_gt_atTop r).filter_mono hU'
  refine ⟨embed, ?_, ?_, ?_, ⟨_, hω⟩⟩
  · intro x y hxy
    rw [hemb, hemb, Filter.Germ.coe_lt]
    exact Eventually.of_forall fun _ => hxy
  · intro hs
    obtain ⟨r, hr⟩ := hs ((fun n : ℕ => (n : ℝ) : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ)
    have := hω r
    rw [hr] at this
    exact lt_irrefl _ this
  · refine ⟨((fun n : ℕ => 1 / ((n : ℝ) + 1) : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ), ?_, ?_⟩
    · rw [Filter.Germ.coe_pos]
      exact Eventually.of_forall fun n => by positivity
    · intro r hr
      rw [hemb, Filter.Germ.coe_lt]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hr).filter_mono hU'
