import OMAStatements.S_mo_396893
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_396893.main := by
  intro Prog _ evWrite
  dsimp only
  have hW : ∀ γ : Ordinal.{0},
      ({x | ∃ p : Prog, evWrite p γ = some x} : Set (ℕ → Bool)).Countable := by
    intro γ
    have : ({x | ∃ p : Prog, evWrite p γ = some x} : Set (ℕ → Bool)) =
        ⋃ p, {x | evWrite p γ = some x} := by
      ext x; simp
    rw [this]
    refine Set.countable_iUnion (fun p => Set.Subsingleton.countable ?_)
    intro x hx y hy
    have hx' : evWrite p γ = some x := hx
    have hy' : evWrite p γ = some y := hy
    rw [hx'] at hy'
    exact Option.some_inj.1 hy'
  have hU : ¬ Countable (Set.Iio (Cardinal.aleph 1).ord) := by
    intro h
    have h1 := Cardinal.mk_le_aleph0_iff.2 h
    rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord] at h1
    exact absurd (Cardinal.lift_le_aleph0.1 h1) (not_le.2 Cardinal.aleph0_lt_aleph_one)
  refine ⟨hW, hU, ?_⟩
  intro code hcode hall
  by_contra hcon
  push Not at hcon
  have hsub : ∀ β, code β ∈
      ({x | ∃ p : Prog, evWrite p (Cardinal.aleph 1).ord = some x} : Set (ℕ → Bool)) := by
    intro β
    obtain ⟨α, hα, hmem⟩ := hall β
    exact hcon α (code β) hα hmem
  have : Countable
      ({x | ∃ p : Prog, evWrite p (Cardinal.aleph 1).ord = some x} : Set (ℕ → Bool)) :=
    (hW _).to_subtype
  exact hU ((Set.injective_codRestrict hsub).2 hcode).countable
