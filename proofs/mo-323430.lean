import OMAStatements.S_mo_323430
import Mathlib
-- Credit: @pankajarm

theorem OMA.not_countable_nat_int_x203 : ¬ Countable (ℕ → ℤ) := by
  classical
  intro hc
  have hinj : Function.Injective (fun (s : Set ℕ) (n : ℕ) => if n ∈ s then (1 : ℤ) else 0) := by
    intro s t hst
    ext n
    have := congrFun hst n
    by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp_all
  have : Countable (Set ℕ) := hinj.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

theorem OMA.not_fg_nat_int_x203 : ¬ AddGroup.FG (ℕ → ℤ) := by
  intro hfg
  have hmf : Module.Finite ℤ (ℕ → ℤ) := Module.Finite.iff_addGroup_fg.mpr hfg
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ (ℕ → ℤ)
  exact OMA.not_countable_nat_int_x203 (hf.countable)

theorem OMA.solution : type_of% @OMA.S_mo_323430.main := by
  refine ⟨inferInstance, inferInstance, ?_, OMA.not_fg_nat_int_x203⟩
  infer_instance
