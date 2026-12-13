import OMAStatements.S_mo_326981
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_326981

theorem OMA.pk_notcont : ¬ Continuous pawlikowski := by
  intro h
  have h1 : Continuous (fun a : OnePoint ℕ => pawlikowski (fun _ => a) 0) :=
    (continuous_apply 0).comp (h.comp (continuous_pi fun _ => continuous_id))
  have h2 : IsOpen ((fun a : OnePoint ℕ => pawlikowski (fun _ => a) 0) ⁻¹' {0}) :=
    (isOpen_discrete _).preimage h1
  have h3 : ((fun a : OnePoint ℕ => pawlikowski (fun _ => a) 0) ⁻¹' {0}) = {OnePoint.infty} := by
    ext a
    cases a with
    | infty => simp [pawlikowski, onePointNatEquiv]
    | coe n => simp [pawlikowski, onePointNatEquiv]
  rw [h3, OnePoint.isOpen_iff_of_mem (Set.mem_singleton _)] at h2
  have h4 : ((OnePoint.some : ℕ → OnePoint ℕ) ⁻¹' {OnePoint.infty})ᶜ = Set.univ := by
    ext n; simp
  rw [h4] at h2
  exact Set.infinite_univ (h2.2.finite_of_discrete)

theorem OMA.solution : type_of% @OMA.S_mo_326981.main := by
  refine ⟨?_, OMA.pk_notcont, ?_, ?_, ?_⟩
  · rw [Function.bijective_iff_has_inverse]
    refine ⟨fun y k => onePointNatEquiv.symm (y k), fun x => ?_, fun y => ?_⟩
    · funext k; simp [pawlikowski]
    · funext k; simp [pawlikowski]
  · rintro X Y hXY ⟨C, hC, hc⟩
    exact ⟨C, hXY.trans hC, hc⟩
  · intro U hU
    choose C hC hc using hU
    refine ⟨fun m => C (Nat.unpair m).1 (Nat.unpair m).2, ?_, fun m => hc _ _⟩
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hC k hk)
    refine Set.mem_iUnion.2 ⟨Nat.pair k j, ?_⟩
    simpa [Nat.unpair_pair] using hj
  · intro X hX
    obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.1 hX
    refine ⟨fun n => {f n}, ?_, fun n => ?_⟩
    · intro x hx
      obtain ⟨n, rfl⟩ := hf hx
      exact Set.mem_iUnion.2 ⟨n, rfl⟩
    · refine continuous_of_const fun p q => ?_
      rw [Set.mem_singleton_iff.1 p.2, Set.mem_singleton_iff.1 q.2]
