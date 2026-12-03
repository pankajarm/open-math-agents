import OMAStatements.S_mo_327662
import Mathlib
open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_327662.main := by
  intro Ω _ μ _ p _ hp a b X P hmesh hlim
  let t0 : (n : ℕ) → (P n).Tags := fun n i =>
    ⟨(P n).endpoint i.castSucc, le_rfl, ((P n).increasing (Fin.castSucc_lt_succ (i := i))).le⟩
  obtain ⟨I, hI⟩ := hlim t0
  refine ⟨I, fun t => ?_⟩
  obtain ⟨J, hJ⟩ := hlim t
  let m : (n : ℕ) → (P n).Tags := fun n => if Even n then t0 n else t n
  obtain ⟨K, hK⟩ := hlim m
  have e2 : StrictMono (fun k : ℕ => 2 * k) := fun x y h => by dsimp only; omega
  have e3 : StrictMono (fun k : ℕ => 2 * k + 1) := fun x y h => by dsimp only; omega
  have h1 := hK.comp e2.tendsto_atTop
  have h1' := hI.comp e2.tendsto_atTop
  have h2 := hK.comp e3.tendsto_atTop
  have h2' := hJ.comp e3.tendsto_atTop
  have q1 : ((fun n => OMA.S_mo_327662.riemannSum X (P n) (m n)) ∘ fun k : ℕ => 2 * k) =
      ((fun n => OMA.S_mo_327662.riemannSum X (P n) (t0 n)) ∘ fun k : ℕ => 2 * k) := by
    funext k
    simp [m]
  have q2 : ((fun n => OMA.S_mo_327662.riemannSum X (P n) (m n)) ∘ fun k : ℕ => 2 * k + 1) =
      ((fun n => OMA.S_mo_327662.riemannSum X (P n) (t n)) ∘ fun k : ℕ => 2 * k + 1) := by
    funext k
    have : ¬ Even (2 * k + 1) := by simp
    simp [m, this]
  rw [q1] at h1
  rw [q2] at h2
  have := tendsto_nhds_unique h1 h1'
  have := tendsto_nhds_unique h2 h2'
  subst_vars
  exact hJ
