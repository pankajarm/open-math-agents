import OMAStatements.S_mo_398253
import Mathlib

theorem OMA.W218.aux398 (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V]
    (k : ℕ) (α : Fin k → V →ₗ[F] V →ₗ[F] F)
    (halt : ∀ i x, α i x x = 0) (hk : k + 2 ≤ Module.finrank F V) :
    ∃ W : Submodule F V, Module.finrank F W = 2 ∧
      ∀ i, ∀ x ∈ W, ∀ y ∈ W, α i x y = 0 := by
  have hpos : 0 < Module.finrank F V := by omega
  have : Nontrivial V := Module.finrank_pos_iff.mp hpos
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  let φ : V →ₗ[F] (Fin k → F) := LinearMap.pi (fun i => α i u)
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hr : Module.finrank F (LinearMap.range φ) ≤ k := by
    have := Submodule.finrank_le (LinearMap.range φ)
    simpa using this
  have hker : 2 ≤ Module.finrank F (LinearMap.ker φ) := by omega
  have hnle : ¬ (LinearMap.ker φ ≤ Submodule.span F {u}) := by
    intro hle
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank F (Submodule.span F {u}) ≤ 1 := by
      rw [finrank_span_singleton hu]
    omega
  obtain ⟨v, hv, hvn⟩ := Set.not_subset.mp hnle
  have huv : ∀ i, α i u v = 0 := by
    intro i
    have : φ v = 0 := hv
    have := congrFun this i
    simpa [φ] using this
  have hvu : ∀ i, α i v u = 0 := by
    intro i
    have h := halt i (u + v)
    simp only [map_add, LinearMap.add_apply, halt, huv i] at h
    simpa using h
  have hli : LinearIndependent F ![u, v] := by
    rw [LinearIndependent.pair_iff' hu]
    intro a ha
    apply hvn
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨a, ha⟩
  refine ⟨Submodule.span F (Set.range ![u, v]), ?_, ?_⟩
  · rw [finrank_span_eq_card hli]; simp
  · intro i x hx y hy
    have hr2 : Set.range ![u, v] = {u, v} := by
      ext z; simp [eq_comm, or_comm]
    rw [hr2, Submodule.mem_span_pair] at hx hy
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    simp [halt, huv i, hvu i]

theorem OMA.solution : type_of% @OMA.S_mo_398253.main := OMA.W218.aux398
