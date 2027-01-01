import OMAStatements.S_mo_349251_c2
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.Defs

open OMA.S_mo_349251_c2
open scoped CompactlySupported

private lemma boundMode {I : Type} (p : Config I) (x : I × ℕ) (hx : p x ≠ 0) :
    p x ≤ energy p ∧ x.2 < energy p := by
  have hb : p x * (x.2+1) ≤ energy p := by
    unfold energy
    exact Finset.single_le_sum (f := fun i => p i * (i.2 + 1))
      (fun i _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hx)
  exact ⟨(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hb,
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hx)).trans hb⟩

private lemma finiteEnergy (I : Type) [Fintype I] (n : ℕ) :
    Finite {p : Config I // energy p = n} := by
  let code (p : {p : Config I // energy p = n}) (x : I × Fin n) : Fin (n+1) :=
    ⟨p.val (x.1, x.2.val), by
      by_cases h : p.val (x.1, x.2.val) = 0
      · rw [h]; exact Nat.succ_pos _
      · exact Nat.lt_succ_of_le ((boundMode p.val _ h).1.trans p.property.le)⟩
  apply Finite.of_injective code
  intro p q h
  apply Subtype.ext
  apply Finsupp.ext
  rintro ⟨i,j⟩
  by_cases hj : j < n
  · exact congrArg Fin.val (congrFun h (i, ⟨j,hj⟩))
  · have vanish (r : {p : Config I // energy p = n}) : r.val (i,j) = 0 := by
      by_contra hn
      exact hj (lt_of_lt_of_le (boundMode r.val _ hn).2 r.property.le)
    exact (vanish p).trans (vanish q).symm

private noncomputable def compactEquiv (X : Type) [TopologicalSpace X] [DiscreteTopology X] :
    (X →₀ ℂ) ≃ₗ[ℂ] C_c(X, ℂ) where
  toFun f := ⟨⟨f, continuous_of_discreteTopology⟩, by
    change HasCompactSupport (f : X → ℂ)
    rw [HasCompactSupport, tsupport, closure_discrete, isCompact_iff_finite]
    exact f.hasFiniteSupport⟩
  invFun g := Finsupp.ofSupportFinite g (by
    have h := g.hasCompactSupport
    rw [HasCompactSupport, tsupport, closure_discrete, isCompact_iff_finite] at h
    exact h)
  left_inv f := Finsupp.ext fun x => rfl
  right_inv g := CompactlySupportedContinuousMap.ext fun x => rfl
  map_add' _ _ := CompactlySupportedContinuousMap.ext fun x => rfl
  map_smul' _ _ := CompactlySupportedContinuousMap.ext fun x => rfl

theorem OMA.solution : type_of% @OMA.S_mo_349251_c2.main := by
  intro I _ _ _
  refine ⟨finiteEnergy I, ?_⟩
  intro M _ _ b
  let F := b.repr.trans (compactEquiv (Config I))
  refine ⟨F, ?_, ?_⟩
  · intro p q
    change b.repr (b p) q = _
    rw [b.repr_self]
  · intro L _ κ D hD
    let T := fun m x => F.conj (D m x)
    have hT (m : ℤ) (x : L) (u : M) : T m x (F u) = F (D m x u) := by
      simp [T, LinearEquiv.conj_apply_apply]
    refine ⟨T, ?_, hT⟩
    intro m n x y v
    obtain ⟨u, rfl⟩ := F.surjective v
    rw [hT, hT, hT, hT, hT, ← map_sub, hD m n x y u, map_add, map_smul]
