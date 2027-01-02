import OMAStatements.S_mo_241782_c2
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Topology.Separation.Hausdorff

open OMA.S_mo_241782_c2 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_241782_c2.main := by
  constructor
  · intro K A _ _ _ _ _ M τ E hτ fac ran tr bim lim x
    constructor
    · intro hx
      have stage (n : ℕ) : E n x = algebraMap K A (τ x) := by
        have cen (y : A) (hy : y ∈ M n) : E n x * y = y * E n x := by
          obtain ⟨l,r⟩ := bim n x y hy
          rw [← l, hx y, r]
        obtain ⟨c,hc⟩ := fac n _ (ran n x) cen
        have h : τ x = c := by
          rw [← tr n x, hc, Algebra.algebraMap_eq_smul_one, map_smul, hτ, smul_eq_mul, mul_one]
        rw [hc, h]
      have hlim := lim x
      have seq : (fun n => E n x) = fun _ => algebraMap K A (τ x) := funext stage
      rw [seq] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · intro hx y
      exact (congrArg (fun t => t*y) hx).trans
        ((Algebra.commutes (τ x) y).trans (congrArg (fun t => y*t) hx.symm))
  · intro I fus S e he unit bound
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, hz⟩
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨_, bound n m x y z hn hm hz⟩
    · intro hz
      exact ⟨e, Set.mem_iUnion.mpr ⟨0, he⟩, z, hz, unit z⟩
