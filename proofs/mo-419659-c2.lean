import OMAStatements.S_mo_419659_c2
import Mathlib.RingTheory.OrzechProperty
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

open OMA.S_mo_419659_c2

private theorem nondeg {K S : Type} [Field K] {d : Nat} (w : S → K) (x : Pairs S d)
    (hw : ∀ i, w (x i) ≠ 0) (u : Tangent K d)
    (h : ∀ v, traceForm w x u v = 0) : u = 0 := by
  funext i
  have ht (v : K × K) : (u i).1 * v.2 - (u i).2 * v.1 = 0 := by
    have e := h (fun j => if j = i then v else 0)
    unfold traceForm at e
    rw [Finset.sum_eq_single i] at e
    · simp only at e
      have hc : (if i.1 then -w (x i) else w (x i)) ≠ 0 := by
        split
        · exact neg_ne_zero.mpr (hw i)
        · exact hw i
      exact (mul_eq_zero.mp e).resolve_left hc
    · intro b _ hb
      simp [hb]
    · simp
  apply Prod.ext
  · simpa using ht (0,1)
  · simpa using ht (1,0)

private theorem count_fibre {S A K : Type} [TopologicalSpace S] [SecondCountableTopology S]
    [AddCommGroup A] [Field K] [OrzechProperty K] {d : Nat} (cl : S → A) (w : S → K)
    (x : Pairs S d) (hx : regular cl w x) (hw : ∀ i, w (x i) ≠ 0) :
    (fibre cl x).Countable := by
  obtain ⟨B, hB, hreg⟩ := hx
  have hc (j : Nat) : (B j).Countable := by
    apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro y hy
    obtain ⟨r, P, Q, hP, hpair, htrace, hlocal⟩ := hreg j y hy
    have hker (u : Fin r → K) (hu : Q u = 0) : u = 0 := by
      apply hpair u _ hu
      apply nondeg w x hw
      intro z
      obtain ⟨v, rfl⟩ := hP z
      rw [htrace, hu]
      simp [traceForm]
    have hQ : Function.Injective Q := by
      intro u v h
      exact sub_eq_zero.mp (hker (u-v) (by rw [map_sub, h, sub_self]))
    exact hlocal (OrzechProperty.injective_of_surjective_of_injective Q P hQ hP)
  apply ((Set.countable_iUnion hc).image forget).mono
  intro z hz
  induction z using Quot.inductionOn with
  | h y =>
    have e : signedClass cl y = signedClass cl x := hz
    exact ⟨y, Set.mem_iUnion.mpr ((hB y).mp e), rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_419659_c2.main := by
  intro S A K _ _ _ _ _ d cl w
  refine ⟨count_fibre cl w, ?_⟩
  intro hopen hd p
  apply Classical.byContradiction
  intro hp
  let U : Set (Pairs S d) := ⋂ i : Labels d, {x | w (x i) ≠ 0}
  have ho : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    exact hopen.preimage (continuous_apply (A := fun _ : Labels d => S) i)
  have hu : U.Nonempty := ⟨fun _ => p, Set.mem_iInter.mpr (fun _ => hp)⟩
  obtain ⟨x, ⟨hr,hunc⟩, hmem⟩ := hd.exists_mem_open ho hu
  exact hunc (count_fibre cl w x hr (Set.mem_iInter.mp hmem))
