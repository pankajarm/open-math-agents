import OMAStatements.S_mo_311351_c2
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.NatInt
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.RingTheory.Coprime.Basic

open OMA.S_mo_311351_c2

theorem OMA.solution : type_of% @OMA.S_mo_311351_c2.main := by
  intro G A _ _ _ p ho hd
  have commute (g : G) (m : ℤ) (v : A) : g • m • v = m • g • v :=
    map_zsmul (DistribSMul.toAddMonoidHom A g) m v
  have step (x : A) (hx : ∀ g : G, g • x = x) :
      ∃ z : A, (∀ g : G, g • z = z) ∧ p • z = x := by
    obtain ⟨y,hy⟩ := hd x
    obtain ⟨s,hs,a,b,hab⟩ := ho y
    let t := ∑ z ∈ s, z
    have ht (g : G) : g • t = t := by
      unfold t
      rw [Finset.smul_sum]
      refine Finset.sum_bij' (fun z _ => g • z) (fun z _ => g⁻¹ • z) ?_ ?_ ?_ ?_ (by intros; rfl)
      · exact fun z hz => (hs _).mpr (MulAction.mem_orbit_of_mem_orbit g ((hs z).mp hz))
      · exact fun z hz => (hs _).mpr (MulAction.mem_orbit_of_mem_orbit g⁻¹ ((hs z).mp hz))
      · exact fun z _ => inv_smul_smul g z
      · exact fun z _ => smul_inv_smul g z
    have hpt : p • t = (s.card : ℤ) • x := by
      unfold t
      rw [Finset.smul_sum, natCast_zsmul, ← Finset.sum_const]
      refine Finset.sum_congr rfl ?_
      intro z hz
      obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp ((hs z).mp hz)
      rw [← commute, hy, hx]
    refine ⟨a • t + b • x, ?_, ?_⟩
    · intro g
      rw [smul_add, commute, commute g b, ht, hx]
    · rw [smul_add, smul_comm p a, hpt, smul_comm p b, ← mul_smul, ← mul_smul,
          ← add_smul, hab, one_smul]
  intro n x hx
  induction n with
  | zero => exact ⟨x,hx,by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := ih
    obtain ⟨z,hz,h⟩ := step y hy
    exact ⟨z,hz,by rw [pow_succ, mul_smul, h, he]⟩
