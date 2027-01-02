import OMAStatements.S_mo_140076_c2
import Mathlib.LinearAlgebra.Dual.Lemmas

open OMA.S_mo_140076_c2

theorem OMA.solution : type_of% @OMA.S_mo_140076_c2.main := by
  intro K G V I _ _ _ _ ρ L H N χ r w _ hr cover equiv fin hw
  have shift (a b : G) (v : V) : W ρ L v (a*b) = W ρ L (ρ b v) a := by
    unfold W
    rw [map_mul]
    rfl
  constructor
  · intro test
    let forms (i : I) := L.comp (ρ (r i))
    let target := L.comp (ρ w)
    have hk : (⨅ i, LinearMap.ker (forms i)) ≤ LinearMap.ker target := by
      intro v hv
      apply test v
      intro h hh
      obtain ⟨i,n,rfl⟩ := cover h hh
      have h0 : L (ρ (r i) v) = 0 :=
        LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv i)
      rw [shift,equiv,h0,mul_zero]
    have mem : target ∈ Submodule.span K (Set.range forms) := by
      rcases fin with h|h
      · exact FiniteDimensional.mem_span_of_iInf_ker_le_ker hk
      · exact mem_span_of_iInf_ker_le_ker hk
    obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp mem
    have formula (v : V) (g : G) :
        W ρ L v (w*g) = ∑ i ∈ c.support, c i * W ρ L v (r i*g) := by
      simp only [shift]
      have he := LinearMap.congr_fun hc (ρ g v)
      simpa only [Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
        target,forms,LinearMap.comp_apply,W] using he.symm
    refine ⟨c,fun v g => ⟨formula v g,?_⟩⟩
    simpa only [← mul_assoc,hw,one_mul] using formula v (w*g)
  · rintro ⟨c,hc⟩ v hv
    have he := (hc v 1).1
    simp only [mul_one] at he
    rw [he]
    exact Finset.sum_eq_zero fun i _ => by rw [hv _ (hr i),mul_zero]
