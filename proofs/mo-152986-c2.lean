import OMAStatements.S_mo_152986_c2
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.GroupTheory.OrderOfElement

open OMA.S_mo_152986_c2

theorem OMA.solution : type_of% @OMA.S_mo_152986_c2.main := by
  classical
  intro G _ _ R _
  have cn (g : G) : (normElt R G).coeff g = 1 := by
    simp [normElt, Finsupp.finsetSum_apply]
  let q : MonoidAlgebra R G →ₗ[R] ({g : G // g ≠ 1} → R) :=
    { toFun := fun x g => x.coeff g.val - x.coeff 1
      map_add' := by
        intro x y
        funext g
        simp [add_sub_add_comm]
      map_smul' := by
        intro c x
        funext g
        simp [mul_sub] }
  have onto : Function.Surjective q := by
    intro b
    let f : G → R := fun g => if h : g = 1 then 0 else b ⟨g,h⟩
    refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f), ?_⟩
    funext g
    change f g.val - f 1 = b g
    simp [f,g.property]
  have ker : (condition R G).restrictScalars R = LinearMap.ker q := by
    ext x
    change x ∈ Ideal.span {normElt R G} ↔ q x = 0
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨u,rfl⟩
      funext g
      change (normElt R G * u).coeff g.val - (normElt R G * u).coeff 1 = 0
      rw [mul_comm,MonoidAlgebra.coeff_mul_apply_left,MonoidAlgebra.coeff_mul_apply_left]
      simp_rw [cn]
      exact sub_self _
    · intro h
      refine ⟨MonoidAlgebra.single 1 (x.coeff 1),?_⟩
      ext g
      rw [MonoidAlgebra.coeff_mul_single_apply,cn,one_mul]
      by_cases hg : g = 1
      · rw [hg]
      exact sub_eq_zero.mp (congrFun h ⟨g,hg⟩)
  refine ⟨⟨(Submodule.Quotient.restrictScalarsEquiv R (condition R G)).symm.trans
    ((Submodule.quotEquivOfEq _ _ ker).trans (q.quotKerEquivOfSurjective onto))⟩,?_,?_⟩
  · intro S _ _ χ
    let f := MonoidAlgebra.lift R S G χ
    have eval : f (normElt R G) = ∑ g, χ g := by simp [f,normElt]
    constructor
    · rintro ⟨φ,hφ,_⟩
      have h := DFunLike.congr_fun hφ (normElt R G)
      change φ (Ideal.Quotient.mk (condition R G) (normElt R G)) = f (normElt R G) at h
      have mem : normElt R G ∈ condition R G := Ideal.subset_span (Set.mem_singleton _)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr mem,map_zero,eval] at h
      exact h.symm
    · intro h
      have hz : ∀ x ∈ condition R G, f x = 0 := by
        intro x hx
        obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hx
        rw [map_mul,eval,h,zero_mul]
      have hc := Ideal.Quotient.liftₐ_comp (condition R G) f hz
      refine ⟨_,hc,?_⟩
      intro ψ hψ
      exact Ideal.Quotient.algHom_ext R (hψ.trans hc.symm)
  · intro p _ hp K _ χ
    have hpow : χ ^ p = 1 := by
      ext g
      change χ g ^ p = 1
      rw [← map_pow,hp,map_one]
    rw [orderOf_eq_prime_iff,and_iff_right hpow]
    by_cases h : χ = 1
    · simp [h]
    refine iff_of_true ?_ (Or.inl h)
    obtain ⟨a,ha⟩ := DFunLike.ne_iff.mp h
    apply eq_zero_of_mul_eq_self_left (show χ a ≠ 1 from ha)
    have reindex := Equiv.sum_comp (Equiv.mulLeft a) (fun g => χ g)
    change (∑ g, χ (a * g)) = ∑ g, χ g at reindex
    simpa only [map_mul,← Finset.mul_sum] using reindex
