import OMAStatements.S_mo_196022
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_196022.X

open MvPolynomial

theorem descent (k K G : Type) [Field k] [Infinite k] [Field K] [Algebra k K] [Group G]
    (n : ℕ) (ρ₁ ρ₂ : G →* Matrix (Fin n) (Fin n) k)
    (P : Matrix (Fin n) (Fin n) K) (hP : IsUnit P.det)
    (hI : ∀ g : G, P * (ρ₁ g).map (algebraMap k K) = (ρ₂ g).map (algebraMap k K) * P) :
    ∃ Q : Matrix (Fin n) (Fin n) k, IsUnit Q.det ∧ ∀ g : G, Q * ρ₁ g = ρ₂ g * Q := by
  let W : Submodule k K := Submodule.span k (Set.range fun p : Fin n × Fin n => P p.1 p.2)
  have : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range _)
  let bb := Module.finBasis k W
  let m := Module.finrank k W
  let b : Fin m → K := fun j => (bb j : K)
  have hb : LinearIndependent k b :=
    bb.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have mem : ∀ a c, P a c ∈ W := fun a c => Submodule.subset_span ⟨(a, c), rfl⟩
  let Pj : Fin m → Matrix (Fin n) (Fin n) k := fun j a c => bb.repr ⟨P a c, mem a c⟩ j
  have hPe : ∀ a c, P a c = ∑ j, b j * algebraMap k K (Pj j a c) := by
    intro a c
    have h : ((∑ i, bb.repr ⟨P a c, mem a c⟩ i • bb i : W) : K) = P a c :=
      congrArg Subtype.val (bb.sum_repr ⟨P a c, mem a c⟩)
    refine h.symm.trans ?_
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def, b, Pj]
    apply Finset.sum_congr rfl
    intro j _
    ring
  -- intertwining for each Pj
  have hPj : ∀ j g, Pj j * ρ₁ g = ρ₂ g * Pj j := by
    intro j g
    ext a c
    have key : ∀ i, (Pj i * ρ₁ g - ρ₂ g * Pj i) a c = 0 := by
      have hsum : ∑ i, (Pj i * ρ₁ g - ρ₂ g * Pj i) a c • b i = 0 := by
        have h1 := congrFun (congrFun (hI g) a) c
        simp only [Matrix.mul_apply, Matrix.map_apply, hPe] at h1
        simp only [Algebra.smul_def, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum,
          map_mul]
        simp only [Finset.sum_mul, Finset.mul_sum] at h1
        rw [Finset.sum_comm] at h1
        conv_rhs at h1 => rw [Finset.sum_comm]
        have : ∀ x y : K, x = y → x - y = 0 := fun x y h => by rw [h, sub_self]
        have h2 := this _ _ h1
        rw [← h2, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        ring
      exact fun i => Fintype.linearIndependent_iff.mp hb _ hsum i
    have := key j
    rw [Matrix.sub_apply, sub_eq_zero] at this
    exact this
  -- the determinant polynomial
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) k) :=
    Matrix.of fun a c => ∑ j, X j * C (Pj j a c)
  have hMb : (aeval b).toRingHom.mapMatrix M = P := by
    ext a c
    simp [M, hPe a c]
  have hF : M.det ≠ 0 := by
    intro h0
    have := RingHom.map_det (aeval b).toRingHom M
    rw [hMb, h0, map_zero] at this
    exact hP.ne_zero this.symm
  have hc : ∃ c : Fin m → k, eval c M.det ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hF
    apply MvPolynomial.funext
    intro x
    rw [hcon x, map_zero]
  obtain ⟨c, hc⟩ := hc
  let Q : Matrix (Fin n) (Fin n) k := ∑ j, c j • Pj j
  have hMc : (eval c).mapMatrix M = Q := by
    ext a d
    simp [M, Q, Matrix.sum_apply]
  refine ⟨Q, ?_, fun g => ?_⟩
  · have := RingHom.map_det (eval c) M
    rw [hMc] at this
    rw [← this]
    exact Ne.isUnit hc
  · simp only [Q, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hPj]

end OMA.S_mo_196022.X

theorem OMA.solution : type_of% @OMA.S_mo_196022.main := by
  intro k K G _ _ _ _ _ n ρ₁ ρ₂ ⟨P, hP, hI⟩
  exact OMA.S_mo_196022.X.descent k K G n ρ₁ ρ₂ P hP hI
