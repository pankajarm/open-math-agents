import OMAStatements.S_mo_409137_c2
import Mathlib

namespace OMA.S_mo_409137_c2

instance fd (n d : ℕ) : FiniteDimensional ℂ (Form n d) :=
  Module.Finite.iff_fg.2 (MvPolynomial.homogeneousSubmodule_fg (σ := Fin (n + 1)) (R := ℂ) d)

theorem cyc_iff {n d e : ℕ} (F : Form n d) (F' : Form n e) (h : F ≠ 0) (h' : F' ≠ 0) :
    cycle F = cycle F' ↔ Associated F.1 F'.1 := by
  have h0 : F.1 ≠ 0 := fun h1 => h (Subtype.ext h1)
  have h0' : F'.1 ≠ 0 := fun h1 => h' (Subtype.ext h1)
  have e1 := UniqueFactorizationMonoid.factors_prod h0
  have e2 := UniqueFactorizationMonoid.factors_prod h0'
  constructor
  · intro hc
    have : Associates.mk (UniqueFactorizationMonoid.factors F.1).prod =
        Associates.mk (UniqueFactorizationMonoid.factors F'.1).prod := by
      rw [← Associates.prod_mk, ← Associates.prod_mk]; exact congrArg _ hc
    exact e1.symm.trans ((Associates.mk_eq_mk_iff_associated.1 this).trans e2)
  · intro ha
    exact Multiset.map_mk_eq_map_mk_of_rel (UniqueFactorizationMonoid.factors_unique
      (fun _ => UniqueFactorizationMonoid.irreducible_of_factor _)
      (fun _ => UniqueFactorizationMonoid.irreducible_of_factor _) (e1.trans (ha.trans e2.symm)))

theorem assoc_iff {n d : ℕ} (F F' : Form n d) : Associated F.1 F'.1 ↔ ∃ u : ℂ, u ≠ 0 ∧ F' = u • F := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨r, hr, hr'⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 u.isUnit
    refine ⟨r, hr.ne_zero, Subtype.ext ?_⟩
    rw [← hu, hr', Submodule.coe_smul, MvPolynomial.smul_eq_C_mul, mul_comm]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨((IsUnit.mk0 u hu).map (MvPolynomial.C (σ := Fin (n + 1)))).unit, ?_⟩
    rw [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul, mul_comm]; rfl

/-- Multiplication by G. -/
noncomputable def mulG {n e : ℕ} (d : ℕ) (G : Form n e) : Form n d →ₗ[ℂ] Form n (d + e) where
  toFun F := ⟨F.1 * G.1, MvPolynomial.IsHomogeneous.mul F.2 G.2⟩
  map_add' F F' := Subtype.ext (add_mul _ _ _)
  map_smul' c F := Subtype.ext (smul_mul_assoc _ _ _)

theorem mulG_inj {n e : ℕ} (d : ℕ) (G : Form n e) (hG : G ≠ 0) : Function.Injective (mulG d G) := by
  intro F F' h
  have h0 : G.1 ≠ 0 := fun h1 => hG (Subtype.ext h1)
  exact Subtype.ext (mul_right_cancel₀ h0 (congrArg Subtype.val h))

theorem cyc_mul {n d e : ℕ} (F : Form n d) (G : Form n e) (h : F ≠ 0) (h' : G ≠ 0) :
    cycle (mulG d G F) = cycle F + cycle G := by
  have h0 : F.1 ≠ 0 := fun h1 => h (Subtype.ext h1)
  have h0' : G.1 ≠ 0 := fun h1 => h' (Subtype.ext h1)
  rw [cycle, cycle, cycle, ← Multiset.map_add]
  exact Multiset.map_mk_eq_map_mk_of_rel (UniqueFactorizationMonoid.factors_mul h0 h0')


theorem aux :
    (∀ (n d : ℕ) (F F' : Form n d), F ≠ 0 → F' ≠ 0 →
      (cycle F = cycle F' ↔ ∃ u : ℂ, u ≠ 0 ∧ F' = u • F)) ∧
    ∀ (n d e : ℕ) (G : Form n e), G ≠ 0 →
      (∀ F : Form n d, F ≠ 0 → ∃ H : Form n (d + e), H ≠ 0 ∧ cycle H = cycle F + cycle G) ∧
      ∃ (N : ℕ) (ℓ : Fin N → Module.Dual ℂ (Form n (d + e))),
        LinearIndependent ℂ ℓ ∧
        N + Module.finrank ℂ (Form n d) = Module.finrank ℂ (Form n (d + e)) ∧
        ∀ H : Form n (d + e), H ≠ 0 →
          ((∃ F : Form n d, F ≠ 0 ∧ cycle H = cycle F + cycle G) ↔ ∀ i, ℓ i H = 0) := by
  refine ⟨fun n d F F' h h' => (cyc_iff F F' h h').trans (assoc_iff F F'), fun n d e G hG => ?_⟩
  have hinj := mulG_inj d G hG
  have hne : ∀ F : Form n d, F ≠ 0 → mulG d G F ≠ 0 := fun F hF h => hF (hinj (h.trans (map_zero _).symm))
  refine ⟨fun F hF => ⟨mulG d G F, hne F hF, cyc_mul F G hF hG⟩, ?_⟩
  let S : Subspace ℂ (Form n (d + e)) := LinearMap.range (mulG d G)
  let b := Module.finBasis ℂ S.dualAnnihilator
  refine ⟨_, fun i => (b i).1, ?_, ?_, fun H hH => ?_⟩
  · exact b.linearIndependent.map' S.dualAnnihilator.subtype (Submodule.ker_subtype _)
  · have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq S
    have h2 : Module.finrank ℂ S = Module.finrank ℂ (Form n d) := LinearMap.finrank_range_of_inj hinj
    rw [← h1, h2, add_comm]
  · have hS : (∀ i, (b i).1 H = 0) ↔ H ∈ S := by
      constructor
      · intro h
        rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S), Submodule.mem_dualCoannihilator]
        intro φ hφ
        have := b.sum_repr ⟨φ, hφ⟩
        have h3 := congrArg (fun x : S.dualAnnihilator => x.1 H) this
        simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.sum_apply, LinearMap.smul_apply, h, smul_zero,
          Finset.sum_const_zero] at h3
        exact h3.symm
      · intro h i
        exact (Submodule.mem_dualAnnihilator _).1 (b i).2 H h
    rw [hS]
    constructor
    · rintro ⟨F, hF, hc⟩
      rw [← cyc_mul F G hF hG, eq_comm, cyc_iff _ _ (hne F hF) hH, assoc_iff] at hc
      obtain ⟨u, -, rfl⟩ := hc
      exact S.smul_mem u ⟨F, rfl⟩
    · rintro ⟨F, rfl⟩
      have hF : F ≠ 0 := fun h => hH (by rw [h, map_zero])
      exact ⟨F, hF, cyc_mul F G hF hG⟩

end OMA.S_mo_409137_c2

theorem OMA.solution : type_of% @OMA.S_mo_409137_c2.main := @OMA.S_mo_409137_c2.aux
