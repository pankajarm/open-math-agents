import OMAStatements.S_arxiv_2603_26626_c2
import Mathlib

namespace Iw
open OMA.S_arxiv_2603_26626_c2

section alg
variable {K A : Type} [Field K] [Ring A] [Algebra K A]

abbrev Z (K A : Type) [Field K] [Ring A] [Algebra K A] := Subalgebra.center K A

/-- Left multiplication, linear over the centre. -/
def L (K : Type) {A : Type} [Field K] [Ring A] [Algebra K A] : A →* Module.End (Z K A) A where
  toFun a :=
    { toFun := fun x => a * x
      map_add' := mul_add a
      map_smul' := fun c x => by
        change a * ((c : A) * x) = (c : A) * (a * x)
        rw [← mul_assoc, ← mul_assoc, Subalgebra.mem_center_iff.1 c.2 a] }
  map_one' := by ext x; exact one_mul x
  map_mul' a b := by ext x; exact mul_assoc a b x

/-- In a prime finite-dimensional algebra a central multiplicative commutator is a root of unity. -/
lemma comm_root [FiniteDimensional K A] [Nontrivial A]
    (hpr : ∀ a b : A, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ a b : Aˣ, ((a * b * a⁻¹ * b⁻¹ : Aˣ) : A) ∈ Z K A → (a * b * a⁻¹ * b⁻¹) ^ m = 1 := by
  have hdom : IsDomain (Z K A) := by
    have : NoZeroDivisors (Z K A) := ⟨fun {x y} hxy => by
      have h0 : (x : A) * y = 0 := congrArg Subtype.val hxy
      rcases hpr x y (fun r => by
        rw [← Subalgebra.mem_center_iff.1 x.2 r, mul_assoc, h0, mul_zero]) with h | h
      · left; exact Subtype.ext h
      · right; exact Subtype.ext h⟩
    exact NoZeroDivisors.to_isDomain _
  have hF : IsField (Z K A) := by
    have : FiniteDimensional K (Z K A) := inferInstanceAs (FiniteDimensional K (Subalgebra.toSubmodule (Z K A)))
    exact isField_of_isIntegral_of_isField' (Field.toIsField K)
  have hfree : Module.Free (Z K A) A := by
    let := hF.toField
    infer_instance
  have hfin : Module.Finite (Z K A) A := Module.Finite.of_restrictScalars_finite K (Z K A) A
  refine ⟨Module.finrank (Z K A) A, Module.finrank_pos, fun a b hc => ?_⟩
  set c := a * b * a⁻¹ * b⁻¹ with hcdef
  have h1 : LinearMap.det (L K (c : A)) = 1 := by
    have e : ∀ u v : Aˣ, LinearMap.det (L K ((u * v : Aˣ) : A)) =
        LinearMap.det (L K (u : A)) * LinearMap.det (L K (v : A)) := fun u v => by
      rw [Units.val_mul, map_mul, map_mul]
    have e1 : ∀ u : Aˣ, LinearMap.det (L K (u : A)) * LinearMap.det (L K ((u⁻¹ : Aˣ) : A)) = 1 := fun u => by
      rw [← e, mul_inv_cancel, Units.val_one, map_one, map_one]
    rw [hcdef, e, e, e]
    rw [mul_right_comm (LinearMap.det (L K (a : A))), e1, one_mul, e1]
  have h2 : L K (c : A) = (⟨(c : A), hc⟩ : Z K A) • (1 : Module.End (Z K A) A) := by
    ext x; rfl
  rw [h2, LinearMap.det_smul, map_one, mul_one] at h1
  have h3 := congrArg (fun z : Z K A => (z : A)) h1
  apply Units.ext
  simpa using h3

end alg

section grp
variable {G : Type} [Group G]

lemma comm_of_nilp [hn : Group.IsNilpotent G]
    (h : ∀ z : G, (∀ g, z * g * z⁻¹ * g⁻¹ ∈ Subgroup.center G) → z ∈ Subgroup.center G) :
    ∀ a b : G, a * b = b * a := by
  obtain ⟨n, hn⟩ := hn.nilpotent'
  have h1 : ∀ m, Subgroup.upperCentralSeries G m ≤ Subgroup.center G := by
    intro m
    induction m with
    | zero => rw [Subgroup.upperCentralSeries_zero]; exact bot_le
    | succ m ih =>
      intro z hz
      exact h z fun g => ih (Subgroup.mem_upperCentralSeries_succ_iff.1 hz g)
  intro a b
  have : a ∈ Subgroup.center G := h1 n (by rw [hn]; trivial)
  exact (Subgroup.mem_center_iff.1 this b).symm

end grp

theorem part1 {K G : Type} [Field K] [Group G] [Group.IsNilpotent G]
    (htf : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1)
    (R : Type) [Ring R] [Algebra K R] (f : G →* Rˣ) (P : Ideal R) [P.IsTwoSided]
    (hP : IsPrimeIdeal P) (hf : ∀ g, ((f g : R) - 1) ∈ P → g = 1) (hfd : FiniteDimensional K (R ⧸ P))
    (hs : Submodule.span K (Set.range fun g => Ideal.Quotient.mk P (f g : R)) = ⊤) :
    ∀ a b : G, a * b = b * a := by
  have hnt : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.2 hP.1
  have hpr : ∀ a b : R ⧸ P, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0 := by
    intro a b hab
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
    apply hP.2
    intro r
    have := hab (Ideal.Quotient.mk P r)
    rwa [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this
  let ρ : G →* (R ⧸ P)ˣ := (Units.map (Ideal.Quotient.mk P).toMonoidHom).comp f
  have hρ : ∀ g, ((ρ g : (R ⧸ P)ˣ) : R ⧸ P) = Ideal.Quotient.mk P (f g : R) := fun g => rfl
  have hinj : ∀ g, ρ g = 1 → g = 1 := by
    intro g hg
    apply hf
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, ← hρ, hg, Units.val_one, sub_self]
  obtain ⟨m, hm, hroot⟩ := comm_root (K := K) hpr
  apply comm_of_nilp
  intro z hz
  rw [Subgroup.mem_center_iff]
  intro g
  have hcen : ((ρ (z * g * z⁻¹ * g⁻¹) : (R ⧸ P)ˣ) : R ⧸ P) ∈ Z K (R ⧸ P) := by
    rw [Subalgebra.mem_center_iff]
    intro b
    have hb : b ∈ Submodule.span K (Set.range fun g => Ideal.Quotient.mk P (f g : R)) := by
      rw [hs]; trivial
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      change Ideal.Quotient.mk P (f h : R) * _ = _ * Ideal.Quotient.mk P (f h : R)
      rw [← hρ h, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul,
        Subgroup.mem_center_iff.1 (hz g) h]
    | zero => rw [zero_mul, mul_zero]
    | add x y _ _ h1 h2 => rw [add_mul, mul_add, h1, h2]
    | smul c x _ h1 => rw [smul_mul_assoc, mul_smul_comm, h1]
  have h1 := hroot (ρ z) (ρ g) (by simpa only [map_mul, map_inv] using hcen)
  have h2 : (z * g * z⁻¹ * g⁻¹) ^ m = 1 := hinj _ (by simpa only [map_pow, map_mul, map_inv] using h1)
  have h3 := htf _ m hm h2
  have h4 : z * g = g * z := by
    have h5 : z * g * z⁻¹ * g⁻¹ * (g * z) = g * z := by rw [h3, one_mul]
    rw [← h5]; group
  exact h4.symm

theorem part2 {K G : Type} [Field K] [Group G] [Group.IsNilpotent G]
    (htf : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) (P : Ideal (MonoidAlgebra K G)) [P.IsTwoSided]
    (hP : IsPrimeIdeal P) (hf : ∀ g, MonoidAlgebra.single g (1 : K) - 1 ∈ P → g = 1)
    (hfd : FiniteDimensional K (MonoidAlgebra K G ⧸ P)) :
    P = Ideal.span {x | x ∈ P ∧ ∀ g, x.coeff g ≠ 0 → g ∈ Subgroup.center G} := by
  let f : G →* (MonoidAlgebra K G)ˣ := (MonoidAlgebra.of K G).toHomUnits
  have hfv : ∀ g, ((f g : (MonoidAlgebra K G)ˣ) : MonoidAlgebra K G) = MonoidAlgebra.single g 1 := fun g => rfl
  have hs : Submodule.span K (Set.range fun g => Ideal.Quotient.mk P (f g : MonoidAlgebra K G)) = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | single g a =>
      have h1 : (MonoidAlgebra.single g a : MonoidAlgebra K G) = a • MonoidAlgebra.single g 1 := by simp
      have h2 : Ideal.Quotient.mk P (MonoidAlgebra.single g a) = a • Ideal.Quotient.mk P (f g : MonoidAlgebra K G) := by
        rw [h1, hfv]; rfl
      rw [h2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have hc := part1 htf (MonoidAlgebra K G) f P hP (fun g hg => hf g hg) hfd hs
  apply le_antisymm
  · intro x hx
    exact Ideal.subset_span ⟨hx, fun g _ => Subgroup.mem_center_iff.2 fun h => hc h g⟩
  · exact Ideal.span_le.2 fun x hx => hx.1

end Iw

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_26626_c2.main := by
  intro K G _ _ _ htf
  exact ⟨fun R _ _ f P _ hP hf hfd hs => Iw.part1 htf R f P hP hf hfd hs,
    fun P _ hP hf hfd => Iw.part2 htf P hP hf hfd⟩
