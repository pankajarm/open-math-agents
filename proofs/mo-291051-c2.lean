import OMAStatements.S_mo_291051_c2
import Mathlib

namespace OMAProof.mo291051c2

/-- The associator `B(B(x, y), z) - B(x, B(y, z))` as a trilinear map. -/
def assoc {M : Type} [AddCommGroup M] [Module ℚ M] (B : M →ₗ[ℚ] M →ₗ[ℚ] M) :
    M →ₗ[ℚ] M →ₗ[ℚ] M →ₗ[ℚ] M :=
  (LinearMap.llcomp ℚ M M (M →ₗ[ℚ] M) B).comp B -
    LinearMap.mk₂ ℚ (fun x y => (B x).comp (B y))
      (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)

theorem assoc_apply {M : Type} [AddCommGroup M] [Module ℚ M] (B : M →ₗ[ℚ] M →ₗ[ℚ] M)
    (x y z : M) : assoc B x y z = B (B x y) z - B x (B y z) := by
  simp [assoc]

/-- `rot a x y z = a z x y`. -/
def rot {M : Type} [AddCommGroup M] [Module ℚ M] (a : M →ₗ[ℚ] M →ₗ[ℚ] M →ₗ[ℚ] M) :
    M →ₗ[ℚ] M →ₗ[ℚ] M →ₗ[ℚ] M :=
  (LinearMap.lflip).comp a.flip

theorem rot_apply {M : Type} [AddCommGroup M] [Module ℚ M] (a : M →ₗ[ℚ] M →ₗ[ℚ] M →ₗ[ℚ] M)
    (x y z : M) : rot a x y z = a z x y := by
  simp [rot]

/-- `sw23 a x y z = a x z y`. -/
def sw23 {M : Type} [AddCommGroup M] [Module ℚ M] (a : M →ₗ[ℚ] M →ₗ[ℚ] M →ₗ[ℚ] M) :
    M →ₗ[ℚ] M →ₗ[ℚ] M →ₗ[ℚ] M :=
  (LinearMap.lflip).comp a

theorem sw23_apply {M : Type} [AddCommGroup M] [Module ℚ M] (a : M →ₗ[ℚ] M →ₗ[ℚ] M →ₗ[ℚ] M)
    (x y z : M) : sw23 a x y z = a x z y := by
  simp [sw23]

theorem law2_assoc {M : Type} [AddCommGroup M] [Module ℚ M] (B : M →ₗ[ℚ] M →ₗ[ℚ] M)
    (a b c : M × M) :
    OMA.S_mo_291051_c2.law2 B (OMA.S_mo_291051_c2.law2 B a b) c =
      OMA.S_mo_291051_c2.law2 B a (OMA.S_mo_291051_c2.law2 B b c) := by
  simp only [OMA.S_mo_291051_c2.law2, map_add, LinearMap.add_apply, Prod.mk.injEq]
  constructor <;> abel

theorem fwd {M : Type} [AddCommGroup M] [Module ℚ M] (B : M →ₗ[ℚ] M →ₗ[ℚ] M)
    (P Q : M →ₗ[ℚ] M →ₗ[ℚ] M →ₗ[ℚ] M)
    (h : ∀ a b c : M × M × M,
      OMA.S_mo_291051_c2.law3 B P Q (OMA.S_mo_291051_c2.law3 B P Q a b) c =
        OMA.S_mo_291051_c2.law3 B P Q a (OMA.S_mo_291051_c2.law3 B P Q b c))
    (x y z : M) :
    OMA.S_mo_291051_c2.bracket B x (OMA.S_mo_291051_c2.bracket B y z) +
      OMA.S_mo_291051_c2.bracket B y (OMA.S_mo_291051_c2.bracket B z x) +
      OMA.S_mo_291051_c2.bracket B z (OMA.S_mo_291051_c2.bracket B x y) = 0 := by
  have e : ∀ u v w : M, P u u v + Q u v v + B (B u v) w + P (u + v) (u + v) w + Q (u + v) w w =
      P v v w + Q v w w + B u (B v w) + P u u (v + w) + Q u (v + w) (v + w) := by
    intro u v w
    have := congrArg (fun t => t.2.2) (h (u, 0, 0) (v, 0, 0) (w, 0, 0))
    simp only [OMA.S_mo_291051_c2.law3, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      map_add, LinearMap.add_apply] at this ⊢
    linear_combination (norm := module) this
  have e1 := e x y z
  have e2 := e y x z
  have e3 := e x z y
  have e4 := e y z x
  have e5 := e z x y
  have e6 := e z y x
  simp only [OMA.S_mo_291051_c2.bracket, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply] at e1 e2 e3 e4 e5 e6 ⊢
  linear_combination (norm := module) -e1 + e2 + e3 - e4 - e5 + e6

theorem bwd {M : Type} [AddCommGroup M] [Module ℚ M] (B : M →ₗ[ℚ] M →ₗ[ℚ] M)
    (hJ : ∀ x y z : M, OMA.S_mo_291051_c2.bracket B x (OMA.S_mo_291051_c2.bracket B y z) +
      OMA.S_mo_291051_c2.bracket B y (OMA.S_mo_291051_c2.bracket B z x) +
      OMA.S_mo_291051_c2.bracket B z (OMA.S_mo_291051_c2.bracket B x y) = 0) :
    ∃ P Q : M →ₗ[ℚ] M →ₗ[ℚ] M →ₗ[ℚ] M, ∀ a b c : M × M × M,
      OMA.S_mo_291051_c2.law3 B P Q (OMA.S_mo_291051_c2.law3 B P Q a b) c =
        OMA.S_mo_291051_c2.law3 B P Q a (OMA.S_mo_291051_c2.law3 B P Q b c) := by
  refine ⟨(-1/2 : ℚ) • assoc B + (1/6 : ℚ) • sw23 (assoc B) - (1/6 : ℚ) • rot (assoc B),
    (1/3 : ℚ) • assoc B - (1/3 : ℚ) • (assoc B).flip, ?_⟩
  intro a b c
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨c1, c2, c3⟩ := c
  have j := hJ a1 b1 c1
  simp only [OMA.S_mo_291051_c2.bracket, map_sub, LinearMap.sub_apply] at j
  simp only [OMA.S_mo_291051_c2.law3, Prod.mk.injEq]
  refine ⟨by abel, ?_, ?_⟩
  · simp only [map_add, LinearMap.add_apply]; abel
  · simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, assoc_apply, sw23_apply, rot_apply, LinearMap.flip_apply]
    linear_combination (norm := module) (-1/6 : ℚ) • j

theorem heis_jacobi :
    (OMA.S_mo_291051_c2.bracket OMA.S_mo_291051_c2.heis ((1 : ℚ), (0 : ℚ), (0 : ℚ))
        (OMA.S_mo_291051_c2.bracket OMA.S_mo_291051_c2.heis ((0 : ℚ), (1 : ℚ), (0 : ℚ))
          ((0 : ℚ), (0 : ℚ), (1 : ℚ))) +
      OMA.S_mo_291051_c2.bracket OMA.S_mo_291051_c2.heis ((0 : ℚ), (1 : ℚ), (0 : ℚ))
        (OMA.S_mo_291051_c2.bracket OMA.S_mo_291051_c2.heis ((0 : ℚ), (0 : ℚ), (1 : ℚ))
          ((1 : ℚ), (0 : ℚ), (0 : ℚ))) +
      OMA.S_mo_291051_c2.bracket OMA.S_mo_291051_c2.heis ((0 : ℚ), (0 : ℚ), (1 : ℚ))
        (OMA.S_mo_291051_c2.bracket OMA.S_mo_291051_c2.heis ((1 : ℚ), (0 : ℚ), (0 : ℚ))
          ((0 : ℚ), (1 : ℚ), (0 : ℚ)))).1 = 1 := by
  simp [OMA.S_mo_291051_c2.bracket, OMA.S_mo_291051_c2.heis]

theorem main' :
    (∀ (M : Type) [AddCommGroup M] [Module ℚ M] (B : M →ₗ[ℚ] M →ₗ[ℚ] M) (a b c : M × M),
      OMA.S_mo_291051_c2.law2 B (OMA.S_mo_291051_c2.law2 B a b) c =
        OMA.S_mo_291051_c2.law2 B a (OMA.S_mo_291051_c2.law2 B b c)) ∧
    (∀ (M : Type) [AddCommGroup M] [Module ℚ M] (B : M →ₗ[ℚ] M →ₗ[ℚ] M),
      (∃ P Q : M →ₗ[ℚ] M →ₗ[ℚ] M →ₗ[ℚ] M, ∀ a b c : M × M × M,
          OMA.S_mo_291051_c2.law3 B P Q (OMA.S_mo_291051_c2.law3 B P Q a b) c =
            OMA.S_mo_291051_c2.law3 B P Q a (OMA.S_mo_291051_c2.law3 B P Q b c)) ↔
        ∀ x y z : M, OMA.S_mo_291051_c2.bracket B x (OMA.S_mo_291051_c2.bracket B y z) +
          OMA.S_mo_291051_c2.bracket B y (OMA.S_mo_291051_c2.bracket B z x) +
          OMA.S_mo_291051_c2.bracket B z (OMA.S_mo_291051_c2.bracket B x y) = 0) ∧
    ¬ ∃ P Q : (ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ),
      ∀ a b c : (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ),
        OMA.S_mo_291051_c2.law3 OMA.S_mo_291051_c2.heis P Q
            (OMA.S_mo_291051_c2.law3 OMA.S_mo_291051_c2.heis P Q a b) c =
          OMA.S_mo_291051_c2.law3 OMA.S_mo_291051_c2.heis P Q a
            (OMA.S_mo_291051_c2.law3 OMA.S_mo_291051_c2.heis P Q b c) := by
  refine ⟨fun M _ _ B a b c => law2_assoc B a b c, fun M _ _ B => ⟨?_, bwd B⟩, ?_⟩
  · rintro ⟨P, Q, h⟩
    exact fwd B P Q h
  · rintro ⟨P, Q, h⟩
    have := fwd _ P Q h ((1 : ℚ), (0 : ℚ), (0 : ℚ)) ((0 : ℚ), (1 : ℚ), (0 : ℚ))
      ((0 : ℚ), (0 : ℚ), (1 : ℚ))
    have h1 := heis_jacobi
    rw [this] at h1
    simp at h1

end OMAProof.mo291051c2

theorem OMA.solution : type_of% @OMA.S_mo_291051_c2.main := OMAProof.mo291051c2.main'
