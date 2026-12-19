import OMAStatements.S_mo_293893
import Mathlib

namespace OMA.W3010.mo293893

open Set Metric OMA.S_mo_293893
open scoped ContinuousMap

lemma inj_of_exact {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (h : Function.Exact f g) [Subsingleton A] :
    Function.Injective g := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := (h x).mp hx
  rw [Subsingleton.elim a 0, map_zero]

lemma hg_sub {N X : Type} [TopologicalSpace X] [Subsingleton X] (x : X) :
    Subsingleton (HomotopyGroup N X x) := by
  constructor
  intro a b
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  congr 1
  apply Subtype.ext
  ext y
  exact Subsingleton.elim _ _

lemma curveUnit_empty : IsEmpty (Curve Unit) := by
  constructor
  intro c
  obtain ⟨a, -, b, -, hab⟩ := c.property.2.2
  exact hab (Subsingleton.elim a b)

lemma cyclesUnit_sub : Subsingleton (Cycles Unit) := by
  have := curveUnit_empty
  have : Subsingleton (Effective Unit) := inferInstanceAs (Subsingleton (Curve Unit →₀ ℕ))
  constructor
  intro a b
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  congr 1
  exact Subsingleton.elim _ _

lemma lawsonUnit_sub (n : ℕ) : Subsingleton (lawsonOne Unit n) := by
  unfold lawsonOne
  split_ifs
  · have := cyclesUnit_sub
    exact hg_sub _
  · infer_instance

lemma inf_cof : Infinite (CofiniteTopology (OnePoint ℂ)) :=
  Infinite.of_injective (fun z : ℂ => CofiniteTopology.of (z : OnePoint ℂ))
    (fun _ _ h => OnePoint.coe_injective (CofiniteTopology.of.injective h))

lemma irr_univ : IsIrreducible (Set.univ : Set (CofiniteTopology (OnePoint ℂ))) := by
  have := inf_cof
  exact IrreducibleSpace.isIrreducible_univ _

/-- The whole line, the only curve on it. -/
noncomputable def lineCurve : Curve (OnePoint ℂ) :=
  ⟨Set.univ, isClosed_univ, irr_univ,
    ⟨CofiniteTopology.of (OnePoint.infty), trivial, CofiniteTopology.of ((0 : ℂ) : OnePoint ℂ),
      trivial, by simp [CofiniteTopology.of]⟩⟩

lemma cycles_discrete (X : Type) : DiscreteTopology (Cycles X) := by
  constructor
  apply eq_bot_of_singletons_open
  intro c
  show IsOpen (Quotient.mk (cycleSetoid X) ⁻¹' {c})
  exact isOpen_discrete _

lemma two_cycles : ∃ c : Cycles (OnePoint ℂ), c ≠ zeroCycle (OnePoint ℂ) := by
  refine ⟨Quotient.mk (cycleSetoid (OnePoint ℂ))
    ((Finsupp.single lineCurve 1 : Curve (OnePoint ℂ) →₀ ℕ), (0 : Curve (OnePoint ℂ) →₀ ℕ)), ?_⟩
  intro h
  have h2 := Quotient.exact h
  change (Finsupp.single lineCurve 1 : Curve (OnePoint ℂ) →₀ ℕ) + 0 = 0 + 0 at h2
  simp at h2

lemma lawsonLine_nontriv : ¬ Subsingleton (lawsonOne (OnePoint ℂ) 2) := by
  intro hs
  have e : lawsonOne (OnePoint ℂ) 2 ≃ ZerothHomotopy (Cycles (OnePoint ℂ)) :=
    (Equiv.cast (by unfold lawsonOne; rw [if_pos le_rfl])).trans
      (HomotopyGroup.pi0EquivZerothHomotopy (X := Cycles (OnePoint ℂ))
        (x := zeroCycle (OnePoint ℂ)))
  have := e.symm.subsingleton
  obtain ⟨c, hc⟩ := two_cycles
  apply hc
  have h1 : ZerothHomotopy.mk c = ZerothHomotopy.mk (zeroCycle (OnePoint ℂ)) :=
    Subsingleton.elim _ _
  have h2 : Joined c (zeroCycle (OnePoint ℂ)) := Quotient.exact h1
  obtain ⟨γ⟩ := h2
  have := cycles_discrete (OnePoint ℂ)
  have hp : IsPreconnected (Set.range γ) := isPreconnected_range γ.continuous
  exact hp.subsingleton ⟨0, γ.source⟩ ⟨1, γ.target⟩

lemma disk_contr (k : ℕ) : ContractibleSpace (Disk k) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩

/-- The boundary of the disk is the sphere. -/
noncomputable def boundaryHomeo (k : ℕ) : ↥(diskBoundary k) ≃ₜ Sphere k where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, sphere_subset_closedBall y.2⟩, y.2⟩
  left_inv x := rfl
  right_inv y := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma boundary0_finite : Finite ↥(diskBoundary 0) := by
  have key : ∀ x : ↥(diskBoundary 0), x.1.1 0 = 1 ∨ x.1.1 0 = -1 := by
    intro x
    have hx : ‖(x.1.1 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
      have := x.2
      simpa [diskBoundary] using this
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
      Real.norm_eq_abs] at hx
    exact abs_eq zero_le_one |>.mp hx
  let f : ↥(diskBoundary 0) → ↥({1, -1} : Set ℝ) := fun x => ⟨x.1.1 0, by
    rcases key x with h | h <;> simp [h]⟩
  apply Finite.of_injective f
  intro x y hxy
  have h0 : x.1.1 0 = y.1.1 0 := congrArg Subtype.val hxy
  apply Subtype.ext
  apply Subtype.ext
  apply PiLp.ext
  intro i
  have : i = 0 := Fin.fin_one_eq_zero i
  subst this
  exact h0

theorem aux : ¬ (∃ E : HomologyData,
      (∀ n : ℕ, Nonempty (E.H n (TopCat.of Unit) ≃ lawsonOne Unit n)) ∧
      (∀ n : ℕ, Nonempty (E.H n (TopCat.of (OnePoint ℂ)) ≃ lawsonOne (OnePoint ℂ) n))) := by
  rintro ⟨E, hU, hP⟩
  have hpt : ∀ n, Subsingleton (E.H n (TopCat.of Unit)) := by
    intro n
    obtain ⟨e⟩ := hU n
    have := lawsonUnit_sub n
    exact e.subsingleton
  -- contractible spaces have trivial groups
  have hcontr : ∀ n (X : TopCat.{0}), (X ≃ₕ TopCat.of Unit) → Subsingleton (E.H n X) := by
    intro n X h
    obtain ⟨e⟩ := E.homotopy n X (TopCat.of Unit) h
    have := hpt n
    exact e.toEquiv.subsingleton
  have hdisk : ∀ n k, Subsingleton (E.H n (TopCat.of (Disk k))) := by
    intro n k
    have := disk_contr k
    exact hcontr n _ (ContractibleSpace.hequiv_unit (Disk k)).some
  have hsing : ∀ n (Y : TopCat.{0}) (p : Y), Subsingleton (E.H n (TopCat.of ↥({p} : Set Y))) := by
    intro n Y p
    exact hcontr n _ (Homeomorph.homeomorphOfUnique _ _).toHomotopyEquiv
  -- one step of the suspension argument
  have step : ∀ (k : ℕ) (p : Sphere (k + 1)),
      Subsingleton (E.H k (TopCat.of ↥(diskBoundary k))) →
      Subsingleton (E.H (k + 1) (TopCat.of (Sphere (k + 1)))) := by
    intro k p hb
    have := hsing (k + 1) (TopCat.of (Sphere (k + 1))) p
    have := hdisk (k + 1) (k + 1)
    have i1 := inj_of_exact _ _ (E.exactAbsolute (k + 1) (TopCat.of (Sphere (k + 1))) {p})
    have i2 := inj_of_exact _ _ (E.exactRelative k (TopCat.of (Disk (k + 1))) (diskBoundary k))
    obtain ⟨e⟩ := E.collapseDisk (k + 1) k p
    constructor
    intro x y
    apply i1
    apply e.symm.injective
    apply i2
    exact Subsingleton.elim _ _
  have hpt0 : ∀ k : ℕ, Sphere (k + 1) := fun k =>
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hb0 : Subsingleton (E.H 0 (TopCat.of ↥(diskBoundary 0))) := by
    have := boundary0_finite
    have : DiscreteTopology ↥(diskBoundary 0) := inferInstance
    exact E.finiteDiscrete 0 (TopCat.of ↥(diskBoundary 0)) boundary0_finite inferInstance (hpt 0)
  have hs1 : Subsingleton (E.H 1 (TopCat.of (Sphere 1))) := step 0 (hpt0 0) hb0
  have hb1 : Subsingleton (E.H 1 (TopCat.of ↥(diskBoundary 1))) := by
    obtain ⟨e⟩ := E.homotopy 1 (TopCat.of ↥(diskBoundary 1)) (TopCat.of (Sphere 1))
      (boundaryHomeo 1).toHomotopyEquiv
    exact e.toEquiv.subsingleton
  have hs2 : Subsingleton (E.H 2 (TopCat.of (Sphere 2))) := step 1 (hpt0 1) hb1
  have hline : Subsingleton (E.H 2 (TopCat.of (OnePoint ℂ))) := by
    have hfin : Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by
      rw [Complex.finrank_real_complex]
      rfl
    obtain ⟨e⟩ := E.homotopy 2 (TopCat.of (OnePoint ℂ)) (TopCat.of (Sphere 2))
      (onePointEquivSphereOfFinrankEq hfin).toHomotopyEquiv
    exact e.toEquiv.subsingleton
  obtain ⟨e⟩ := hP 2
  exact lawsonLine_nontriv e.symm.subsingleton

end OMA.W3010.mo293893

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293893.main) := OMA.W3010.mo293893.aux
