import OMAStatements.S_mo_430040_c2
import Mathlib

namespace P430040
open CategoryTheory TopologicalSpace Opposite Limits

lemma functor_enough (T : Type 1) [Category.{0} T] [HasColimits T] [EnoughProjectives T] (C : Type) [SmallCategory C] :
    EnoughProjectives (C ⥤ T) where
  presentation F := by
    haveI : ∀ c : C, Projective ((evaluationLeftAdjoint T c).obj (Projective.over (F.obj c))) := fun c =>
      (evaluationAdjunctionRight T c).map_projective _ inferInstance
    let g : ∀ c : C, (evaluationLeftAdjoint T c).obj (Projective.over (F.obj c)) ⟶ F := fun c =>
      ((evaluationAdjunctionRight T c).homEquiv _ _).symm (Projective.π (F.obj c))
    have hg : ∀ c, (evaluationAdjunctionRight T c).unit.app _ ≫ (g c).app c = Projective.π (F.obj c) := by
      intro c
      have := ((evaluationAdjunctionRight T c).homEquiv _ _).apply_symm_apply (Projective.π (F.obj c))
      rwa [Adjunction.homEquiv_unit] at this
    have hpi : ∀ c, Epi (Projective.π (F.obj c)) := fun c => Projective.π_epi _
    let A : C → (C ⥤ T) := fun c => (evaluationLeftAdjoint T c).obj (Projective.over (F.obj c))
    have hg' : ∀ c, Limits.Sigma.ι A c ≫ Limits.Sigma.desc g = g c := fun c => Limits.Sigma.ι_desc _ _
    haveI : ∀ c, Epi ((Limits.Sigma.desc g).app c) := by
      intro c
      have e : ((evaluationAdjunctionRight T c).unit.app _ ≫ NatTrans.app (Limits.Sigma.ι A c) c) ≫ (Limits.Sigma.desc g).app c
          = Projective.π (F.obj c) := by
        rw [Category.assoc, ← NatTrans.comp_app, hg']
        exact hg c
      haveI : Epi (((evaluationAdjunctionRight T c).unit.app _ ≫ NatTrans.app (Limits.Sigma.ι A c) c) ≫ (Limits.Sigma.desc g).app c) := by
        rw [e]; exact hpi c
      exact epi_of_epi ((evaluationAdjunctionRight T c).unit.app _ ≫ NatTrans.app (Limits.Sigma.ι A c) c) ((Limits.Sigma.desc g).app c)
    haveI : Epi (Limits.Sigma.desc g) := NatTrans.epi_of_epi_app _
    exact ⟨{ p := ∐ fun c => (evaluationLeftAdjoint T c).obj (Projective.over (F.obj c)), f := Limits.Sigma.desc g }⟩

abbrev R : TopCat.{0} := TopCat.of ℝ

/-- integer valued functions that follow `(n+1) x` with error less than one -/
def near (n : ℕ) : TopCat.LocalPredicate (fun _ : R => ℤ) where
  pred {U} f := ∀ x : U, |((f x : ℤ) : ℝ) - (n + 1) * (x.1 : ℝ)| < 1
  res i f h x := h ⟨x.1, i.le x.2⟩
  locality {U} f w x := by
    obtain ⟨V, hV, i, h⟩ := w x
    exact h ⟨x.1, hV⟩

/-- the sheaf of continuous functions of this kind -/
def F (n : ℕ) : TopCat.Sheaf (Type 0) R := TopCat.subsheafToTypes ((TopCat.continuousLocal R ℤ).and (near n))

/-- the one point sheaf -/
def Q : TopCat.Sheaf (Type 0) R := TopCat.subsheafToTypes
  ({ pred := fun _ => True, res := fun _ _ _ => trivial, locality := fun _ _ => trivial } :
    TopCat.LocalPredicate (fun _ : R => Unit))

def pt (U : (Opens R)ᵒᵖ) : Q.presheaf.obj U := ⟨fun _ => (), trivial⟩

lemma Q_sub (U : (Opens R)ᵒᵖ) (a b : Q.presheaf.obj U) : a = b := Subtype.ext (funext fun _ => rfl)

def toQ (P : TopCat.Sheaf (Type 0) R) : P ⟶ Q :=
  ⟨{ app := fun U => ↾fun _ => pt U
     naturality := by intros; ext; exact Q_sub _ _ _ }⟩

lemma epi_toQ (n : ℕ) : Epi (toQ (F n)) := by
  rw [← TopCat.Sheaf.isLocallySurjective_iff_epi, TopCat.Presheaf.isLocallySurjective_iff]
  intro U t x hx
  let m : ℤ := ⌊((n : ℝ) + 1) * (show ℝ from x)⌋
  let W : Set ℝ := {y | |(m : ℝ) - (n + 1) * y| < 1}
  have hW : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  let V : Opens R := U ⊓ ⟨W, hW⟩
  refine ⟨V, inf_le_left, ⟨⟨fun _ => m, continuous_const, fun y => y.2.2⟩, Q_sub _ _ _⟩, hx, ?_⟩
  change |(m : ℝ) - (n + 1) * (show ℝ from x)| < 1
  have h1 := Int.floor_le (((n : ℝ) + 1) * (show ℝ from x))
  have h2 := Int.lt_floor_add_one (((n : ℝ) + 1) * (show ℝ from x))
  rw [abs_lt]
  constructor <;> simp only [m] <;> linarith

lemma empty_of_projective (P : TopCat.Sheaf (Type 0) R) (hP : Projective P) (U : Opens R) (hU : (U : Set ℝ).Nonempty) :
    IsEmpty (P.presheaf.obj (op U)) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨x, hx⟩ := hU
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 U.2 x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / r)
  haveI := epi_toQ n
  let g : P ⟶ F n := Projective.factorThru (toQ P) (toQ (F n))
  obtain ⟨f, hf, hf'⟩ := (g.hom.app (op U)) s
  have hf : Continuous f := hf
  have hf' : ∀ x : U, |((f x : ℤ) : ℝ) - (n + 1) * (x.1 : ℝ)| < 1 := hf'
  have hpre : PreconnectedSpace (Metric.ball x r) := Subtype.preconnectedSpace (convex_ball x r).isPreconnected
  let j : Metric.ball x r → U := fun y => ⟨y.1, hb y.2⟩
  have hj : Continuous j := by
    exact Continuous.subtype_mk continuous_subtype_val _
  have hy : x + r / 2 ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith
  have hc : f (j ⟨x, Metric.mem_ball_self hr⟩) = f (j ⟨x + r / 2, hy⟩) :=
    PreconnectedSpace.constant hpre (hf.comp hj)
  have a1 : |((f (j ⟨x, Metric.mem_ball_self hr⟩) : ℤ) : ℝ) - (n + 1) * x| < 1 := hf' _
  have a2 : |((f (j ⟨x + r / 2, hy⟩) : ℤ) : ℝ) - (n + 1) * (x + r / 2)| < 1 := hf' _
  rw [← hc] at a2
  rw [abs_lt] at a1 a2
  rw [div_lt_iff₀ hr] at hn
  nlinarith [a1.1, a1.2, a2.1, a2.2]

lemma not_enough : ¬ EnoughProjectives (TopCat.Sheaf (Type 0) R) := by
  intro h
  let π : Projective.over Q ⟶ Q := Projective.π Q
  have h1 : Epi π := inferInstance
  rw [← TopCat.Sheaf.isLocallySurjective_iff_epi, TopCat.Presheaf.isLocallySurjective_iff] at h1
  obtain ⟨V, _, ⟨s, _⟩, hV⟩ := h1 ⊤ (pt _) (0 : ℝ) trivial
  exact (empty_of_projective _ inferInstance V ⟨_, hV⟩).false s

end P430040

open P430040 in
theorem OMA.solution : type_of% @OMA.S_mo_430040_c2.main :=
  ⟨fun T _ _ _ C _ => functor_enough T C, functor_enough (Type 0) _, empty_of_projective, not_enough⟩
