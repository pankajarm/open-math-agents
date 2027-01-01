import OMAStatements.S_mo_352895_c2
import Mathlib

/-! A map on the boundary of a disk extends to the disk iff it is null-homotopic (cone argument);
then glue along the pushout, and use lifting properties for transfinite compositions. -/

namespace ObstrPf

open CategoryTheory Limits HomotopicalAlgebra TopCat OMA.S_mo_352895_c2 unitInterval

abbrev Sph (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
abbrev Bal (n : ℕ) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

/-- `(t, s) ↦ (1 - t) s` from the cylinder to the disk. -/
def cone (n : ℕ) : C(I × Sph n, Bal n) where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin n)), by
    have h2 : ‖(p.2 : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    rw [mem_closedBall_zero_iff, norm_smul, h2, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [p.1.2.1, p.1.2.2]⟩
  continuous_toFun := by fun_prop

lemma cone_norm {n : ℕ} (p : I × Sph n) :
    ‖(cone n p : EuclideanSpace ℝ (Fin n))‖ = 1 - (p.1 : ℝ) := by
  have h2 : ‖(p.2 : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  change ‖(1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin n))‖ = _
  rw [norm_smul, h2, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith [p.1.2.2])]

lemma cone_surj {n : ℕ} (hn : n ≠ 0) : Function.Surjective (cone n) := by
  intro x
  have hx : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  by_cases h0 : (x : EuclideanSpace ℝ (Fin n)) = 0
  · haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨s, hs⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin n)))
      (r := 1)).2 zero_le_one
    refine ⟨(1, ⟨s, hs⟩), Subtype.ext ?_⟩
    change (1 - ((1 : I) : ℝ)) • s = _
    simp [h0]
  · have hp := norm_pos_iff.2 h0
    refine ⟨(⟨1 - ‖(x : EuclideanSpace ℝ (Fin n))‖, by constructor <;> linarith⟩,
      ⟨‖(x : EuclideanSpace ℝ (Fin n))‖⁻¹ • (x : EuclideanSpace ℝ (Fin n)), ?_⟩),
      Subtype.ext ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
    · change (1 - (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖)) • (_ • _) = _
      rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

lemma ball_ext {n : ℕ} {Y : Type} [TopologicalSpace Y] (g : C(Sph n, Y))
    (hg : g.Nullhomotopic) :
    ∃ G : C(Bal n, Y), ∀ s : Sph n, G ⟨s, Metric.sphere_subset_closedBall s.2⟩ = g s := by
  obtain ⟨y, ⟨H⟩⟩ := hg
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨ContinuousMap.const _ y, fun s => ?_⟩
    have h := s.2
    rw [Subsingleton.elim (s : EuclideanSpace ℝ (Fin 0)) 0] at h
    simp at h
  · have hq : Topology.IsQuotientMap (cone n) :=
      (cone n).continuous.isClosedMap.isQuotientMap (cone n).continuous (cone_surj hn)
    have hf : Function.FactorsThrough H.toContinuousMap (cone n) := by
      rintro ⟨t, s⟩ ⟨t', s'⟩ h
      have ht : (t : ℝ) = t' := by
        have a := cone_norm (t, s)
        have b := cone_norm (t', s')
        rw [h, b] at a
        simp only at a
        linarith
      obtain rfl : t = t' := Subtype.ext ht
      rcases eq_or_ne t 1 with rfl | h1
      · change H (1, s) = H (1, s')
        simp
      · have h' : (1 - (t : ℝ)) • (s : EuclideanSpace ℝ (Fin n)) = (1 - (t : ℝ)) • (s' : _) :=
          congrArg Subtype.val h
        have hne : (1 - (t : ℝ)) ≠ 0 := fun e => h1 (Subtype.ext (sub_eq_zero.1 e).symm)
        rw [Subtype.ext (smul_right_injective _ hne h')]
    refine ⟨hq.lift H.toContinuousMap hf, fun s => ?_⟩
    have e : (⟨s, Metric.sphere_subset_closedBall s.2⟩ : Bal n) = cone n (0, s) := by
      apply Subtype.ext
      change (s : EuclideanSpace ℝ (Fin n)) = (1 - ((0 : I) : ℝ)) • (s : EuclideanSpace ℝ (Fin n))
      simp
    rw [e]
    have := congrArg (fun F : C(I × Sph n, Y) => F (0, s)) (hq.lift_comp H.toContinuousMap hf)
    refine this.trans ?_
    change H (0, s) = g s
    simp

instance (n : ℕ) : ContractibleSpace (disk.{0} n) := by
  haveI : ContractibleSpace (Bal n) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  exact (Homeomorph.ulift (X := Bal n)).contractibleSpace

lemma disk_iff {n : ℕ} {Y : TopCat.{0}} (g : diskBoundary.{0} n ⟶ Y) :
    (∃ G : disk.{0} n ⟶ Y, diskBoundaryInclusion n ≫ G = g) ↔ g.hom.Nullhomotopic := by
  constructor
  · rintro ⟨G, rfl⟩
    have h := (id_nullhomotopic (disk.{0} n)).comp_right G.hom
    exact h.comp_left (diskBoundaryInclusion n).hom
  · intro h
    let u : C(Sph n, diskBoundary.{0} n) := ⟨ULift.up, continuous_uliftUp⟩
    let d : C(disk.{0} n, Bal n) := ⟨ULift.down, continuous_uliftDown⟩
    obtain ⟨G, hG⟩ := ball_ext (g.hom.comp u) (h.comp_left u)
    refine ⟨TopCat.ofHom (G.comp d), ?_⟩
    ext x
    exact hG x.down

lemma attach_iff (n : ℕ) (A X Y : TopCat.{0}) (i : A ⟶ X) (c : AttachDisks n i) (f : A ⟶ Y) :
    (∃ g : X ⟶ Y, i ≫ g = f) ↔
        ∀ j : c.ι, (attachingMap c j ≫ f).hom.Nullhomotopic := by
  constructor
  · rintro ⟨g, rfl⟩ j
    rw [← disk_iff]
    refine ⟨c.cofan₂.inj j ≫ c.g₂ ≫ g, ?_⟩
    have h1 := c.hm j
    have h2 := c.isPushout.w
    rw [attachingMap, Category.assoc, reassoc_of% h2, reassoc_of% h1]
  · intro h
    choose G hG using fun j => (disk_iff _).2 (h j)
    let D : c.cofan₂.pt ⟶ Y := Cofan.IsColimit.desc c.isColimit₂ G
    have hD : ∀ j, c.cofan₂.inj j ≫ D = G j := fun j => Cofan.IsColimit.fac c.isColimit₂ G j
    refine ⟨c.isPushout.desc f D ?_, c.isPushout.inl_desc _ _ _⟩
    apply Cofan.IsColimit.hom_ext c.isColimit₁
    intro j
    have h1 := c.hm j
    rw [reassoc_of% h1, hD, hG, attachingMap, Category.assoc]

lemma cw_ext (A X Y : TopCat.{0}) (i : A ⟶ X) (c : RelativeCWComplex i)
    (h : ∀ γ : c.Cells, ∀ s : C(diskBoundary.{0} γ.j, Y), s.Nullhomotopic) (f : A ⟶ Y) :
    ∃ g : X ⟶ Y, i ≫ g = f := by
  let W : MorphismProperty TopCat.{0} := MorphismProperty.ofHoms (fun _ : Unit => terminal.from Y)
  have hc : ∀ γ : c.Cells, W.llp (RelativeCWComplex.basicCell γ.j γ.i) := by
    rintro γ _ _ _ ⟨⟩
    refine ⟨fun {a b} sq => ?_⟩
    obtain ⟨G, hG⟩ := (disk_iff a).2 (h γ a.hom)
    exact ⟨⟨⟨G, hG, Subsingleton.elim _ _⟩⟩⟩
  have h1 := MorphismProperty.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp
    W.llp ℕ _ (c.transfiniteCompositionOfShape' hc).mem
  rw [MorphismProperty.llp_rlp_llp] at h1
  have h2 : HasLiftingProperty i (terminal.from Y) := h1 _ ⟨()⟩
  have sq : CommSq f i (terminal.from Y) (terminal.from X) := ⟨Subsingleton.elim _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

end ObstrPf

theorem OMA.solution : type_of% @OMA.S_mo_352895_c2.main :=
  ⟨ObstrPf.attach_iff, ObstrPf.cw_ext⟩
