import OMAStatements.S_mo_306675

namespace OMA.S_mo_306675_Proof

open OMA.S_mo_306675 Module

section RootSystemHelpers

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
variable (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]

private lemma perm_apply_inv (σ : Equiv.Perm ι) (x : ι) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

private lemma perm_inv_apply (σ : Equiv.Perm ι) (x : ι) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

private lemma toLinearMap_injective : Function.Injective P.toLinearMap :=
  P.toPerfPair.injective

private lemma toLinearMap_flip_injective : Function.Injective P.toLinearMap.flip :=
  P.flip.toPerfPair.injective

private lemma root'_injective : Function.Injective P.root' :=
  (toLinearMap_injective P).comp P.root.injective

private lemma root'_coreflection (i j : ι) :
    P.root' j ∘ₗ (P.coreflection i : N →ₗ[ℝ] N) = P.root' (P.reflectionPerm i j) := by
  exact (P.flip.coroot'_reflectionPerm (i := i) (j := j)).symm

private lemma root'_coreflection_apply (i j : ι) (x : N) :
    P.root' j (P.coreflection i x) = P.root' (P.reflectionPerm i j) x :=
  LinearMap.congr_fun (root'_coreflection P i j) x

private lemma coreflection_reflectionPerm (i j : ι) :
    P.coreflection (P.reflectionPerm j i) =
      P.coreflection j * P.coreflection i * P.coreflection j :=
  P.flip.reflection_reflectionPerm

private lemma coreflection_neg (i : ι) :
    P.coreflection (P.reflectionPerm i i) = P.coreflection i := by
  rw [coreflection_reflectionPerm]
  ext x
  simp [LinearEquiv.mul_apply, P.coreflection_same]

/-- Every element of `weyl P` permutes the root functionals `P.root' j` via `(w α)(x) = α(w⁻¹ x)`. -/
private lemma exists_perm_of_mem_weyl {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) :
    ∃ σ : Equiv.Perm ι, ∀ j : ι, P.root' j ∘ₗ (w.symm : N →ₗ[ℝ] N) = P.root' (σ j) := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    refine ⟨P.reflectionPerm i, fun j => ?_⟩
    change P.root' j ∘ₗ ((P.coreflection i)⁻¹ : N ≃ₗ[ℝ] N).toLinearMap = _
    rw [P.coreflection_inv]
    exact root'_coreflection P i j
  | one =>
    refine ⟨1, fun j => ?_⟩
    ext x
    rfl
  | mul x y hx hy ihx ihy =>
    rcases ihx with ⟨σx, hσx⟩
    rcases ihy with ⟨σy, hσy⟩
    refine ⟨σx * σy, fun j => ?_⟩
    ext v
    change P.root' j (y.symm (x.symm v)) = P.root' (σx (σy j)) v
    have h1 := LinearMap.congr_fun (hσy j) (x.symm v)
    have h2 := LinearMap.congr_fun (hσx (σy j)) v
    exact h1.trans h2
  | inv x hx ihx =>
    rcases ihx with ⟨σx, hσx⟩
    refine ⟨σx⁻¹, fun j => ?_⟩
    ext v
    have h1 := LinearMap.congr_fun (hσx (σx⁻¹ j)) (x v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      perm_apply_inv] at h1
    exact h1.symm

/-- The unique root permutation associated to `w ∈ weyl P`. -/
private noncomputable def weylPerm {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) : Equiv.Perm ι :=
  (exists_perm_of_mem_weyl P hw).choose

private lemma root'_comp_symm_eq {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) (j : ι) :
    P.root' j ∘ₗ (w.symm : N →ₗ[ℝ] N) = P.root' (weylPerm P hw j) :=
  (exists_perm_of_mem_weyl P hw).choose_spec j

private lemma root'_symm_apply {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) (j : ι) (x : N) :
    P.root' j (w.symm x) = P.root' (weylPerm P hw j) x :=
  LinearMap.congr_fun (root'_comp_symm_eq P hw j) x

private lemma root'_apply_eq {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) (j : ι) (x : N) :
    P.root' j (w x) = P.root' ((weylPerm P hw)⁻¹ j) x := by
  have h := root'_symm_apply P hw ((weylPerm P hw)⁻¹ j) (w x)
  simp only [LinearEquiv.symm_apply_apply, perm_apply_inv] at h
  exact h.symm

private lemma weylPerm_eq_iff {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) (σ : Equiv.Perm ι) :
    weylPerm P hw = σ ↔ ∀ j : ι, P.root' j ∘ₗ (w.symm : N →ₗ[ℝ] N) = P.root' (σ j) := by
  constructor
  · rintro rfl; exact root'_comp_symm_eq P hw
  · intro h
    ext j
    exact root'_injective P ((root'_comp_symm_eq P hw j).symm.trans (h j))

private lemma weylPerm_one : weylPerm P (one_mem (weyl P)) = 1 := by
  rw [weylPerm_eq_iff]
  intro j; ext x; rfl

private lemma weylPerm_coreflection (i : ι) :
    weylPerm P (show P.coreflection i ∈ weyl P from
      Subgroup.subset_closure (Set.mem_range_self i)) = P.reflectionPerm i := by
  refine (weylPerm_eq_iff P _ _).mpr fun j => ?_
  change P.root' j ∘ₗ ((P.coreflection i)⁻¹ : N ≃ₗ[ℝ] N).toLinearMap = _
  rw [P.coreflection_inv]
  exact root'_coreflection P i j

private lemma weylPerm_mul {w₁ w₂ : N ≃ₗ[ℝ] N} (h₁ : w₁ ∈ weyl P) (h₂ : w₂ ∈ weyl P) :
    weylPerm P (mul_mem h₁ h₂) = weylPerm P h₁ * weylPerm P h₂ := by
  rw [weylPerm_eq_iff]
  intro j
  ext x
  change P.root' j (w₂.symm (w₁.symm x)) = P.root' (weylPerm P h₁ (weylPerm P h₂ j)) x
  rw [root'_symm_apply P h₂, root'_symm_apply P h₁]

private lemma weylPerm_inv {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) :
    weylPerm P (inv_mem hw) = (weylPerm P hw)⁻¹ := by
  rw [weylPerm_eq_iff]
  intro j
  ext x
  change P.root' j (w x) = P.root' ((weylPerm P hw)⁻¹ j) x
  exact root'_apply_eq P hw j x

private lemma weylPerm_neg {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) (j : ι) :
    weylPerm P hw (P.reflectionPerm j j) = P.reflectionPerm (weylPerm P hw j) (weylPerm P hw j) := by
  apply root'_injective P
  ext x
  rw [← root'_symm_apply P hw]
  have h1 : P.root (P.reflectionPerm j j) = -P.root j := by
    rw [P.root_eq_neg_iff]
  have h2 : P.root (P.reflectionPerm (weylPerm P hw j) (weylPerm P hw j)) =
      -P.root (weylPerm P hw j) := by
    rw [P.root_eq_neg_iff]
  simp only [RootPairing.root', h1, h2, map_neg, LinearMap.neg_apply]
  rw [root'_symm_apply P hw]

private lemma weylPerm_inv_neg {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) (j : ι) :
    (weylPerm P hw)⁻¹ (P.reflectionPerm j j) =
      P.reflectionPerm ((weylPerm P hw)⁻¹ j) ((weylPerm P hw)⁻¹ j) := by
  rw [← weylPerm_inv P hw]
  exact weylPerm_neg P (inv_mem hw) j

private lemma eq_one_of_weylPerm_eq_one {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P)
    (h1 : weylPerm P hw = 1) : w = 1 := by
  ext x
  apply toLinearMap_flip_injective P
  ext m
  have hm : m ∈ Submodule.span ℝ (Set.range P.root) := by
    rw [RootPairing.IsRootSystem.span_root_eq_top (P := P)]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨j, rfl⟩
    change P.root' j (w x) = P.root' j x
    rw [root'_apply_eq P hw, h1, inv_one, Equiv.Perm.one_apply]
  · simp only [map_zero]
  · intro a b _ _ ha hb
    simp only [LinearMap.flip_apply, map_add] at ha hb ⊢
    rw [ha, hb]
  · intro c a _ ha
    simp only [LinearMap.flip_apply, map_smul] at ha ⊢
    rw [ha]

private lemma conj_coreflection_of_mem_weyl {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) (j : ι) :
    w * P.coreflection j * w⁻¹ = P.coreflection (weylPerm P hw j) := by
  have hmem : w * P.coreflection j * w⁻¹ ∈ weyl P :=
    mul_mem (mul_mem hw (Subgroup.subset_closure (Set.mem_range_self j))) (inv_mem hw)
  have hmem' : P.coreflection (weylPerm P hw j) ∈ weyl P :=
    Subgroup.subset_closure (Set.mem_range_self _)
  have heq : (w * P.coreflection j * w⁻¹) * (P.coreflection (weylPerm P hw j))⁻¹ = 1 := by
    apply eq_one_of_weylPerm_eq_one P (mul_mem hmem (inv_mem hmem'))
    rw [weylPerm_mul P hmem (inv_mem hmem'), weylPerm_inv P hmem', weylPerm_coreflection,
      weylPerm_mul P (mul_mem hw (Subgroup.subset_closure (Set.mem_range_self j))) (inv_mem hw),
      weylPerm_mul P hw (Subgroup.subset_closure (Set.mem_range_self j)),
      weylPerm_coreflection, weylPerm_inv P hw]
    rw [mul_inv_eq_one]
    ext k
    apply root'_injective P
    ext x
    have hact : ∀ (u : N ≃ₗ[ℝ] N) (hu : u ∈ weyl P) (a : ι) (y : N),
        P.root' a (u.symm y) = P.root' (weylPerm P hu a) y :=
      fun u hu a y => root'_symm_apply P hu a y
    have hL : P.root' ((weylPerm P hw * P.reflectionPerm j * (weylPerm P hw)⁻¹) k) x =
        P.root' k ((w * P.coreflection j * w⁻¹).symm x) := by
      have := root'_symm_apply P hmem k x
      rw [weylPerm_mul P (mul_mem hw (Subgroup.subset_closure (Set.mem_range_self j))) (inv_mem hw),
        weylPerm_mul P hw (Subgroup.subset_closure (Set.mem_range_self j)),
        weylPerm_coreflection, weylPerm_inv P hw] at this
      exact this.symm
    have hR : P.root' (P.reflectionPerm (weylPerm P hw j) k) x =
        P.root' k (P.coreflection (weylPerm P hw j) x) :=
      (root'_coreflection_apply P _ _ _).symm
    rw [hL, hR]
    change P.root' k (w (P.coreflection j (w.symm x))) = _
    rw [P.coreflection_apply, P.coreflection_apply]
    simp only [map_sub, map_smul, LinearEquiv.apply_symm_apply]
    have hcoroot : w (P.coroot j) = P.coroot (weylPerm P hw j) := by
      apply toLinearMap_flip_injective P
      ext m
      have hm : m ∈ Submodule.span ℝ (Set.range P.root) := by
        rw [RootPairing.IsRootSystem.span_root_eq_top (P := P)]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · rintro _ ⟨a, rfl⟩
        change P.root' a (w (P.coroot j)) = P.root' a (P.coroot (weylPerm P hw j))
        rw [root'_apply_eq P hw]
        have hpair : ∀ (u : N ≃ₗ[ℝ] N) (hu : u ∈ weyl P) (p q : ι),
            P.pairing ((weylPerm P hu)⁻¹ p) q = P.pairing p (weylPerm P hu q) := by
          intro u hu
          induction hu using Subgroup.closure_induction with
          | mem z hz =>
            rcases hz with ⟨r, rfl⟩
            intro p q
            rw [weylPerm_coreflection, P.reflectionPerm_inv]
            exact (P.pairing_reflectionPerm r p q).symm
          | one =>
            intro p q
            rw [weylPerm_one, inv_one, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
          | mul z₁ z₂ hz₁ hz₂ ih₁ ih₂ =>
            intro p q
            rw [weylPerm_mul P hz₁ hz₂, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
            rw [ih₂, ih₁]
          | inv z hz ih =>
            intro p q
            rw [weylPerm_inv P hz, inv_inv]
            have := ih (weylPerm P hz p) ((weylPerm P hz)⁻¹ q)
            simp only [perm_inv_apply, perm_apply_inv] at this
            exact this.symm
        exact hpair w hw a j
      · simp only [map_zero]
      · intro a b _ _ ha hb
        simp only [LinearMap.flip_apply, map_add] at ha hb ⊢
        rw [ha, hb]
      · intro c a _ ha
        simp only [LinearMap.flip_apply, map_smul] at ha ⊢
        rw [ha]
    rw [hcoroot, root'_symm_apply P hw]
  exact mul_inv_eq_one.mp heq

private lemma weyl_eq_closure_support (b : P.Base) :
    weyl P = Subgroup.closure (P.coreflection '' (b.support : Set ι)) := by
  apply le_antisymm
  · rw [weyl, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    have hpos_mem : ∀ j : ι, b.IsPos j →
        P.coreflection j ∈ Subgroup.closure (P.coreflection '' (b.support : Set ι)) := by
      intro j hj
      refine RootPairing.Base.IsPos.induction_on_reflect hj
        (fun k hk => Subgroup.subset_closure (Set.mem_image_of_mem P.coreflection hk))
        (fun k r ih hr => ?_)
      have hkr : P.coreflection (P.reflectionPerm r k) =
          P.coreflection r * P.coreflection k * P.coreflection r :=
        coreflection_reflectionPerm P k r
      rw [hkr]
      have hr_mem : P.coreflection r ∈ Subgroup.closure (P.coreflection '' (b.support : Set ι)) :=
        Subgroup.subset_closure (Set.mem_image_of_mem P.coreflection hr)
      exact mul_mem (mul_mem hr_mem ih) hr_mem
    rcases RootPairing.Base.IsPos.or_neg b i with hi | hi
    · exact hpos_mem i hi
    · rw [← coreflection_neg P i]
      exact hpos_mem (P.reflectionPerm i i) hi
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, _, rfl⟩
    exact Subgroup.subset_closure (Set.mem_range_self i)

private lemma exists_word_of_mem_weyl (b : P.Base) {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) :
    ∃ L : List ι, (∀ i ∈ L, i ∈ b.support) ∧ (L.map P.coreflection).prod = w := by
  rw [weyl_eq_closure_support P b] at hw
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, hi, rfl⟩
    exact ⟨[i], by simpa using hi, by simp⟩
  | one =>
    exact ⟨[], by simp, by simp⟩
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨Lx, hLx, rfl⟩
    rcases ihy with ⟨Ly, hLy, rfl⟩
    exact ⟨Lx ++ Ly, fun i hi => by
      rcases List.mem_append.mp hi with h | h
      · exact hLx i h
      · exact hLy i h, by simp⟩
  | inv x _ ihx =>
    rcases ihx with ⟨Lx, hLx, rfl⟩
    refine ⟨Lx.reverse, fun i hi => hLx i (List.mem_reverse.mp hi), ?_⟩
    have hrev : ∀ L : List ι, (L.reverse.map P.coreflection).prod = (L.map P.coreflection).prod⁻¹ := by
      intro L
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev]
        rw [ih, P.coreflection_inv]
    exact hrev Lx

/-- Inversion set of `w ∈ weyl P`: positive roots sent to negative roots by `weylPerm P hw`. -/
private noncomputable def invSet (b : P.Base) {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) : Finset ι :=
  haveI := Fintype.ofFinite ι
  open Classical in Finset.univ.filter fun i => b.IsPos i ∧ ¬ b.IsPos (weylPerm P hw i)

private lemma mem_invSet (b : P.Base) {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) {i : ι} :
    i ∈ invSet P b hw ↔ b.IsPos i ∧ ¬ b.IsPos (weylPerm P hw i) := by
  classical
  simp [invSet]

private lemma invSet_one (b : P.Base) : invSet P b (one_mem (weyl P)) = ∅ := by
  ext i
  simp [mem_invSet, weylPerm_one]

private lemma invSet_card_inv (b : P.Base) {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) :
    (invSet P b (inv_mem hw)).card = (invSet P b hw).card := by
  refine Finset.card_bij (fun i _ => P.reflectionPerm (weylPerm P (inv_mem hw) i)
      (weylPerm P (inv_mem hw) i)) ?_ ?_ ?_
  · intro i hi
    rw [mem_invSet] at hi ⊢
    have hneg : b.IsPos (P.reflectionPerm (weylPerm P (inv_mem hw) i)
        (weylPerm P (inv_mem hw) i)) :=
      (RootPairing.Base.IsPos.neg_iff_not b _).mpr hi.2
    refine ⟨hneg, ?_⟩
    rw [weylPerm_neg P hw, weylPerm_inv P hw, perm_apply_inv]
    exact fun h => ((RootPairing.Base.IsPos.neg_iff_not b i).mp h) hi.1
  · intro i₁ _ i₂ _ heq
    have h1 : weylPerm P (inv_mem hw) i₁ = weylPerm P (inv_mem hw) i₂ := by
      have hne := congrArg (fun a => P.reflectionPerm a a) heq
      let _ := P.indexNeg
      exact (neg_inj (a := weylPerm P (inv_mem hw) i₁) (b := weylPerm P (inv_mem hw) i₂)).mp heq
    exact (weylPerm P (inv_mem hw)).injective h1
  · intro j hj
    rw [mem_invSet] at hj
    refine ⟨P.reflectionPerm (weylPerm P hw j) (weylPerm P hw j), ?_, ?_⟩
    · rw [mem_invSet]
      refine ⟨(RootPairing.Base.IsPos.neg_iff_not b _).mpr hj.2, ?_⟩
      rw [weylPerm_neg P (inv_mem hw), weylPerm_inv P hw, perm_inv_apply]
      exact fun h => ((RootPairing.Base.IsPos.neg_iff_not b j).mp h) hj.1
    · rw [weylPerm_neg P (inv_mem hw), weylPerm_inv P hw, perm_inv_apply]
      let _ := P.indexNeg
      exact neg_neg j

private lemma isPos_reflectionPerm_iff (b : P.Base) {j : ι} (hj : j ∈ b.support) {k : ι}
    (hk1 : k ≠ j) (hk2 : k ≠ P.reflectionPerm j j) :
    b.IsPos (P.reflectionPerm j k) ↔ b.IsPos k := by
  constructor
  · intro h
    by_contra hk
    have hneg : b.IsPos (P.reflectionPerm k k) := (RootPairing.Base.IsPos.neg_iff_not b k).mpr hk
    have hne : P.reflectionPerm k k ≠ j := by
      intro heq
      apply hk2
      let _ := P.indexNeg
      exact (neg_eq_iff_eq_neg.mp heq)
    have hpos := hneg.reflectionPerm hj hne
    have hcomm : P.reflectionPerm j (P.reflectionPerm k k) =
        P.reflectionPerm (P.reflectionPerm j k) (P.reflectionPerm j k) := by
      have := weylPerm_neg P (Subgroup.subset_closure (Set.mem_range_self j)) k
      simpa [weylPerm_coreflection] using this
    rw [hcomm] at hpos
    exact ((RootPairing.Base.IsPos.neg_iff_not b _).mp hpos) h
  · intro h
    exact h.reflectionPerm hj hk1

private lemma invSet_mul_simple_pos (b : P.Base) {j : ι} (hj : j ∈ b.support)
    {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P)
    (hpos : b.IsPos ((weylPerm P hw)⁻¹ j)) :
    (invSet P b (mul_mem (Subgroup.subset_closure (Set.mem_range_self j)) hw)).card =
      (invSet P b hw).card + 1 := by
  classical
  have hs : P.coreflection j ∈ weyl P := Subgroup.subset_closure (Set.mem_range_self j)
  let i₀ := (weylPerm P hw)⁻¹ j
  have hi₀_not : i₀ ∉ invSet P b hw := by
    rw [mem_invSet]
    intro h
    have : weylPerm P hw i₀ = j := perm_apply_inv _ _
    rw [this] at h
    exact h.2 (b.isPos_of_mem_support hj)
  have hset : invSet P b (mul_mem hs hw) = insert i₀ (invSet P b hw) := by
    ext i
    rw [Finset.mem_insert, mem_invSet, mem_invSet, weylPerm_mul P hs hw, weylPerm_coreflection,
      Equiv.Perm.mul_apply]
    by_cases h1 : i = i₀
    · subst h1
      have : weylPerm P hw i₀ = j := perm_apply_inv _ _
      rw [this]
      simp only [true_or, iff_true]
      refine ⟨hpos, ?_⟩
      exact fun h => ((RootPairing.Base.IsPos.neg_iff_not b j).mp h) (b.isPos_of_mem_support hj)
    · by_cases h2 : i = P.reflectionPerm i₀ i₀
      · subst h2
        have hnot : ¬ b.IsPos (P.reflectionPerm i₀ i₀) :=
          fun h => ((RootPairing.Base.IsPos.neg_iff_not b i₀).mp h) hpos
        simp [h1, hnot]
      · have hk1 : weylPerm P hw i ≠ j := by
          intro heq
          apply h1
          exact (weylPerm P hw).injective (heq.trans (perm_apply_inv _ _).symm)
        have hk2 : weylPerm P hw i ≠ P.reflectionPerm j j := by
          intro heq
          apply h2
          apply (weylPerm P hw).injective
          rw [weylPerm_neg, show weylPerm P hw i₀ = j from perm_apply_inv _ _]
          exact heq
        simp [h1, isPos_reflectionPerm_iff P b hj hk1 hk2]
  rw [hset, Finset.card_insert_of_notMem hi₀_not]

private lemma invSet_mul_simple_neg (b : P.Base) {j : ι} (hj : j ∈ b.support)
    {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P)
    (hneg : ¬ b.IsPos ((weylPerm P hw)⁻¹ j)) :
    (invSet P b (mul_mem (Subgroup.subset_closure (Set.mem_range_self j)) hw)).card + 1 =
      (invSet P b hw).card := by
  have hs : P.coreflection j ∈ weyl P := Subgroup.subset_closure (Set.mem_range_self j)
  have h1 : b.IsPos ((weylPerm P (mul_mem hs hw))⁻¹ j) := by
    rw [weylPerm_mul P hs hw, weylPerm_coreflection, mul_inv_rev, P.reflectionPerm_inv,
      Equiv.Perm.mul_apply, weylPerm_inv_neg P hw]
    exact (RootPairing.Base.IsPos.neg_iff_not b _).mpr hneg
  have h2 := invSet_mul_simple_pos P b hj (mul_mem hs hw) h1
  have hmul : P.coreflection j * (P.coreflection j * w) = w := by
    rw [← mul_assoc]
    have hsq : P.coreflection j * P.coreflection j = 1 := by
      simpa [sq] using P.coreflection_sq j
    rw [hsq, one_mul]
  have hcard : (invSet P b (mul_mem hs (mul_mem hs hw))).card = (invSet P b hw).card := by
    congr 1
    ext i
    simp only [mem_invSet]
    have hpeq : weylPerm P (mul_mem hs (mul_mem hs hw)) = weylPerm P hw := by
      rw [weylPerm_mul P hs (mul_mem hs hw), weylPerm_mul P hs hw, weylPerm_coreflection,
        ← mul_assoc]
      have hsq : P.reflectionPerm j * P.reflectionPerm j = 1 := by
        simpa [sq] using P.reflectionPerm_sq j
      rw [hsq, one_mul]
    rw [hpeq]
  rw [hcard] at h2
  exact h2.symm

private lemma invSet_card_le_word_length (b : P.Base) (L : List ι)
    (hL : ∀ i ∈ L, i ∈ b.support) :
    ∀ (hw : (L.map P.coreflection).prod ∈ weyl P), (invSet P b hw).card ≤ L.length := by
  induction L with
  | nil =>
    intro hw
    simp [invSet_one]
  | cons j t ih =>
    intro hw
    have hj : j ∈ b.support := hL j (List.mem_cons_self ..)
    have ht : ∀ i ∈ t, i ∈ b.support := fun i hi => hL i (List.mem_cons_of_mem _ hi)
    have hwt : (t.map P.coreflection).prod ∈ weyl P := by
      rw [weyl_eq_closure_support P b]
      exact list_prod_mem fun x hx => by
        rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
        exact Subgroup.subset_closure ⟨a, ht a ha, rfl⟩
    have ih_t := ih ht hwt
    by_cases hpos : b.IsPos ((weylPerm P hwt)⁻¹ j)
    · have hcard := invSet_mul_simple_pos P b hj hwt hpos
      have heq : (invSet P b hw).card = (invSet P b hwt).card + 1 := by
        simpa [List.map_cons, List.prod_cons] using hcard
      simp only [List.length_cons]
      omega
    · have hcard := invSet_mul_simple_neg P b hj hwt hpos
      have heq : (invSet P b hw).card + 1 = (invSet P b hwt).card := by
        simpa [List.map_cons, List.prod_cons] using hcard
      simp only [List.length_cons]
      omega

private lemma eq_one_of_invSet_empty (b : P.Base) {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P)
    (hemp : invSet P b hw = ∅) : w = 1 := by
  classical
  have hex : ∃ n : ℕ, ∃ L : List ι, (∀ i ∈ L, i ∈ b.support) ∧ L.length = n ∧
      (L.map P.coreflection).prod = w := by
    obtain ⟨L, hL, hprod⟩ := exists_word_of_mem_weyl P b hw
    exact ⟨L.length, L, hL, rfl, hprod⟩
  let n := Nat.find hex
  obtain ⟨L, hL, hlen, hprod⟩ := Nat.find_spec hex
  cases L with
  | nil =>
    simpa using hprod.symm
  | cons a t =>
    exfalso
    -- Reverse to access the last element of `L = L_init ++ [r]`
    have hne : (a :: t) ≠ [] := List.cons_ne_nil a t
    let init : List ι := (a :: t).dropLast
    let r : ι := (a :: t).getLast hne
    have hsplit : a :: t = init ++ [r] := (List.dropLast_append_getLast hne).symm
    have hL' : ∀ i ∈ init ++ [r], i ∈ b.support := by
      rwa [← hsplit]
    have hr : r ∈ b.support := hL' r (by simp)
    -- Suffix products along `init ++ [r]`: look for the first step from the right where `r` flips back to positive
    have hmem_weyl_list : ∀ (M : List ι), (∀ i ∈ M, i ∈ b.support) →
        (M.map P.coreflection).prod ∈ weyl P := by
      intro M hM
      rw [weyl_eq_closure_support P b]
      exact list_prod_mem fun x hx => by
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
        exact Subgroup.subset_closure ⟨q, hM q hq, rfl⟩
    -- Prove by induction on `init`: if `init ++ [r]` sends `r` to a positive root, there is a shorter word
    suffices hshort : ∀ (M : List ι) (hM : ∀ i ∈ M, i ∈ b.support),
        b.IsPos (weylPerm P (hmem_weyl_list (M ++ [r]) (fun i hi => by
          rcases List.mem_append.mp hi with h | h
          · exact hM i h
          · simp only [List.mem_singleton] at h; rwa [h])) r) →
        ∃ M' : List ι, (∀ i ∈ M', i ∈ b.support) ∧ M'.length < (M ++ [r]).length ∧
          (M'.map P.coreflection).prod = ((M ++ [r]).map P.coreflection).prod by
      have hinit : ∀ i ∈ init, i ∈ b.support := fun i hi => hL' i (List.mem_append_left _ hi)
      have hpos_r : b.IsPos (weylPerm P hw r) := by
        by_contra hnot
        have hmem : r ∈ invSet P b hw := (mem_invSet P b hw).mpr ⟨b.isPos_of_mem_support hr, hnot⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty r hmem
      have hprod' : ((init ++ [r]).map P.coreflection).prod = w := by
        rw [← hsplit]; exact hprod
      have hpos_r' : b.IsPos (weylPerm P (hmem_weyl_list (init ++ [r]) (fun i hi => by
          rcases List.mem_append.mp hi with h | h
          · exact hinit i h
          · simp only [List.mem_singleton] at h; rwa [h])) r) := by
        convert hpos_r using 3
      obtain ⟨M', hM', hlt, hMprod⟩ := hshort init hinit hpos_r'
      have hlt_n : M'.length < n := by
        change M'.length < Nat.find hex
        rw [← hlen, hsplit]
        exact hlt
      exact Nat.find_min hex hlt_n ⟨M', hM', rfl, hMprod.trans hprod'⟩
    intro M hM
    induction M with
    | nil =>
      intro hpos
      have hneg : ¬ b.IsPos (P.reflectionPerm r r) :=
        fun h => ((RootPairing.Base.IsPos.neg_iff_not b r).mp h) (b.isPos_of_mem_support hr)
      have hpeq : weylPerm P (hmem_weyl_list ([] ++ [r]) (by simpa using hr)) =
          P.reflectionPerm r := by
        have := weylPerm_coreflection P r
        simpa using this
      rw [hpeq] at hpos
      exact (hneg hpos).elim
    | cons d rest ih =>
      intro hpos
      have hd : d ∈ b.support := hM d (List.mem_cons_self ..)
      have hrest : ∀ i ∈ rest, i ∈ b.support := fun i hi => hM i (List.mem_cons_of_mem _ hi)
      have hrest_r : ∀ i ∈ rest ++ [r], i ∈ b.support := fun i hi => by
        rcases List.mem_append.mp hi with h | h
        · exact hrest i h
        · simp only [List.mem_singleton] at h; rwa [h]
      have hwr := hmem_weyl_list (rest ++ [r]) hrest_r
      by_cases hpos_rest : b.IsPos (weylPerm P hwr r)
      · obtain ⟨M', hM', hlt, hMprod⟩ := ih hrest hpos_rest
        refine ⟨d :: M', fun i hi => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hi with rfl | hi'
          · exact hd
          · exact hM' i hi'
        · simp only [List.length_cons, List.length_append] at hlt ⊢
          omega
        · simp only [List.cons_append, List.map_cons, List.prod_cons, hMprod]
      · -- `weylPerm P hwr r` is negative, while `reflectionPerm d (weylPerm P hwr r)` is positive!
        -- Therefore `weylPerm P hwr r = -d`, so `s_d * (rest ++ [r]) = rest`!
        have hsd : P.coreflection d ∈ weyl P := Subgroup.subset_closure (Set.mem_range_self d)
        have hpos' : b.IsPos (P.reflectionPerm d (weylPerm P hwr r)) := by
          have hd_rest_r : ∀ i ∈ (d :: rest) ++ [r], i ∈ b.support := fun i hi => by
            rcases List.mem_append.mp hi with h | h
            · exact hM i h
            · simp only [List.mem_singleton] at h; rwa [h]
          have heq_p : weylPerm P (hmem_weyl_list ((d :: rest) ++ [r]) hd_rest_r) =
              P.reflectionPerm d * weylPerm P hwr := by
            have := weylPerm_mul P hsd hwr
            rw [weylPerm_coreflection] at this
            convert this using 2
            simp [List.cons_append, List.map_cons, List.prod_cons]
          rw [heq_p, Equiv.Perm.mul_apply] at hpos
          exact hpos
        have heq_neg_d : weylPerm P hwr r = P.reflectionPerm d d := by
          by_contra hne2
          have hne1 : weylPerm P hwr r ≠ d := by
            intro h1
            exact hpos_rest (h1 ▸ b.isPos_of_mem_support hd)
          exact hpos_rest ((isPos_reflectionPerm_iff P b hd hne1 hne2).mp hpos')
        have hconj : ((rest ++ [r]).map P.coreflection).prod * P.coreflection r *
            (((rest ++ [r]).map P.coreflection).prod)⁻¹ = P.coreflection d := by
          have hc := conj_coreflection_of_mem_weyl P hwr r
          rw [heq_neg_d, coreflection_neg] at hc
          exact hc
        have hcomm : P.coreflection d * ((rest ++ [r]).map P.coreflection).prod =
            ((rest ++ [r]).map P.coreflection).prod * P.coreflection r := by
          rw [← hconj, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
        have hcancel : ((rest ++ [r]).map P.coreflection).prod * P.coreflection r =
            (rest.map P.coreflection).prod := by
          simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
            List.prod_cons, List.prod_nil, mul_one, mul_assoc]
          have hsq : P.coreflection r * P.coreflection r = 1 := by
            simpa [sq] using P.coreflection_sq r
          rw [hsq, mul_one]
        refine ⟨rest, hrest, by simp, ?_⟩
        simp only [List.cons_append, List.map_cons, List.prod_cons]
        rw [hcomm, hcancel]

private lemma exists_word_of_invSet_card (b : P.Base) :
    ∀ (n : ℕ) {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P), (invSet P b hw).card = n →
      ∃ L : List ι, (∀ i ∈ L, i ∈ b.support) ∧ L.length = n ∧ (L.map P.coreflection).prod = w := by
  intro n
  induction n with
  | zero =>
    intro w hw h0
    have hemp : invSet P b hw = ∅ := Finset.card_eq_zero.mp h0
    have hw1 : w = 1 := eq_one_of_invSet_empty P b hw hemp
    exact ⟨[], by simp, rfl, by simp [hw1]⟩
  | succ k ih =>
    intro w hw hk
    -- Find a simple root `j ∈ b.support` with `¬ b.IsPos ((weylPerm P hw)⁻¹ j)`
    have hex_j : ∃ j ∈ b.support, ¬ b.IsPos ((weylPerm P hw)⁻¹ j) := by
      by_contra hall
      push Not at hall
      -- Every simple root is sent to a positive root by `w⁻¹`, so every positive root is too!
      have hall_pos : ∀ i : ι, b.IsPos i → b.IsPos ((weylPerm P hw)⁻¹ i) := by
        intro i hi
        refine RootPairing.Base.IsPos.induction_on_add hi (fun j hj => hall j hj)
          (fun a c d had iha hc => ?_)
        have hadd : P.root ((weylPerm P hw)⁻¹ d) =
            P.root ((weylPerm P hw)⁻¹ a) + P.root ((weylPerm P hw)⁻¹ c) := by
          apply toLinearMap_injective P
          ext x
          rw [map_add, LinearMap.add_apply]
          change P.root' ((weylPerm P hw)⁻¹ d) x =
            P.root' ((weylPerm P hw)⁻¹ a) x + P.root' ((weylPerm P hw)⁻¹ c) x
          rw [← root'_apply_eq P hw, ← root'_apply_eq P hw, ← root'_apply_eq P hw]
          simp only [RootPairing.root', had, map_add, LinearMap.add_apply]
        exact iha.add (hall c hc) hadd
      have hemp_inv : invSet P b (inv_mem hw) = ∅ := by
        ext i
        simp only [mem_invSet, Finset.notMem_empty, iff_false, not_and, not_not, weylPerm_inv P hw]
        exact hall_pos i
      have hcard0 : (invSet P b hw).card = 0 := by
        rw [← invSet_card_inv P b hw, hemp_inv, Finset.card_empty]
      omega
    obtain ⟨j, hj, hneg⟩ := hex_j
    have hs : P.coreflection j ∈ weyl P := Subgroup.subset_closure (Set.mem_range_self j)
    have hcard := invSet_mul_simple_neg P b hj hw hneg
    have hcard_k : (invSet P b (mul_mem hs hw)).card = k := by omega
    obtain ⟨L', hL', hlen', hprod'⟩ := ih (mul_mem hs hw) hcard_k
    refine ⟨j :: L', fun i hi => ?_, by simp [hlen'], ?_⟩
    · rcases List.mem_cons.mp hi with rfl | hi'
      · exact hj
      · exact hL' i hi'
    · simp only [List.map_cons, List.prod_cons, hprod', ← mul_assoc]
      have hsq : P.coreflection j * P.coreflection j = 1 := by
        simpa [sq] using P.coreflection_sq j
      rw [hsq, one_mul]

private lemma length_eq_invSet_card (b : P.Base) {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) :
    OMA.S_mo_306675.length P b w = (invSet P b hw).card := by
  unfold OMA.S_mo_306675.length
  apply le_antisymm
  · obtain ⟨L, hL, hlen, hprod⟩ := exists_word_of_invSet_card P b (invSet P b hw).card hw rfl
    exact Nat.sInf_le ⟨L, hL, hlen, hprod⟩
  · have hne : {n | ∃ L : List ι, (∀ i ∈ L, i ∈ b.support) ∧ L.length = n ∧
        (L.map P.coreflection).prod = w}.Nonempty := by
      obtain ⟨L, hL, hlen, hprod⟩ := exists_word_of_invSet_card P b (invSet P b hw).card hw rfl
      exact ⟨(invSet P b hw).card, L, hL, hlen, hprod⟩
    refine le_csInf hne ?_
    rintro n ⟨L, hL, rfl, rfl⟩
    exact invSet_card_le_word_length P b L hL hw

private lemma length_eq_invSet_card_inv (b : P.Base) {w : N ≃ₗ[ℝ] N} (hw : w ∈ weyl P) :
    length P b w = (invSet P b (inv_mem hw)).card := by
  rw [length_eq_invSet_card P b hw, invSet_card_inv P b hw]

/-! ### Chambers, positive roots, and separating hyperplanes -/

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma chamber_nonempty (b : P.Base) {Θ : Set ι} (hΘ : Θ ⊆ b.support) :
    (chamber P b Θ).Nonempty := by
  classical
  let φ : M →ₗ[ℝ] ℝ :=
    b.toWeightBasis.constr ℝ (fun i : b.support => if (i : ι) ∈ Θ then (0 : ℝ) else 1)
  obtain ⟨x, hx⟩ := P.flip.toPerfPair.surjective φ
  have hval : ∀ i : ι, i ∈ b.support → P.root' i x = if i ∈ Θ then 0 else 1 := by
    intro i hi
    have h1 : P.root' i x = φ (P.root i) := by
      change P.flip.toPerfPair x (P.root i) = φ (P.root i)
      rw [hx]
    rw [h1, ← b.toWeightBasis_apply ⟨i, hi⟩, Basis.constr_basis]
  refine ⟨x, ?_, ?_⟩
  · rw [aSub, Submodule.mem_iInf]
    intro i
    rw [Submodule.mem_iInf]
    intro hi
    rw [LinearMap.mem_ker, hval i (hΘ hi), if_pos hi]
  · intro i hi hiΘ
    rw [hval i hi, if_neg hiΘ]
    norm_num

omit [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] in
private lemma root_eq_sum_nonneg_of_isPos (b : P.Base) {i : ι} (hi : b.IsPos i) :
    ∃ f : ι → ℕ, f.support ⊆ b.support ∧ P.root i = ∑ j ∈ b.support, f j • P.root j := by
  obtain ⟨f, hf, hf_eq | hf_eq⟩ := b.exists_root_eq_sum_nat_or_neg i
  · exact ⟨f, hf, hf_eq⟩
  · exfalso
    have heq : P.root i = ∑ j ∈ b.support, (-(f j : ℤ)) • P.root j := by
      rw [hf_eq, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_smul, natCast_zsmul]
    have hh : b.height i = ∑ j ∈ b.support, -(f j : ℤ) := b.height_eq_sum heq
    have hpos : 0 < b.height i := hi
    have hnonpos : ∑ j ∈ b.support, -(f j : ℤ) ≤ 0 :=
      Finset.sum_nonpos fun j _ => Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
    omega

private lemma root'_pos_on_chamber (b : P.Base) {Θ : Set ι} (hΘ : Θ ⊆ b.support)
    {i : ι} (hpos : b.IsPos i) (hnot : P.root i ∉ Submodule.span ℝ (P.root '' Θ)) :
    ∀ x ∈ chamber P b Θ, 0 < P.root' i x := by
  obtain ⟨f, hf, hsum⟩ := root_eq_sum_nonneg_of_isPos P b hpos
  have hex : ∃ j ∈ b.support, j ∉ Θ ∧ 0 < f j := by
    by_contra hall
    push Not at hall
    apply hnot
    rw [hsum]
    refine Submodule.sum_mem _ fun j hj => ?_
    by_cases hjΘ : j ∈ Θ
    · rw [← Nat.cast_smul_eq_nsmul ℝ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem P.root hjΘ))
    · have hfj : f j = 0 := Nat.eq_zero_of_le_zero (hall j hj hjΘ)
      rw [hfj, zero_smul]
      exact Submodule.zero_mem _
  intro x hx
  have hval : P.root' i x = ∑ j ∈ b.support, (f j : ℝ) * P.root' j x := by
    simp only [RootPairing.root', hsum, map_sum, map_nsmul, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, nsmul_eq_mul]
  rw [hval]
  obtain ⟨j₀, hj₀_supp, hj₀_not, hj₀_pos⟩ := hex
  refine Finset.sum_pos' (fun j hj => ?_) ⟨j₀, hj₀_supp, ?_⟩
  · by_cases hjΘ : j ∈ Θ
    · have hzero : P.root' j x = 0 := by
        have hx1 := hx.1
        rw [aSub, Submodule.mem_iInf] at hx1
        have := hx1 j
        rw [Submodule.mem_iInf] at this
        exact LinearMap.mem_ker.mp (this hjΘ)
      rw [hzero, mul_zero]
    · exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hx.2 j hj hjΘ))
  · exact mul_pos (Nat.cast_pos.mpr hj₀_pos) (hx.2 j₀ hj₀_supp hj₀_not)

private lemma root'_neg_on_chamber (b : P.Base) {Θ : Set ι} (hΘ : Θ ⊆ b.support)
    {i : ι} (hneg : ¬ b.IsPos i) (hnot : P.root i ∉ Submodule.span ℝ (P.root '' Θ)) :
    ∀ x ∈ chamber P b Θ, P.root' i x < 0 := by
  have hpos_neg : b.IsPos (P.reflectionPerm i i) := (RootPairing.Base.IsPos.neg_iff_not b i).mpr hneg
  have hnot_neg : P.root (P.reflectionPerm i i) ∉ Submodule.span ℝ (P.root '' Θ) := by
    have hr : P.root (P.reflectionPerm i i) = -P.root i := by rw [P.root_eq_neg_iff]
    rw [hr, Submodule.neg_mem_iff]
    exact hnot
  intro x hx
  have h1 := root'_pos_on_chamber P b hΘ hpos_neg hnot_neg x hx
  have hr : P.root (P.reflectionPerm i i) = -P.root i := by rw [P.root_eq_neg_iff]
  simp only [RootPairing.root', hr, map_neg, LinearMap.neg_apply] at h1
  linarith

omit [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] in
private lemma root'_eq_zero_on_aSub_of_mem_span {Θ : Set ι} {i : ι}
    (hmem : P.root i ∈ Submodule.span ℝ (P.root '' Θ)) :
    ∀ x ∈ aSub P Θ, P.root' i x = 0 := by
  intro x hx
  change P.toLinearMap (P.root i) x = 0
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨j, hj, rfl⟩
    rw [aSub, Submodule.mem_iInf] at hx
    have := hx j
    rw [Submodule.mem_iInf] at this
    exact LinearMap.mem_ker.mp (this hj)
  · simp
  · intro a c _ _ ha hc
    simp only [map_add, LinearMap.add_apply, ha, hc, add_zero]
  · intro r a _ ha
    simp only [map_smul, LinearMap.smul_apply, ha, smul_zero]

/-- Two linear functionals on `aSub P Θ` with the same kernel (and nonzero on `aSub P Θ`) are scalar multiples. -/
private lemma root'_proportional_on_aSub {Θ : Set ι} {i j : ι} {v₀ : N}
    (hv₀ : v₀ ∈ aSub P Θ) (hnz : P.root' j v₀ ≠ 0)
    (hker : aSub P Θ ⊓ LinearMap.ker (P.root' i) = aSub P Θ ⊓ LinearMap.ker (P.root' j)) :
    ∃ c : ℝ, ∀ x ∈ aSub P Θ, P.root' i x = c * P.root' j x := by
  refine ⟨P.root' i v₀ / P.root' j v₀, fun x hx => ?_⟩
  let u : N := x - (P.root' j x / P.root' j v₀) • v₀
  have hu_a : u ∈ aSub P Θ := Submodule.sub_mem _ hx (Submodule.smul_mem _ _ hv₀)
  have hu_kerj : u ∈ LinearMap.ker (P.root' j) := by
    rw [LinearMap.mem_ker]
    simp only [u, map_sub, map_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ hnz, sub_self]
  have hu_keri : u ∈ LinearMap.ker (P.root' i) := by
    have hm : u ∈ aSub P Θ ⊓ LinearMap.ker (P.root' j) := ⟨hu_a, hu_kerj⟩
    rw [← hker] at hm
    exact hm.2
  rw [LinearMap.mem_ker] at hu_keri
  simp only [u, map_sub, map_smul, smul_eq_mul] at hu_keri
  have h1 : P.root' i x = (P.root' j x / P.root' j v₀) * P.root' i v₀ := sub_eq_zero.mp hu_keri
  rw [h1]
  ring

private lemma assoc_weylPerm_image {Θ Ω : Set ι} {w : N ≃ₗ[ℝ] N} (hw : w ∈ assoc P Θ Ω) :
    (weylPerm P hw.1 : ι → ι) '' Ω = Θ := by
  rcases hw with ⟨hw1, hw2⟩
  ext i
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hm : P.root' (weylPerm P hw1 j) ∈
        (fun k => P.root' k ∘ₗ (w.symm : N →ₗ[ℝ] N)) '' Ω :=
      ⟨j, hj, root'_comp_symm_eq P hw1 j⟩
    rw [hw2] at hm
    rcases hm with ⟨k, hk, hk_eq⟩
    have hkeq : k = weylPerm P hw1 j := root'_injective P hk_eq
    rwa [← hkeq]
  · intro hi
    have hm : P.root' i ∈ (fun k => P.root' k ∘ₗ (w.symm : N →ₗ[ℝ] N)) '' Ω := by
      rw [hw2]
      exact ⟨i, hi, rfl⟩
    rcases hm with ⟨j, hj, hj_eq⟩
    dsimp only at hj_eq
    rw [root'_comp_symm_eq P hw1 j] at hj_eq
    exact ⟨j, hj, root'_injective P hj_eq⟩

private lemma assoc_weylPerm_inv_image {Θ Ω : Set ι} {w : N ≃ₗ[ℝ] N} (hw : w ∈ assoc P Θ Ω) :
    ((weylPerm P hw.1)⁻¹ : Equiv.Perm ι) '' Θ = Ω := by
  let σ : Equiv.Perm ι := weylPerm P hw.1
  have himg : (σ : ι → ι) '' Ω = Θ := assoc_weylPerm_image P hw
  change (σ⁻¹ : Equiv.Perm ι) '' Θ = Ω
  rw [← himg]
  ext j
  simp only [Set.mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨k, hk, hkj⟩
    rw [perm_inv_apply] at hkj
    rwa [← hkj]
  · intro hj
    exact ⟨j, hj, perm_inv_apply _ _⟩

private lemma assoc_weylPerm_mem {Θ Ω : Set ι} {w : N ≃ₗ[ℝ] N} (hw : w ∈ assoc P Θ Ω)
    {i : ι} (hi : i ∈ Ω) : weylPerm P hw.1 i ∈ Θ := by
  have hm : weylPerm P hw.1 i ∈ (weylPerm P hw.1 : ι → ι) '' Ω := ⟨i, hi, rfl⟩
  rwa [assoc_weylPerm_image P hw] at hm

private lemma assoc_weylPerm_inv_mem {Θ Ω : Set ι} {w : N ≃ₗ[ℝ] N} (hw : w ∈ assoc P Θ Ω)
    {i : ι} (hi : i ∈ Θ) : (weylPerm P hw.1)⁻¹ i ∈ Ω := by
  have hm : (weylPerm P hw.1)⁻¹ i ∈ ((weylPerm P hw.1)⁻¹ : Equiv.Perm ι) '' Θ := ⟨i, hi, rfl⟩
  rwa [assoc_weylPerm_inv_image P hw] at hm

private lemma assoc_maps_aSub {Θ Ω : Set ι} {w : N ≃ₗ[ℝ] N} (hw : w ∈ assoc P Θ Ω) :
    ∀ x : N, x ∈ aSub P Ω ↔ w x ∈ aSub P Θ := by
  intro x
  simp only [aSub, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro hx i hi
    rw [root'_apply_eq P hw.1]
    have hmem : (weylPerm P hw.1)⁻¹ i ∈ Ω := assoc_weylPerm_inv_mem P hw hi
    exact hx _ hmem
  · intro hx j hj
    have hmem : weylPerm P hw.1 j ∈ Θ := assoc_weylPerm_mem P hw hj
    have h1 := hx (weylPerm P hw.1 j) hmem
    rw [root'_apply_eq P hw.1, perm_inv_apply] at h1
    exact h1

private lemma assoc_mem_span_iff {Θ Ω : Set ι} {w : N ≃ₗ[ℝ] N} (hw : w ∈ assoc P Θ Ω) (i : ι) :
    P.root i ∈ Submodule.span ℝ (P.root '' Θ) ↔
      P.root ((weylPerm P hw.1)⁻¹ i) ∈ Submodule.span ℝ (P.root '' Ω) := by
  -- Use `P.toLinearMap` to transport to `Dual ℝ N`, where `precomp w` maps `root' '' Θ` to `root' '' Ω`
  let φ : M →ₗ[ℝ] M :=
    P.toPerfPair.symm.toLinearMap ∘ₗ
      (LinearMap.dualMap (w : N →ₗ[ℝ] N)) ∘ₗ P.toPerfPair.toLinearMap
  have hφ : ∀ k : ι, φ (P.root k) = P.root ((weylPerm P hw.1)⁻¹ k) := by
    intro k
    apply toLinearMap_injective P
    change P.toPerfPair (φ (P.root k)) = P.root' ((weylPerm P hw.1)⁻¹ k)
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    ext x
    exact root'_apply_eq P hw.1 k x
  let ψ : M →ₗ[ℝ] M :=
    P.toPerfPair.symm.toLinearMap ∘ₗ
      (LinearMap.dualMap (w.symm : N →ₗ[ℝ] N)) ∘ₗ P.toPerfPair.toLinearMap
  have hψ : ∀ k : ι, ψ (P.root k) = P.root (weylPerm P hw.1 k) := by
    intro k
    apply toLinearMap_injective P
    change P.toPerfPair (ψ (P.root k)) = P.root' (weylPerm P hw.1 k)
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    ext x
    exact root'_symm_apply P hw.1 k x
  constructor
  · intro h
    rw [← hφ i]
    have hmap : φ '' (P.root '' Θ) ⊆ P.root '' Ω := by
      rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      rw [hφ k]
      exact ⟨(weylPerm P hw.1)⁻¹ k, assoc_weylPerm_inv_mem P hw hk, rfl⟩
    exact Submodule.span_mono hmap (by
      rw [← Submodule.map_span]
      exact Submodule.mem_map_of_mem h)
  · intro h
    have hinv : ψ (P.root ((weylPerm P hw.1)⁻¹ i)) = P.root i := by
      rw [hψ, perm_apply_inv]
    rw [← hinv]
    have hmap : ψ '' (P.root '' Ω) ⊆ P.root '' Θ := by
      rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      rw [hψ k]
      exact ⟨weylPerm P hw.1 k, assoc_weylPerm_mem P hw hk, rfl⟩
    exact Submodule.span_mono hmap (by
      rw [← Submodule.map_span]
      exact Submodule.mem_map_of_mem h)

private lemma assoc_isPos_of_mem_span (b : P.Base) {Θ Ω : Set ι}
    (hΘ : Θ ⊆ b.support) (hΩ : Ω ⊆ b.support)
    {w : N ≃ₗ[ℝ] N} (hw : w ∈ assoc P Θ Ω) {i : ι}
    (hpos : b.IsPos i) (hmem : P.root i ∈ Submodule.span ℝ (P.root '' Θ)) :
    b.IsPos ((weylPerm P hw.1)⁻¹ i) := by
  classical
  obtain ⟨f, hf, hsum⟩ := root_eq_sum_nonneg_of_isPos P b hpos
  -- Every `j ∈ b.support \ Θ` must have `f j = 0` by linear independence of `b.support`
  have hf_zero : ∀ j ∈ b.support, j ∉ Θ → f j = 0 := by
    intro j hj hjΘ
    have hmem' : ∑ k ∈ b.support, (f k : ℝ) • P.root k ∈ Submodule.span ℝ (P.root '' Θ) := by
      simpa only [Nat.cast_smul_eq_nsmul, ← hsum] using hmem
    -- Evaluate against the coordinate functional of `b.toWeightBasis` at `⟨j, hj⟩`
    have hcoord_span : ∀ m ∈ Submodule.span ℝ (P.root '' Θ),
        b.toWeightBasis.repr m ⟨j, hj⟩ = 0 := by
      intro m hm
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · rintro _ ⟨k, hk, rfl⟩
        have hk_supp : k ∈ b.support := hΘ hk
        rw [b.toWeightBasis_repr_root ⟨k, hk_supp⟩, Finsupp.single_apply]
        have hne : (⟨k, hk_supp⟩ : b.support) ≠ ⟨j, hj⟩ := fun heq => by
          have hkj : k = j := congrArg Subtype.val heq
          subst hkj
          exact hjΘ hk
        exact if_neg hne
      · simp
      · intro a c _ _ ha hc; simp [ha, hc]
      · intro r a _ ha; simp [ha]
    have h0 := hcoord_span _ hmem'
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h0
    have hval : ∑ k ∈ b.support, (f k : ℝ) * b.toWeightBasis.repr (P.root k) ⟨j, hj⟩ = (f j : ℝ) := by
      rw [Finset.sum_eq_single j]
      · rw [b.toWeightBasis_repr_root ⟨j, hj⟩, Finsupp.single_eq_same, mul_one]
      · intro k hk hkj
        rw [b.toWeightBasis_repr_root ⟨k, hk⟩, Finsupp.single_apply,
          if_neg (fun heq => hkj (congrArg Subtype.val heq)), mul_zero]
      · intro hj'; exact (hj' hj).elim
    rw [hval] at h0
    exact Nat.cast_eq_zero.mp h0
  -- Transport the nonnegative sum via `φ` (i.e., `precomp w` on `Dual ℝ N`)
  have hsum_img : P.root ((weylPerm P hw.1)⁻¹ i) =
      ∑ k ∈ b.support, (f k : ℤ) • P.root ((weylPerm P hw.1)⁻¹ k) := by
    apply toLinearMap_injective P
    ext x
    change P.root' ((weylPerm P hw.1)⁻¹ i) x =
      P.toLinearMap (∑ k ∈ b.support, (f k : ℤ) • P.root ((weylPerm P hw.1)⁻¹ k)) x
    rw [← root'_apply_eq P hw.1]
    simp only [RootPairing.root', hsum, map_sum, map_nsmul, map_zsmul, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, nsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [root'_apply_eq P hw.1]
  -- Rewrite as a sum over `b.support` using `(weylPerm P hw.1)⁻¹ k ∈ Ω ⊆ b.support` whenever `f k ≠ 0`
  classical
  let g : ι → ℤ := fun m => if (weylPerm P hw.1) m ∈ Θ then (f (weylPerm P hw.1 m) : ℤ) else 0
  have hg_sum : P.root ((weylPerm P hw.1)⁻¹ i) = ∑ m ∈ b.support, g m • P.root m := by
    rw [hsum_img]
    have h1 : ∑ k ∈ b.support, (f k : ℤ) • P.root ((weylPerm P hw.1)⁻¹ k) =
        ∑ k ∈ b.support.filter (fun k => k ∈ Θ), (f k : ℤ) • P.root ((weylPerm P hw.1)⁻¹ k) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases hkΘ : k ∈ Θ
      · simp [hkΘ]
      · simp [hkΘ, hf_zero k hk hkΘ]
    have h2 : ∑ m ∈ b.support, g m • P.root m =
        ∑ m ∈ b.support.filter (fun m => weylPerm P hw.1 m ∈ Θ),
          (f (weylPerm P hw.1 m) : ℤ) • P.root m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : weylPerm P hw.1 m ∈ Θ
      · simp [g, hm]
      · simp [g, hm]
    rw [h1, h2]
    refine Finset.sum_bij (fun k _ => (weylPerm P hw.1)⁻¹ k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      have hmemΩ : (weylPerm P hw.1)⁻¹ k ∈ Ω := assoc_weylPerm_inv_mem P hw hk.2
      exact ⟨hΩ hmemΩ, by simpa using hk.2⟩
    · intro k₁ _ k₂ _ heq
      exact (weylPerm P hw.1)⁻¹.injective heq
    · intro m hm
      simp only [Finset.mem_filter] at hm
      refine ⟨weylPerm P hw.1 m, ?_, perm_inv_apply _ _⟩
      simp only [Finset.mem_filter]
      exact ⟨hΘ hm.2, hm.2⟩
    · intro k _
      simp
  rw [RootPairing.Base.isPos_iff', b.height_eq_sum hg_sum]
  refine Finset.sum_nonneg fun m _ => ?_
  dsimp only [g]
  split_ifs
  · exact Int.natCast_nonneg _
  · exact le_rfl

private lemma assoc_not_mem_span_of_mem_invSet (b : P.Base) {Θ Ω : Set ι}
    (hΘ : Θ ⊆ b.support) (hΩ : Ω ⊆ b.support)
    {w : N ≃ₗ[ℝ] N} (hw : w ∈ assoc P Θ Ω) {i : ι}
    (hi : i ∈ invSet P b (inv_mem hw.1)) :
    P.root i ∉ Submodule.span ℝ (P.root '' Θ) := by
  rw [mem_invSet, weylPerm_inv P hw.1] at hi
  intro hmem
  exact hi.2 (assoc_isPos_of_mem_span P b hΘ hΩ hw hi.1 hmem)

private lemma mem_separating_iff_mem_invSet (b : P.Base) {Θ Ω : Set ι}
    (hΘ : Θ ⊆ b.support) (hΩ : Ω ⊆ b.support)
    {w : N ≃ₗ[ℝ] N} (hw : w ∈ assoc P Θ Ω) {i : ι}
    (hpos : b.IsPos i) (hnot : P.root i ∉ Submodule.span ℝ (P.root '' Θ)) :
    aSub P Θ ⊓ LinearMap.ker (P.root' i) ∈ separating P b Θ Ω w ↔
      i ∈ invSet P b (inv_mem hw.1) := by
  rw [mem_invSet, weylPerm_inv P hw.1]
  constructor
  · intro hsep
    refine ⟨hpos, ?_⟩
    rcases hsep with ⟨i₀, hi₀_not, hker, hi₀_pos, hi₀_neg⟩
    obtain ⟨xΘ, hxΘ⟩ := chamber_nonempty P b hΘ
    obtain ⟨xΩ, hxΩ⟩ := chamber_nonempty P b hΩ
    have hi₀_xΘ : 0 < P.root' i₀ xΘ := hi₀_pos xΘ hxΘ
    obtain ⟨c, hc⟩ := root'_proportional_on_aSub P hxΘ.1 (ne_of_gt hi₀_xΘ) hker
    have hi_xΘ : 0 < P.root' i xΘ := root'_pos_on_chamber P b hΘ hpos hnot xΘ hxΘ
    have hc_pos : 0 < c := by
      have h1 := hc xΘ hxΘ.1
      nlinarith
    have hwxΩ_a : w xΩ ∈ aSub P Θ := (assoc_maps_aSub P hw xΩ).mp hxΩ.1
    have hi₀_wxΩ : P.root' i₀ (w xΩ) < 0 := hi₀_neg (w xΩ) ⟨xΩ, hxΩ, rfl⟩
    have hi_wxΩ : P.root' i (w xΩ) < 0 := by
      rw [hc (w xΩ) hwxΩ_a]
      exact mul_neg_of_pos_of_neg hc_pos hi₀_wxΩ
    rw [root'_apply_eq P hw.1] at hi_wxΩ
    intro hpos'
    have hnot' : P.root ((weylPerm P hw.1)⁻¹ i) ∉ Submodule.span ℝ (P.root '' Ω) := by
      rwa [← assoc_mem_span_iff P hw]
    have hpos_xΩ := root'_pos_on_chamber P b hΩ hpos' hnot' xΩ hxΩ
    linarith
  · rintro ⟨_, hneg'⟩
    refine ⟨i, hnot, rfl, root'_pos_on_chamber P b hΘ hpos hnot, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [root'_apply_eq P hw.1]
    have hnot' : P.root ((weylPerm P hw.1)⁻¹ i) ∉ Submodule.span ℝ (P.root '' Ω) := by
      rwa [← assoc_mem_span_iff P hw]
    exact root'_neg_on_chamber P b hΩ hneg' hnot' x hx

omit [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] in
private lemma separating_finite (b : P.Base) (Θ Ω : Set ι) (w : N ≃ₗ[ℝ] N) :
    (separating P b Θ Ω w).Finite := by
  have hsub : separating P b Θ Ω w ⊆ Set.range (fun i : ι => aSub P Θ ⊓ LinearMap.ker (P.root' i)) := by
    rintro H ⟨i, _, rfl, _, _⟩
    exact ⟨i, rfl⟩
  exact (Set.finite_range _).subset hsub

private lemma map_hyperplane_eq {Θ Ω : Set ι} {w : N ≃ₗ[ℝ] N} (hw : w ∈ assoc P Θ Ω) (j : ι) :
    (aSub P Ω ⊓ LinearMap.ker (P.root' j)).map (w : N →ₗ[ℝ] N) =
      aSub P Θ ⊓ LinearMap.ker (P.root' (weylPerm P hw.1 j)) := by
  ext y
  simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨(assoc_maps_aSub P hw x).mp hx1, ?_⟩
    rw [root'_apply_eq P hw.1, perm_inv_apply]
    exact hx2
  · rintro ⟨hy1, hy2⟩
    refine ⟨w.symm y, ⟨(assoc_maps_aSub P hw (w.symm y)).mpr (by simpa using hy1), ?_⟩,
      w.apply_symm_apply y⟩
    rw [root'_symm_apply P hw.1]
    exact hy2

omit [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] in
private lemma map_hyperplane_neg {Θ : Set ι} (i : ι) :
    aSub P Θ ⊓ LinearMap.ker (P.root' (P.reflectionPerm i i)) =
      aSub P Θ ⊓ LinearMap.ker (P.root' i) := by
  ext y
  have hr : P.root (P.reflectionPerm i i) = -P.root i := by rw [P.root_eq_neg_iff]
  simp only [Submodule.mem_inf, LinearMap.mem_ker, RootPairing.root', hr, map_neg,
    LinearMap.neg_apply, neg_eq_zero]

private lemma assoc_mul {Θ₁ Θ₂ Θ₃ : Set ι} {w₁ w₂ : N ≃ₗ[ℝ] N}
    (hw₁ : w₁ ∈ assoc P Θ₂ Θ₁) (hw₂ : w₂ ∈ assoc P Θ₃ Θ₂) :
    w₂ * w₁ ∈ assoc P Θ₃ Θ₁ := by
  refine ⟨mul_mem hw₂.1 hw₁.1, ?_⟩
  ext f
  simp only [Set.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [root'_comp_symm_eq P (mul_mem hw₂.1 hw₁.1), weylPerm_mul P hw₂.1 hw₁.1,
      Equiv.Perm.mul_apply]
    have h2 : weylPerm P hw₁.1 i ∈ Θ₂ := assoc_weylPerm_mem P hw₁ hi
    have h3 : weylPerm P hw₂.1 (weylPerm P hw₁.1 i) ∈ Θ₃ := assoc_weylPerm_mem P hw₂ h2
    exact ⟨_, h3, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    have h2 : (weylPerm P hw₂.1)⁻¹ k ∈ Θ₂ := assoc_weylPerm_inv_mem P hw₂ hk
    have h1 : (weylPerm P hw₁.1)⁻¹ ((weylPerm P hw₂.1)⁻¹ k) ∈ Θ₁ := assoc_weylPerm_inv_mem P hw₁ h2
    refine ⟨(weylPerm P hw₁.1)⁻¹ ((weylPerm P hw₂.1)⁻¹ k), h1, ?_⟩
    rw [root'_comp_symm_eq P (mul_mem hw₂.1 hw₁.1), weylPerm_mul P hw₂.1 hw₁.1,
      Equiv.Perm.mul_apply, perm_apply_inv, perm_apply_inv]

theorem main_proof (b : P.Base) (Θ₁ Θ₂ Θ₃ : Set ι)
    (hΘ₁ : Θ₁ ⊆ b.support) (hΘ₂ : Θ₂ ⊆ b.support) (hΘ₃ : Θ₃ ⊆ b.support)
    (w₁ : N ≃ₗ[ℝ] N) (hw₁ : w₁ ∈ assoc P Θ₂ Θ₁)
    (w₂ : N ≃ₗ[ℝ] N) (hw₂ : w₂ ∈ assoc P Θ₃ Θ₂)
    (hht : ht P b Θ₃ Θ₁ (w₂ * w₁) = ht P b Θ₃ Θ₂ w₂ + ht P b Θ₂ Θ₁ w₁) :
    length P b (w₂ * w₁) = length P b w₂ + length P b w₁ := by
  have hw12 : w₂ * w₁ ∈ assoc P Θ₃ Θ₁ := assoc_mul P hw₁ hw₂
  let S₃₁ := separating P b Θ₃ Θ₁ (w₂ * w₁)
  let S₃₂ := separating P b Θ₃ Θ₂ w₂
  let S₂₁ := separating P b Θ₂ Θ₁ w₁
  let f : Submodule ℝ N → Submodule ℝ N := fun H => H.map (w₂ : N →ₗ[ℝ] N)
  have hf_inj : Function.Injective f := by
    intro H₁ H₂ heq
    have h1 : (H₁.map (w₂ : N →ₗ[ℝ] N)).map (w₂.symm : N →ₗ[ℝ] N) = H₁ := by
      rw [← Submodule.map_comp]
      convert Submodule.map_id H₁
      ext x; simp
    have h2 : (H₂.map (w₂ : N →ₗ[ℝ] N)).map (w₂.symm : N →ₗ[ℝ] N) = H₂ := by
      rw [← Submodule.map_comp]
      convert Submodule.map_id H₂
      ext x; simp
    rw [← h1, ← h2]
    exact congrArg (Submodule.map (w₂.symm : N →ₗ[ℝ] N)) heq
  have hS₃₁_fin : S₃₁.Finite := separating_finite P b Θ₃ Θ₁ (w₂ * w₁)
  have hS₃₂_fin : S₃₂.Finite := separating_finite P b Θ₃ Θ₂ w₂
  have hS₂₁_fin : S₂₁.Finite := separating_finite P b Θ₂ Θ₁ w₁
  have hfS₂₁_fin : (f '' S₂₁).Finite := hS₂₁_fin.image f
  -- Step 1: `S₃₁ ⊆ S₃₂ ∪ f '' S₂₁`
  have hsub : S₃₁ ⊆ S₃₂ ∪ f '' S₂₁ := by
    rintro H ⟨i, hi_not, rfl, hi_pos, hi_neg⟩
    have hj_not : P.root ((weylPerm P hw₂.1)⁻¹ i) ∉ Submodule.span ℝ (P.root '' Θ₂) := by
      rwa [← assoc_mem_span_iff P hw₂]
    by_cases hj_pos : b.IsPos ((weylPerm P hw₂.1)⁻¹ i)
    · right
      let j := (weylPerm P hw₂.1)⁻¹ i
      have hH' : aSub P Θ₂ ⊓ LinearMap.ker (P.root' j) ∈ S₂₁ := by
        refine ⟨j, hj_not, rfl, root'_pos_on_chamber P b hΘ₂ hj_pos hj_not, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have h1 := hi_neg ((w₂ * w₁) x) ⟨x, hx, rfl⟩
        change P.root' i (w₂ (w₁ x)) < 0 at h1
        rwa [root'_apply_eq P hw₂.1] at h1
      refine ⟨aSub P Θ₂ ⊓ LinearMap.ker (P.root' j), hH', ?_⟩
      change (aSub P Θ₂ ⊓ LinearMap.ker (P.root' j)).map (w₂ : N →ₗ[ℝ] N) = _
      rw [map_hyperplane_eq P hw₂ j]
      simp [j]
    · left
      refine ⟨i, hi_not, rfl, hi_pos, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [root'_apply_eq P hw₂.1]
      exact root'_neg_on_chamber P b hΘ₂ hj_pos hj_not x hx
  -- Step 2: `Disjoint S₃₁ (S₃₂ ∩ f '' S₂₁)`
  have hdisj_inter : Disjoint S₃₁ (S₃₂ ∩ f '' S₂₁) := by
    rw [Set.disjoint_left]
    intro H hH₃₁ ⟨hH₃₂, ⟨H', hH'₂₁, hH_eq⟩⟩
    rcases hH₃₁ with ⟨i₁, hi₁_not, hker₁, hi₁_pos, hi₁_neg⟩
    rcases hH₃₂ with ⟨i₂, hi₂_not, hker₂, hi₂_pos, hi₂_neg⟩
    rcases hH'₂₁ with ⟨j, hj_not, hker_j, hj_pos, hj_neg⟩
    obtain ⟨xΘ₃, hxΘ₃⟩ := chamber_nonempty P b hΘ₃
    obtain ⟨xΘ₂, hxΘ₂⟩ := chamber_nonempty P b hΘ₂
    obtain ⟨xΘ₁, hxΘ₁⟩ := chamber_nonempty P b hΘ₁
    -- Compare `i₁` and `i₂` on `aSub P Θ₃`: same kernel `H`, both positive on `xΘ₃`, so `c₁ > 0`
    have hker₁₂ : aSub P Θ₃ ⊓ LinearMap.ker (P.root' i₁) =
        aSub P Θ₃ ⊓ LinearMap.ker (P.root' i₂) := hker₁.symm.trans hker₂
    obtain ⟨c₁, hc₁⟩ := root'_proportional_on_aSub P hxΘ₃.1 (ne_of_gt (hi₂_pos xΘ₃ hxΘ₃)) hker₁₂
    have hc₁_pos : 0 < c₁ := by
      have h0 := hc₁ xΘ₃ hxΘ₃.1
      have hpos1 := hi₁_pos xΘ₃ hxΘ₃
      have hpos2 := hi₂_pos xΘ₃ hxΘ₃
      nlinarith
    -- Compare `i₂ ∘ w₂` (`(weylPerm P hw₂.1)⁻¹ i₂`) and `j` on `aSub P Θ₂`
    have hH_eq2 : aSub P Θ₃ ⊓ LinearMap.ker (P.root' i₂) =
        aSub P Θ₃ ⊓ LinearMap.ker (P.root' (weylPerm P hw₂.1 j)) := by
      rw [← hker₂, ← hH_eq]
      change (H'.map (w₂ : N →ₗ[ℝ] N)) = _
      rw [hker_j, map_hyperplane_eq P hw₂ j]
    have hker_j2 : aSub P Θ₂ ⊓ LinearMap.ker (P.root' ((weylPerm P hw₂.1)⁻¹ i₂)) =
        aSub P Θ₂ ⊓ LinearMap.ker (P.root' j) := by
      apply hf_inj
      change (aSub P Θ₂ ⊓ LinearMap.ker (P.root' ((weylPerm P hw₂.1)⁻¹ i₂))).map (w₂ : N →ₗ[ℝ] N) =
        (aSub P Θ₂ ⊓ LinearMap.ker (P.root' j)).map (w₂ : N →ₗ[ℝ] N)
      rw [map_hyperplane_eq P hw₂, map_hyperplane_eq P hw₂, perm_apply_inv]
      exact hH_eq2
    obtain ⟨c₂, hc₂⟩ := root'_proportional_on_aSub P hxΘ₂.1 (ne_of_gt (hj_pos xΘ₂ hxΘ₂)) hker_j2
    have hc₂_neg : c₂ < 0 := by
      have h0 := hc₂ xΘ₂ hxΘ₂.1
      rw [← root'_apply_eq P hw₂.1] at h0
      have hneg2 := hi₂_neg (w₂ xΘ₂) ⟨xΘ₂, hxΘ₂, rfl⟩
      have hposj := hj_pos xΘ₂ hxΘ₂
      nlinarith
    -- Evaluate at `w₁ xΘ₁ ∈ aSub P Θ₂`
    have hw₁x₁_a : w₁ xΘ₁ ∈ aSub P Θ₂ := (assoc_maps_aSub P hw₁ xΘ₁).mp hxΘ₁.1
    have hneg_j := hj_neg (w₁ xΘ₁) ⟨xΘ₁, hxΘ₁, rfl⟩
    have hi₂_pos_w : 0 < P.root' i₂ (w₂ (w₁ xΘ₁)) := by
      rw [root'_apply_eq P hw₂.1, hc₂ (w₁ xΘ₁) hw₁x₁_a]
      exact mul_pos_of_neg_of_neg hc₂_neg hneg_j
    have hw₂w₁x₁_a : w₂ (w₁ xΘ₁) ∈ aSub P Θ₃ := (assoc_maps_aSub P hw₂ (w₁ xΘ₁)).mp hw₁x₁_a
    have hi₁_pos_w : 0 < P.root' i₁ (w₂ (w₁ xΘ₁)) := by
      rw [hc₁ (w₂ (w₁ xΘ₁)) hw₂w₁x₁_a]
      exact mul_pos hc₁_pos hi₂_pos_w
    have hi₁_neg_w : P.root' i₁ (w₂ (w₁ xΘ₁)) < 0 := hi₁_neg ((w₂ * w₁) xΘ₁) ⟨xΘ₁, hxΘ₁, rfl⟩
    linarith
  -- Step 3: Deduce `Disjoint S₃₂ (f '' S₂₁)` from `ht(w₂ * w₁) = ht(w₂) + ht(w₁)`
  have hdisj : Disjoint S₃₂ (f '' S₂₁) := by
    have hsub' : S₃₁ ⊆ (S₃₂ ∪ f '' S₂₁) \ (S₃₂ ∩ f '' S₂₁) :=
      Set.subset_sdiff.mpr ⟨hsub, hdisj_inter⟩
    have hcard_le : S₃₁.ncard ≤ ((S₃₂ ∪ f '' S₂₁) \ (S₃₂ ∩ f '' S₂₁)).ncard :=
      Set.ncard_le_ncard hsub' ((hS₃₂_fin.union hfS₂₁_fin).sdiff)
    have hdiff : ((S₃₂ ∪ f '' S₂₁) \ (S₃₂ ∩ f '' S₂₁)).ncard =
        (S₃₂ ∪ f '' S₂₁).ncard - (S₃₂ ∩ f '' S₂₁).ncard :=
      Set.ncard_sdiff (Set.inter_subset_left.trans Set.subset_union_left)
        (hS₃₂_fin.inter_of_left _)
    have hunion : (S₃₂ ∪ f '' S₂₁).ncard + (S₃₂ ∩ f '' S₂₁).ncard =
        S₃₂.ncard + (f '' S₂₁).ncard :=
      Set.ncard_union_add_ncard_inter S₃₂ (f '' S₂₁) hS₃₂_fin hfS₂₁_fin
    have himg_card : (f '' S₂₁).ncard = S₂₁.ncard := Set.ncard_image_of_injective S₂₁ hf_inj
    have hht' : S₃₁.ncard = S₃₂.ncard + S₂₁.ncard := hht
    have hinter_zero : (S₃₂ ∩ f '' S₂₁).ncard = 0 := by omega
    have hinter_empty : S₃₂ ∩ f '' S₂₁ = ∅ :=
      (Set.ncard_eq_zero (hS₃₂_fin.inter_of_left _)).mp hinter_zero
    exact Set.disjoint_iff_inter_eq_empty.mpr hinter_empty
  -- Step 4: Exact disjoint decomposition of `invSet (w₂ * w₁)⁻¹`
  classical
  have hinv_eq : invSet P b (inv_mem hw12.1) =
      invSet P b (inv_mem hw₂.1) ∪ (invSet P b (inv_mem hw₁.1)).image (weylPerm P hw₂.1) := by
    ext i
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hi
      rw [mem_invSet, weylPerm_inv P hw12.1, weylPerm_mul P hw₂.1 hw₁.1, mul_inv_rev,
        Equiv.Perm.mul_apply] at hi
      by_cases hmid : b.IsPos ((weylPerm P hw₂.1)⁻¹ i)
      · right
        refine ⟨(weylPerm P hw₂.1)⁻¹ i, ?_, perm_apply_inv _ _⟩
        rw [mem_invSet, weylPerm_inv P hw₁.1]
        exact ⟨hmid, hi.2⟩
      · left
        rw [mem_invSet, weylPerm_inv P hw₂.1]
        exact ⟨hi.1, hmid⟩
    · rintro (hi | ⟨j, hj, rfl⟩)
      · -- `i ∈ invSet w₂⁻¹` ⟹ `i ∈ invSet (w₂ * w₁)⁻¹` using `Disjoint S₃₂ (f '' S₂₁)`
        have hi_not : P.root i ∉ Submodule.span ℝ (P.root '' Θ₃) :=
          assoc_not_mem_span_of_mem_invSet P b hΘ₃ hΘ₂ hw₂ hi
        have hi_mem := (mem_invSet P b (inv_mem hw₂.1)).mp hi
        rw [weylPerm_inv P hw₂.1] at hi_mem
        have hH₃₂ : aSub P Θ₃ ⊓ LinearMap.ker (P.root' i) ∈ S₃₂ :=
          (mem_separating_iff_mem_invSet P b hΘ₃ hΘ₂ hw₂ hi_mem.1 hi_not).mpr hi
        rw [mem_invSet, weylPerm_inv P hw12.1, weylPerm_mul P hw₂.1 hw₁.1, mul_inv_rev,
          Equiv.Perm.mul_apply]
        refine ⟨hi_mem.1, ?_⟩
        intro hpos12
        -- Let `j = -((weylPerm P hw₂.1)⁻¹ i)`: then `b.IsPos j` and `¬ b.IsPos (w₁⁻¹ j)`!
        let k := (weylPerm P hw₂.1)⁻¹ i
        let j := P.reflectionPerm k k
        have hj_pos : b.IsPos j := (RootPairing.Base.IsPos.neg_iff_not b k).mpr hi_mem.2
        have hj_neg1 : ¬ b.IsPos ((weylPerm P hw₁.1)⁻¹ j) := by
          rw [weylPerm_inv_neg P hw₁.1 k]
          exact fun h => ((RootPairing.Base.IsPos.neg_iff_not b _).mp h) hpos12
        have hj_inv : j ∈ invSet P b (inv_mem hw₁.1) := by
          rw [mem_invSet, weylPerm_inv P hw₁.1]; exact ⟨hj_pos, hj_neg1⟩
        have hj_not : P.root j ∉ Submodule.span ℝ (P.root '' Θ₂) :=
          assoc_not_mem_span_of_mem_invSet P b hΘ₂ hΘ₁ hw₁ hj_inv
        have hH'₂₁ : aSub P Θ₂ ⊓ LinearMap.ker (P.root' j) ∈ S₂₁ :=
          (mem_separating_iff_mem_invSet P b hΘ₂ hΘ₁ hw₁ hj_pos hj_not).mpr hj_inv
        have hfH' : f (aSub P Θ₂ ⊓ LinearMap.ker (P.root' j)) =
            aSub P Θ₃ ⊓ LinearMap.ker (P.root' i) := by
          change (aSub P Θ₂ ⊓ LinearMap.ker (P.root' j)).map (w₂ : N →ₗ[ℝ] N) = _
          rw [map_hyperplane_eq P hw₂ j, weylPerm_neg P hw₂.1 k]
          simp only [k, perm_apply_inv]
          exact map_hyperplane_neg P i
        have hmem_f : aSub P Θ₃ ⊓ LinearMap.ker (P.root' i) ∈ f '' S₂₁ :=
          ⟨_, hH'₂₁, hfH'⟩
        exact Set.disjoint_left.mp hdisj hH₃₂ hmem_f
      · -- `j ∈ invSet w₁⁻¹` ⟹ `weylPerm P hw₂.1 j ∈ invSet (w₂ * w₁)⁻¹`
        have hj_not : P.root j ∉ Submodule.span ℝ (P.root '' Θ₂) :=
          assoc_not_mem_span_of_mem_invSet P b hΘ₂ hΘ₁ hw₁ hj
        have hj_mem := (mem_invSet P b (inv_mem hw₁.1)).mp hj
        rw [weylPerm_inv P hw₁.1] at hj_mem
        have hH'₂₁ : aSub P Θ₂ ⊓ LinearMap.ker (P.root' j) ∈ S₂₁ :=
          (mem_separating_iff_mem_invSet P b hΘ₂ hΘ₁ hw₁ hj_mem.1 hj_not).mpr hj
        have hw₂j_pos : b.IsPos (weylPerm P hw₂.1 j) := by
          by_contra hneg2
          let k := P.reflectionPerm (weylPerm P hw₂.1 j) (weylPerm P hw₂.1 j)
          have hk_pos : b.IsPos k := (RootPairing.Base.IsPos.neg_iff_not b _).mpr hneg2
          have hk_neg2 : ¬ b.IsPos ((weylPerm P hw₂.1)⁻¹ k) := by
            rw [weylPerm_inv_neg P hw₂.1, perm_inv_apply]
            exact fun h => ((RootPairing.Base.IsPos.neg_iff_not b j).mp h) hj_mem.1
          have hk_inv : k ∈ invSet P b (inv_mem hw₂.1) := by
            rw [mem_invSet, weylPerm_inv P hw₂.1]; exact ⟨hk_pos, hk_neg2⟩
          have hk_not : P.root k ∉ Submodule.span ℝ (P.root '' Θ₃) :=
            assoc_not_mem_span_of_mem_invSet P b hΘ₃ hΘ₂ hw₂ hk_inv
          have hH₃₂ : aSub P Θ₃ ⊓ LinearMap.ker (P.root' k) ∈ S₃₂ :=
            (mem_separating_iff_mem_invSet P b hΘ₃ hΘ₂ hw₂ hk_pos hk_not).mpr hk_inv
          have hfH' : f (aSub P Θ₂ ⊓ LinearMap.ker (P.root' j)) =
              aSub P Θ₃ ⊓ LinearMap.ker (P.root' k) := by
            change (aSub P Θ₂ ⊓ LinearMap.ker (P.root' j)).map (w₂ : N →ₗ[ℝ] N) = _
            rw [map_hyperplane_eq P hw₂ j]
            exact (map_hyperplane_neg P (weylPerm P hw₂.1 j)).symm
          exact Set.disjoint_left.mp hdisj hH₃₂ ⟨_, hH'₂₁, hfH'⟩
        rw [mem_invSet, weylPerm_inv P hw12.1, weylPerm_mul P hw₂.1 hw₁.1, mul_inv_rev,
          Equiv.Perm.mul_apply, perm_inv_apply]
        exact ⟨hw₂j_pos, hj_mem.2⟩
  have hinv_disj : Disjoint (invSet P b (inv_mem hw₂.1))
      ((invSet P b (inv_mem hw₁.1)).image (weylPerm P hw₂.1)) := by
    rw [Finset.disjoint_left]
    intro i hi₂ himg
    rcases Finset.mem_image.mp himg with ⟨j, hj₁, rfl⟩
    have hi₂' := (mem_invSet P b (inv_mem hw₂.1)).mp hi₂
    have hj₁' := (mem_invSet P b (inv_mem hw₁.1)).mp hj₁
    rw [weylPerm_inv P hw₂.1, perm_inv_apply] at hi₂'
    exact hi₂'.2 hj₁'.1
  rw [length_eq_invSet_card_inv P b hw12.1, length_eq_invSet_card_inv P b hw₂.1,
    length_eq_invSet_card_inv P b hw₁.1, hinv_eq,
    Finset.card_union_of_disjoint hinv_disj,
    Finset.card_image_of_injective _ (weylPerm P hw₂.1).injective]

end RootSystemHelpers

end OMA.S_mo_306675_Proof

theorem OMA.solution : type_of% @OMA.S_mo_306675.main := by
  intro ι M N _ _ _ _ _ P _ _ _ b Θ₁ Θ₂ Θ₃ hΘ₁ hΘ₂ hΘ₃ w₁ hw₁ w₂ hw₂ hht
  exact OMA.S_mo_306675_Proof.main_proof P b Θ₁ Θ₂ Θ₃ hΘ₁ hΘ₂ hΘ₃ w₁ hw₁ w₂ hw₂ hht

