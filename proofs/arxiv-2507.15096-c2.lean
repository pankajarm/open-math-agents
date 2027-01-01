import OMAStatements.S_arxiv_2507_15096_c2
import Mathlib

namespace Crem
open OMA.S_arxiv_2507_15096_c2

lemma one_le_ed (G : Type) [Group G] [Nontrivial G] : 1 ≤ essentialDim G := by
  unfold essentialDim
  refine le_iInf₂ fun d hd => ?_
  obtain ⟨n, φ, E, -, -, -, hf, ht⟩ := hd
  have h0 : d ≠ 0 := by
    rintro rfl
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    apply hg
    apply hf
    intro x hx
    replace ht := trdeg_eq_zero_iff.1 (ht.trans Nat.cast_zero)
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := E)).2 ⟨x, hx⟩
    have : x = algebraMap ℂ (RatField n) c := congrArg Subtype.val hc.symm
    rw [this, AlgEquiv.commutes]
  exact_mod_cast Nat.one_le_iff_ne_zero.2 h0

lemma one_le_cd (G : Type) [Group G] [Nontrivial G] : 1 ≤ cremonaDim G := by
  unfold cremonaDim
  refine le_iInf₂ fun n hn => ?_
  obtain ⟨φ, hφ⟩ := hn
  have h0 : n ≠ 0 := by
    rintro rfl
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    apply hg
    apply hφ
    rw [map_one]
    ext x
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 0) ℂ) x
    obtain ⟨a, rfl⟩ := MvPolynomial.C_surjective (Fin 0) a
    obtain ⟨b, rfl⟩ := MvPolynomial.C_surjective (Fin 0) b
    have h : ∀ c : ℂ, algebraMap (MvPolynomial (Fin 0) ℂ) (RatField 0) (MvPolynomial.C c) =
        algebraMap ℂ (RatField 0) c := fun c =>
      (IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 0) ℂ) (RatField 0) c).symm
    rw [h, h, map_div₀, AlgEquiv.commutes, AlgEquiv.commutes]
    rfl
  exact_mod_cast Nat.one_le_iff_ne_zero.2 h0

abbrev K := RatField 1
noncomputable def x : K := var 0

lemma x_trans : Transcendental ℂ x := by
  intro h
  exact MvPolynomial.transcendental_X (R := ℂ) (0 : Fin 1)
    ((isAlgebraic_algebraMap_iff (IsFractionRing.injective (MvPolynomial (Fin 1) ℂ) K)).1 h)

lemma x_ne : x ≠ 0 := fun h => x_trans (h ▸ isAlgebraic_zero)

lemma hom_ext {f g : K →ₐ[ℂ] K} (h : f x = g x) : f = g := by
  apply IsLocalization.algHom_ext (nonZeroDivisors (MvPolynomial (Fin 1) ℂ))
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  exact h

lemma exists_hom (t : K) (ht : Transcendental ℂ t) : ∃ f : K →ₐ[ℂ] K, f x = t := by
  have hi : Function.Injective (MvPolynomial.aeval (R := ℂ) fun _ : Fin 1 => t) :=
    (algebraicIndependent_unique_type_iff (ι := Fin 1) (x := fun _ => t)).2 ht
  refine ⟨IsFractionRing.liftAlgHom hi, ?_⟩
  unfold x var
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  simp

noncomputable def c (a : ℂ) : K := algebraMap ℂ K a

lemma trans_mul (a : ℂ) (ha : a ≠ 0) (t : K) (ht : Transcendental ℂ t) :
    Transcendental ℂ (c a * t) := by
  intro h
  apply ht
  have h1 : t = c a⁻¹ * (c a * t) := by
    rw [← mul_assoc, c, c, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  rw [h1]
  exact (isAlgebraic_algebraMap _).mul h

section dihedral
variable (n : ℕ) [NeZero n]

noncomputable def e (i : ZMod n) : ℂ := ZMod.stdAddChar i

lemma e_add (i j : ZMod n) : e n (i + j) = e n i * e n j := AddChar.map_add_eq_mul _ _ _
lemma e_zero : e n 0 = 1 := AddChar.map_zero_eq_one _
lemma e_ne (i : ZMod n) : e n i ≠ 0 := by
  intro h
  have := e_add n i (-i)
  rw [add_neg_cancel, e_zero, h, zero_mul] at this
  exact one_ne_zero this
lemma e_sub (i j : ZMod n) : e n (i - j) = e n i * (e n j)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq₀ (e_ne n j), ← e_add, sub_add_cancel]

/-- The image of `x` under a group element. -/
noncomputable def img : DihedralGroup n → K
  | .r i => c (e n i) * x
  | .sr i => c (e n i) * x⁻¹

lemma img_trans (g : DihedralGroup n) : Transcendental ℂ (img n g) := by
  cases g with
  | r i => exact trans_mul _ (e_ne n i) _ x_trans
  | sr i => exact trans_mul _ (e_ne n i) _ fun h => x_trans (IsAlgebraic.inv_iff.1 h)

noncomputable def act (g : DihedralGroup n) : K →ₐ[ℂ] K :=
  (exists_hom (img n g) (img_trans n g)).choose

lemma act_x (g : DihedralGroup n) : act n g x = img n g :=
  (exists_hom (img n g) (img_trans n g)).choose_spec

lemma act_c (g : DihedralGroup n) (a : ℂ) : act n g (c a) = c a := (act n g).commutes a

lemma c_mul (a b : ℂ) : c (a * b) = c a * c b := map_mul _ _ _
lemma c_inv (a : ℂ) : c a⁻¹ = (c a)⁻¹ := map_inv₀ _ _
lemma c_ne {a : ℂ} (h : a ≠ 0) : c a ≠ 0 := (map_ne_zero _).2 h

noncomputable def homD : DihedralGroup n →* (K →ₐ[ℂ] K) where
  toFun := act n
  map_one' := by
    apply hom_ext
    rw [act_x, DihedralGroup.one_def]
    simp [img, e_zero, c]
  map_mul' g h := by
    apply hom_ext
    rw [AlgHom.mul_apply, act_x, act_x]
    have hx := x_ne
    cases g with
    | r i =>
      have hi := c_ne (e_ne n i)
      cases h with
      | r j =>
        simp only [DihedralGroup.r_mul_r, img, map_mul, act_c, act_x, e_add, c_mul]; ring
      | sr j =>
        simp only [DihedralGroup.r_mul_sr, img, map_mul, map_inv₀, act_c, act_x, e_sub, c_mul, c_inv]
        field_simp
    | sr i =>
      have hi := c_ne (e_ne n i)
      cases h with
      | r j =>
        simp only [DihedralGroup.sr_mul_r, img, map_mul, act_c, act_x, e_add, c_mul]; ring
      | sr j =>
        simp only [DihedralGroup.sr_mul_sr, img, map_mul, map_inv₀, act_c, act_x, e_sub, c_mul, c_inv]
        field_simp

noncomputable def autD : DihedralGroup n →* (K ≃ₐ[ℂ] K) :=
  (AlgEquiv.algHomUnitsEquiv ℂ K).toMonoidHom.comp (homD n).toHomUnits

lemma autD_apply (g : DihedralGroup n) (y : K) : autD n g y = act n g y := rfl

lemma img_eq_x (g : DihedralGroup n) (h : img n g = x) : g = 1 := by
  cases g with
  | r i =>
    have h1 : c (e n i) = 1 := mul_right_cancel₀ x_ne (by rw [one_mul]; exact h)
    have h2 : e n i = 1 := (algebraMap ℂ K).injective (by rw [map_one]; exact h1)
    have h3 : i = 0 := ZMod.injective_stdAddChar (by
      change e n i = e n 0
      rw [h2, e_zero])
    rw [h3]; rfl
  | sr i =>
    exfalso
    have h1 : x ^ 2 = c (e n i) := by
      have h2 : c (e n i) * x⁻¹ = x := h
      have hx := x_ne
      field_simp at h2
      exact h2.symm
    exact x_trans (IsAlgebraic.of_pow (n := 2) (by norm_num) (h1 ▸ isAlgebraic_algebraMap _))

lemma autD_inj : Function.Injective (autD n) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  apply img_eq_x
  rw [← act_x, ← autD_apply, hg]
  rfl

end dihedral

lemma cd_le_one {G : Type} [Group G] (φ : G →* (K ≃ₐ[ℂ] K)) (h : Function.Injective φ) :
    cremonaDim G ≤ 1 := by
  unfold cremonaDim
  exact (iInf₂_le 1 ⟨φ, h⟩).trans (by simp)

lemma trdeg_K : Algebra.trdeg ℂ K = 1 := by
  have : Algebra.IsAlgebraic (MvPolynomial (Fin 1) ℂ) K :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial (Fin 1) ℂ))
  have h := (IsTranscendenceBasis.mvPolynomial (Fin 1) ℂ).algebraMap_comp (A := K)
  have := h.cardinalMk_eq_trdeg
  rw [← this]; simp

lemma cyclic_hom (G : Type) [Group G] [Finite G] (hG : IsCyclic G) :
    ∃ φ : G →* (K ≃ₐ[ℂ] K), Function.Injective φ ∧ ∀ g, ∃ a : ℂ, φ g x = a • x := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let m := (zmodCyclicMulEquiv hG).symm
  let ρ : Multiplicative (ZMod (Nat.card G)) →* DihedralGroup (Nat.card G) :=
    { toFun := fun i => .r i.toAdd
      map_one' := rfl
      map_mul' := fun i j => by simp }
  refine ⟨(autD _).comp (ρ.comp m.toMonoidHom), ?_, ?_⟩
  · have hρ : Function.Injective ρ := by
      intro i j h
      have h' : DihedralGroup.r i.toAdd = DihedralGroup.r j.toAdd := h
      injection h' with h'
    exact (autD_inj _).comp (hρ.comp m.injective)
  · intro g
    refine ⟨e _ (m g).toAdd, ?_⟩
    change autD _ (DihedralGroup.r _) x = _
    rw [autD_apply, act_x, Algebra.smul_def]
    rfl

lemma ed_cyclic (G : Type) [Group G] [Finite G] (hG : IsCyclic G) : essentialDim G ≤ 1 := by
  obtain ⟨φ, hφ, hx⟩ := cyclic_hom G hG
  unfold essentialDim
  refine (iInf₂_le 1 ⟨1, φ, ⊤, hφ, ?_, fun _ _ _ => trivial, ?_, ?_⟩).trans (by simp)
  · intro g i
    obtain ⟨a, ha⟩ := hx g
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    change φ g x ∈ _
    rw [ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · intro g hg
    apply hφ
    rw [map_one]
    ext y
    exact hg y trivial
  · rw [(IntermediateField.topEquiv (F := ℂ) (E := K)).trdeg_eq, trdeg_K]; simp

end Crem

open Crem in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15096_c2.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _
    refine ⟨fun h => ?_, fun hG => ?_⟩
    · have h1 := le_antisymm h (one_le_cd G)
      exact ⟨h1, h1 ▸ one_le_ed G⟩
    · obtain ⟨φ, hφ, -⟩ := cyclic_hom G hG
      exact ⟨le_antisymm (cd_le_one φ hφ) (one_le_cd G), le_antisymm (ed_cyclic G hG) (one_le_ed G)⟩
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    have : Nontrivial (DihedralGroup n) := ⟨⟨.sr 0, .r 0, fun h => by injection h⟩⟩
    exact ⟨le_antisymm (cd_le_one _ (autD_inj n)) (one_le_cd _), one_le_ed _⟩
