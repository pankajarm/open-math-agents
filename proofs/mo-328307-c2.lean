import OMAStatements.S_mo_328307_c2
import Mathlib

namespace P328307
open OMA.S_mo_328307_c2
open scoped commutatorElement

def L (f : Fin 4 → F4) : F4 →* F4 := FreeGroup.lift f

theorem L_x (f : Fin 4 → F4) (i : Fin 4) : L f (x i) = f i := by simp [L, x]

theorem hom4 {H : Type} [Group H] (f g : F4 →* H) (h0 : f (x 0) = g (x 0)) (h1 : f (x 1) = g (x 1))
    (h2 : f (x 2) = g (x 2)) (h3 : f (x 3) = g (x 3)) : f = g := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- automorphism from mutually inverse substitutions -/
def aut (f h : Fin 4 → F4) (h1 : ∀ i, L h (f i) = x i) (h2 : ∀ i, L f (h i) = x i) : F4 ≃* F4 :=
  MonoidHom.toMulEquiv (L f) (L h)
    (by apply FreeGroup.ext_hom; intro i; show L h (L f (x i)) = x i; rw [L_x, h1])
    (by apply FreeGroup.ext_hom; intro i; show L f (L h (x i)) = x i; rw [L_x, h2])

theorem aut_x (f h : Fin 4 → F4) (h1 h2) (i : Fin 4) : aut f h h1 h2 (x i) = f i := L_x f i

def r : F4 := ⁅x 2, x 3⁆
def g : F4 := r⁻¹ * x 1 * x 0 * (x 1)⁻¹

def fa : Fin 4 → F4 := ![x 0, r⁻¹ * x 1, g * x 2 * g⁻¹, g * x 3 * g⁻¹]
def ha : Fin 4 → F4 := ![x 0, g⁻¹ * r * g * x 1, g⁻¹ * x 2 * g, g⁻¹ * x 3 * g]

theorem fa_r : L fa r = g * r * g⁻¹ := by
  simp only [r, map_commutatorElement, L_x]
  show ⁅g * x 2 * g⁻¹, g * x 3 * g⁻¹⁆ = _
  simp only [commutatorElement_def]; group
theorem ha_r : L ha r = g⁻¹ * r * g := by
  simp only [r, map_commutatorElement, L_x]
  show ⁅g⁻¹ * x 2 * g, g⁻¹ * x 3 * g⁆ = _
  simp only [commutatorElement_def]; group
theorem fa_g : L fa g = g := by
  have : L fa g = (L fa r)⁻¹ * (r⁻¹ * x 1) * x 0 * (r⁻¹ * x 1)⁻¹ := by
    conv_lhs => rw [g]
    simp only [map_mul, map_inv, L_x]; rfl
  rw [this, fa_r]
  have e : r⁻¹ * x 1 * x 0 * (r⁻¹ * x 1)⁻¹ = g * r := by simp only [g]; group
  rw [mul_assoc _ _ (x 0), mul_assoc _ _ (r⁻¹ * x 1)⁻¹, e]; group
theorem ha_g : L ha g = g := by
  have : L ha g = (L ha r)⁻¹ * (g⁻¹ * r * g * x 1) * x 0 * (g⁻¹ * r * g * x 1)⁻¹ := by
    conv_lhs => rw [g]
    simp only [map_mul, map_inv, L_x]; rfl
  rw [this, ha_r]
  have e : x 1 * x 0 * (x 1)⁻¹ = r * g := by simp only [g]; group
  calc _ = (x 1 * x 0 * (x 1)⁻¹) * g⁻¹ * r⁻¹ * g := by group
    _ = g := by rw [e]; group

def Pa : F4 ≃* F4 := aut fa ha
  (by
    intro i; fin_cases i
    · exact L_x ha 0
    · show L ha (r⁻¹ * x 1) = x 1
      rw [map_mul, map_inv, ha_r, L_x]; show _ * (g⁻¹ * r * g * x 1) = _; group
    · show L ha (g * x 2 * g⁻¹) = x 2
      rw [map_mul, map_mul, map_inv, ha_g, L_x]; show _ * (g⁻¹ * x 2 * g) * _ = _; group
    · show L ha (g * x 3 * g⁻¹) = x 3
      rw [map_mul, map_mul, map_inv, ha_g, L_x]; show _ * (g⁻¹ * x 3 * g) * _ = _; group)
  (by
    intro i; fin_cases i
    · exact L_x fa 0
    · show L fa (g⁻¹ * r * g * x 1) = x 1
      rw [map_mul, map_mul, map_mul, map_inv, fa_r, fa_g, L_x]; show _ * (r⁻¹ * x 1) = _; group
    · show L fa (g⁻¹ * x 2 * g) = x 2
      rw [map_mul, map_mul, map_inv, fa_g, L_x]; show _ * (g * x 2 * g⁻¹) * _ = _; group
    · show L fa (g⁻¹ * x 3 * g) = x 3
      rw [map_mul, map_mul, map_inv, fa_g, L_x]; show _ * (g * x 3 * g⁻¹) * _ = _; group)

theorem zeta_eq : zeta = x 0 * g⁻¹ := by
  simp only [zeta, g, r, commutatorElement_def]; group

theorem Pa_zeta : Pa zeta = zeta := by
  rw [zeta_eq, map_mul, map_inv]
  show L fa (x 0) * (L fa g)⁻¹ = _
  rw [fa_g, L_x]; rfl

/-- the other symmetries -/
def sg : F4 ≃* F4 := aut ![(x 1)⁻¹, x 1 * x 0 * (x 1)⁻¹, x 2, x 3] ![x 0 * x 1 * (x 0)⁻¹, (x 0)⁻¹, x 2, x 3]
  (by intro i; fin_cases i <;> simp [L_x] <;> group)
  (by intro i; fin_cases i <;> simp [L_x] <;> group)

def rh : F4 ≃* F4 := aut ![x 2, x 3, ⁅x 2, x 3⁆⁻¹ * x 0 * ⁅x 2, x 3⁆, ⁅x 2, x 3⁆⁻¹ * x 1 * ⁅x 2, x 3⁆]
    ![⁅x 0, x 1⁆ * x 2 * ⁅x 0, x 1⁆⁻¹, ⁅x 0, x 1⁆ * x 3 * ⁅x 0, x 1⁆⁻¹, x 0, x 1]
  (by intro i; fin_cases i <;> simp [L_x, map_commutatorElement] <;> group)
  (by intro i; fin_cases i <;> simp [L_x, map_commutatorElement] <;> group)

theorem sg_zeta : sg zeta = zeta := by
  simp only [zeta, map_mul, map_commutatorElement, sg, aut_x]
  simp [commutatorElement_def, mul_assoc]

theorem rh_zeta : rh zeta = zeta := by
  simp only [zeta, map_mul, map_commutatorElement, rh, aut_x]
  simp [commutatorElement_def, mul_assoc]

abbrev N : Subgroup F4 := Subgroup.normalClosure {zeta}
abbrev mk : F4 →* F4 ⧸ N := QuotientGroup.mk' N

def Good (γ : F4) (P : F4 ≃* F4) : Prop :=
  P zeta = zeta ∧ (∀ w, mk (P w) = mk γ * mk w * (mk γ)⁻¹) ∧ ∀ w, Abelianization.of (P w) = Abelianization.of w

theorem mk_zeta : mk zeta = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)

theorem good_a : Good (x 0) Pa := by
  have hg : mk g = mk (x 0) := by
    have h : mk (x 0 * g⁻¹) = 1 := (congrArg mk zeta_eq).symm.trans mk_zeta
    rw [map_mul, map_inv, mul_inv_eq_one] at h
    exact h.symm
  have hr : mk r⁻¹ = mk (x 0) * mk (x 1) * (mk (x 0))⁻¹ * (mk (x 1))⁻¹ := by
    have h : mk (⁅x 0, x 1⁆ * r) = 1 := mk_zeta
    rw [map_mul, mul_eq_one_iff_eq_inv] at h
    rw [map_inv, ← h, commutatorElement_def]; simp only [map_mul, map_inv]
  have hab : Abelianization.of r = 1 := by
    simp only [r, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
  refine ⟨Pa_zeta, fun w => ?_, fun w => ?_⟩
  · have : mk.comp Pa.toMonoidHom = (MulAut.conj (mk (x 0))).toMonoidHom.comp mk := by
      apply hom4
      · show mk (L fa (x 0)) = mk (x 0) * mk (x 0) * (mk (x 0))⁻¹
        rw [L_x]; show mk (x 0) = _; group
      · show mk (L fa (x 1)) = mk (x 0) * mk (x 1) * (mk (x 0))⁻¹
        rw [L_x]; show mk (r⁻¹ * x 1) = _; rw [map_mul, hr]; group
      · show mk (L fa (x 2)) = mk (x 0) * mk (x 2) * (mk (x 0))⁻¹
        rw [L_x]; show mk (g * x 2 * g⁻¹) = _; rw [map_mul, map_mul, map_inv, hg]
      · show mk (L fa (x 3)) = mk (x 0) * mk (x 3) * (mk (x 0))⁻¹
        rw [L_x]; show mk (g * x 3 * g⁻¹) = _; rw [map_mul, map_mul, map_inv, hg]
    exact DFunLike.congr_fun this w
  · have : Abelianization.of.comp Pa.toMonoidHom = Abelianization.of := by
      apply hom4
      · show Abelianization.of (L fa (x 0)) = _
        rw [L_x]; rfl
      · show Abelianization.of (L fa (x 1)) = _
        rw [L_x]; show Abelianization.of (r⁻¹ * x 1) = _; rw [map_mul, map_inv, hab]; simp
      · show Abelianization.of (L fa (x 2)) = _
        rw [L_x]; show Abelianization.of (g * x 2 * g⁻¹) = _; rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
      · show Abelianization.of (L fa (x 3)) = _
        rw [L_x]; show Abelianization.of (g * x 3 * g⁻¹) = _; rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
    exact DFunLike.congr_fun this w

theorem good_one : Good 1 (MulEquiv.refl F4) := ⟨rfl, fun w => by simp, fun w => rfl⟩

theorem good_mul {γ δ : F4} {P Q : F4 ≃* F4} (hP : Good γ P) (hQ : Good δ Q) : Good (γ * δ) (Q.trans P) := by
  refine ⟨?_, fun w => ?_, fun w => ?_⟩
  · show P (Q zeta) = _; rw [hQ.1, hP.1]
  · show mk (P (Q w)) = _; rw [hP.2.1, hQ.2.1, map_mul]; group
  · show Abelianization.of (P (Q w)) = _; rw [hP.2.2, hQ.2.2]

theorem good_inv {γ : F4} {P : F4 ≃* F4} (hP : Good γ P) : Good γ⁻¹ P.symm := by
  refine ⟨?_, fun w => ?_, fun w => ?_⟩
  · rw [MulEquiv.symm_apply_eq, hP.1]
  · have := hP.2.1 (P.symm w)
    rw [MulEquiv.apply_symm_apply] at this
    rw [this, map_inv]; group
  · have := hP.2.2 (P.symm w)
    rw [MulEquiv.apply_symm_apply] at this
    exact this.symm

theorem good_conj {γ : F4} {P : F4 ≃* F4} (hP : Good γ P) (s : F4 ≃* F4) (hs : s zeta = zeta) :
    Good (s γ) ((s.symm.trans P).trans s) := by
  have hN : N ≤ N.comap s.toMonoidHom := by
    apply Subgroup.normalClosure_le_normal
    rintro _ rfl
    show s zeta ∈ N
    rw [hs]; exact Subgroup.subset_normalClosure rfl
  let t : F4 ⧸ N →* F4 ⧸ N := QuotientGroup.map N N s.toMonoidHom hN
  have ht : ∀ w, mk (s w) = t (mk w) := fun w => rfl
  have ha : ∀ w, Abelianization.of (s w) = Abelianization.map s.toMonoidHom (Abelianization.of w) := fun w => rfl
  refine ⟨?_, fun w => ?_, fun w => ?_⟩
  · show s (P (s.symm zeta)) = _
    rw [(MulEquiv.symm_apply_eq s).2 hs.symm, hP.1, hs]
  · show mk (s (P (s.symm w))) = _
    rw [ht, hP.2.1, map_mul, map_mul, map_inv, ← ht, ← ht, MulEquiv.apply_symm_apply]
  · show Abelianization.of (s (P (s.symm w))) = _
    rw [ha, hP.2.2, ← ha, MulEquiv.apply_symm_apply]

theorem good_all (γ : F4) : ∃ P, Good γ P := by
  have hb' : ∃ P, Good (x 1)⁻¹ P := ⟨_, by have := good_conj good_a sg sg_zeta; rwa [sg, aut_x] at this⟩
  have hb : ∃ P, Good (x 1) P := by
    obtain ⟨P, h⟩ := hb'
    exact ⟨_, by simpa using good_inv h⟩
  have hc : ∃ P, Good (x 2) P := ⟨_, by have := good_conj good_a rh rh_zeta; rwa [rh, aut_x] at this⟩
  have hd : ∃ P, Good (x 3) P := by
    obtain ⟨P, h⟩ := hb
    exact ⟨_, by have := good_conj h rh rh_zeta; rwa [rh, aut_x] at this⟩
  have hi : ∀ i, ∃ P, Good (x i) P := by
    intro i; fin_cases i
    · exact ⟨_, good_a⟩
    · exact hb
    · exact hc
    · exact hd
  induction γ using FreeGroup.induction_on with
  | C1 => exact ⟨_, good_one⟩
  | of i => exact hi i
  | inv_of i h => obtain ⟨P, h⟩ := h; exact ⟨_, good_inv h⟩
  | mul a b ha hb => obtain ⟨P, h⟩ := ha; obtain ⟨Q, k⟩ := hb; exact ⟨_, good_mul h k⟩

/-- images of the six generators -/
def im (P : F4 →* F4) : Fin 6 → G3 :=
  ![toG3 (P (x 0)), toG3 (P (x 1)), toG3 (P (x 2)), toG3 (P (x 3)), PresentedGroup.of 4, PresentedGroup.of 5]

theorem lift_incl (P : F4 →* F4) (w : F4) : FreeGroup.lift (im P) (incl w) = toG3 (P w) := by
  have : (FreeGroup.lift (im P)).comp incl = toG3.comp P := by
    apply hom4 <;> simp [incl, x] <;> rfl
  exact DFunLike.congr_fun this w

theorem rel3 : toG3 zeta * ⁅(PresentedGroup.of 4 : G3), PresentedGroup.of 5⁆ = 1 := by
  have : (PresentedGroup.mk {rel}) rel = 1 :=
    PresentedGroup.one_of_mem rfl
  rw [rel, map_mul, map_commutatorElement] at this
  exact this

def ext3 (P : F4 →* F4) (h : P zeta = zeta) : G3 →* G3 :=
  PresentedGroup.toGroup (f := im P) (by
    rintro _ rfl
    show FreeGroup.lift (im P) (incl zeta * ⁅(FreeGroup.of 4 : FreeGroup (Fin 6)), (FreeGroup.of 5 : FreeGroup (Fin 6))⁆) = 1
    rw [map_mul, lift_incl, h, map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact rel3)

theorem ext3_to (P : F4 →* F4) (h : P zeta = zeta) (w : F4) : ext3 P h (toG3 w) = toG3 (P w) := lift_incl P w
theorem ext3_4 (P : F4 →* F4) (h : P zeta = zeta) : ext3 P h (PresentedGroup.of 4) = PresentedGroup.of 4 :=
  PresentedGroup.toGroup.of _
theorem ext3_5 (P : F4 →* F4) (h : P zeta = zeta) : ext3 P h (PresentedGroup.of 5) = PresentedGroup.of 5 :=
  PresentedGroup.toGroup.of _

theorem hom3 {H : Type} [Group H] (f k : G3 →* H) (h : ∀ w, f (toG3 w) = k (toG3 w))
    (h4 : f (PresentedGroup.of 4) = k (PresentedGroup.of 4)) (h5 : f (PresentedGroup.of 5) = k (PresentedGroup.of 5)) : f = k := by
  have hx : ∀ i : Fin 4, toG3 (x i) = PresentedGroup.of (Fin.castLE (by decide) i) := by
    intro i; simp [toG3, incl, x]; rfl
  apply PresentedGroup.ext
  intro i
  fin_cases i
  · have := h (x 0); rw [hx] at this; exact this
  · have := h (x 1); rw [hx] at this; exact this
  · have := h (x 2); rw [hx] at this; exact this
  · have := h (x 3); rw [hx] at this; exact this
  · exact h4
  · exact h5

theorem push_of_good {γ : F4} {P : F4 ≃* F4} (hP : Good γ P) : ∃ Q, IsPush γ P Q := by
  have h1 : P.toMonoidHom zeta = zeta := hP.1
  have h2 : P.symm.toMonoidHom zeta = zeta := (good_inv hP).1
  refine ⟨MonoidHom.toMulEquiv (ext3 _ h1) (ext3 _ h2) ?_ ?_, hP.1, fun w => ?_, ext3_to _ h1, ext3_4 _ h1, ext3_5 _ h1, fun y => ?_⟩
  · apply hom3
    · intro w
      show ext3 _ h2 (ext3 _ h1 (toG3 w)) = toG3 w
      rw [ext3_to, ext3_to]; exact congrArg toG3 (P.symm_apply_apply w)
    · rw [MonoidHom.comp_apply, ext3_4, ext3_4]; rfl
    · rw [MonoidHom.comp_apply, ext3_5, ext3_5]; rfl
  · apply hom3
    · intro w
      show ext3 _ h1 (ext3 _ h2 (toG3 w)) = toG3 w
      rw [ext3_to, ext3_to]; exact congrArg toG3 (P.apply_symm_apply w)
    · rw [MonoidHom.comp_apply, ext3_4, ext3_4]; rfl
    · rw [MonoidHom.comp_apply, ext3_5, ext3_5]; rfl
  · have := hP.2.1 w
    rw [← QuotientGroup.eq_one_iff]
    show mk (P w * (γ * w * γ⁻¹)⁻¹) = 1
    rw [map_mul, this, map_inv, map_mul, map_mul, map_inv, mul_inv_cancel]
  · have : Abelianization.of.comp (ext3 _ h1) = Abelianization.of := by
      apply hom3
      · intro w
        show Abelianization.of (ext3 _ h1 (toG3 w)) = _
        rw [ext3_to]
        exact congrArg (Abelianization.map toG3) (hP.2.2 w)
      · show Abelianization.of (ext3 _ h1 _) = _; rw [ext3_4]
      · show Abelianization.of (ext3 _ h1 _) = _; rw [ext3_5]
    exact DFunLike.congr_fun this y

theorem good_zeta : Good 1 (MulAut.conj zeta) := by
  refine ⟨by simp, fun w => ?_, fun w => ?_⟩
  · rw [MulAut.conj_apply, map_mul, map_mul, map_inv, mk_zeta, map_one]
  · rw [MulAut.conj_apply, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]

theorem conj_ne : (MulAut.conj zeta : F4 ≃* F4) ≠ MulEquiv.refl F4 := by
  intro h
  have h1 : zeta * x 0 * zeta⁻¹ = x 0 := DFunLike.congr_fun h (x 0)
  have h2 : zeta * x 0 = x 0 * zeta := by rw [← mul_inv_eq_iff_eq_mul]; exact h1
  revert h2
  unfold zeta x
  decide

end P328307

theorem OMA.solution : type_of% @OMA.S_mo_328307_c2.main := by
  refine ⟨fun γ => ?_, ?_, ?_⟩
  · obtain ⟨P, h⟩ := P328307.good_all γ
    obtain ⟨Q, h'⟩ := P328307.push_of_good h
    exact ⟨P, Q, h'⟩
  · obtain ⟨Q, h⟩ := P328307.push_of_good P328307.good_a
    exact ⟨_, Q, h, P328307.L_x P328307.fa 0, P328307.L_x P328307.fa 1, P328307.L_x P328307.fa 2, P328307.L_x P328307.fa 3⟩
  · obtain ⟨Q, h⟩ := P328307.push_of_good P328307.good_zeta
    exact ⟨_, Q, h, fun w => rfl, P328307.conj_ne⟩
