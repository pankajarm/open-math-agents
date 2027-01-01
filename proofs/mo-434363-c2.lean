import OMAStatements.S_mo_434363_c2
import Mathlib

namespace P434363
open OMA.S_mo_434363_c2 UpperHalfPlane MatrixGroups

/-- The open upper half plane as a set. -/
abbrev U : Set ℂ := {z | 0 < z.im}

theorem const {H : ℂ → ℂ} (h : ∀ z : ℍ, HasDerivAt H 0 (z : ℂ)) (z w : ℍ) : H z = H w := by
  have hU : Convex ℝ U := convex_halfSpace_im_gt 0
  have hO : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  refine hU.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := H) (fun x hx => (h ⟨x, hx⟩).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_) z.2 w.2
  rw [fderivWithin_of_isOpen hO hx]
  have := (h ⟨x, hx⟩).hasFDerivAt.fderiv
  rw [show ((⟨x, hx⟩ : ℍ) : ℂ) = x from rfl] at this
  rw [this]
  ext; simp

variable {Γ : Subgroup SL(2, ℤ)} {f : CuspForm Γ 2}

theorem exists_prim (f : CuspForm Γ 2) : ∃ F, IsPrimitive f F := by
  have hO : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hf : DifferentiableOn ℂ (f ∘ ofComplex) U := UpperHalfPlane.mdifferentiable_iff.1 f.holo'
  let φ : ℂ → ℂ := fun w => Complex.I * (1 + w) / (1 - w)
  let φ' : ℂ → ℂ := fun w => 2 * Complex.I / (1 - w) ^ 2
  have n1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - w ≠ 0 := by
    intro w hw h
    rw [mem_ball_zero_iff, ← sub_eq_zero.1 h] at hw
    simp at hw
  have hφ : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt φ (φ' w) w := by
    intro w hw
    have h0 := n1 w hw
    have h1 := (((hasDerivAt_id w).const_add 1).const_mul Complex.I).div ((hasDerivAt_id w).const_sub 1) h0
    refine HasDerivAt.congr_deriv h1 ?_
    simp only [φ', id]
    field_simp
    ring
  have hU : ∀ w ∈ Metric.ball (0 : ℂ) 1, φ w ∈ U := by
    intro w hw
    have h0 := n1 w hw
    have h1 : Complex.normSq w < 1 := by
      rw [mem_ball_zero_iff] at hw
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg w]
    change 0 < (Complex.I * (1 + w) / (1 - w)).im
    have h2 : (Complex.I * (1 + w) / (1 - w)).im = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
      rw [Complex.div_im, ← sub_div]
      congr 1
      simp [Complex.normSq_apply]
      ring
    rw [h2]
    exact div_pos (by linarith) (Complex.normSq_pos.2 h0)
  have hd : DifferentiableOn ℂ (fun w => (f ∘ ofComplex) (φ w) * φ' w) (Metric.ball 0 1) := by
    refine DifferentiableOn.mul (hf.comp (fun w hw => (hφ w hw).differentiableAt.differentiableWithinAt) hU) ?_
    exact DifferentiableOn.div (by fun_prop) (by fun_prop) fun w hw => pow_ne_zero 2 (n1 w hw)
  obtain ⟨G, hG⟩ := hd.isExactOn_ball
  let ψ : ℂ → ℂ := fun z => (z - Complex.I) / (z + Complex.I)
  refine ⟨G ∘ ψ, fun z => ?_⟩
  have hz : 0 < (z : ℂ).im := z.2
  have h0 : (z : ℂ) + Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    have hz' : 0 < z.im := z.2
    linarith
  have hb : ψ z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    change ‖((z : ℂ) - Complex.I) / (z + Complex.I)‖ < 1
    rw [norm_div, div_lt_one (norm_pos_iff.2 h0), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.I_re, Complex.I_im]
    nlinarith
  have hψ : HasDerivAt ψ (2 * Complex.I / ((z : ℂ) + Complex.I) ^ 2) z := by
    have h1 := ((hasDerivAt_id (z : ℂ)).sub_const Complex.I).div ((hasDerivAt_id (z : ℂ)).add_const Complex.I) h0
    refine HasDerivAt.congr_deriv h1 ?_
    simp only [id]
    congr 1
    ring
  have e1 : 1 - ψ z = 2 * Complex.I / ((z : ℂ) + Complex.I) := by
    change 1 - ((z : ℂ) - Complex.I) / (z + Complex.I) = _
    field_simp; ring
  have e2 : φ (ψ z) = z := by
    change Complex.I * (1 + ψ z) / (1 - ψ z) = z
    rw [e1]
    change Complex.I * (1 + ((z : ℂ) - Complex.I) / (z + Complex.I)) / _ = _
    have := Complex.I_ne_zero
    field_simp; ring
  have h2 := (hG (ψ z) hb).comp (z : ℂ) hψ
  refine HasDerivAt.congr_deriv h2 ?_
  change f (ofComplex (φ (ψ z))) * (2 * Complex.I / (1 - ψ z) ^ 2) * (2 * Complex.I / ((z : ℂ) + Complex.I) ^ 2) = f z
  rw [e2, ofComplex_apply, e1]
  have := Complex.I_ne_zero
  field_simp

theorem moeb {F : ℂ → ℂ} (hF : IsPrimitive f F) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (z w : ℍ) :
    F (γ • z : ℍ) - F z = F (γ • w : ℍ) - F w := by
  let m : ℂ → ℂ := fun z => ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1)
  have hm : ∀ z : ℍ, ((γ • z : ℍ) : ℂ) = m z := fun z => by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [m]
  have key := const (H := fun z => F (m z) - F z) (fun z => by
    have hd : (γ 1 0 : ℂ) * z + γ 1 1 ≠ 0 := by
      have := denom_ne_zero (γ : GL (Fin 2) ℝ) z
      simpa [ModularGroup.denom_apply] using this
    have hdet : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have := γ.det_coe
      rw [Matrix.det_fin_two] at this
      exact_mod_cast this
    have h1 : HasDerivAt m (1 / ((γ 1 0 : ℂ) * z + γ 1 1) ^ 2) z := by
      have h := (((hasDerivAt_id (z : ℂ)).const_mul (γ 0 0 : ℂ)).add_const (γ 0 1 : ℂ)).div
        (((hasDerivAt_id (z : ℂ)).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)) hd
      refine HasDerivAt.congr_deriv h ?_
      simp only [id]
      congr 1
      linear_combination hdet
    have h2 : HasDerivAt F (f (γ • z)) (m z) := by rw [← hm]; exact hF (γ • z)
    have h3 := (h2.comp (z : ℂ) h1).sub (hF z)
    refine HasDerivAt.congr_deriv h3 ?_
    have h4 := SlashInvariantForm.slash_action_eqn_SL'' f hγ z
    rw [h4, ModularGroup.denom_apply]
    have h5 : ((γ 1 0 : ℂ) * z + γ 1 1) ^ (2 : ℤ) = ((γ 1 0 : ℂ) * z + γ 1 1) ^ 2 := by norm_cast
    rw [h5]
    field_simp
    ring) z w
  simpa only [hm] using key

theorem periods_eq {F G : ℂ → ℂ} (hF : IsPrimitive f F) (hG : IsPrimitive f G) : periods Γ G = periods Γ F := by
  have h : ∀ z w : ℍ, G z - F z = G w - F w := const (H := fun z => G z - F z) fun z => by
    have := (hG z).sub (hF z)
    rwa [sub_self] at this
  ext u
  constructor
  · rintro ⟨γ, hγ, z, rfl⟩
    exact ⟨γ, hγ, z, by linear_combination h (γ • z) z⟩
  · rintro ⟨γ, hγ, z, rfl⟩
    exact ⟨γ, hγ, z, by linear_combination -h (γ • z) z⟩

end P434363

open OMA.S_mo_434363_c2 P434363 UpperHalfPlane MatrixGroups in
theorem OMA.solution : type_of% @OMA.S_mo_434363_c2.main := by
  intro Γ f
  refine ⟨exists_prim f, fun F hF => ⟨?_, fun G hG => periods_eq hF hG⟩, fun F hF L hL => ⟨fun z hz => ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine ⟨MonoidHom.mk' (fun γ => Multiplicative.ofAdd (F (γ.1 • I : ℍ) - F I)) fun a b => ?_, fun γ z => moeb hF γ.2 z I⟩
    rw [← ofAdd_add]
    congr 1
    have h1 := moeb hF a.2 (b.1 • I) I
    have h2 : (a * b).1 • I = a.1 • b.1 • I := mul_smul a.1 b.1 I
    rw [h2]
    linear_combination h1
  · have := L.derivWeierstrassP_sq (F z) hz
    linear_combination this / 4
  · have h1 : DifferentiableAt ℂ L.weierstrassP (F z) :=
      (L.differentiableOn_weierstrassP _ hz).differentiableAt (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
    have h2 := h1.hasDerivAt
    rw [L.deriv_weierstrassP] at h2
    have h3 := h2.comp (z : ℂ) (hF z)
    refine HasDerivAt.congr_deriv h3 ?_
    ring
  · intro γ hγ z
    have hm : F (γ • z : ℍ) - F z ∈ L.lattice := by
      have : F (γ • z : ℍ) - F z ∈ periods Γ F := ⟨γ, hγ, z, rfl⟩
      rw [hL] at this; exact this
    have e : F (γ • z : ℍ) = F z + ((⟨_, hm⟩ : L.lattice) : ℂ) := by
      change _ = F z + (F (γ • z : ℍ) - F z); ring
    rw [e]
    exact ⟨L.weierstrassP_add_coe _ _, L.derivWeierstrassP_add_coe _ _⟩
  · intro F G hF hG L L' h h'
    have e : L.lattice = L'.lattice := SetLike.coe_injective (by rw [← h, ← h', periods_eq hF hG])
    have g : ∀ n, L.G n = L'.G n := fun n => by
      unfold PeriodPair.G
      rw [e]
    exact ⟨by rw [PeriodPair.g₂, PeriodPair.g₂, g], by rw [PeriodPair.g₃, PeriodPair.g₃, g]⟩
