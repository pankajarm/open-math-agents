import OMAStatements.S_mo_211477_c2
import Mathlib

namespace P211477
open OMA.S_mo_211477_c2

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma fs_mk (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) :
    fsDist (Projectivization.mk ℂ x hx) (Projectivization.mk ℂ y hy) =
      Real.arccos (‖(inner ℂ x y : ℂ)‖ / (‖x‖ * ‖y‖)) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℂ y hy
  have ha' : ‖(a : ℂ)‖ ≠ 0 := by simp
  have hb' : ‖(b : ℂ)‖ ≠ 0 := by simp
  have hx' : ‖x‖ ≠ 0 := by simpa
  have hy' : ‖y‖ ≠ 0 := by simpa
  unfold fsDist
  rw [← ha, ← hb]
  simp only [Units.smul_def, inner_smul_left, inner_smul_right, norm_mul, norm_smul, RCLike.norm_conj]
  congr 1
  field_simp

lemma inner_pt (x u v : V) (hx : ‖x‖ = 1) (h1 : inner ℂ x u = 0) (h2 : inner ℂ x v = 0) (a b : ℝ) :
    inner ℂ (pt x u a) (pt x v b) =
      ((Real.cos a * Real.cos b : ℝ) : ℂ) + ((Real.sin a * Real.sin b : ℝ) : ℂ) * inner ℂ u v := by
  have h3 : inner ℂ u x = 0 := by rw [← inner_conj_symm, h1, map_zero]
  have h4 : inner ℂ x x = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hx]; simp
  simp only [pt, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h2, h3, h4,
    Complex.conj_ofReal]
  push_cast
  ring

lemma norm_pt (x u : V) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (h1 : inner ℂ x u = 0) (a : ℝ) :
    ‖pt x u a‖ = 1 := by
  have h := inner_pt x u u hx h1 h1 a a
  have h4 : inner ℂ u u = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  rw [h4, inner_self_eq_norm_sq_to_K] at h
  have h5 : ‖pt x u a‖ ^ 2 = 1 := by
    have : ((‖pt x u a‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [← Real.cos_sq_add_sin_sq a]
      push_cast at h ⊢
      refine h.trans ?_
      ring
    exact_mod_cast this
  nlinarith [norm_nonneg (pt x u a)]

end P211477

theorem OMA.solution : type_of% @OMA.S_mo_211477_c2.main := by
  intro V _ _ x u v hx hu hv hxu hxv
  have ne : ∀ w : V, ‖w‖ = 1 → w ≠ 0 := fun w h h0 => by simp [h0] at h
  have nu := fun a => P211477.norm_pt x u hx hu hxu a
  have nv := fun a => P211477.norm_pt x v hx hv hxv a
  refine ⟨fun a h0 h1 => ⟨ne _ hx, ne _ (nu a), ?_⟩, fun a b ha ha' hb hb' =>
    ⟨ne _ (nu a), ne _ (nv b), ?_⟩, fun huv k t hk ht => ⟨ne _ (nu t), ne _ (nv t), ?_⟩⟩
  · rw [P211477.fs_mk, hx, nu]
    have h4 : inner ℂ x x = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hx]; simp
    have : (inner ℂ x (OMA.S_mo_211477_c2.pt x u a) : ℂ) = (Real.cos a : ℂ) := by
      simp only [OMA.S_mo_211477_c2.pt, inner_add_right, inner_smul_right, hxu, h4]; ring
    have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith : -(Real.pi / 2) ≤ a) h1
    rw [this, Complex.norm_real, Real.norm_of_nonneg hc, mul_one, div_one,
      Real.arccos_cos h0 (by linarith [Real.pi_pos])]
  · rw [P211477.fs_mk, nu, nv, P211477.inner_pt x u v hx hxu hxv]
    unfold OMA.S_mo_211477_c2.modelDist
    have hle : |(inner ℂ u v : ℂ).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm u v).trans (by rw [hu, hv]; norm_num))
    rw [Real.cos_arccos (abs_le.1 hle).1 (abs_le.1 hle).2]
    simp only [Real.sqrt_one, one_mul, div_one, mul_one]
    apply Real.arccos_le_arccos
    refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_mul]
  · rw [P211477.fs_mk, nu, nv, P211477.inner_pt x u v hx hxu hxv, huv]
    have hs : 1 < √k := by rw [Real.lt_sqrt] <;> norm_num; exact hk
    have hs0 : 0 < √k := by linarith
    have e : √k * t = Real.pi / 2 := by rw [ht]; field_simp
    have t0 : 0 < t := by rw [ht]; positivity
    have t1 : t < Real.pi / 2 := by rw [← e]; nlinarith
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
    have hc1 : Real.cos t < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl t1.le t0
      simpa using this
    have hm : OMA.S_mo_211477_c2.modelDist k t t (Real.pi / 2) = t := by
      unfold OMA.S_mo_211477_c2.modelDist
      rw [e]; simp [ht]; field_simp
    rw [hm, mul_zero, add_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_one, div_one]
    calc t = Real.arccos (Real.cos t) := (Real.arccos_cos t0.le (by linarith)).symm
      _ < _ := Real.arccos_lt_arccos (by nlinarith) (by nlinarith) hc1.le
