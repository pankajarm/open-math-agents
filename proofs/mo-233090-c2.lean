import OMAStatements.S_mo_233090_c2
import Mathlib

namespace P233090
open OMA.S_mo_233090_c2 RealInnerProductSpace

lemma openQuot {X ι : Type} [TopologicalSpace X] (s : Setoid X) (φ : ι → X → X) (hφ : ∀ i, Continuous (φ i))
    (h : ∀ x y, s.r x y ↔ ∃ i, φ i x = y) : IsOpenQuotientMap (Quotient.mk s) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', ?_⟩
  intro U hU
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  have : Quotient.mk s ⁻¹' (Quotient.mk s '' U) = ⋃ i, φ i ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, e⟩
      obtain ⟨i, hi⟩ := (h x y).1 (s.symm (Quotient.exact e))
      exact ⟨i, by rwa [hi]⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, hi, Quotient.sound (s.symm ((h x _).2 ⟨i, rfl⟩))⟩
  change IsOpen (Quotient.mk s ⁻¹' (Quotient.mk s '' U))
  rw [this]
  exact isOpen_iUnion fun i => hU.preimage (hφ i)

lemma evc {M : Type} [TopologicalSpace M] {n : ℕ} (i : Fin n) : Continuous fun c : Conf M n => c.1 i :=
  (continuous_apply i).comp continuous_subtype_val

lemma quotB (M : Type) [TopologicalSpace M] (n : ℕ) : IsOpenQuotientMap (Quotient.mk (permSetoid M n)) := by
  refine openQuot _ (fun (σ : Equiv.Perm (Fin n)) c => ⟨fun i => c.1 (σ i), c.2.comp σ.injective⟩) ?_ ?_
  · intro σ; exact Continuous.subtype_mk (continuous_pi fun i => evc (σ i)) _
  · intro x y
    exact exists_congr fun σ => ⟨fun h => Subtype.ext (funext fun i => (h i).symm), fun h i => by rw [← h]⟩

lemma one (M : Type) [TopologicalSpace M] : ∃ e : B M 1 ≃ₜ M, ∀ c : Conf M 1, e (Quotient.mk _ c) = c.1 0 := by
  let f : B M 1 → M := Quotient.lift (fun c : Conf M 1 => c.1 0) (by
    rintro c d ⟨σ, h⟩
    change c.1 0 = d.1 0
    rw [h, Subsingleton.elim (σ 0) 0])
  let g : M → B M 1 := fun m => Quotient.mk _ ⟨fun _ => m, fun _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨⟨⟨f, g, ?_, fun _ => rfl⟩, ?_, ?_⟩, fun _ => rfl⟩
  · intro q
    induction q using Quotient.inductionOn with | h c => ?_
    refine congrArg (Quotient.mk _) (Subtype.ext (funext fun i => ?_))
    rw [Subsingleton.elim i 0]; rfl
  · exact Continuous.quotient_lift (evc 0) _
  · exact continuous_quotient_mk'.comp (by fun_prop)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def dir (c : Conf (Sph E) 2) : E := ‖(c.1 0 : E) - c.1 1‖⁻¹ • ((c.1 0 : E) - c.1 1)

lemma nrm1 (x : Sph E) : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2

lemma ne01 (c : Conf (Sph E) 2) : (c.1 0 : E) - c.1 1 ≠ 0 := by
  intro h
  have := c.2 (Subtype.ext (sub_eq_zero.1 h))
  exact absurd this (by decide)

lemma dir_norm (c : Conf (Sph E) 2) : ‖dir c‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (ne01 c)

lemma evE (i : Fin 2) : Continuous fun c : Conf (Sph E) 2 => (c.1 i : E) := continuous_subtype_val.comp (evc i)

lemma dir_cont : Continuous (dir : Conf (Sph E) 2 → E) := by
  have h : Continuous fun c : Conf (Sph E) 2 => (c.1 0 : E) - c.1 1 := (evE 0).sub (evE 1)
  exact Continuous.smul (Continuous.inv₀ h.norm fun c => norm_ne_zero_iff.2 (ne01 c)) h

noncomputable def dirS (c : Conf (Sph E) 2) : Sph E := ⟨dir c, mem_sphere_zero_iff_norm.2 (dir_norm c)⟩

lemma dir_pos (c : Conf (Sph E) 2) : 0 < ⟪(c.1 0 : E), dir c⟫ ∧ ⟪(c.1 1 : E), dir c⟫ < 0 := by
  have h0 := nrm1 (c.1 0)
  have h1 := nrm1 (c.1 1)
  have hn : 0 < ‖(c.1 0 : E) - c.1 1‖ := norm_pos_iff.2 (ne01 c)
  have hs : ‖(c.1 0 : E) - c.1 1‖ ^ 2 = 2 - 2 * ⟪(c.1 0 : E), (c.1 1 : E)⟫ := by
    rw [norm_sub_sq_real, h0, h1]; ring
  have hp : ⟪(c.1 0 : E), (c.1 1 : E)⟫ < 1 := by nlinarith [pow_pos hn 2]
  have hi : 0 < ‖(c.1 0 : E) - c.1 1‖⁻¹ := inv_pos.2 hn
  unfold dir
  rw [inner_smul_right, inner_smul_right, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, h0, h1, real_inner_comm (c.1 0 : E) (c.1 1 : E)]
  constructor
  · exact mul_pos hi (by linarith)
  · exact mul_neg_of_pos_of_neg hi (by linarith)

noncomputable def va (p : unitInterval × Conf (Sph E) 2) : E := (1 - (p.1 : ℝ)) • (p.2.1 0 : E) + (p.1 : ℝ) • dir p.2
noncomputable def vb (p : unitInterval × Conf (Sph E) 2) : E := (1 - (p.1 : ℝ)) • (p.2.1 1 : E) - (p.1 : ℝ) • dir p.2

lemma va_pos (p : unitInterval × Conf (Sph E) 2) : 0 < ⟪va p, dir p.2⟫ := by
  unfold va
  rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, dir_norm]
  have := (dir_pos p.2).1
  have h0 := p.1.2.1
  have h1 := p.1.2.2
  simp only [conj_trivial, one_pow, mul_one]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) this.le]

lemma vb_neg (p : unitInterval × Conf (Sph E) 2) : ⟪vb p, dir p.2⟫ < 0 := by
  unfold vb
  rw [inner_sub_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, dir_norm]
  have := (dir_pos p.2).2
  have h0 := p.1.2.1
  have h1 := p.1.2.2
  simp only [conj_trivial, one_pow, mul_one]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_pos.2 this).le]

lemma va_ne (p : unitInterval × Conf (Sph E) 2) : va p ≠ 0 := by
  intro h; have := va_pos p; rw [h, inner_zero_left] at this; exact lt_irrefl _ this
lemma vb_ne (p : unitInterval × Conf (Sph E) 2) : vb p ≠ 0 := by
  intro h; have := vb_neg p; rw [h, inner_zero_left] at this; exact lt_irrefl _ this

noncomputable def nz (v : E) (h : v ≠ 0) : Sph E :=
  ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) h)⟩

lemma nz_unit (v : E) (h : v ≠ 0) (h1 : ‖v‖ = 1) : (nz v h : E) = v := by simp [nz, h1]

noncomputable def Ht (p : unitInterval × Conf (Sph E) 2) : Conf (Sph E) 2 :=
  ⟨![nz (va p) (va_ne p), nz (vb p) (vb_ne p)], by
    have key : nz (va p) (va_ne p) ≠ nz (vb p) (vb_ne p) := by
      intro h
      have h' : ‖va p‖⁻¹ • va p = ‖vb p‖⁻¹ • vb p := congrArg Subtype.val h
      have h2 : ⟪‖va p‖⁻¹ • va p, dir p.2⟫ = ⟪‖vb p‖⁻¹ • vb p, dir p.2⟫ := by rw [h']
      rw [real_inner_smul_left, real_inner_smul_left] at h2
      have a1 := mul_pos (inv_pos.2 (norm_pos_iff.2 (va_ne p))) (va_pos p)
      have a2 := mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 (vb_ne p))) (vb_neg p)
      linarith
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

lemma Ht_cont : Continuous (Ht : unitInterval × Conf (Sph E) 2 → Conf (Sph E) 2) := by
  have hd : Continuous fun p : unitInterval × Conf (Sph E) 2 => dir p.2 := dir_cont.comp continuous_snd
  have ht : Continuous fun p : unitInterval × Conf (Sph E) 2 => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have h0 : Continuous fun p : unitInterval × Conf (Sph E) 2 => (p.2.1 0 : E) := (evE 0).comp continuous_snd
  have h1 : Continuous fun p : unitInterval × Conf (Sph E) 2 => (p.2.1 1 : E) := (evE 1).comp continuous_snd
  have ha : Continuous (va : unitInterval × Conf (Sph E) 2 → E) := ((continuous_const.sub ht).smul h0).add (ht.smul hd)
  have hb : Continuous (vb : unitInterval × Conf (Sph E) 2 → E) := ((continuous_const.sub ht).smul h1).sub (ht.smul hd)
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact Continuous.subtype_mk ((ha.norm.inv₀ fun p => norm_ne_zero_iff.2 (va_ne p)).smul ha) _
  · exact Continuous.subtype_mk ((hb.norm.inv₀ fun p => norm_ne_zero_iff.2 (vb_ne p)).smul hb) _

lemma perm2 (c d : Conf (Sph E) 2) (h : (permSetoid (Sph E) 2).r c d) :
    d = c ∨ (d.1 0 = c.1 1 ∧ d.1 1 = c.1 0) := by
  obtain ⟨σ, h⟩ := h
  have : σ = 1 ∨ σ = Equiv.swap 0 1 := (by decide : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1) σ
  rcases this with rfl | rfl
  · left; exact Subtype.ext (funext h)
  · right; exact ⟨by rw [h]; simp, by rw [h]; simp⟩

lemma dir_swap (c d : Conf (Sph E) 2) (h : d.1 0 = c.1 1 ∧ d.1 1 = c.1 0) : dir d = - dir c := by
  unfold dir; rw [h.1, h.2, norm_sub_rev, ← smul_neg, neg_sub]

lemma Ht_rel (t : unitInterval) (c d : Conf (Sph E) 2) (h : (permSetoid (Sph E) 2).r c d) :
    (permSetoid (Sph E) 2).r (Ht (t, c)) (Ht (t, d)) := by
  rcases perm2 c d h with rfl | h
  · exact (permSetoid _ 2).refl _
  · refine ⟨Equiv.swap 0 1, fun i => ?_⟩
    have e1 : va (t, d) = vb (t, c) := by simp [va, vb, dir_swap c d h, h.1, sub_eq_add_neg]
    have e2 : vb (t, d) = va (t, c) := by simp [va, vb, dir_swap c d h, h.2, sub_eq_add_neg]
    fin_cases i
    · apply Subtype.ext; simp [Ht, nz, e1]
    · apply Subtype.ext; simp [Ht, nz, e2]

noncomputable def anti (x : Sph E) : Conf (Sph E) 2 :=
  ⟨![x, -x], by
    have key : x ≠ -x := by
      intro h
      have h' : (x : E) = -(x : E) := congrArg Subtype.val h
      have h0 : (x : E) = 0 := by
        have h2 : (2 : ℝ) • (x : E) = 0 := by rw [two_smul]; nth_rw 2 [h']; exact add_neg_cancel _
        exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
      have := nrm1 x
      rw [h0, norm_zero] at this; exact zero_ne_one this
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

noncomputable def F : C(B (Sph E) 2, Proj E) where
  toFun := Quotient.lift (fun c => Quotient.mk _ (dirS c)) (by
    intro c d h
    rcases perm2 c d h with rfl | h
    · rfl
    · exact Quotient.sound (Or.inr (Subtype.ext (dir_swap c d h))))
  continuous_toFun := Continuous.quotient_lift
    (continuous_quotient_mk'.comp (Continuous.subtype_mk dir_cont _)) _

noncomputable def G : C(Proj E, B (Sph E) 2) where
  toFun := Quotient.lift (fun x => Quotient.mk _ (anti x)) (by
    rintro x y (rfl | rfl)
    · rfl
    · refine Quotient.sound ⟨Equiv.swap 0 1, fun i => ?_⟩
      fin_cases i <;> simp [anti])
  continuous_toFun := Continuous.quotient_lift (continuous_quotient_mk'.comp
    (Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i
      · exact continuous_id
      · exact continuous_neg) _)) _

lemma FG (x : Proj E) : F (G x) = x := by
  induction x using Quotient.inductionOn with | h x => ?_
  refine congrArg (Quotient.mk _) (Subtype.ext ?_)
  change dir (anti x) = x
  have h1 : (x : E) - -(x : E) = (2 : ℝ) • (x : E) := by rw [two_smul]; abel
  have : dir (anti x) = ‖(x : E) - -(x : E)‖⁻¹ • ((x : E) - -(x : E)) := rfl
  rw [this, h1, norm_smul, nrm1, smul_smul]; norm_num

noncomputable def K : unitInterval × B (Sph E) 2 → B (Sph E) 2 := fun p =>
  Quotient.map (fun c => Ht (p.1, c)) (fun c d h => Ht_rel p.1 c d h) p.2

lemma K_cont : Continuous (K : unitInterval × B (Sph E) 2 → B (Sph E) 2) := by
  have hq := (IsOpenQuotientMap.id (X := unitInterval)).prodMap (quotB (Sph E) 2)
  rw [hq.isQuotientMap.continuous_iff]
  exact continuous_quotient_mk'.comp Ht_cont

noncomputable def hom : ContinuousMap.Homotopy (ContinuousMap.id (B (Sph E) 2)) (G.comp F) where
  toFun := K
  continuous_toFun := K_cont
  map_zero_left q := by
    induction q using Quotient.inductionOn with | h c => ?_
    refine congrArg (Quotient.mk _) (Subtype.ext (funext fun i => Subtype.ext ?_))
    fin_cases i
    · simp [Ht, nz, va, nrm1]
    · simp [Ht, nz, vb, nrm1]
  map_one_left q := by
    induction q using Quotient.inductionOn with | h c => ?_
    refine congrArg (Quotient.mk _) (Subtype.ext (funext fun i => Subtype.ext ?_))
    fin_cases i
    · simp [Ht, nz, va, dir_norm, anti, dirS]
    · simp [Ht, nz, vb, dir_norm, anti, dirS]

noncomputable def he : ContinuousMap.HomotopyEquiv (B (Sph E) 2) (Proj E) where
  toFun := F
  invFun := G
  left_inv := ⟨hom.symm⟩
  right_inv := by
    have : F.comp G = ContinuousMap.id (Proj E) := ContinuousMap.ext FG
    rw [this]

end P233090

open P233090 in
theorem OMA.solution : type_of% @OMA.S_mo_233090_c2.main := by
  refine ⟨fun M _ => one M, fun E _ _ => ⟨he, ?_, ?_⟩⟩
  · intro c u hu
    exact congrArg (Quotient.mk _) (Subtype.ext hu.symm)
  · intro c hc
    refine congrArg (Quotient.mk _) (Subtype.ext (funext fun i => ?_))
    fin_cases i
    · rfl
    · exact hc.symm
