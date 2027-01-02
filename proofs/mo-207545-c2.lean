import OMAStatements.S_mo_207545_c2
import Mathlib

namespace MO207545
open Set Filter Topology OMA.S_mo_207545_c2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma levi_neg (F : E → ℝ) (x u v : E) : levi (fun y => -F y) x u v = -levi F x u v := by
  have h1 : fderiv ℝ (fun y => -F y) = fun y => -fderiv ℝ F y := by ext1 y; exact fderiv_fun_neg
  have h2 : fderiv ℝ (fderiv ℝ (fun y => -F y)) x = -fderiv ℝ (fderiv ℝ F) x := by rw [h1]; exact fderiv_fun_neg
  simp only [levi, h2, _root_.neg_apply]; ring

lemma cont_D {F : E → ℝ} (hF : ContDiff ℝ 2 F) : Continuous (fderiv ℝ (fderiv ℝ F)) :=
  (hF.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)

lemma levi_cont {F : E → ℝ} (hF : ContDiff ℝ 2 F) : Continuous fun p : E × E => levi F p.1 p.2 p.2 := by
  have h := cont_D hF
  unfold levi
  have h1 : Continuous fun p : E × E => fderiv ℝ (fderiv ℝ F) p.1 p.2 p.2 :=
    ((h.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have h2 : Continuous fun p : E × E => fderiv ℝ (fderiv ℝ F) p.1 (Complex.I • p.2) (Complex.I • p.2) :=
    ((h.comp continuous_fst).clm_apply (continuous_snd.const_smul _)).clm_apply (continuous_snd.const_smul _)
  exact (h1.add h2).div_const _

lemma levi_symm {F : E → ℝ} (hF : ContDiff ℝ 2 F) (x u v : E) : levi F x u v = levi F x v u := by
  have h : IsSymmSndFDerivAt ℝ F x := hF.contDiffAt.isSymmSndFDerivAt (by simp)
  unfold levi; rw [h u v, h (Complex.I • u)]

lemma levi_lin (F : E → ℝ) (x u v w : E) (t : ℝ) :
    levi F x (u + t • v) w = levi F x u w + t * levi F x v w := by
  simp only [levi, smul_add, smul_comm Complex.I t v, map_add, map_smul, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]; ring

lemma levi_quad {F : E → ℝ} (hF : ContDiff ℝ 2 F) (x u v : E) (t : ℝ) :
    levi F x (u + t • v) (u + t • v) = levi F x u u + 2 * t * levi F x v u + t ^ 2 * levi F x v v := by
  rw [levi_lin, levi_symm hF x u, levi_symm hF x v, levi_lin, levi_lin, levi_symm hF x u v]; ring

/-- positive semidefinite with a null vector: the null vector is in the kernel -/
lemma ker_of_null {F : E → ℝ} (hF : ContDiff ℝ 2 F) {x v : E} (hp : ∀ u, 0 ≤ levi F x u u)
    (hv : levi F x v v = 0) (u : E) : levi F x u v = 0 := by
  have a := hp u
  have h := hp (v + (-(levi F x u v) / (levi F x u u + 1)) • u)
  rw [levi_quad hF, hv] at h
  set c := levi F x u v
  set q := levi F x u u
  have e : 0 + 2 * (-c / (q + 1)) * c + (-c / (q + 1)) ^ 2 * q = -(c ^ 2 * (q + 2)) / (q + 1) ^ 2 := by
    field_simp; ring
  rw [e, le_div_iff₀ (by positivity)] at h
  have : c ^ 2 = 0 := by nlinarith [sq_nonneg c]
  exact pow_eq_zero_iff two_ne_zero |>.1 this

lemma second_nonpos {F : E → ℝ} (hF : ContDiff ℝ 2 F) {x : E} (hm : ∀ y, F y ≤ F x) (v : E) :
    fderiv ℝ (fderiv ℝ F) x v v ≤ 0 := by
  by_contra hcon
  push Not at hcon
  let g : ℝ → ℝ := fun t => F (x + t • v)
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have h1 : deriv g = fun t => fderiv ℝ F (x + t • v) v := by
    ext t
    exact ((hF.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have h2 : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ F) x v v := by
    rw [h1]
    have hd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (x + (0 : ℝ) • v)) (x + (0 : ℝ) • v) :=
      ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) _).hasFDerivAt
    have h := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp _ hd).comp_hasDerivAt (0 : ℝ) (hl 0)
    have := h.deriv
    rw [zero_smul, add_zero] at this
    exact this
  have hmax : ∀ t, g t ≤ g 0 := fun t => by simpa [g] using hm (x + t • v)
  have h3 : deriv g 0 = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall hmax)
  have hgc : Continuous g := hF.continuous.comp (by fun_prop)
  have hmin := isLocalMin_of_deriv_deriv_pos (h2 ▸ hcon) h3 hgc.continuousAt
  have hc : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hmin] with t ht using le_antisymm (hmax t) ht
  have : deriv (deriv g) 0 = 0 := by
    rw [hc.deriv.deriv_eq]; simp
  rw [h2] at this; linarith

lemma levi_nonpos {F : E → ℝ} (hF : ContDiff ℝ 2 F) {x : E} (hm : ∀ y, F y ≤ F x) (v : E) : levi F x v v ≤ 0 := by
  have a := second_nonpos hF hm v
  have b := second_nonpos hF hm (Complex.I • v)
  unfold levi; linarith

lemma levi_nonneg {F : E → ℝ} (hF : ContDiff ℝ 2 F) {x : E} (hm : ∀ y, F x ≤ F y) (v : E) : 0 ≤ levi F x v v := by
  have := levi_nonpos (F := fun y => -F y) hF.neg (x := x) (fun y => neg_le_neg (hm y)) v
  rw [levi_neg] at this; linarith

lemma exists_max [ProperSpace E] {L : AddSubgroup E} (hL : IsLatticeIn L) {F : E → ℝ} (hF : Continuous F)
    (hp : ∀ x, ∀ l ∈ L, F (x + l) = F x) : ∃ x, ∀ y, F y ≤ F x := by
  obtain ⟨-, r, hr⟩ := hL
  have hne : (Metric.closedBall (0 : E) r).Nonempty := by
    obtain ⟨l, _, h⟩ := hr 0
    exact ⟨0 - l, by simpa using h⟩
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0 : E) r).exists_isMaxOn hne hF.continuousOn
  refine ⟨x, fun y => ?_⟩
  obtain ⟨l, hl, h⟩ := hr y
  have := hx (show y - l ∈ Metric.closedBall (0 : E) r by simpa using h)
  have e := hp (y - l) l hl
  rw [sub_add_cancel] at e
  rw [e]; exact this

lemma exists_min [ProperSpace E] {L : AddSubgroup E} (hL : IsLatticeIn L) {F : E → ℝ} (hF : Continuous F)
    (hp : ∀ x, ∀ l ∈ L, F (x + l) = F x) : ∃ x, ∀ y, F x ≤ F y := by
  obtain ⟨x, hx⟩ := exists_max hL (F := fun y => -F y) hF.neg (fun x l hl => by rw [hp x l hl])
  exact ⟨x, fun y => neg_le_neg_iff.1 (hx y)⟩

lemma part1 [ProperSpace E] [Nontrivial E] {L : AddSubgroup E} (hL : IsLatticeIn L) {F : E → ℝ}
    (hF : ContDiff ℝ 2 F) (hp : ∀ x, ∀ l ∈ L, F (x + l) = F x) : (degenerate F).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hnd : ∀ x v, v ≠ 0 → ¬ ∀ u, levi F x u v = 0 := by
    intro x v hv h
    have : x ∈ degenerate F := ⟨v, hv, h⟩
    rw [hne] at this; exact this
  let S : Set E := {x | ∀ u, 0 ≤ levi F x u u}
  have hpos : ∀ x ∈ S, ∀ u, u ≠ 0 → 0 < levi F x u u := by
    intro x hx u hu
    refine lt_of_le_of_ne (hx u) fun h => hnd x u hu (ker_of_null hF hx h.symm)
  have hc := levi_cont hF
  have hclosed : IsClosed S := by
    have : S = ⋂ u, {x | 0 ≤ levi F x u u} := by ext; simp [S]
    rw [this]
    exact isClosed_iInter fun u => isClosed_le continuous_const
      (hc.comp (Continuous.prodMk continuous_id continuous_const))
  have hopen : IsOpen S := by
    rw [isOpen_iff_eventually]
    intro x hx
    have := (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
      (x₀ := x) (P := fun x u => 0 < levi F x u u) (fun u hu => by
        have hu0 : u ≠ 0 := by rintro rfl; simp at hu
        exact hc.continuousAt.eventually (lt_mem_nhds (hpos x hx u hu0)))
    filter_upwards [this] with y hy u
    by_cases hu : u = 0
    · subst hu; simp [levi]
    · have h1 := hy ((‖u‖⁻¹ : ℝ) • u) (by simp [norm_smul, hu])
      have h2 := levi_quad hF y 0 u (‖u‖⁻¹)
      simp only [zero_add] at h2
      rw [h2] at h1
      have h3 : levi F y 0 0 = 0 := by simp [levi]
      have h4 : levi F y u 0 = 0 := by simp [levi]
      rw [h3, h4] at h1
      have : 0 < (‖u‖⁻¹) ^ 2 := by positivity
      have h5 : 0 < (‖u‖⁻¹) ^ 2 * levi F y u u := by linarith
      exact ((pos_iff_pos_of_mul_pos h5).1 this).le
  obtain ⟨a, ha⟩ := exists_min hL hF.continuous hp
  obtain ⟨b, hb⟩ := exists_max hL hF.continuous hp
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨a, fun u => levi_nonneg hF ha u⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h1 := hpos b (huniv ▸ mem_univ b) v hv
  linarith [levi_nonpos hF hb v]

/-! the plane -/
noncomputable def lap (F : ℂ → ℝ) (x : ℂ) : ℝ := 4 * levi F x 1 1

lemma bil (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (a b c d : ℝ) :
    B (a • (1 : ℂ) + b • Complex.I) (c • (1 : ℂ) + d • Complex.I) =
      a * c * B 1 1 + a * d * B 1 Complex.I + b * c * B Complex.I 1 + b * d * B Complex.I Complex.I := by
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

lemma levi_plane {F : ℂ → ℝ} (hF : ContDiff ℝ 2 F) (x u v : ℂ) :
    levi F x u v = lap F x / 4 * (u.re * v.re + u.im * v.im) := by
  have h : IsSymmSndFDerivAt ℝ F x := hF.contDiffAt.isSymmSndFDerivAt (by simp)
  have hs := h 1 Complex.I
  have h0 : ∀ B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ, B u v = u.re * v.re * B 1 1 + u.re * v.im * B 1 Complex.I
      + u.im * v.re * B Complex.I 1 + u.im * v.im * B Complex.I Complex.I := by
    intro B; rw [← bil]; congr <;> simp
  have h1 : ∀ B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ, B (Complex.I • u) (Complex.I • v) = (-u.im) * (-v.im) * B 1 1
      + (-u.im) * v.re * B 1 Complex.I + u.re * (-v.im) * B Complex.I 1 + u.re * v.re * B Complex.I Complex.I := by
    intro B; rw [← bil]; congr <;> (apply Complex.ext <;> simp)
  have h2 : Complex.I • (1 : ℂ) = Complex.I := by simp
  unfold lap levi
  rw [h0, h1, h2, hs]; ring

lemma mem_zero_iff {F : ℂ → ℝ} (hF : ContDiff ℝ 2 F) (x : ℂ) : x ∈ zeroLocus F ↔ lap F x = 0 := by
  constructor
  · intro h; simp [lap, h 1 1]
  · intro h u v; rw [levi_plane hF, h]; simp

lemma deg_eq_zero {F : ℂ → ℝ} (hF : ContDiff ℝ 2 F) : degenerate F = zeroLocus F := by
  ext x
  rw [mem_zero_iff hF]
  constructor
  · rintro ⟨v, hv, h⟩
    have h1 := h v
    rw [levi_plane hF] at h1
    have h2 : v.re * v.re + v.im * v.im ≠ 0 := by
      rw [← Complex.normSq_apply]; simpa using hv
    have := (mul_eq_zero.1 h1).resolve_right h2
    linarith
  · intro h
    exact ⟨1, one_ne_zero, fun u => by rw [levi_plane hF, h]; simp⟩

lemma lap_shift {F : ℂ → ℝ} (hF : ContDiff ℝ 2 F) (a x : ℂ) :
    lap (fun y => F y + F (y + a)) x = lap F x + lap F (x + a) := by
  have hG : ContDiff ℝ 2 fun y => F (y + a) := hF.comp (contDiff_id.add contDiff_const)
  have e0 : fderiv ℝ (fun y => F (y + a)) = fun y => fderiv ℝ F (y + a) := by
    ext1 y; exact fderiv_comp_add_right a
  have e1 : fderiv ℝ (fun y => F y + F (y + a)) = fun y => fderiv ℝ F y + fderiv ℝ F (y + a) := by
    ext1 y
    rw [fderiv_fun_add (hF.differentiable (by norm_num) y) (hG.differentiable (by norm_num) y), fderiv_comp_add_right]
  have d1 := (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have d2 : Differentiable ℝ fun y => fderiv ℝ F (y + a) := d1.comp (by fun_prop)
  have e2 : fderiv ℝ (fderiv ℝ (fun y => F y + F (y + a))) x =
      fderiv ℝ (fderiv ℝ F) x + fderiv ℝ (fderiv ℝ F) (x + a) := by
    rw [e1, fderiv_fun_add (d1 x) (d2 x), fderiv_comp_add_right]
  unfold lap levi
  rw [e2]; simp only [_root_.add_apply]; ring

lemma lap_cont {F : ℂ → ℝ} (hF : ContDiff ℝ 2 F) : Continuous (lap F) :=
  continuous_const.mul ((levi_cont hF).comp (Continuous.prodMk continuous_id continuous_const))

/-- positivity off a countable set is impossible for a doubly periodic function -/
lemma no_pos {L : AddSubgroup ℂ} (hL : IsLatticeIn L) {F : ℂ → ℝ} (hF : ContDiff ℝ 2 F)
    (hp : ∀ x, ∀ l ∈ L, F (x + l) = F x) (hZ : {x | lap F x = 0}.Countable) :
    ¬ ∀ x, lap F x ≠ 0 → 0 < lap F x := by
  intro hpos
  obtain ⟨a, ha⟩ : ∃ a, a ∉ (fun p : ℂ × ℂ => p.1 - p.2) '' ({x | lap F x = 0} ×ˢ {x | lap F x = 0}) := by
    by_contra hcon
    push Not at hcon
    have : (univ : Set ℂ).Countable := ((hZ.prod hZ).image _).mono fun x _ => hcon x
    exact not_countable_complex this
  have hG : ContDiff ℝ 2 fun y => F y + F (y + a) :=
    hF.add (hF.comp (contDiff_id.add contDiff_const))
  obtain ⟨x, hx⟩ := exists_max hL (F := fun y => F y + F (y + a)) hG.continuous (fun x l hl => by
    rw [hp x l hl, add_right_comm x l a, hp (x + a) l hl])
  have h1 : lap (fun y => F y + F (y + a)) x ≤ 0 := by
    have := levi_nonpos hG hx 1
    unfold lap; linarith
  rw [lap_shift hF] at h1
  have nn : ∀ x, 0 ≤ lap F x := fun x => by
    by_cases h : lap F x = 0
    · exact h.ge
    · exact (hpos x h).le
  exact ha ⟨(x + a, x), ⟨by linarith [nn x, nn (x + a)] |> fun h => le_antisymm h (nn _),
    by linarith [nn x, nn (x + a)] |> fun h => le_antisymm h (nn _)⟩, by simp⟩

lemma not_countable {L : AddSubgroup ℂ} (hL : IsLatticeIn L) {F : ℂ → ℝ} (hF : ContDiff ℝ 2 F)
    (hp : ∀ x, ∀ l ∈ L, F (x + l) = F x) : ¬ {x | lap F x = 0}.Countable := by
  intro hZ
  have hconn : IsPreconnected ({x | lap F x = 0}ᶜ) := (hZ.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have hneg : lap (fun y => -F y) = fun y => -lap F y := by
    ext y; simp only [lap, levi_neg]; ring
  by_cases h : ∀ x, lap F x ≠ 0 → 0 < lap F x
  · exact no_pos hL hF hp hZ h
  · push Not at h
    obtain ⟨b, hb, hb'⟩ := h
    refine no_pos hL (F := fun y => -F y) hF.neg (fun x l hl => by rw [hp x l hl]) (by simpa [hneg] using hZ) ?_
    intro x hx
    rw [hneg] at hx ⊢
    simp only [ne_eq, neg_eq_zero] at hx
    by_contra hcon
    have : (0 : ℝ) ∈ lap F '' ({x | lap F x = 0}ᶜ) :=
      hconn.intermediate_value hb hx (lap_cont hF).continuousOn ⟨hb', by simpa using hcon⟩
    obtain ⟨y, hy, hy'⟩ := this
    exact hy hy'

lemma part3 {L : AddSubgroup ℂ} (hL : IsLatticeIn L) {F : ℂ → ℝ} (hF : ContDiff ℝ 2 F)
    (hp : ∀ x, ∀ l ∈ L, F (x + l) = F x) :
    ¬ ((QuotientAddGroup.mk : ℂ → ℂ ⧸ L) '' zeroLocus F).Countable := by
  intro hC
  have hZ : zeroLocus F = {x | lap F x = 0} := by ext x; exact mem_zero_iff hF x
  have := hL.1
  have hLc : Countable L := countable_of_Lindelof_of_discrete
  refine not_countable hL hF hp (hZ ▸ ?_)
  refine ((hC.prod (countable_univ (α := L))).image (fun p : (ℂ ⧸ L) × L => p.1.out + (p.2 : ℂ))).mono ?_
  intro x hx
  have h1 : ((QuotientAddGroup.mk x : ℂ ⧸ L).out : ℂ ⧸ L) = QuotientAddGroup.mk x := Quotient.out_eq _
  have h2 := QuotientAddGroup.eq.1 h1
  exact ⟨(QuotientAddGroup.mk x, ⟨_, h2⟩), ⟨⟨x, hx, rfl⟩, mem_univ _⟩, by simp⟩

/-! the norm square -/
lemma part2 (n : ℕ) : ContDiff ℝ 2 (fun z : EuclideanSpace ℂ (Fin n) => ‖z‖ ^ 2) ∧
      degenerate (fun z : EuclideanSpace ℂ (Fin n) => ‖z‖ ^ 2) = ∅ := by
  letI : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := InnerProductSpace.rclikeToReal ℂ _
  refine ⟨contDiff_norm_sq ℝ, ?_⟩
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨v, hv, h⟩
  have h1 : fderiv ℝ (fun z : EuclideanSpace ℂ (Fin n) => ‖z‖ ^ 2) = fun z => 2 • innerSL ℝ z := by
    ext1 z; exact (hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv
  have h2 : fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℂ (Fin n) => ‖z‖ ^ 2)) x = 2 • innerSL ℝ := by
    rw [h1]; exact (2 • innerSL ℝ (E := EuclideanSpace ℂ (Fin n))).fderiv
  have h3 := h v
  unfold levi at h3
  rw [h2] at h3
  have h4 : ∀ w : EuclideanSpace ℂ (Fin n), (2 • innerSL ℝ (E := EuclideanSpace ℂ (Fin n))) w w = 2 * ‖w‖ ^ 2 := by
    intro w; simp [two_mul, two_smul]
  rw [h4, h4, norm_smul, Complex.norm_I, one_mul] at h3
  have : 0 < ‖v‖ := norm_pos_iff.2 hv
  nlinarith

end MO207545

open OMA.S_mo_207545_c2 MO207545 in
theorem OMA.solution : type_of% @OMA.S_mo_207545_c2.main := by
  refine ⟨fun n hn L hL F hF hp => ?_, part2, fun L hL F hF hp => ⟨deg_eq_zero hF, part3 hL hF hp⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact part1 hL hF hp
