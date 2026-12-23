import OMAStatements.S_mo_84694
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_84694

namespace X84694

open unitInterval

theorem comm_rel {B : Type*} [NormedCommRing B] [StarRing B] [CStarRing B]
    [NormedAlgebra ℂ B] [StarModule ℂ B] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (a b : B)
    (h : OqSU2Rel q a b) : b = 0 ∧ star a * a = 1 := by
  obtain ⟨h1, h2, -, -, -⟩ := h
  have hq : (1 - (q : ℂ) ^ 2) ≠ 0 := by
    intro h0
    have h3 : ((q ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; linear_combination -h0
    have h4 : q ^ 2 = 1 := by exact_mod_cast h3
    nlinarith
  have h2' : star a * a + ((q : ℂ) ^ 2) • (star b * b) = 1 := by
    rw [mul_comm (star a) a, mul_comm (star b) b]; exact h2
  have hs : star b * b = ((q : ℂ) ^ 2) • (star b * b) := add_left_cancel (h1.trans h2'.symm)
  have e : (1 - (q : ℂ) ^ 2) • (star b * b) = 0 := by
    rw [sub_smul, one_smul, ← hs, sub_self]
  have hbb : star b * b = 0 := (smul_eq_zero.mp e).resolve_left hq
  have hb : b = 0 := by
    have hn : ‖b‖ * ‖b‖ = 0 := by rw [← CStarRing.norm_star_mul_self, hbb, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)
  refine ⟨hb, ?_⟩
  rw [hb, star_zero, zero_mul, add_zero] at h1
  exact h1

theorem pt_rel {X : Type*} [TopologicalSpace X] {q : ℝ} {A B : C(X, ℂ)}
    (h : OqSU2Rel q A B) (x : X) : OqSU2Rel q (A x) (B x) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using congrArg (fun F : C(X, ℂ) => F x) h1
  · simpa using congrArg (fun F : C(X, ℂ) => F x) h2
  · simpa using congrArg (fun F : C(X, ℂ) => F x) h3
  · simpa using congrArg (fun F : C(X, ℂ) => F x) h4
  · simpa using congrArg (fun F : C(X, ℂ) => F x) h5

theorem norm_of_star_mul {z : ℂ} (h : star z * z = 1) : ‖z‖ = 1 := by
  have h' : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  rw [h] at h'
  have h2 : ‖z‖ ^ 2 = 1 := by exact_mod_cast h'.symm
  have := norm_nonneg z
  nlinarith

theorem fun_rel {X : Type*} [TopologicalSpace X] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {A B : C(X, ℂ)} (h : OqSU2Rel q A B) : B = 0 ∧ ∀ x, ‖A x‖ = 1 := by
  refine ⟨?_, fun x => norm_of_star_mul (comm_rel q hq0 hq1 _ _ (pt_rel h x)).2⟩
  ext x
  simpa using (comm_rel q hq0 hq1 _ _ (pt_rel h x)).1

theorem circ_star_mul (z : Circle) : star (z : ℂ) * (z : ℂ) = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  norm_num

noncomputable def coeC : C(Circle, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

@[simp] theorem coeC_apply (z : Circle) : coeC z = (z : ℂ) := rfl

theorem circ_conj_mul (z : Circle) : (starRingEnd ℂ) (z : ℂ) * (z : ℂ) = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  norm_num

theorem circ_mul_conj (z : Circle) : (z : ℂ) * (starRingEnd ℂ) (z : ℂ) = 1 := by
  rw [mul_comm]; exact circ_conj_mul z

theorem rel_circ {X : Type*} [TopologicalSpace X] (q : ℝ) (C : C(X, Circle)) :
    OqSU2Rel q (coeC.comp C) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp [circ_conj_mul]
  · ext x; simp [circ_mul_conj]
  · ext x; simp
  · ext x; simp
  · ext x; simp

noncomputable def toCirc {X : Type*} [TopologicalSpace X] (A : C(X, ℂ)) (hA : ∀ x, ‖A x‖ = 1) :
    C(X, Circle) :=
  ⟨fun x => ⟨A x, mem_sphere_zero_iff_norm.2 (hA x)⟩, A.continuous.subtype_mk _⟩

@[simp] theorem toCirc_coe {X : Type*} [TopologicalSpace X] (A : C(X, ℂ)) (hA : ∀ x, ‖A x‖ = 1)
    (x : X) : ((toCirc A hA x : Circle) : ℂ) = A x := rfl

noncomputable def sP : C(I, ℝ) := ⟨fun s => 2 * Real.pi * (s : ℝ), by fun_prop⟩

noncomputable def eP : C(I, Circle) := Circle.exp.comp sP

theorem eP_apply (s : I) : eP s = Circle.exp (2 * Real.pi * (s : ℝ)) := rfl

theorem eP_zero : eP 0 = 1 := by simp [eP_apply]

theorem eP_one : eP 1 = 1 := by simp [eP_apply]

noncomputable def loopPath (f : C(Circle, Circle)) : C(I, Circle) := f.comp eP

theorem loopPath_zero (f : C(Circle, Circle)) (hf : f 1 = 1) : loopPath f 0 = Circle.exp 0 := by
  simp [loopPath, eP_zero, hf]

noncomputable def liftL (f : C(Circle, Circle)) (hf : f 1 = 1) : C(I, ℝ) :=
  Circle.isCoveringMap_exp.liftPath (loopPath f) 0 (loopPath_zero f hf)

theorem liftL_spec (f : C(Circle, Circle)) (hf : f 1 = 1) (s : I) :
    Circle.exp (liftL f hf s) = f (eP s) :=
  congrFun (Circle.isCoveringMap_exp.liftPath_lifts (loopPath f) 0 (loopPath_zero f hf)) s

theorem liftL_zero (f : C(Circle, Circle)) (hf : f 1 = 1) : liftL f hf 0 = 0 :=
  Circle.isCoveringMap_exp.liftPath_zero (loopPath f) 0 (loopPath_zero f hf)

noncomputable def wind (f : C(Circle, Circle)) (hf : f 1 = 1) : ℝ := liftL f hf 1

theorem exp_wind (f : C(Circle, Circle)) (hf : f 1 = 1) : Circle.exp (wind f hf) = 1 := by
  rw [wind, liftL_spec, eP_one, hf]

theorem wind_congr {f g : C(Circle, Circle)} (hfg : f = g) (hf : f 1 = 1) (hg : g 1 = 1) :
    wind f hf = wind g hg := by
  subst hfg; rfl

theorem wind_eq_of_htpy (f g : C(Circle, Circle)) (hf : f 1 = 1) (hg : g 1 = 1)
    (H : C(I × Circle, Circle)) (hH1 : ∀ t, H (t, 1) = 1) (h0 : ∀ z, H (0, z) = f z)
    (h1 : ∀ z, H (1, z) = g z) : wind f hf = wind g hg := by
  have hrel : (loopPath f).HomotopicRel (loopPath g) {0, 1} := by
    refine ⟨{ toFun := fun p => H (p.1, eP p.2)
              continuous_toFun := H.continuous.comp
                (continuous_fst.prodMk (eP.continuous.comp continuous_snd))
              map_zero_left := fun s => by simp [loopPath, h0]
              map_one_left := fun s => by simp [loopPath, h1]
              prop' := ?_ }⟩
    intro t x hx
    rcases hx with rfl | rfl
    · simp [loopPath, eP_zero, hH1, hf]
    · simp [loopPath, eP_one, hH1, hf]
  exact Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel hrel 0 _ _

noncomputable def powC (n : ℤ) : C(Circle, Circle) := ⟨fun z => z ^ n, continuous_zpow n⟩

theorem powC_one (n : ℤ) : powC n 1 = 1 := by simp [powC]

theorem wind_powC (n : ℤ) : wind (powC n) (powC_one n) = n * (2 * Real.pi) := by
  have key : (⟨fun s : I => (n : ℝ) * (2 * Real.pi * (s : ℝ)), by fun_prop⟩ : C(I, ℝ)) =
      liftL (powC n) (powC_one n) := by
    refine (Circle.isCoveringMap_exp.eq_liftPath_iff' (loopPath_zero _ (powC_one n))).2
      ⟨?_, ?_⟩
    · funext s
      simp [loopPath, powC, eP_apply, Circle.exp_intCast_mul]
    · simp
  rw [wind, ← key]
  simp

theorem eP_surj : Function.Surjective eP := by
  intro z
  have hz : Circle.exp (Complex.arg (z : ℂ)) = z := Circle.exp_arg z
  have h1 := Complex.neg_pi_lt_arg (z : ℂ)
  have h2 := Complex.arg_le_pi (z : ℂ)
  have hpi := Real.pi_pos
  by_cases h : 0 ≤ Complex.arg (z : ℂ)
  · refine ⟨⟨Complex.arg (z : ℂ) / (2 * Real.pi), ?_, ?_⟩, ?_⟩
    · positivity
    · rw [div_le_one (by positivity)]; linarith
    · rw [eP_apply]
      conv_rhs => rw [← hz]
      congr 1
      simp only
      field_simp
  · push Not at h
    have h3 : -1 / 2 < Complex.arg (z : ℂ) / (2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have h4 : Complex.arg (z : ℂ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos h (by positivity)
    refine ⟨⟨Complex.arg (z : ℂ) / (2 * Real.pi) + 1, ?_, ?_⟩, ?_⟩
    · linarith
    · linarith
    · rw [eP_apply]
      conv_rhs => rw [← hz, ← Circle.exp_add_two_pi]
      congr 1
      simp only
      field_simp

theorem eP_eq {s t : I} (h : eP s = eP t) :
    s = t ∨ (((s : ℝ) = 0 ∨ (s : ℝ) = 1) ∧ ((t : ℝ) = 0 ∨ (t : ℝ) = 1)) := by
  rw [eP_apply, eP_apply, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  have hpi := Real.pi_pos
  have hst : (s : ℝ) = t + m := by
    have h5 : 2 * Real.pi * ((s : ℝ) - t - m) = 0 := by linear_combination hm
    have h6 := (mul_eq_zero.mp h5).resolve_left (by positivity)
    linarith
  have hs0 := s.2.1
  have hs1 := s.2.2
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hm1 : (m : ℝ) ≤ 1 := by linarith
  have hm2 : (-1 : ℝ) ≤ m := by linarith
  have hm3 : m = -1 ∨ m = 0 ∨ m = 1 := by
    have h1' : m ≤ 1 := by exact_mod_cast hm1
    have h2' : -1 ≤ m := by exact_mod_cast hm2
    omega
  rcases hm3 with rfl | rfl | rfl
  · right
    push_cast at hst
    exact ⟨Or.inl (by linarith), Or.inr (by linarith)⟩
  · left
    apply Subtype.ext
    push_cast at hst
    linarith
  · right
    push_cast at hst
    exact ⟨Or.inr (by linarith), Or.inl (by linarith)⟩

noncomputable def sec (z : Circle) : I := Classical.choose (eP_surj z)

theorem sec_spec (z : Circle) : eP (sec z) = z := Classical.choose_spec (eP_surj z)

noncomputable def Gm (Lf Lg : C(I, ℝ)) : C(I × I, Circle) :=
  Circle.exp.comp ⟨fun p => (1 - (p.1 : ℝ)) * Lf p.2 + (p.1 : ℝ) * Lg p.2, by fun_prop⟩

theorem Gm_apply (Lf Lg : C(I, ℝ)) (p : I × I) :
    Gm Lf Lg p = Circle.exp ((1 - (p.1 : ℝ)) * Lf p.2 + (p.1 : ℝ) * Lg p.2) := rfl

theorem Gm_end (Lf Lg : C(I, ℝ)) (h0f : Lf 0 = 0) (h0g : Lg 0 = 0) (h1 : Lf 1 = Lg 1)
    (hw : Circle.exp (Lf 1) = 1) (t s : I) (hs : (s : ℝ) = 0 ∨ (s : ℝ) = 1) :
    Gm Lf Lg (t, s) = 1 := by
  rcases hs with hs | hs
  · have : s = 0 := Subtype.ext hs
    subst this
    rw [Gm_apply]; simp [h0f, h0g]
  · have : s = 1 := Subtype.ext hs
    subst this
    rw [Gm_apply]
    simp only
    rw [← h1]
    have e : (1 - (t : ℝ)) * Lf 1 + (t : ℝ) * Lf 1 = Lf 1 := by ring
    rw [e, hw]

theorem htpy_of_wind (f g : C(Circle, Circle)) (hf : f 1 = 1) (hg : g 1 = 1)
    (hw : wind f hf = wind g hg) :
    ∃ H : C(I × Circle, Circle), (∀ t, H (t, 1) = 1) ∧ (∀ z, H (0, z) = f z) ∧
      (∀ z, H (1, z) = g z) := by
  set Lf := liftL f hf with hLf
  set Lg := liftL g hg with hLg
  have h0f : Lf 0 = 0 := liftL_zero f hf
  have h0g : Lg 0 = 0 := liftL_zero g hg
  have h1 : Lf 1 = Lg 1 := hw
  have hexp : Circle.exp (Lf 1) = 1 := exp_wind f hf
  let qm : I × I → I × Circle := fun p => (p.1, eP p.2)
  have hqs : Function.Surjective qm := fun p => ⟨(p.1, sec p.2), by simp [qm, sec_spec]⟩
  have hqc : Continuous qm := continuous_fst.prodMk (eP.continuous.comp continuous_snd)
  have hq : Topology.IsQuotientMap qm := Topology.IsQuotientMap.of_surjective_continuous hqs hqc
  let Hf : I × Circle → Circle := fun p => Gm Lf Lg (p.1, sec p.2)
  have hcomp : Hf ∘ qm = Gm Lf Lg := by
    funext p
    obtain ⟨t, s⟩ := p
    simp only [Function.comp, Hf, qm]
    rcases eP_eq (sec_spec (eP s)) with h | ⟨ha, hb⟩
    · rw [h]
    · rw [Gm_end Lf Lg h0f h0g h1 hexp t _ ha, Gm_end Lf Lg h0f h0g h1 hexp t _ hb]
  have hcont : Continuous Hf := by
    rw [hq.continuous_iff, hcomp]; exact (Gm Lf Lg).continuous
  refine ⟨⟨Hf, hcont⟩, ?_, ?_, ?_⟩
  · intro t
    show Gm Lf Lg (t, sec 1) = 1
    have h : eP (sec 1) = eP 0 := by rw [sec_spec, eP_zero]
    rcases eP_eq h with h' | ⟨ha, -⟩
    · apply Gm_end Lf Lg h0f h0g h1 hexp
      left; rw [h']; rfl
    · exact Gm_end Lf Lg h0f h0g h1 hexp t _ ha
  · intro z
    show Gm Lf Lg (0, sec z) = f z
    rw [Gm_apply]
    simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    rw [hLf, liftL_spec, sec_spec]
  · intro z
    show Gm Lf Lg (1, sec z) = g z
    rw [Gm_apply]
    simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    rw [hLg, liftL_spec, sec_spec]

section
variable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
include hq0 hq1

noncomputable def circ (x : BasedLoop q) : C(Circle, Circle) :=
  toCirc x.1.1 (fun_rel hq0 hq1 x.2.1).2

theorem circ_one (x : BasedLoop q) : circ hq0 hq1 x 1 = 1 :=
  Subtype.ext (by simp [circ, x.2.2.1])

noncomputable def windL (x : BasedLoop q) : ℝ := wind (circ hq0 hq1 x) (circ_one hq0 hq1 x)

theorem htpy_iff (x y : BasedLoop q) :
    BasedHomotopic q x y ↔ windL hq0 hq1 x = windL hq0 hq1 y := by
  constructor
  · rintro ⟨H, hrel, hbase, h0, h1⟩
    obtain ⟨-, hA⟩ := fun_rel hq0 hq1 hrel
    apply wind_eq_of_htpy _ _ _ _ (toCirc H.1 hA)
    · intro t; apply Subtype.ext; simp [(hbase t).1]
    · intro z; apply Subtype.ext; simp [circ, (h0 z).1]
    · intro z; apply Subtype.ext; simp [circ, (h1 z).1]
  · intro hw
    obtain ⟨Hc, hH1, h0, h1⟩ := htpy_of_wind _ _ _ _ hw
    refine ⟨(coeC.comp Hc, 0), rel_circ q Hc, ?_, ?_, ?_⟩
    · intro t; simp [hH1]
    · intro z
      refine ⟨?_, ?_⟩
      · simp [h0, circ]
      · rw [(fun_rel hq0 hq1 x.2.1).1]; rfl
    · intro z
      refine ⟨?_, ?_⟩
      · simp [h1, circ]
      · rw [(fun_rel hq0 hq1 y.2.1).1]; rfl

theorem circ_power (n : ℤ) : circ hq0 hq1 (powerLoop q n) = powC n :=
  ContinuousMap.ext fun _ => Subtype.ext rfl

theorem windL_power (n : ℤ) : windL hq0 hq1 (powerLoop q n) = n * (2 * Real.pi) := by
  rw [windL, wind_congr (circ_power hq0 hq1 n) _ (powC_one n), wind_powC]

end

theorem solveAll : type_of% @OMA.S_mo_84694.main := by
  intro q hq0 hq1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B _ _ _ _ _ _ a b h
    exact comm_rel q hq0 hq1 a b h
  · exact ⟨fun x => (htpy_iff hq0 hq1 x x).2 rfl,
      fun h => (htpy_iff hq0 hq1 _ _).2 ((htpy_iff hq0 hq1 _ _).1 h).symm,
      fun h1 h2 => (htpy_iff hq0 hq1 _ _).2
        (((htpy_iff hq0 hq1 _ _).1 h1).trans ((htpy_iff hq0 hq1 _ _).1 h2))⟩
  · intro n m h
    have e := (htpy_iff hq0 hq1 _ _).1 h
    rw [windL_power, windL_power] at e
    have hpi := Real.pi_pos
    have e2 : (n : ℝ) = m := mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) e
    exact_mod_cast e2
  · intro x
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (exp_wind _ (circ_one hq0 hq1 x))
    exact ⟨k, (htpy_iff hq0 hq1 _ _).2 (by rw [windL_power]; exact hk)⟩

end X84694

theorem OMA.solution : type_of% @OMA.S_mo_84694.main := X84694.solveAll
