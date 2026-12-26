import OMAStatements.S_mo_442545
import Mathlib

namespace OMA_H_KS
open OMA.S_mo_442545

section aux
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]
lemma dfst {c : ℝ → E × G} {v : E × G} {s : ℝ} (h : HasDerivAt c v s) :
    HasDerivAt (fun s => (c s).1) v.1 s :=
  (ContinuousLinearMap.fst ℝ E G).hasFDerivAt.comp_hasDerivAt s h
lemma dsnd {c : ℝ → E × G} {v : E × G} {s : ℝ} (h : HasDerivAt c v s) :
    HasDerivAt (fun s => (c s).2) v.2 s :=
  (ContinuousLinearMap.snd ℝ E G).hasFDerivAt.comp_hasDerivAt s h
lemma dneg {c : ℝ → E} {v : E} {s : ℝ} (h : HasDerivAt c v s) :
    HasDerivAt (fun s => - c s) (-v) s := HasDerivAt.neg h
lemma dsub {c d : ℝ → E} {v w : E} {s : ℝ} (h : HasDerivAt c v s) (h' : HasDerivAt d w s) :
    HasDerivAt (fun s => c s - d s) (v - w) s := HasDerivAt.sub h h'
lemma dsm {c : ℝ → E} {v : E} {s : ℝ} (a : ℝ) (h : HasDerivAt c v s) :
    HasDerivAt (fun s => a • c s) (a • v) s := HasDerivAt.const_smul a h
lemma dpr {c : ℝ → E} {d : ℝ → G} {v : E} {w : G} {s : ℝ} (h : HasDerivAt c v s)
    (h' : HasDerivAt d w s) : HasDerivAt (fun s => (c s, d s)) (v, w) s := HasDerivAt.prodMk h h'
end aux

lemma pair_coords (L : X →L[ℝ] ℝ) (x : X) : pairX (coords L) x = L x := by
  have h1 : L x = L (x.1, 0) + L (0, x.2) := by rw [← map_add]; simp
  have e1 : L (x.1, 0) = ∑ i, L (Pi.single i 1, 0) * x.1 i := by
    have : ((x.1, 0) : X) = ∑ i, x.1 i • ((Pi.single i 1, 0) : X) := by
      ext j
      · fin_cases j <;> simp [Fin.sum_univ_four, Pi.single_apply]
      · simp [Fin.sum_univ_four]
    rw [this, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have e2 : L (0, x.2) = ∑ i, L (0, Pi.single i 1) * x.2 i := by
    have : ((0, x.2) : X) = ∑ i, x.2 i • ((0, Pi.single i 1) : X) := by
      ext j
      · simp [Fin.sum_univ_four]
      · fin_cases j <;> simp [Fin.sum_univ_four, Pi.single_apply]
    rw [this, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [h1, e1, e2]; rfl

lemma coords_deriv {c : ℝ → X →L[ℝ] ℝ} {L : X →L[ℝ] ℝ} {s : ℝ} (h : HasDerivAt c L s) :
    HasDerivAt (fun s => coords (c s)) (coords L) s := by
  unfold coords
  refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun i => ?_) (hasDerivAt_pi.2 fun i => ?_)
  · simpa using h.clm_apply (hasDerivAt_const s ((Pi.single i 1, 0) : X))
  · simpa using h.clm_apply (hasDerivAt_const s ((0, Pi.single i 1) : X))

lemma pair_sub (a b x : X) (h : ℝ) : pairX (a - h • b) x = pairX a x - h * pairX b x := by
  simp [pairX, dot, Fin.sum_univ_four]; ring

lemma dcurve {F : X → ℝ} (hF : ContDiff ℝ 2 F) {c : ℝ → Phase} {v : Phase}
    (hc : HasDerivAt c v 0) :
    HasDerivAt (fun s => fderiv ℝ F (c s).1) (fderiv ℝ (fderiv ℝ F) (c 0).1 v.1) 0 := by
  have hd : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : HasDerivAt (fun s => (c s).1) v.1 0 := dfst hc
  exact (hd _).hasFDerivAt.comp_hasDerivAt 0 h1

lemma kick_symp {F : X → ℝ} (hF : ContDiff ℝ 2 F) (h : ℝ) : Symp (kick F h) := by
  intro c d v w h0 hc hd
  have a1 : HasDerivAt (fun s => kick F h (c s)) _ 0 :=
    dpr (dfst hc) (dsub (dsnd hc) (dsm h (coords_deriv (dcurve hF hc))))
  have a2 : HasDerivAt (fun s => kick F h (d s)) _ 0 :=
    dpr (dfst hd) (dsub (dsnd hd) (dsm h (coords_deriv (dcurve hF hd))))
  refine ⟨_, _, a1, a2, ?_⟩
  have hs : IsSymmSndFDerivAt ℝ F (d 0).1 :=
    hF.contDiffAt.isSymmSndFDerivAt (by simp)
  have := hs v.1 w.1
  simp only [form, pair_sub, pair_coords, h0, this]
  ring

lemma symp_comp {S T : Phase → Phase} (hS : Symp S) (hT : Symp T) :
    Symp (fun z => T (S z)) := by
  intro c d v w h0 hc hd
  obtain ⟨u, t, h1, h2, h3⟩ := hS c d v w h0 hc hd
  obtain ⟨u', t', h1', h2', h3'⟩ := hT _ _ u t (by simp [h0]) h1 h2
  exact ⟨u', t', h1', h2', h3'.trans h3⟩

/-- A linear symplectic change of variables. -/
def Lin (R : Phase → Phase) : Prop :=
  (∀ (c : ℝ → Phase) v, HasDerivAt c v 0 → HasDerivAt (fun s => R (c s)) (R v) 0) ∧
  (∀ v w, form (R v) (R w) = form v w) ∧ ∀ v w, R (v + w) = R v + R w

lemma lin_symp {R} (h : Lin R) : Symp R := fun c d v w _ hc hd =>
  ⟨_, _, h.1 c v hc, h.1 d w hd, h.2.1 v w⟩

lemma lin_tU : Lin turnU := by
  refine ⟨fun c v h => dpr (dpr (dfst (dsnd h)) (dsnd (dfst h))) (dpr (dneg (dfst (dfst h))) (dsnd (dsnd h))), ?_, ?_⟩
  · intro v w; simp [form, pairX, dot, turnU, Fin.sum_univ_four]; ring
  · intro v w; simp [turnU]; abel
lemma lin_bU : Lin backU := by
  refine ⟨fun c v h => dpr (dpr (dneg (dfst (dsnd h))) (dsnd (dfst h))) (dpr (dfst (dfst h)) (dsnd (dsnd h))), ?_, ?_⟩
  · intro v w; simp [form, pairX, dot, backU, Fin.sum_univ_four]; ring
  · intro v w; simp [backU]; abel
lemma lin_tY : Lin turnY := by
  refine ⟨fun c v h => dpr (dpr (dfst (dfst h)) (dsnd (dsnd h))) (dpr (dfst (dsnd h)) (dneg (dsnd (dfst h)))), ?_, ?_⟩
  · intro v w; simp [form, pairX, dot, turnY, Fin.sum_univ_four]; ring
  · intro v w; simp [turnY]; abel
lemma lin_bY : Lin backY := by
  refine ⟨fun c v h => dpr (dpr (dfst (dfst h)) (dneg (dsnd (dsnd h)))) (dpr (dfst (dsnd h)) (dsnd (dfst h))), ?_, ?_⟩
  · intro v w; simp [form, pairX, dot, backY, Fin.sum_univ_four]; ring
  · intro v w; simp [backY]; abel

lemma bt_U (z) : backU (turnU z) = z := by simp [backU, turnU]
lemma tb_U (z) : turnU (backU z) = z := by simp [backU, turnU]
lemma bt_Y (z) : backY (turnY z) = z := by simp [backY, turnY]
lemma tb_Y (z) : turnY (backY z) = z := by simp [backY, turnY]

lemma layer_symp {R T F} (hR : Lin R) (hT : Lin T) (hF : ContDiff ℝ 2 F) (h : ℝ) :
    Symp (layer R T F h) := by
  have a := symp_comp (lin_symp hR) (kick_symp hF h)
  have b := symp_comp a (lin_symp hT)
  exact b

lemma kick_inv (F h z) : kick F (-h) (kick F h z) = z := by simp [kick]
lemma kick_inv' (F h z) : kick F h (kick F (-h) z) = z := by simp [kick]

lemma layer_inv {R T F} (h1 : ∀ z, T (R z) = z) (h2 : ∀ z, R (T z) = z) (h z) :
    layer R T F (-h) (layer R T F h z) = z := by simp [layer, h1, h2, kick_inv]

lemma cons_comp {H1 H2 S1 S2} (h1 : Consistent H1 S1) (h2 : Consistent H2 S2) :
    Consistent (fun z => H1 z + H2 z) (fun h z => S2 h (S1 h z)) := by
  refine ⟨fun z => by simp [h1.1, h2.1], fun z => ?_⟩
  obtain ⟨b1, a1, e1⟩ := h1.2 z
  obtain ⟨b2, a2, e2⟩ := h2.2 z
  refine ⟨b1 + b2, fun c v h0 hc => ?_, fun c v h0 hc => ?_⟩
  · have := a2 _ _ (by simp [h1.1, h0]) (a1 c v h0 hc)
    rwa [add_assoc] at this
  · refine (HasDerivAt.add (e1 c v h0 hc) (e2 c v h0 hc)).congr_deriv ?_
    simp [form, pairX, dot, Fin.sum_univ_four]; ring

lemma kick_cons {F : X → ℝ} (hF : ContDiff ℝ 2 F) :
    Consistent (fun z => F z.1) (kick F) := by
  refine ⟨fun z => by simp [kick], fun z => ⟨(0, - coords (fderiv ℝ F z.1)), ?_, ?_⟩⟩
  · intro c v h0 hc
    have a1 := dpr (dfst hc)
      (dsub (dsnd hc) ((hasDerivAt_id (0:ℝ)).smul (coords_deriv (dcurve hF hc))))
    refine (a1.congr_deriv ?_)
    ext <;> simp [h0, sub_eq_add_neg]
  · intro c v h0 hc
    have hd := (hF.differentiable (by norm_num) (c 0).1).hasFDerivAt.comp_hasDerivAt 0 (dfst hc)
    refine hd.congr_deriv ?_
    have := pair_coords (fderiv ℝ F (c 0).1) v.1
    rw [← this, h0]
    simp [form, pairX, dot, Fin.sum_univ_four]; ring

lemma layer_cons {R T : Phase → Phase} {F} (hR : Lin R) (hT : Lin T) (h1 : ∀ z, T (R z) = z)
    (h2 : ∀ z, R (T z) = z) (hF : ContDiff ℝ 2 F) :
    Consistent (fun z => F (R z).1) (layer R T F) := by
  have hk := kick_cons hF
  refine ⟨fun z => by simp [layer, hk.1, h1], fun z => ?_⟩
  obtain ⟨b, a, e⟩ := hk.2 (R z)
  refine ⟨T b, fun c v h0 hc => ?_, fun c v h0 hc => ?_⟩
  · have := hT.1 _ _ (a _ _ (by simp [h0]) (hR.1 c v hc))
    rwa [hT.2.2, h1] at this
  · have := e _ _ (by simp [h0]) (hR.1 c v hc)
    rwa [← h2 b, hR.2.1] at this

lemma cd_dot {n : ℕ} {f g : X → Fin n → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (fun x => dot (f x) (g x)) := by
  unfold dot
  exact ContDiff.sum fun i _ => (contDiff_pi.1 hf i).mul (contDiff_pi.1 hg i)

lemma cd_free (μ : ℝ) : ContDiff ℝ 2 (free μ) :=
  (cd_dot contDiff_fst contDiff_fst).div_const _

lemma cd_clock (M : ℝ) : ContDiff ℝ 2 (clockPart M) := by
  refine ((cd_dot contDiff_fst contDiff_fst).mul ?_).div_const _
  unfold bulk; fun_prop

lemma cd_hopf : ContDiff ℝ 2 hopf := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [hopf] <;> fun_prop

lemma cd_trap (k : ℝ) {V : V3 × V4 → ℝ} (hV : ContDiff ℝ 2 V) : ContDiff ℝ 2 (trapPart k V) :=
  ((cd_dot contDiff_fst contDiff_fst).mul
    (hV.comp ((cd_hopf.comp contDiff_fst).prodMk contDiff_snd))).sub contDiff_const

lemma reg_eq (μ M k : ℝ) (V : V3 × V4 → ℝ) : regular μ M k V = fun z =>
    ((((free μ (turnU z).1 + clockPart M (turnY z).1) + trapPart k V z.1)
      + clockPart M (turnY z).1) + free μ (turnU z).1) := by
  funext z
  simp only [regular, free, clockPart, trapPart, turnU, turnY]; ring

lemma cd_reg (μ M k : ℝ) {V : V3 × V4 → ℝ} (hV : ContDiff ℝ 2 V) :
    ContDiff ℝ 2 (regular μ M k V) := by
  rw [reg_eq]
  have h1 : ContDiff ℝ 2 (fun z : Phase => free μ (turnU z).1) :=
    (cd_free μ).comp (by unfold turnU; fun_prop)
  have h2 : ContDiff ℝ 2 (fun z : Phase => clockPart M (turnY z).1) :=
    (cd_clock M).comp (by unfold turnY; fun_prop)
  exact (((h1.add h2).add ((cd_trap k hV).comp contDiff_fst)).add h2).add h1

lemma step_cons (μ M k : ℝ) {V : V3 × V4 → ℝ} (hV : ContDiff ℝ 2 V) :
    Consistent (regular μ M k V) (step μ M k V) := by
  rw [reg_eq]
  have h1 := layer_cons lin_tU lin_bU bt_U tb_U (cd_free μ)
  have h2 := layer_cons lin_tY lin_bY bt_Y tb_Y (cd_clock M)
  have a := cons_comp h1 h2
  have b := cons_comp a (kick_cons (cd_trap k hV))
  have c := cons_comp b h2
  have d := cons_comp c h1
  exact d

lemma step_symp (μ M k : ℝ) {V : V3 × V4 → ℝ} (hV : ContDiff ℝ 2 V) (h : ℝ) :
    Symp (step μ M k V h) := by
  have h1 := layer_symp lin_tU lin_bU (cd_free μ) h
  have h2 := layer_symp lin_tY lin_bY (cd_clock M) h
  have a := symp_comp h1 h2
  have b := symp_comp a (kick_symp (cd_trap k hV) h)
  have c := symp_comp b h2
  have d := symp_comp c h1
  exact d

lemma step_inv (μ M k : ℝ) (V : V3 × V4 → ℝ) (h z) :
    step μ M k V (-h) (step μ M k V h z) = z := by
  simp only [step, layer_inv bt_U tb_U, layer_inv bt_Y tb_Y, kick_inv]

/-- Partial derivative from a one dimensional restriction. -/
lemma line {F : X → ℝ} (hF : ContDiff ℝ 2 F) (x e : X) {r : ℝ}
    (h : HasDerivAt (fun s : ℝ => F (x + s • e)) r 0) : fderiv ℝ F x e = r := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
  have h2 := (hF.differentiable (by norm_num) (x + (0:ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 h1
  simp only [zero_smul, add_zero] at h2
  exact h2.unique h

lemma even_zero {F : X → ℝ} (hF : ContDiff ℝ 2 F) (x e : X)
    (h : ∀ s : ℝ, F (x + (-s) • e) = F (x + s • e)) : fderiv ℝ F x e = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
  have h2 := (hF.differentiable (by norm_num) (x + (0:ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 h1
  simp only [zero_smul, add_zero] at h2
  have h3 : HasDerivAt (fun s : ℝ => x + (-s) • e) (-e) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).neg).smul_const e).const_add x
  have h4 := (hF.differentiable (by norm_num) (x + (-(0:ℝ)) • e)).hasFDerivAt.comp_hasDerivAt 0 h3
  simp only [neg_zero, zero_smul, add_zero, map_neg] at h4
  have h5 : (F ∘ fun s : ℝ => x + (-s) • e) = F ∘ fun s : ℝ => x + s • e := funext h
  rw [h5] at h4
  have := h4.unique h2
  linarith

lemma dot_coords (L : X →L[ℝ] ℝ) (e : V4) : dot (coords L).1 e = L (e, 0) := by
  rw [← pair_coords]; simp [pairX, dot]

lemma trap_vert (k : ℝ) {V : V3 × V4 → ℝ} (hV : ContDiff ℝ 2 V) (x : X) :
    dot (coords (fderiv ℝ (trapPart k V) x)).1 (vertical x.1) = 0 := by
  rw [dot_coords]
  refine even_zero (cd_trap k hV) _ _ fun s => ?_
  have h1 : hopf (x.1 + (-s) • vertical x.1) = hopf (x.1 + s • vertical x.1) := by
    ext i; fin_cases i <;> simp [hopf, vertical] <;> ring
  have h2 : square (x.1 + (-s) • vertical x.1) = square (x.1 + s • vertical x.1) := by
    simp [square, dot, vertical, Fin.sum_univ_four]; ring
  simp only [trapPart, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, h1, h2, smul_zero]

lemma d_free (μ : ℝ) (x : X) : coords (fderiv ℝ (free μ) x) = ((1 / (8 * μ)) • x.1, 0) := by
  have key : ∀ e : X, fderiv ℝ (free μ) x e = (2 * dot x.1 e.1) / (16 * μ) := fun e => by
    refine line (cd_free μ) x e ?_
    have : (fun s : ℝ => free μ (x + s • e)) = fun s : ℝ =>
        (square x.1 + s * (2 * dot x.1 e.1) + s ^ 2 * square e.1) / (16 * μ) := by
      funext s; simp [free, square, dot, Fin.sum_univ_four]; ring
    rw [this]
    have h := (((hasDerivAt_id (0:ℝ)).mul_const (2 * dot x.1 e.1)).const_add (square x.1)).add
      (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (square e.1))
    simpa using h.div_const (16 * μ)
  ext i
  · simp [coords, key, dot, Pi.single_apply]; ring
  · simp [coords, key, dot]

lemma d_clock1 (M : ℝ) (x : X) (e : V4) :
    dot (coords (fderiv ℝ (clockPart M) x)).1 e = dot x.1 e * bulk M x.2 := by
  rw [dot_coords]
  refine line (cd_clock M) x (e, 0) ?_
  have : (fun s : ℝ => clockPart M (x + s • ((e, 0) : X))) = fun s : ℝ =>
      (square x.1 + s * (2 * dot x.1 e) + s ^ 2 * square e) * (bulk M x.2 / 2) := by
    funext s; simp [clockPart, square, dot, Fin.sum_univ_four]; ring
  rw [this]
  have h := (((hasDerivAt_id (0:ℝ)).mul_const (2 * dot x.1 e)).const_add (square x.1)).add
      (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (square e))
  refine (h.mul_const (bulk M x.2 / 2)).congr_deriv ?_
  simp; ring

lemma d_clock2 (M : ℝ) (x : X) :
    (coords (fderiv ℝ (clockPart M) x)).2 3 = square x.1 / 2 := by
  refine line (cd_clock M) x (0, Pi.single 3 1) ?_
  have : (fun s : ℝ => clockPart M (x + s • ((0, Pi.single 3 1) : X))) = fun s : ℝ =>
      square x.1 * bulk M x.2 / 2 + s * (square x.1 / 2) := by
    funext s; simp [clockPart, bulk, Pi.single_apply]; ring
  rw [this]
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (square x.1 / 2)).const_add
    (square x.1 * bulk M x.2 / 2)

lemma vert_self (u : V4) : dot u (vertical u) = 0 := by
  simp [dot, vertical, Fin.sum_univ_four]; ring

lemma dot_sub_smul (q d e : V4) (h : ℝ) : dot (q - h • d) e = dot q e - h * dot d e := by
  simp [dot, Fin.sum_univ_four]; ring

lemma g_a (μ h : ℝ) (z) : OMA.S_mo_442545.gauge (layer turnU backU (free μ) h z) = OMA.S_mo_442545.gauge z := by
  simp only [OMA.S_mo_442545.gauge, layer, kick, d_free, turnU, backU]
  simp [dot, vertical, Fin.sum_univ_four]; ring

lemma g_b (M h : ℝ) (z) : OMA.S_mo_442545.gauge (layer turnY backY (clockPart M) h z) = OMA.S_mo_442545.gauge z := by
  change dot (z.2.1 - h • (coords (fderiv ℝ (clockPart M) (z.1.1, z.2.2))).1) (vertical z.1.1) = _
  rw [dot_sub_smul, d_clock1, vert_self]; simp [OMA.S_mo_442545.gauge]

lemma g_c (k h : ℝ) {V : V3 × V4 → ℝ} (hV : ContDiff ℝ 2 V) (z) :
    OMA.S_mo_442545.gauge (kick (trapPart k V) h z) = OMA.S_mo_442545.gauge z := by
  change dot (z.2.1 - h • (coords (fderiv ℝ (trapPart k V) z.1)).1) (vertical z.1.1) = _
  rw [dot_sub_smul, trap_vert k hV]; simp [OMA.S_mo_442545.gauge]

lemma t_a (μ h : ℝ) (z) : (layer turnU backU (free μ) h z).1.2 = z.1.2 := rfl

lemma t_b (M h : ℝ) (z) : (layer turnY backY (clockPart M) h z).1.2 3 =
    z.1.2 3 + h * (square z.1.1 / 2) := by
  change -(-z.1.2 3 - h * (coords (fderiv ℝ (clockPart M) (z.1.1, z.2.2))).2 3) = _
  rw [d_clock2]; ring

lemma u_b (M h : ℝ) (z) : (layer turnY backY (clockPart M) h z).1.1 = z.1.1 := rfl

lemma clock (μ M k : ℝ) (V : V3 × V4 → ℝ) (h z) : (step μ M k V h z).1.2 3 =
    z.1.2 3 + h * square (layer turnU backU (free μ) h z).1.1 := by
  simp only [step]
  rw [t_a, t_b]
  simp only [kick]
  rw [t_b, u_b, t_a]; ring

lemma sq_hopf (u : V4) : square (hopf u) = square u ^ 2 := by
  simp [square, dot, hopf, Fin.sum_univ_four, Fin.sum_univ_three]; ring

lemma sq_nonneg' {n : ℕ} (u : Fin n → ℝ) : 0 ≤ square u := by
  unfold square dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma sqrt_hopf (u : V4) : Real.sqrt (square (hopf u)) = square u := by
  rw [sq_hopf, Real.sqrt_sq (sq_nonneg' u)]

lemma hopf_surj (x : V3) : ∃ u, hopf u = x := by
  set r := Real.sqrt (square x) with hr
  have h0 : 0 ≤ r := Real.sqrt_nonneg _
  have h2 : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [hr, Real.sq_sqrt (sq_nonneg' x)]; simp [square, dot, Fin.sum_univ_three]; ring
  have h3 : 0 ≤ r + x 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  rcases h3.eq_or_lt with h | h
  · have e : x 1 ^ 2 + x 2 ^ 2 = 0 := by
      have : x 0 = - r := by linarith
      rw [this] at h2; linarith
    have e1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have e2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    refine ⟨![0, 0, Real.sqrt r, 0], ?_⟩
    ext i; fin_cases i
    · simp [hopf, Real.sq_sqrt h0]; linarith
    · simp [hopf, e1]
    · simp [hopf, e2]
  · set a := Real.sqrt ((r + x 0) / 2) with ha
    have a0 : 0 < a := Real.sqrt_pos.2 (by linarith)
    have a2 : a ^ 2 = (r + x 0) / 2 := Real.sq_sqrt (by linarith)
    refine ⟨![a, 0, x 1 / (2 * a), - x 2 / (2 * a)], ?_⟩
    ext i; fin_cases i
    · simp [hopf, div_pow, mul_pow, a2]
      field_simp
      nlinarith
    · simp [hopf]; field_simp
    · simp [hopf]; field_simp

lemma pull_deriv (p : V3) (c : ℝ → V4) (v : V4) (hc : HasDerivAt c v 0) :
    HasDerivAt (fun s => dot p (hopf (c s))) (dot (pull (c 0) p) v) 0 := by
  have h := hasDerivAt_pi.1 hc
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have k0 := (((h0.pow 2).add (h1.pow 2)).sub (h2.pow 2)).sub (h3.pow 2)
  have k1 := ((h0.mul h2).add (h1.mul h3)).const_mul 2
  have k2 := ((h1.mul h2).sub (h0.mul h3)).const_mul 2
  have := ((k0.const_mul (p 0)).add (k1.const_mul (p 1))).add (k2.const_mul (p 2))
  have e : (fun s => dot p (hopf (c s))) = fun s =>
      p 0 * (c s 0 ^ 2 + c s 1 ^ 2 - c s 2 ^ 2 - c s 3 ^ 2)
      + p 1 * (2 * (c s 0 * c s 2 + c s 1 * c s 3))
      + p 2 * (2 * (c s 1 * c s 2 - c s 0 * c s 3)) := by
    funext s; simp [dot, hopf, Fin.sum_univ_three]
  rw [e]
  refine this.congr_deriv ?_
  · simp [dot, pull, Fin.sum_univ_four]; ring

lemma sq_pull (u : V4) (p : V3) : square (pull u p) = 4 * square u * square p := by
  simp [square, dot, pull, Fin.sum_univ_four, Fin.sum_univ_three]; ring

lemma sq4 (u : V4) : square u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
  simp [square, dot, Fin.sum_univ_four]; ring

lemma read_pull (u : V4) (p : V3) (h : 0 < square u) : readP u (pull u p) = p := by
  have h' := h.ne'
  ext i; fin_cases i <;> simp [readP, pull] <;> rw [div_eq_iff (by positivity), sq4] <;> ring

lemma pull_read (u q : V4) (h : 0 < square u) (hq : dot q (vertical u) = 0) :
    pull u (readP u q) = q := by
  have h' := h.ne'
  have e : -(q 0 * u 1) + q 1 * u 0 + -(q 2 * u 3) + q 3 * u 2 = 0 := by
    simpa [dot, vertical, Fin.sum_univ_four] using hq
  ext i; fin_cases i <;> simp [readP, pull] <;> field_simp <;> rw [sq4]
  · linear_combination (u 1) * e
  · linear_combination (-u 0) * e
  · linear_combination (u 3) * e
  · linear_combination (-u 2) * e

lemma reg_phys (μ M k : ℝ) (hμ : 0 < μ) (V : V3 × V4 → ℝ) (u : V4) (p : V3) (y P : V4)
    (h : 0 < square u) : regular μ M k V ((u,y),(pull u p,P)) =
      square u * physical μ M k V (hopf u) p y P := by
  simp only [regular, physical, sqrt_hopf, sq_pull]
  have h' := h.ne'
  field_simp
  ring

end OMA_H_KS

open OMA_H_KS in
theorem OMA.solution : type_of% @OMA.S_mo_442545.main := by
  refine ⟨hopf_surj, sqrt_hopf, pull_deriv, ?_, read_pull, pull_read, ?_⟩
  · intro u p
    simp [OMA.S_mo_442545.dot, OMA.S_mo_442545.pull, OMA.S_mo_442545.vertical,
      Fin.sum_univ_four]; ring
  · intro μ M k hμ _ _ V hV
    refine ⟨fun u p y P h => reg_phys μ M k hμ V u p y P h, cd_reg μ M k hV,
      step_symp μ M k hV, step_inv μ M k V, step_cons μ M k hV, fun h z => ?_, clock μ M k V⟩
    simp only [OMA.S_mo_442545.step]
    rw [g_a, g_b, g_c k h hV, g_b, g_a]
