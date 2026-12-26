import OMAStatements.S_mo_465982

noncomputable section

open Set Filter OMA.S_mo_465982

namespace Mo465982

universe u

private abbrev CInf : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)
private abbrev IMod (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  modelWithCornersSelf ℝ E
private abbrev CMult (n : ℕ) (E F : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F

private lemma cinf_ne_zero : CInf ≠ 0 := by
  intro h
  exact (by simp : (⊤ : ℕ∞) ≠ 0) (WithTop.coe_injective h)

private lemma natCast_le_cinf (n : ℕ) : (n : WithTop ℕ∞) ≤ CInf := by
  change ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top

private lemma cinf_add_nat_le (n : ℕ) : CInf + (n : WithTop ℕ∞) ≤ CInf := by
  change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  rw [← WithTop.coe_add, top_add]

private lemma one_le_cinf : (1 : WithTop ℕ∞) ≤ CInf := by
  change ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top

/-! ### Section 1: Rebracketing, Frame basics, Charts, and `NS.pt` -/

private lemma frame_mk'_lin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
    (x : N) {T : E →L[ℝ] E} (hT : T.IsInvertible) :
    (Frame.mk' x T).lin = T := by
  have he : (Frame.mk' x T).frame = (hT.choose : E ≃L[ℝ] E) := dif_pos hT
  exact (congrArg (fun e : E ≃L[ℝ] E => (e : E →L[ℝ] E)) he).trans hT.choose_spec

private def rebracket (E : NS) : (k : ℕ) → (E.carrier × (E.fib k).carrier) ≃L[ℝ] (E.pow k).carrier
  | 0 =>
    { toFun := fun p => p.1
      invFun := fun y => (y, PUnit.unit)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨_, PUnit.unit⟩ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst
      continuous_invFun := continuous_id.prodMk continuous_const }
  | k + 1 =>
    { toFun := fun p => (rebracket E k (p.1, p.2.1), p.2.2)
      invFun := fun w =>
        (((rebracket E k).symm w.1).1, (((rebracket E k).symm w.1).2, w.2))
      map_add' := fun p q => by
        refine Prod.ext ?_ rfl
        exact (rebracket E k).map_add (p.1, p.2.1) (q.1, q.2.1)
      map_smul' := fun c p => by
        refine Prod.ext ?_ rfl
        exact (rebracket E k).map_smul c (p.1, p.2.1)
      left_inv := fun ⟨y, ⟨s, T⟩⟩ => by
        dsimp only
        rw [(rebracket E k).symm_apply_apply (y, s)]
      right_inv := fun ⟨w₁, w₂⟩ => by
        exact Prod.ext ((rebracket E k).apply_symm_apply w₁) rfl
      continuous_toFun :=
        ((rebracket E k).continuous.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)
      continuous_invFun :=
        (continuous_fst.comp ((rebracket E k).symm.continuous.comp continuous_fst)).prodMk
          ((continuous_snd.comp ((rebracket E k).symm.continuous.comp continuous_fst)).prodMk
            continuous_snd) }

private lemma rebracket_apply (E : NS) :
    ∀ (k : ℕ) (y : E.carrier) (s : (E.fib k).carrier),
      rebracket E k (y, s) = E.join k y s
  | 0, _, _ => rfl
  | k + 1, y, ⟨s, T⟩ => Prod.ext (rebracket_apply E k y s) rfl

private lemma isOpen_S (E : NS) : ∀ k : ℕ, IsOpen (E.S k)
  | 0 => isOpen_univ
  | k + 1 =>
    ((isOpen_S E k).preimage continuous_fst).inter
      ((ContinuousLinearEquiv.isOpen (𝕜 := ℝ)
        (E := (E.pow k).carrier) (F := (E.pow k).carrier)).preimage continuous_snd)

private lemma chart_source {E : NS} (M : Mfd.{u} E) (c : atlas E.carrier M.carrier) :
    ∀ k : ℕ, (M.chart c k).1.source = M.base k ⁻¹' c.1.source
  | 0 => rfl
  | k + 1 => by
    ext p
    exact Set.ext_iff.mp (chart_source M c k) p.pt

private lemma chart_target {E : NS} (M : Mfd.{u} E) (c : atlas E.carrier M.carrier) :
    ∀ (k : ℕ) (w : (E.pow k).carrier),
      w ∈ (M.chart c k).1.target ↔
        ((rebracket E k).symm w).1 ∈ c.1.target ∧ ((rebracket E k).symm w).2 ∈ E.S k
  | 0, w => by
    change w ∈ c.1.target ↔ w ∈ c.1.target ∧ PUnit.unit ∈ (univ : Set PUnit)
    simp
  | k + 1, ⟨w₁, w₂⟩ => by
    change (w₁ ∈ (M.chart c k).1.target ∧ w₂.IsInvertible) ↔
      ((rebracket E k).symm w₁).1 ∈ c.1.target ∧
        (((rebracket E k).symm w₁).2 ∈ E.S k ∧ w₂.IsInvertible)
    rw [chart_target M c k w₁, and_assoc]

private lemma chart_target_join {E : NS} (M : Mfd.{u} E) (c : atlas E.carrier M.carrier)
    (k : ℕ) (y : E.carrier) (s : (E.fib k).carrier) :
    E.join k y s ∈ (M.chart c k).1.target ↔ y ∈ c.1.target ∧ s ∈ E.S k := by
  rw [← rebracket_apply, chart_target, (rebracket E k).symm_apply_apply]

private lemma base_chart_symm {E : NS} (M : Mfd.{u} E) (c : atlas E.carrier M.carrier) :
    ∀ (k : ℕ) (w : (E.pow k).carrier),
      M.base k ((M.chart c k).1.symm w) = c.1.symm ((rebracket E k).symm w).1
  | 0, _ => rfl
  | k + 1, ⟨w₁, _⟩ => base_chart_symm M c k w₁

private def stdChart (E : NS) : atlas E.carrier E.self.carrier :=
  ⟨OpenPartialHomeomorph.refl E.carrier, by simp⟩

private lemma join_zero_mem_stdTarget (E : NS) (k : ℕ) (s : E.S k) :
    E.join k 0 s.1 ∈ (E.self.chart (stdChart E) k).1.target := by
  rw [chart_target_join]
  exact ⟨trivial, s.2⟩

private lemma stdChart_pt (E : NS) (k : ℕ) (s : E.S k) :
    (E.self.chart (stdChart E) k).1 (E.pt k s) = E.join k 0 s.1 :=
  (E.self.chart (stdChart E) k).1.right_inv (join_zero_mem_stdTarget E k s)

private lemma pt_mem_stdSource (E : NS) (k : ℕ) (s : E.S k) :
    E.pt k s ∈ (E.self.chart (stdChart E) k).1.source :=
  (E.self.chart (stdChart E) k).1.map_target (join_zero_mem_stdTarget E k s)

private lemma pt_injective (E : NS) (k : ℕ) : Function.Injective (E.pt k) := by
  intro s t h
  have h1 : E.join k 0 s.1 = E.join k 0 t.1 := by
    rw [← stdChart_pt, ← stdChart_pt, h]
  rw [← rebracket_apply, ← rebracket_apply] at h1
  have h2 := congrArg (fun w => ((rebracket E k).symm w).2) h1
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h2
  exact Subtype.ext h2

/-! ### Section 2: Coordinate prolongation `prolong` and its smooth / invertibility properties -/

private def prolong (E : NS) :
    (k : ℕ) → (E.carrier → E.carrier) → (E.pow k).carrier → (E.pow k).carrier
  | 0, f => f
  | k + 1, f => fun w => (prolong E k f w.1, fderiv ℝ (prolong E k f) w.1 ∘L w.2)

private def domBase (E : NS) (k : ℕ) (U : Set E.carrier) : Set (E.pow k).carrier :=
  {w | ((rebracket E k).symm w).1 ∈ U}

private lemma isOpen_domBase {E : NS} {U : Set E.carrier} (hU : IsOpen U) (k : ℕ) :
    IsOpen (domBase E k U) :=
  hU.preimage (continuous_fst.comp (rebracket E k).symm.continuous)

private lemma domBase_succ (E : NS) (k : ℕ) (U : Set E.carrier) :
    domBase E (k + 1) U = Prod.fst ⁻¹' domBase E k U := rfl

private lemma mem_domBase_join (E : NS) (k : ℕ) (U : Set E.carrier) (y : E.carrier)
    (s : (E.fib k).carrier) :
    E.join k y s ∈ domBase E k U ↔ y ∈ U := by
  simp only [domBase, mem_setOf_eq, ← rebracket_apply, ContinuousLinearEquiv.symm_apply_apply]

private lemma rebracket_symm_prolong_fst (E : NS) :
    ∀ (k : ℕ) (f : E.carrier → E.carrier) (w : (E.pow k).carrier),
      ((rebracket E k).symm (prolong E k f w)).1 = f ((rebracket E k).symm w).1
  | 0, _, _ => rfl
  | k + 1, f, ⟨w₁, _⟩ => rebracket_symm_prolong_fst E k f w₁

private lemma prolong_contDiffOn {E : NS} {U : Set E.carrier} (hU : IsOpen U)
    {f : E.carrier → E.carrier} (hf : ContDiffOn ℝ CInf f U) :
    ∀ k : ℕ, ContDiffOn ℝ CInf (prolong E k f) (domBase E k U)
  | 0 => hf
  | k + 1 => by
    have ih := prolong_contDiffOn hU hf k
    have h1 : ContDiffOn ℝ CInf
        (fun w : (E.pow (k + 1)).carrier => prolong E k f w.1) (domBase E (k + 1) U) :=
      ih.comp contDiffOn_fst (fun _ h => h)
    have h2 : ContDiffOn ℝ CInf
        (fun w : (E.pow (k + 1)).carrier => fderiv ℝ (prolong E k f) w.1)
        (domBase E (k + 1) U) :=
      (ih.fderiv_of_isOpen (isOpen_domBase hU k) (cinf_add_nat_le 1)).comp
        contDiffOn_fst (fun _ h => h)
    exact h1.prodMk (h2.clm_comp contDiffOn_snd)

private lemma hasFDerivAt_fderiv_prod {D₁ D₂ : Type}
    [NormedAddCommGroup D₁] [NormedSpace ℝ D₁]
    [NormedAddCommGroup D₂] [NormedSpace ℝ D₂]
    {g : D₁ × D₂ → D₁ × D₂} {g' : D₁ × D₂ →L[ℝ] D₁ × D₂} {p : D₁ × D₂}
    (h : HasFDerivAt g g' p) :
    fderiv ℝ g p = g' :=
  h.fderiv

private lemma prolong_fderiv_isInvertible {E : NS} {U : Set E.carrier} (hU : IsOpen U)
    {f : E.carrier → E.carrier} (hf : ContDiffOn ℝ CInf f U)
    (hinv : ∀ x ∈ U, (fderiv ℝ f x).IsInvertible) :
    ∀ (k : ℕ) (w : (E.pow k).carrier), w ∈ domBase E k U →
      (fderiv ℝ (prolong E k f) w).IsInvertible := by
  intro k
  induction k with
  | zero => exact fun w hw => hinv w hw
  | succ k ih =>
    rintro ⟨x, T⟩ hw
    have hF_cd : ContDiffOn ℝ CInf (prolong E k f) (domBase E k U) :=
      prolong_contDiffOn hU hf k
    have hV : IsOpen (domBase E k U) := isOpen_domBase hU k
    have hx : x ∈ domBase E k U := hw
    have hF : DifferentiableAt ℝ (prolong E k f) x :=
      (hF_cd.differentiableOn cinf_ne_zero).differentiableAt (hV.mem_nhds hx)
    have hDF_cd : ContDiffOn ℝ CInf (fderiv ℝ (prolong E k f)) (domBase E k U) :=
      hF_cd.fderiv_of_isOpen hV (cinf_add_nat_le 1)
    have hDF : DifferentiableAt ℝ (fderiv ℝ (prolong E k f)) x :=
      (hDF_cd.differentiableOn cinf_ne_zero).differentiableAt (hV.mem_nhds hx)
    let D₁ := (E.pow k).carrier
    let D₂ := D₁ →L[ℝ] D₁
    let D := D₁ × D₂
    let A : D₁ →L[ℝ] D₁ := fderiv ℝ (prolong E k f) x
    let B : D₁ →L[ℝ] D₂ := fderiv ℝ (fderiv ℝ (prolong E k f)) x
    let compB : D₂ →L[ℝ] D₂ →L[ℝ] D₂ := ContinuousLinearMap.compL ℝ D₁ D₁ D₁
    have hG₁ : HasFDerivAt (fun w : D => prolong E k f w.1)
        (A.comp (ContinuousLinearMap.fst ℝ D₁ D₂)) (x, T) :=
      hF.hasFDerivAt.comp (x, T) hasFDerivAt_fst
    have hc : HasFDerivAt (fun w : D => fderiv ℝ (prolong E k f) w.1)
        (B.comp (ContinuousLinearMap.fst ℝ D₁ D₂)) (x, T) :=
      hDF.hasFDerivAt.comp (x, T) (hasFDerivAt_fst (𝕜 := ℝ) (E := D₁) (F := D₂) (p := (x, T)))
    have hd : HasFDerivAt (fun w : D => w.2)
        (ContinuousLinearMap.snd ℝ D₁ D₂) (x, T) :=
      hasFDerivAt_snd (𝕜 := ℝ) (E := D₁) (F := D₂) (p := (x, T))
    have hG₂ := hc.clm_comp hd
    let L : D →L[ℝ] D :=
      (A.comp (ContinuousLinearMap.fst ℝ D₁ D₂)).prod
        ((compB A).comp (ContinuousLinearMap.snd ℝ D₁ D₂) +
          (compB.flip T).comp (B.comp (ContinuousLinearMap.fst ℝ D₁ D₂)))
    have hG : HasFDerivAt (fun w : D => (prolong E (k + 1) f w : D)) L (x, T) :=
      hG₁.prodMk hG₂
    have hfd : fderiv ℝ (fun w : D => (prolong E (k + 1) f w : D)) (x, T) = L :=
      hasFDerivAt_fderiv_prod hG
    obtain ⟨e, he⟩ := ih x hx
    have hA : (e : D₁ →L[ℝ] D₁) = A := he
    let inv₁ : D →L[ℝ] D₁ := (e.symm : D₁ →L[ℝ] D₁).comp (ContinuousLinearMap.fst ℝ D₁ D₂)
    let M : D₁ →L[ℝ] D₂ := (compB.flip T).comp B
    let inv₂ : D →L[ℝ] D₂ :=
      (compB (e.symm : D₁ →L[ℝ] D₁)).comp (ContinuousLinearMap.snd ℝ D₁ D₂ - M.comp inv₁)
    let Linv : D →L[ℝ] D := inv₁.prod inv₂
    refine ⟨{
      toLinearMap := L.toLinearMap
      invFun := Linv
      left_inv := fun ⟨dx, dT⟩ => by
        apply Prod.ext
        · change e.symm (A dx) = dx
          rw [← hA]
          exact e.symm_apply_apply dx
        · apply ContinuousLinearMap.ext
          intro v
          change e.symm (A (dT v) + (B dx) (T v) - (B (e.symm (A dx))) (T v)) = dT v
          rw [← hA]
          simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
            add_sub_cancel_right]
      right_inv := fun ⟨u, V⟩ => by
        apply Prod.ext
        · change A (e.symm u) = u
          rw [← hA]
          exact e.apply_symm_apply u
        · apply ContinuousLinearMap.ext
          intro v
          change A (e.symm (V v - (B (e.symm u)) (T v))) + (B (e.symm u)) (T v) = V v
          rw [← hA]
          simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
            sub_add_cancel]
      continuous_toFun := L.continuous
      continuous_invFun := Linv.continuous
    }, hfd.symm⟩

private lemma prolong_mem_S {E : NS} {U : Set E.carrier} (hU : IsOpen U)
    {f : E.carrier → E.carrier} (hf : ContDiffOn ℝ CInf f U)
    (hinv : ∀ x ∈ U, (fderiv ℝ f x).IsInvertible) :
    ∀ (k : ℕ) (w : (E.pow k).carrier),
      w ∈ domBase E k U → ((rebracket E k).symm w).2 ∈ E.S k →
        ((rebracket E k).symm (prolong E k f w)).2 ∈ E.S k := by
  intro k
  induction k with
  | zero => intro _ _ _; trivial
  | succ k ih =>
    rintro ⟨w₁, T⟩ hw hs
    exact ⟨ih w₁ hw hs.1, (prolong_fderiv_isInvertible hU hf hinv k w₁ hw).comp hs.2⟩

private lemma prolong_congr_nhds (E : NS) :
    ∀ (k : ℕ) {f g : E.carrier → E.carrier} {U : Set E.carrier} (_ : IsOpen U)
      (_ : EqOn f g U) {w : (E.pow k).carrier} (_ : w ∈ domBase E k U),
      prolong E k f w = prolong E k g w
  | 0, _, _, _, _, hfg, w, hw => hfg hw
  | k + 1, f, g, U, hU, hfg, ⟨w₁, T⟩, hw => by
    have hV : IsOpen (domBase E k U) := isOpen_domBase hU k
    have heq : prolong E k f =ᶠ[nhds w₁] prolong E k g :=
      Filter.eventually_of_mem (hV.mem_nhds hw) fun z hz => prolong_congr_nhds E k hU hfg hz
    refine Prod.ext (heq.eq_of_nhds) ?_
    change fderiv ℝ (prolong E k f) w₁ ∘L T = fderiv ℝ (prolong E k g) w₁ ∘L T
    rw [heq.fderiv_eq]

private lemma prolong_comp (E : NS) :
    ∀ (k : ℕ) {U V : Set E.carrier} (_ : IsOpen U) (_ : IsOpen V)
      {h f : E.carrier → E.carrier}
      (_ : ContDiffOn ℝ CInf h U) (_ : ContDiffOn ℝ CInf f V) (_ : MapsTo h U V)
      {w : (E.pow k).carrier} (_ : w ∈ domBase E k U),
      prolong E k (f ∘ h) w = prolong E k f (prolong E k h w)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, U, V, hU, hV, h, f, hh, hf, hUV, ⟨w₁, T⟩, hw => by
    have hDU : IsOpen (domBase E k U) := isOpen_domBase hU k
    have hDV : IsOpen (domBase E k V) := isOpen_domBase hV k
    have hph : ContDiffOn ℝ CInf (prolong E k h) (domBase E k U) := prolong_contDiffOn hU hh k
    have hpf : ContDiffOn ℝ CInf (prolong E k f) (domBase E k V) := prolong_contDiffOn hV hf k
    have hw' : prolong E k h w₁ ∈ domBase E k V := by
      change ((rebracket E k).symm (prolong E k h w₁)).1 ∈ V
      rw [rebracket_symm_prolong_fst]
      exact hUV hw
    have heq : prolong E k (f ∘ h) =ᶠ[nhds w₁] prolong E k f ∘ prolong E k h :=
      Filter.eventually_of_mem (hDU.mem_nhds hw) fun z hz =>
        prolong_comp E k hU hV hh hf hUV hz
    refine Prod.ext heq.eq_of_nhds ?_
    have hdh : DifferentiableAt ℝ (prolong E k h) w₁ :=
      (hph.differentiableOn cinf_ne_zero).differentiableAt (hDU.mem_nhds hw)
    have hdf : DifferentiableAt ℝ (prolong E k f) (prolong E k h w₁) :=
      (hpf.differentiableOn cinf_ne_zero).differentiableAt (hDV.mem_nhds hw')
    change fderiv ℝ (prolong E k (f ∘ h)) w₁ ∘L T =
      fderiv ℝ (prolong E k f) (prolong E k h w₁) ∘L (fderiv ℝ (prolong E k h) w₁ ∘L T)
    rw [heq.fderiv_eq, fderiv_comp w₁ hdf hdh, ContinuousLinearMap.comp_assoc]

private lemma prolong_id (E : NS) :
    ∀ (k : ℕ) (w : (E.pow k).carrier), prolong E k id w = w
  | 0, _ => rfl
  | k + 1, ⟨w₁, T⟩ => by
    have hfun : prolong E k id = id := funext (prolong_id E k)
    change (prolong E k id w₁, fderiv ℝ (prolong E k id) w₁ ∘L T) = (w₁, T)
    rw [hfun, fderiv_id]
    exact Prod.ext rfl (ContinuousLinearMap.id_comp T)

private lemma prolong_add_left (E : NS) :
    ∀ (k : ℕ) (y : E.carrier) (w : (E.pow k).carrier),
      prolong E k (fun v => y + v) w = rebracket E k (y, 0) + w
  | 0, _, _ => rfl
  | k + 1, y, ⟨w₁, T⟩ => by
    have hfun : prolong E k (fun v => y + v) = fun u => rebracket E k (y, 0) + id u :=
      funext (prolong_add_left E k y)
    change (prolong E k (fun v => y + v) w₁,
      fderiv ℝ (prolong E k (fun v => y + v)) w₁ ∘L T) =
      (rebracket E k (y, 0) + w₁, (0 : (E.pow k).carrier →L[ℝ] (E.pow k).carrier) + T)
    rw [hfun, fderiv_const_add, fderiv_id, ContinuousLinearMap.id_comp, zero_add]
    rfl

/-! ### Section 3: Bridge between `Mfd.map` in charts and `prolong` -/

private lemma chart_map_eq_prolong {E : NS} {M₁ : Mfd.{0} E} {M₂ : Mfd.{u} E}
    (c₁ : atlas E.carrier M₁.carrier) (c₂ : atlas E.carrier M₂.carrier)
    {f : M₁.carrier → M₂.carrier} {U : Set E.carrier}
    (hU : IsOpen U) (hUc : U ⊆ c₁.1.target)
    (hfU : ∀ y ∈ U, f (c₁.1.symm y) ∈ c₂.1.source)
    (hτ : ContDiffOn ℝ CInf (c₂.1 ∘ f ∘ c₁.1.symm) U)
    (hτ_inv : ∀ y ∈ U, (fderiv ℝ (c₂.1 ∘ f ∘ c₁.1.symm) y).IsInvertible) :
    ∀ (k : ℕ) (p : (M₁.iter k).carrier),
      p ∈ (M₁.chart c₁ k).1.source → (M₁.chart c₁ k).1 p ∈ domBase E k U →
        Mfd.map f k p ∈ (M₂.chart c₂ k).1.source ∧
        (M₂.chart c₂ k).1 (Mfd.map f k p) =
          prolong E k (c₂.1 ∘ f ∘ c₁.1.symm) ((M₁.chart c₁ k).1 p)
  | 0, p, hp, hpU => by
    have hsymm : c₁.1.symm (c₁.1 p) = p := c₁.1.left_inv hp
    have hmem : f p ∈ c₂.1.source := by
      rw [← hsymm]
      exact hfU (c₁.1 p) hpU
    refine ⟨hmem, ?_⟩
    change c₂.1 (f p) = c₂.1 (f (c₁.1.symm (c₁.1 p)))
    rw [hsymm]
  | k + 1, p, hp, hpU => by
    let e₁ := (M₁.chart c₁ k).1
    let e₂ := (M₂.chart c₂ k).1
    let F := Mfd.map f k
    let τ := c₂.1 ∘ f ∘ c₁.1.symm
    have hx_src : p.pt ∈ e₁.source := hp
    have hx_U : e₁ p.pt ∈ domBase E k U := hpU
    have ihx := chart_map_eq_prolong c₁ c₂ hU hUc hfU hτ hτ_inv k p.pt hx_src hx_U
    have hFx_src : F p.pt ∈ e₂.source := ihx.1
    have hFx_val : e₂ (F p.pt) = prolong E k τ (e₁ p.pt) := ihx.2
    haveI : IsManifold (IMod (E.pow k).carrier) 1 (M₁.iter k).carrier :=
      IsManifold.of_le (n := CInf) one_le_cinf
    haveI : IsManifold (IMod (E.pow k).carrier) 1 (M₂.iter k).carrier :=
      IsManifold.of_le (n := CInf) one_le_cinf
    have hW_open : IsOpen (e₁.source ∩ e₁ ⁻¹' domBase E k U) :=
      e₁.isOpen_inter_preimage (isOpen_domBase hU k)
    have hxW : p.pt ∈ e₁.source ∩ e₁ ⁻¹' domBase E k U := ⟨hx_src, hx_U⟩
    have hF_eq : F =ᶠ[nhds p.pt] (e₂.symm ∘ prolong E k τ) ∘ e₁ := by
      refine Filter.eventually_of_mem (hW_open.mem_nhds hxW) fun z hz => ?_
      have ihz := chart_map_eq_prolong c₁ c₂ hU hUc hfU hτ hτ_inv k z hz.1 hz.2
      change F z = e₂.symm (prolong E k τ (e₁ z))
      rw [← ihz.2, e₂.left_inv ihz.1]
    have hmd_e₁ : MDifferentiableAt (IMod (E.pow k).carrier) (IMod (E.pow k).carrier) e₁ p.pt :=
      mdifferentiableAt_atlas (M₁.chart c₁ k).2 hx_src
    have hpτ_cd : ContDiffOn ℝ CInf (prolong E k τ) (domBase E k U) :=
      prolong_contDiffOn hU hτ k
    have hd_pτ : DifferentiableAt ℝ (prolong E k τ) (e₁ p.pt) :=
      (hpτ_cd.differentiableOn cinf_ne_zero).differentiableAt
        ((isOpen_domBase hU k).mem_nhds hx_U)
    have hmd_pτ : MDifferentiableAt (IMod (E.pow k).carrier) (IMod (E.pow k).carrier)
        (prolong E k τ) (e₁ p.pt) :=
      hd_pτ.mdifferentiableAt
    have hmd_e₂s : MDifferentiableAt (IMod (E.pow k).carrier) (IMod (E.pow k).carrier)
        e₂.symm (prolong E k τ (e₁ p.pt)) := by
      rw [← hFx_val]
      exact mdifferentiableAt_atlas_symm (M₂.chart c₂ k).2 (e₂.map_source hFx_src)
    have hDF : D (E.pow k).carrier F p.pt =
        (D (E.pow k).carrier e₂.symm (prolong E k τ (e₁ p.pt)) ∘L
          fderiv ℝ (prolong E k τ) (e₁ p.pt)) ∘L D (E.pow k).carrier e₁ p.pt := by
      unfold D
      rw [hF_eq.mfderiv_eq]
      rw [mfderiv_comp p.pt (hmd_e₂s.comp (e₁ p.pt) hmd_pτ) hmd_e₁]
      rw [mfderiv_comp (e₁ p.pt) hmd_e₂s hmd_pτ, mfderiv_eq_fderiv]
      rfl
    have hinv_e₁ : (D (E.pow k).carrier e₁ p.pt).IsInvertible :=
      ⟨(mdifferentiable_of_mem_atlas (I := IMod (E.pow k).carrier) (M₁.chart c₁ k).2).mfderiv
        hx_src, rfl⟩
    have hinv_e₂s : (D (E.pow k).carrier e₂.symm (prolong E k τ (e₁ p.pt))).IsInvertible := by
      rw [← hFx_val]
      exact ⟨(mdifferentiable_of_mem_atlas (I := IMod (E.pow k).carrier)
        (M₂.chart c₂ k).2).symm.mfderiv (e₂.map_source hFx_src), rfl⟩
    have hinv_pτ : (fderiv ℝ (prolong E k τ) (e₁ p.pt)).IsInvertible :=
      prolong_fderiv_isInvertible hU hτ hτ_inv k (e₁ p.pt) hx_U
    have hinv_DF : (D (E.pow k).carrier F p.pt).IsInvertible := by
      rw [hDF]
      exact (hinv_e₂s.comp hinv_pτ).comp hinv_e₁
    have hcancel :
        D (E.pow k).carrier e₂ (F p.pt) ∘L
          D (E.pow k).carrier e₂.symm (prolong E k τ (e₁ p.pt)) =
          ContinuousLinearMap.id ℝ (E.pow k).carrier := by
      rw [← hFx_val]
      have hc := (mdifferentiable_of_mem_atlas (I := IMod (E.pow k).carrier)
        (M₂.chart c₂ k).2).comp_symm_deriv (e₂.map_source hFx_src)
      rw [e₂.left_inv hFx_src] at hc
      exact hc
    refine ⟨hFx_src, ?_⟩
    refine Prod.ext hFx_val ?_
    let p' : Frame (E.pow k).carrier (M₁.iter k).carrier := p
    change D (E.pow k).carrier e₂ (F p'.pt) ∘L
      (Frame.mk' (F p'.pt) (D (E.pow k).carrier F p'.pt ∘L p'.lin)).lin =
      fderiv ℝ (prolong E k τ) (e₁ p'.pt) ∘L (D (E.pow k).carrier e₁ p'.pt ∘L p'.lin)
    have hlin : (Frame.mk' (F p'.pt) (D (E.pow k).carrier F p'.pt ∘L p'.lin)).lin =
        D (E.pow k).carrier F p'.pt ∘L p'.lin :=
      frame_mk'_lin (F p'.pt) (hinv_DF.comp ⟨p'.frame, rfl⟩)
    rw [hlin, hDF]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply]
    have hc_v := DFunLike.congr_fun hcancel
      ((fderiv ℝ (prolong E k τ) (e₁ p'.pt)) ((D (E.pow k).carrier e₁ p'.pt) (p'.lin v)))
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hc_v

/-! ### Section 4: Bilinear Taylor formula and smooth jet prolongation `jetProlong` -/

private def bilinTaylor (D E₁ E₂ G : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] G) :
    (n : ℕ) →
      (∀ i : Fin (n + 1), CMult i D E₁) × (∀ i : Fin (n + 1), CMult i D E₂) →
      CMult n D G
  | 0 => fun p =>
      (continuousMultilinearCurryFin0 ℝ D G).symm
        (B (continuousMultilinearCurryFin0 ℝ D E₁ (p.1 0))
           (continuousMultilinearCurryFin0 ℝ D E₂ (p.2 0)))
  | n + 1 => fun p =>
      (continuousMultilinearCurryRightEquiv' ℝ n D G).symm
        (bilinTaylor D E₁ (D →L[ℝ] E₂) (D →L[ℝ] G) (B.precompR D) n
          (fun i => p.1 i.castSucc,
           fun i => continuousMultilinearCurryRightEquiv' ℝ i D E₂ (p.2 i.succ)) +
         bilinTaylor D (D →L[ℝ] E₁) E₂ (D →L[ℝ] G) (B.precompL D) n
          (fun i => continuousMultilinearCurryRightEquiv' ℝ i D E₁ (p.1 i.succ),
           fun i => p.2 i.castSucc))

private lemma bilinTaylor_contDiff (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] :
    ∀ (n : ℕ) (E₁ E₂ G : Type)
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      (B : E₁ →L[ℝ] E₂ →L[ℝ] G),
      ContDiff ℝ CInf (bilinTaylor D E₁ E₂ G B n)
  | 0, E₁, E₂, G, _, _, _, _, _, _, B => by
    have h1 : ContDiff ℝ CInf
        (fun p : (∀ i : Fin 1, CMult i D E₁) × (∀ i : Fin 1, CMult i D E₂) =>
          continuousMultilinearCurryFin0 ℝ D E₁ (p.1 0)) :=
      (continuousMultilinearCurryFin0 ℝ D E₁).contDiff.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin 1 => CMult i D E₁) 0).contDiff.comp
          contDiff_fst)
    have h2 : ContDiff ℝ CInf
        (fun p : (∀ i : Fin 1, CMult i D E₁) × (∀ i : Fin 1, CMult i D E₂) =>
          continuousMultilinearCurryFin0 ℝ D E₂ (p.2 0)) :=
      (continuousMultilinearCurryFin0 ℝ D E₂).contDiff.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin 1 => CMult i D E₂) 0).contDiff.comp
          contDiff_snd)
    exact (continuousMultilinearCurryFin0 ℝ D G).symm.contDiff.comp
      (B.isBoundedBilinearMap.contDiff.comp (h1.prodMk h2))
  | n + 1, E₁, E₂, G, _, _, _, _, _, _, B => by
    have ih1 := bilinTaylor_contDiff D n E₁ (D →L[ℝ] E₂) (D →L[ℝ] G) (B.precompR D)
    have ih2 := bilinTaylor_contDiff D n (D →L[ℝ] E₁) E₂ (D →L[ℝ] G) (B.precompL D)
    have hf1 : ContDiff ℝ CInf
        (fun p : (∀ i : Fin (n + 2), CMult i D E₁) × (∀ i : Fin (n + 2), CMult i D E₂) =>
          fun i : Fin (n + 1) => p.1 i.castSucc) :=
      contDiff_pi.mpr fun i =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin (n + 2) => CMult j D E₁)
          i.castSucc).contDiff.comp contDiff_fst
    have hg1 : ContDiff ℝ CInf
        (fun p : (∀ i : Fin (n + 2), CMult i D E₁) × (∀ i : Fin (n + 2), CMult i D E₂) =>
          fun i : Fin (n + 1) => continuousMultilinearCurryRightEquiv' ℝ i D E₂ (p.2 i.succ)) := by
      refine contDiff_pi.mpr fun i => ?_
      let e := continuousMultilinearCurryRightEquiv' ℝ (i : ℕ) D E₂
      have he : ContDiff ℝ CInf (fun x => e x) :=
        (IsBoundedLinearMap.mk ⟨e.map_add, e.map_smul⟩
          ⟨1, zero_lt_one, fun x => by rw [one_mul, e.norm_map]⟩).contDiff
      exact he.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin (n + 2) => CMult j D E₂)
          i.succ).contDiff.comp contDiff_snd)
    have hf2 : ContDiff ℝ CInf
        (fun p : (∀ i : Fin (n + 2), CMult i D E₁) × (∀ i : Fin (n + 2), CMult i D E₂) =>
          fun i : Fin (n + 1) => continuousMultilinearCurryRightEquiv' ℝ i D E₁ (p.1 i.succ)) := by
      refine contDiff_pi.mpr fun i => ?_
      let e := continuousMultilinearCurryRightEquiv' ℝ (i : ℕ) D E₁
      have he : ContDiff ℝ CInf (fun x => e x) :=
        (IsBoundedLinearMap.mk ⟨e.map_add, e.map_smul⟩
          ⟨1, zero_lt_one, fun x => by rw [one_mul, e.norm_map]⟩).contDiff
      exact he.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin (n + 2) => CMult j D E₁)
          i.succ).contDiff.comp contDiff_fst)
    have hg2 : ContDiff ℝ CInf
        (fun p : (∀ i : Fin (n + 2), CMult i D E₁) × (∀ i : Fin (n + 2), CMult i D E₂) =>
          fun i : Fin (n + 1) => p.2 i.castSucc) :=
      contDiff_pi.mpr fun i =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin (n + 2) => CMult j D E₂)
          i.castSucc).contDiff.comp contDiff_snd
    exact (continuousMultilinearCurryRightEquiv' ℝ n D G).symm.contDiff.comp
      ((ih1.comp (hf1.prodMk hg1)).add (ih2.comp (hf2.prodMk hg2)))

private lemma curryRight_iteratedFDeriv_succ {D F : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (f : D → F) (x : D) :
    continuousMultilinearCurryRightEquiv' ℝ n D F (iteratedFDeriv ℝ (n + 1) f x) =
      iteratedFDeriv ℝ n (fderiv ℝ f) x := by
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply]

private lemma iteratedFDeriv_bilin (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] :
    ∀ (n : ℕ) {E₁ E₂ G : Type}
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      (B : E₁ →L[ℝ] E₂ →L[ℝ] G) {U : Set D} (_ : IsOpen U)
      {f : D → E₁} {g : D → E₂}
      (_ : ContDiffOn ℝ CInf f U) (_ : ContDiffOn ℝ CInf g U)
      {x : D} (_ : x ∈ U),
      iteratedFDeriv ℝ n (fun y => B (f y) (g y)) x =
        bilinTaylor D E₁ E₂ G B n
          (fun i => iteratedFDeriv ℝ i f x, fun i => iteratedFDeriv ℝ i g x)
  | 0, _, _, _, _, _, _, _, _, _, B, _, _, _, _, _, _, x, _ => by
    apply ContinuousMultilinearMap.ext
    intro m
    simp [bilinTaylor, iteratedFDeriv_zero_apply]
  | n + 1, E₁, E₂, G, _, _, _, _, _, _, B, U, hU, f, g, hf, hg, x, hx => by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    have hfd_eq : fderiv ℝ (fun y => B (f y) (g y)) =ᶠ[nhds x]
        fun y => B.precompR D (f y) (fderiv ℝ g y) + B.precompL D (fderiv ℝ f y) (g y) := by
      refine Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => ?_
      exact B.fderiv_of_bilinear
        ((hf.differentiableOn cinf_ne_zero).differentiableAt (hU.mem_nhds hy))
        ((hg.differentiableOn cinf_ne_zero).differentiableAt (hU.mem_nhds hy))
    rw [(hfd_eq.iteratedFDeriv ℝ n).eq_of_nhds]
    have hfg1 : ContDiffOn ℝ CInf (fun y => B.precompR D (f y) (fderiv ℝ g y)) U :=
      (B.precompR D).isBoundedBilinearMap.contDiff.comp_contDiffOn
        (hf.prodMk (hg.fderiv_of_isOpen hU (cinf_add_nat_le 1)))
    have hfg2 : ContDiffOn ℝ CInf (fun y => B.precompL D (fderiv ℝ f y) (g y)) U :=
      (B.precompL D).isBoundedBilinearMap.contDiff.comp_contDiffOn
        ((hf.fderiv_of_isOpen hU (cinf_add_nat_le 1)).prodMk hg)
    rw [fun_iteratedFDeriv_add_apply
      ((hfg1.contDiffAt (hU.mem_nhds hx)).of_le (natCast_le_cinf n))
      ((hfg2.contDiffAt (hU.mem_nhds hx)).of_le (natCast_le_cinf n))]
    rw [iteratedFDeriv_bilin D n (B.precompR D) hU hf
          (hg.fderiv_of_isOpen hU (cinf_add_nat_le 1)) hx,
        iteratedFDeriv_bilin D n (B.precompL D) hU
          (hf.fderiv_of_isOpen hU (cinf_add_nat_le 1)) hg hx]
    refine congrArg (continuousMultilinearCurryRightEquiv' ℝ n D G).symm ?_
    refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg (bilinTaylor D E₁ (D →L[ℝ] E₂) (D →L[ℝ] G) (B.precompR D) n) ?_
      refine Prod.ext rfl (funext fun i => ?_)
      exact (curryRight_iteratedFDeriv_succ (i : ℕ) g x).symm
    · refine congrArg (bilinTaylor D (D →L[ℝ] E₁) E₂ (D →L[ℝ] G) (B.precompL D) n) ?_
      refine Prod.ext (funext fun i => ?_) rfl
      exact (curryRight_iteratedFDeriv_succ (i : ℕ) f x).symm

private lemma iteratedFDeriv_comp_clm_right_of_isOpen {D₁ D₂ F : Type}
    [NormedAddCommGroup D₁] [NormedSpace ℝ D₁]
    [NormedAddCommGroup D₂] [NormedSpace ℝ D₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : D₁ →L[ℝ] D₂) {U : Set D₂} (hU : IsOpen U) {f : D₂ → F}
    (hf : ContDiffOn ℝ CInf f U) {x : D₁} (hx : L x ∈ U) (j : ℕ) :
    iteratedFDeriv ℝ j (f ∘ L) x =
      (iteratedFDeriv ℝ j f (L x)).compContinuousLinearMap (fun _ => L) := by
  have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  rw [← iteratedFDerivWithin_of_isOpen j hpre hx,
      ← iteratedFDerivWithin_of_isOpen j hU hx]
  exact L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hpre.uniqueDiffOn hx
    (natCast_le_cinf j)

private abbrev JetVec (E : NS) (m : ℕ) : Type :=
  ∀ i : Fin (m + 1), CMult (i : ℕ) E.carrier E.carrier

private def restrictJet {E : NS} {m n : ℕ} (h : m ≤ n) (J : JetVec E n) : JetVec E m :=
  fun i => J ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.add_le_add_right h 1)⟩

private lemma restrictJet_contDiff {E : NS} {m n : ℕ} (h : m ≤ n) :
    ContDiff ℝ CInf (restrictJet (E := E) h) :=
  contDiff_pi.mpr fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun r : Fin (n + 1) => CMult r E.carrier E.carrier)
      ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.add_le_add_right h 1)⟩).contDiff

private def jetProlong (E : NS) :
    (k j : ℕ) → JetVec E (k + j) × (E.fib k).carrier →
      CMult j (E.pow k).carrier (E.pow k).carrier
  | 0, j => fun p => p.1 ⟨j, by omega⟩
  | k + 1, j => fun p =>
      let D₁ := (E.pow k).carrier
      let D₂ := D₁ →L[ℝ] D₁
      let D := D₁ × D₂
      let fstL : D →L[ℝ] D₁ := ContinuousLinearMap.fst ℝ D₁ D₂
      let A₁ : CMult j D D₁ :=
        (jetProlong E k j (restrictJet (by omega) p.1, p.2.1)).compContinuousLinearMap
          (fun _ => fstL)
      let Fjets : ∀ i : Fin (j + 1), CMult i D D₂ := fun i =>
        (continuousMultilinearCurryRightEquiv' ℝ i D₁ D₁
          (jetProlong E k (i + 1) (restrictJet (by omega) p.1, p.2.1))).compContinuousLinearMap
          (fun _ => fstL)
      let Gjets : ∀ i : Fin (j + 1), CMult i D D₂ := fun i =>
        iteratedFDeriv ℝ i (Prod.snd : D → D₂) (rebracket E k (0, p.2.1), p.2.2)
      let A₂ : CMult j D D₂ :=
        bilinTaylor D D₂ D₂ D₂ (ContinuousLinearMap.compL ℝ D₁ D₁ D₁) j (Fjets, Gjets)
      A₁.prod A₂

private lemma jetProlong_contDiff (E : NS) :
    ∀ (k j : ℕ), ContDiff ℝ CInf (jetProlong E k j)
  | 0, j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun r : Fin (0 + j + 1) => CMult r E.carrier E.carrier)
      ⟨j, by omega⟩).contDiff.comp contDiff_fst
  | k + 1, j => by
    let D₁ := (E.pow k).carrier
    let D₂ := D₁ →L[ℝ] D₁
    let D := D₁ × D₂
    let fstL : D →L[ℝ] D₁ := ContinuousLinearMap.fst ℝ D₁ D₂
    have hA₁ : ContDiff ℝ CInf
        (fun p : JetVec E ((k + 1) + j) × (E.fib (k + 1)).carrier =>
          (jetProlong E k j (restrictJet (by omega) p.1, p.2.1)).compContinuousLinearMap
            (fun _ => fstL)) := by
      have hc : ContDiff ℝ CInf
          (ContinuousMultilinearMap.compContinuousLinearMapL (F := D₁)
            (fun _ : Fin j => fstL)) :=
        ContinuousLinearMap.contDiff _
      exact hc.comp ((jetProlong_contDiff E k j).comp
        (((restrictJet_contDiff (by omega)).comp contDiff_fst).prodMk
          (contDiff_fst.comp contDiff_snd)))
    have hF : ContDiff ℝ CInf
        (fun p : JetVec E ((k + 1) + j) × (E.fib (k + 1)).carrier =>
          fun i : Fin (j + 1) =>
            (continuousMultilinearCurryRightEquiv' ℝ i D₁ D₁
              (jetProlong E k (i + 1)
                (restrictJet (by omega) p.1, p.2.1))).compContinuousLinearMap
              (fun _ => fstL)) := by
      refine contDiff_pi.mpr fun i => ?_
      have hc : ContDiff ℝ CInf
          (ContinuousMultilinearMap.compContinuousLinearMapL (F := D₂)
            (fun _ : Fin i => fstL)) :=
        ContinuousLinearMap.contDiff _
      exact hc.comp ((continuousMultilinearCurryRightEquiv' ℝ i D₁ D₁).contDiff.comp
        ((jetProlong_contDiff E k (i + 1)).comp
          (((restrictJet_contDiff (by omega)).comp contDiff_fst).prodMk
            (contDiff_fst.comp contDiff_snd))))
    have hpt : ContDiff ℝ CInf
        (fun p : JetVec E ((k + 1) + j) × (E.fib (k + 1)).carrier =>
          (rebracket E k (0, p.2.1), p.2.2)) :=
      ((rebracket E k).contDiff.comp
        (contDiff_const.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd)
    have hG : ContDiff ℝ CInf
        (fun p : JetVec E ((k + 1) + j) × (E.fib (k + 1)).carrier =>
          fun i : Fin (j + 1) =>
            iteratedFDeriv ℝ i (Prod.snd : D → D₂) (rebracket E k (0, p.2.1), p.2.2)) := by
      refine contDiff_pi.mpr fun i => ?_
      exact (contDiff_snd.iteratedFDeriv_right (cinf_add_nat_le i)).comp hpt
    have hA₂ : ContDiff ℝ CInf
        (fun p : JetVec E ((k + 1) + j) × (E.fib (k + 1)).carrier =>
          bilinTaylor D D₂ D₂ D₂ (ContinuousLinearMap.compL ℝ D₁ D₁ D₁) j
            (fun i : Fin (j + 1) =>
              (continuousMultilinearCurryRightEquiv' ℝ i D₁ D₁
                (jetProlong E k (i + 1)
                  (restrictJet (by omega) p.1, p.2.1))).compContinuousLinearMap
                (fun _ => fstL),
             fun i : Fin (j + 1) =>
              iteratedFDeriv ℝ i (Prod.snd : D → D₂) (rebracket E k (0, p.2.1), p.2.2))) :=
      (bilinTaylor_contDiff D j D₂ D₂ D₂ (ContinuousLinearMap.compL ℝ D₁ D₁ D₁)).comp
        (hF.prodMk hG)
    let e := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => D) D₁ D₂
    have hprod : ContDiff ℝ CInf (fun p => e p) :=
      (IsBoundedLinearMap.mk ⟨e.map_add, e.map_smul⟩
        ⟨1, zero_lt_one, fun x => by rw [one_mul, e.norm_map]⟩).contDiff
    exact hprod.comp (hA₁.prodMk hA₂)

private lemma iteratedFDeriv_prolong_eq_jetProlong (E : NS) :
    ∀ (k j : ℕ) {U : Set E.carrier} (_ : IsOpen U) (_ : (0 : E.carrier) ∈ U)
      {f : E.carrier → E.carrier} (_ : ContDiffOn ℝ CInf f U) (s : (E.fib k).carrier),
      iteratedFDeriv ℝ j (prolong E k f) (E.join k 0 s) =
        jetProlong E k j (fun i => iteratedFDeriv ℝ i f 0, s)
  | 0, j, _, _, _, _, _, _ => rfl
  | k + 1, j, U, hU, h0, f, hf, ⟨s, T⟩ => by
    let D₁ := (E.pow k).carrier
    let D₂ := D₁ →L[ℝ] D₁
    let D := D₁ × D₂
    let fstL : D →L[ℝ] D₁ := ContinuousLinearMap.fst ℝ D₁ D₂
    let V := domBase E k U
    have hV : IsOpen V := isOpen_domBase hU k
    have hx : E.join k 0 s ∈ V := (mem_domBase_join E k U 0 s).mpr h0
    have hF_cd : ContDiffOn ℝ CInf (prolong E k f) V := prolong_contDiffOn hU hf k
    have hDF_cd : ContDiffOn ℝ CInf (fderiv ℝ (prolong E k f)) V :=
      hF_cd.fderiv_of_isOpen hV (cinf_add_nat_le 1)
    have hW : IsOpen (domBase E (k + 1) U) := isOpen_domBase hU (k + 1)
    have hw : (E.join k 0 s, T) ∈ domBase E (k + 1) U := hx
    have h1_cd : ContDiffOn ℝ CInf (fun w : D => prolong E k f w.1) (domBase E (k + 1) U) :=
      hF_cd.comp contDiffOn_fst (fun _ h => h)
    have h2_cd : ContDiffOn ℝ CInf
        (fun w : D => (ContinuousLinearMap.compL ℝ D₁ D₁ D₁)
          (fderiv ℝ (prolong E k f) w.1) w.2) (domBase E (k + 1) U) :=
      (hDF_cd.comp contDiffOn_fst (fun _ h => h)).clm_comp contDiffOn_snd
    change iteratedFDeriv ℝ j
      (fun w : D => (prolong E k f w.1,
        (ContinuousLinearMap.compL ℝ D₁ D₁ D₁) (fderiv ℝ (prolong E k f) w.1) w.2))
      (E.join k 0 s, T) = _
    rw [iteratedFDeriv_prodMk (h1_cd.contDiffAt (hW.mem_nhds hw))
      (h2_cd.contDiffAt (hW.mem_nhds hw)) (natCast_le_cinf j)]
    have hA₁ : iteratedFDeriv ℝ j (fun w : D => prolong E k f w.1) (E.join k 0 s, T) =
        (jetProlong E k j
          (restrictJet (by omega) (fun i : Fin ((k + 1) + j + 1) => iteratedFDeriv ℝ i f 0),
            s)).compContinuousLinearMap (fun _ => fstL) := by
      have hcomp := iteratedFDeriv_comp_clm_right_of_isOpen fstL hV hF_cd
        (x := (E.join k 0 s, T)) hx j
      change iteratedFDeriv ℝ j (prolong E k f ∘ ⇑fstL) (E.join k 0 s, T) = _
      rw [hcomp]
      change (iteratedFDeriv ℝ j (prolong E k f) (E.join k 0 s)).compContinuousLinearMap
        (fun _ => fstL) = _
      rw [iteratedFDeriv_prolong_eq_jetProlong E k j hU h0 hf s]
      exact congrArg (fun M => M.compContinuousLinearMap (fun _ => fstL))
        (congrArg (jetProlong E k j) (Prod.ext (funext fun _ => rfl) rfl))
    have hA₂ : iteratedFDeriv ℝ j
        (fun w : D => (ContinuousLinearMap.compL ℝ D₁ D₁ D₁)
          (fderiv ℝ (prolong E k f) w.1) w.2) (E.join k 0 s, T) =
        bilinTaylor D D₂ D₂ D₂ (ContinuousLinearMap.compL ℝ D₁ D₁ D₁) j
          (fun i : Fin (j + 1) =>
            (continuousMultilinearCurryRightEquiv' ℝ i D₁ D₁
              (jetProlong E k (i + 1)
                (restrictJet (by omega)
                  (fun r : Fin ((k + 1) + j + 1) => iteratedFDeriv ℝ r f 0), s))).compContinuousLinearMap
              (fun _ => fstL),
           fun i : Fin (j + 1) =>
            iteratedFDeriv ℝ i (Prod.snd : D → D₂) (rebracket E k (0, s), T)) := by
      have hbil := iteratedFDeriv_bilin D j (ContinuousLinearMap.compL ℝ D₁ D₁ D₁) hW
        (hDF_cd.comp contDiffOn_fst (fun _ h => h)) contDiffOn_snd hw
      refine hbil.trans ?_
      refine congrArg (bilinTaylor D D₂ D₂ D₂ (ContinuousLinearMap.compL ℝ D₁ D₁ D₁) j) ?_
      refine Prod.ext ?_ ?_
      · funext i
        have hcomp := iteratedFDeriv_comp_clm_right_of_isOpen fstL hV hDF_cd
          (x := (E.join k 0 s, T)) hx i
        change iteratedFDeriv ℝ i (fderiv ℝ (prolong E k f) ∘ ⇑fstL)
          (E.join k 0 s, T) = _
        rw [hcomp]
        change (iteratedFDeriv ℝ i (fderiv ℝ (prolong E k f)) (E.join k 0 s)).compContinuousLinearMap
          (fun _ => fstL) = _
        rw [← curryRight_iteratedFDeriv_succ (i : ℕ) (prolong E k f) (E.join k 0 s),
          iteratedFDeriv_prolong_eq_jetProlong E k (i + 1) hU h0 hf s]
        exact congrArg (fun M => (continuousMultilinearCurryRightEquiv' ℝ i D₁ D₁ M).compContinuousLinearMap
          (fun _ => fstL))
          (congrArg (jetProlong E k (i + 1)) (Prod.ext (funext fun _ => rfl) rfl))
      · funext i
        rw [rebracket_apply]
    rw [hA₁, hA₂]
    rfl

private def smoothAct (E : NS) (k : ℕ) :
    JetVec E k × (E.fib k).carrier → (E.fib k).carrier :=
  fun p =>
    ((rebracket E k).symm
      (continuousMultilinearCurryFin0 ℝ (E.pow k).carrier (E.pow k).carrier
        (jetProlong E k 0 (restrictJet (by omega) p.1, p.2)))).2

private lemma smoothAct_contDiff (E : NS) (k : ℕ) : ContDiff ℝ CInf (smoothAct E k) :=
  contDiff_snd.comp ((rebracket E k).symm.contDiff.comp
    ((continuousMultilinearCurryFin0 ℝ (E.pow k).carrier (E.pow k).carrier).contDiff.comp
      ((jetProlong_contDiff E k 0).comp
        (((restrictJet_contDiff (by omega)).comp contDiff_fst).prodMk contDiff_snd))))

private lemma prolong_join_zero_eq (E : NS) (k : ℕ) {U : Set E.carrier}
    (hU : IsOpen U) (h0 : (0 : E.carrier) ∈ U)
    {f : E.carrier → E.carrier} (hf : ContDiffOn ℝ CInf f U) (s : (E.fib k).carrier) :
    prolong E k f (E.join k 0 s) =
      continuousMultilinearCurryFin0 ℝ (E.pow k).carrier (E.pow k).carrier
        (jetProlong E k 0 (fun i : Fin (k + 0 + 1) => iteratedFDeriv ℝ i f 0, s)) := by
  rw [← iteratedFDeriv_prolong_eq_jetProlong E k 0 hU h0 hf s]
  exact (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := prolong E k f) (x := E.join k 0 s) 0).symm

private lemma prolong_join_zero_snd_eq_smoothAct (E : NS) (k : ℕ) {U : Set E.carrier}
    (hU : IsOpen U) (h0 : (0 : E.carrier) ∈ U)
    {f : E.carrier → E.carrier} (hf : ContDiffOn ℝ CInf f U) (s : (E.fib k).carrier) :
    ((rebracket E k).symm (prolong E k f (E.join k 0 s))).2 =
      smoothAct E k (fun i => iteratedFDeriv ℝ i f 0, s) := by
  rw [prolong_join_zero_eq E k hU h0 hf s]
  rfl

/-! ### Section 5: `LocParam` / `LocDiff` local coordinate properties -/

private lemma locParam_chart_data {E : NS} {M : Mfd.{u} E} (φ : LocParam M)
    (c : atlas E.carrier M.carrier) (h0 : φ.toFun 0 ∈ c.1.source) :
    let U := φ.toFun.source ∩ φ.toFun ⁻¹' c.1.source
    IsOpen U ∧ (0 : E.carrier) ∈ U ∧
      ContDiffOn ℝ CInf (c.1 ∘ φ.toFun) U ∧
      ∀ y ∈ U, (fderiv ℝ (c.1 ∘ φ.toFun) y).IsInvertible := by
  let U := φ.toFun.source ∩ φ.toFun ⁻¹' c.1.source
  let V := c.1.target ∩ c.1.symm ⁻¹' φ.toFun.target
  have hU : IsOpen U := φ.toFun.isOpen_inter_preimage c.1.open_source
  have hV : IsOpen V := c.1.isOpen_inter_preimage_symm φ.toFun.open_target
  have h0U : (0 : E.carrier) ∈ U := ⟨φ.zero_mem, h0⟩
  have hτ : ContDiffOn ℝ CInf (c.1 ∘ φ.toFun) U := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas c.2)).comp
      (φ.smooth.mono inter_subset_left) inter_subset_right
  have hτ_inv : ContDiffOn ℝ CInf (φ.toFun.symm ∘ c.1.symm) V := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact φ.smooth_symm.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas c.2)).mono
        inter_subset_left)
      inter_subset_right
  refine ⟨hU, h0U, hτ, fun y hy => ?_⟩
  have hτy : (c.1 ∘ φ.toFun) y ∈ V :=
    ⟨c.1.map_source hy.2, by
      change c.1.symm (c.1 (φ.toFun y)) ∈ φ.toFun.target
      rw [c.1.left_inv hy.2]
      exact φ.toFun.map_source hy.1⟩
  have hd1 : DifferentiableAt ℝ (c.1 ∘ φ.toFun) y :=
    (hτ.differentiableOn cinf_ne_zero).differentiableAt (hU.mem_nhds hy)
  have hd2 : DifferentiableAt ℝ (φ.toFun.symm ∘ c.1.symm) ((c.1 ∘ φ.toFun) y) :=
    (hτ_inv.differentiableOn cinf_ne_zero).differentiableAt (hV.mem_nhds hτy)
  have hleft : (φ.toFun.symm ∘ c.1.symm) ∘ (c.1 ∘ φ.toFun) =ᶠ[nhds y] id := by
    refine Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => ?_
    change φ.toFun.symm (c.1.symm (c.1 (φ.toFun z))) = z
    rw [c.1.left_inv hz.2, φ.toFun.left_inv hz.1]
  have hright : (c.1 ∘ φ.toFun) ∘ (φ.toFun.symm ∘ c.1.symm) =ᶠ[nhds ((c.1 ∘ φ.toFun) y)] id := by
    refine Filter.eventually_of_mem (hV.mem_nhds hτy) fun w hw => ?_
    change c.1 (φ.toFun (φ.toFun.symm (c.1.symm w))) = w
    rw [φ.toFun.right_inv hw.2, c.1.right_inv hw.1]
  have hc1 : fderiv ℝ (φ.toFun.symm ∘ c.1.symm) ((c.1 ∘ φ.toFun) y) ∘L
      fderiv ℝ (c.1 ∘ φ.toFun) y = ContinuousLinearMap.id ℝ E.carrier := by
    rw [← fderiv_comp y hd2 hd1, hleft.fderiv_eq, fderiv_id]
  have hc2 : fderiv ℝ (c.1 ∘ φ.toFun) y ∘L
      fderiv ℝ (φ.toFun.symm ∘ c.1.symm) ((c.1 ∘ φ.toFun) y) =
      ContinuousLinearMap.id ℝ E.carrier := by
    have hpt : (φ.toFun.symm ∘ c.1.symm) ((c.1 ∘ φ.toFun) y) = y := by
      change φ.toFun.symm (c.1.symm (c.1 (φ.toFun y))) = y
      rw [c.1.left_inv hy.2, φ.toFun.left_inv hy.1]
    have hd1' : DifferentiableAt ℝ (c.1 ∘ φ.toFun)
        ((φ.toFun.symm ∘ c.1.symm) ((c.1 ∘ φ.toFun) y)) := by
      rwa [hpt]
    have hcomp := fderiv_comp ((c.1 ∘ φ.toFun) y) hd1' hd2
    rw [hpt] at hcomp
    rw [← hcomp, hright.fderiv_eq, fderiv_id]
  exact ContinuousLinearMap.IsInvertible.of_inverse hc2 hc1

private lemma locParam_map_chart {E : NS} {M : Mfd.{u} E} (φ : LocParam M)
    (c : atlas E.carrier M.carrier) (h0 : φ.toFun 0 ∈ c.1.source) (k : ℕ) (s : E.S k) :
    Mfd.map (M := E.self) (M' := M) φ.toFun k (E.pt k s) ∈ (M.chart c k).1.source ∧
    (M.chart c k).1 (Mfd.map (M := E.self) (M' := M) φ.toFun k (E.pt k s)) =
      prolong E k (c.1 ∘ φ.toFun) (E.join k 0 s.1) := by
  obtain ⟨hU, h0U, hτ, hτ_inv⟩ := locParam_chart_data φ c h0
  have hres := chart_map_eq_prolong (stdChart E) c hU (subset_univ _)
    (fun y hy => hy.2) hτ hτ_inv k (E.pt k s) (pt_mem_stdSource E k s)
    (by rw [stdChart_pt, mem_domBase_join]; exact h0U)
  rw [stdChart_pt] at hres
  exact hres

private lemma locDiff_contDiffOn {E : NS} (g : LocDiff E) :
    ContDiffOn ℝ CInf (g.1.toFun : E.carrier → E.carrier) g.1.toFun.source :=
  contMDiffOn_iff_contDiffOn.mp g.1.smooth

private lemma locDiff_contDiffAt_zero {E : NS} (g : LocDiff E) :
    ContDiffAt ℝ CInf (g.1.toFun : E.carrier → E.carrier) 0 :=
  (locDiff_contDiffOn g).contDiffAt (g.1.toFun.open_source.mem_nhds g.1.zero_mem)

private lemma locDiff_jet_eq_iff {E : NS} {k : ℕ} (g h : LocDiff E) :
    g.jet k = h.jet k ↔
      ∀ i ≤ k, iteratedFDeriv ℝ i (g.1.toFun : E.carrier → E.carrier) 0 =
        iteratedFDeriv ℝ i (h.1.toFun : E.carrier → E.carrier) 0 := by
  have hc : (chartAt E.carrier (g.1.toFun 0) : E.carrier → E.carrier) = id := by
    rw [chartAt_self_eq]
    rfl
  constructor
  · intro hq
    have hr := Quotient.exact hq
    intro i hi
    have h1 := hr.2 i hi
    simpa only [hc, Function.id_comp] using h1
  · intro hder
    apply Quotient.sound
    refine ⟨g.2.trans h.2.symm, fun i hi => ?_⟩
    simpa only [hc, Function.id_comp] using hder i hi

private lemma taylorComp_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q₁ q₂ p₁ p₂ : FormalMultilinearSeries ℝ E E} {n : ℕ}
    (hq : ∀ r ≤ n, q₁ r = q₂ r) (hp : ∀ r ≤ n, p₁ r = p₂ r) :
    q₁.taylorComp p₁ n = q₂.taylorComp p₂ n := by
  simp only [FormalMultilinearSeries.taylorComp]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition]
  rw [hq _ c.length_le]
  exact congrArg (c.compAlongOrderedFinpartition (q₂ c.length))
    (funext fun m => hp _ (c.partSize_le m))

private lemma locDiff_comp_congr {E : NS} {k : ℕ} {g₁ g₂ h₁ h₂ : LocDiff E}
    (hg : g₁.jet k = g₂.jet k) (hh : h₁.jet k = h₂.jet k) :
    (g₁.comp h₁).jet k = (g₂.comp h₂).jet k := by
  rw [locDiff_jet_eq_iff] at hg hh ⊢
  intro i hi
  have hcd_g1 : ContDiffAt ℝ CInf (g₁.1.toFun : E.carrier → E.carrier) (h₁.1.toFun 0) := by
    rw [h₁.2]; exact locDiff_contDiffAt_zero g₁
  have hcd_g2 : ContDiffAt ℝ CInf (g₂.1.toFun : E.carrier → E.carrier) (h₂.1.toFun 0) := by
    rw [h₂.2]; exact locDiff_contDiffAt_zero g₂
  change iteratedFDeriv ℝ i (g₁.1.toFun ∘ h₁.1.toFun) 0 =
    iteratedFDeriv ℝ i (g₂.1.toFun ∘ h₂.1.toFun) 0
  rw [iteratedFDeriv_comp hcd_g1 (locDiff_contDiffAt_zero h₁) (natCast_le_cinf i),
      iteratedFDeriv_comp hcd_g2 (locDiff_contDiffAt_zero h₂) (natCast_le_cinf i),
      h₁.2, h₂.2]
  exact taylorComp_congr
    (fun r hr => hg r (le_trans hr hi))
    (fun r hr => hh r (le_trans hr hi))

/-! ### Section 6: Group structure on `JetGroup E k` and action on `E.S k` -/

private def idLocDiff (E : NS) : LocDiff E :=
  ⟨{ toFun := OpenPartialHomeomorph.refl E.carrier
     zero_mem := trivial
     smooth := contMDiffOn_id
     smooth_symm := contMDiffOn_id }, rfl⟩

private def invLocDiff {E : NS} (g : LocDiff E) : LocDiff E :=
  ⟨{ toFun := g.1.toFun.symm
     zero_mem := by
       have hm := g.1.toFun.map_source g.1.zero_mem
       rwa [g.2] at hm
     smooth := g.1.smooth_symm
     smooth_symm := by simpa using g.1.smooth },
   by
     have hl := g.1.toFun.left_inv g.1.zero_mem
     rwa [g.2] at hl⟩

private lemma locDiff_comp_assoc {E : NS} (k : ℕ) (a b c : LocDiff E) :
    ((a.comp b).comp c).jet k = (a.comp (b.comp c)).jet k := by
  rw [locDiff_jet_eq_iff]
  intro i _
  rfl

private lemma locDiff_one_comp {E : NS} (k : ℕ) (g : LocDiff E) :
    ((idLocDiff E).comp g).jet k = g.jet k := by
  rw [locDiff_jet_eq_iff]
  intro i _
  rfl

private lemma locDiff_comp_one {E : NS} (k : ℕ) (g : LocDiff E) :
    (g.comp (idLocDiff E)).jet k = g.jet k := by
  rw [locDiff_jet_eq_iff]
  intro i _
  rfl

private lemma locDiff_inv_comp {E : NS} (k : ℕ) (g : LocDiff E) :
    ((invLocDiff g).comp g).jet k = (idLocDiff E).jet k := by
  rw [locDiff_jet_eq_iff]
  intro i _
  have heq : (((invLocDiff g).comp g).1.toFun : E.carrier → E.carrier) =ᶠ[nhds 0]
      ((idLocDiff E).1.toFun : E.carrier → E.carrier) :=
    Filter.eventually_of_mem (g.1.toFun.open_source.mem_nhds g.1.zero_mem) fun z hz =>
      g.1.toFun.left_inv hz
  exact (heq.iteratedFDeriv ℝ i).eq_of_nhds

private lemma locDiff_comp_inv {E : NS} (k : ℕ) (g : LocDiff E) :
    (g.comp (invLocDiff g)).jet k = (idLocDiff E).jet k := by
  rw [locDiff_jet_eq_iff]
  intro i _
  have h0t : (0 : E.carrier) ∈ g.1.toFun.target := by
    have hm := g.1.toFun.map_source g.1.zero_mem
    rwa [g.2] at hm
  have heq : ((g.comp (invLocDiff g)).1.toFun : E.carrier → E.carrier) =ᶠ[nhds 0]
      ((idLocDiff E).1.toFun : E.carrier → E.carrier) :=
    Filter.eventually_of_mem (g.1.toFun.open_target.mem_nhds h0t) fun z hz =>
      g.1.toFun.right_inv hz
  exact (heq.iteratedFDeriv ℝ i).eq_of_nhds

private def jetMul (E : NS) (k : ℕ) : JetGroup E k → JetGroup E k → JetGroup E k :=
  Quotient.lift₂ (fun g h : LocDiff E => (g.comp h).jet k)
    (fun _ _ _ _ hg hh =>
      locDiff_comp_congr (Quotient.sound hg) (Quotient.sound hh))

private lemma jetMul_assoc (E : NS) (k : ℕ) (a b c : JetGroup E k) :
    jetMul E k (jetMul E k a b) c = jetMul E k a (jetMul E k b c) := by
  refine Quotient.inductionOn₃ a b c fun g h l => locDiff_comp_assoc k g h l

private lemma jetMul_one_left (E : NS) (k : ℕ) (a : JetGroup E k) :
    jetMul E k ((idLocDiff E).jet k) a = a :=
  Quotient.inductionOn a fun g => locDiff_one_comp k g

private lemma jetMul_one_right (E : NS) (k : ℕ) (a : JetGroup E k) :
    jetMul E k a ((idLocDiff E).jet k) = a :=
  Quotient.inductionOn a fun g => locDiff_comp_one k g

private def jetInv (E : NS) (k : ℕ) : JetGroup E k → JetGroup E k :=
  Quotient.lift (fun g : LocDiff E => (invLocDiff g).jet k) fun (g₁ g₂ : LocDiff E) h => by
    have hq : LocDiff.jet k g₁ = LocDiff.jet k g₂ := Quotient.sound h
    calc (invLocDiff g₁).jet k
        = jetMul E k ((invLocDiff g₁).jet k) ((idLocDiff E).jet k) :=
          (jetMul_one_right E k _).symm
      _ = jetMul E k ((invLocDiff g₁).jet k)
            (jetMul E k (LocDiff.jet k g₂) ((invLocDiff g₂).jet k)) := by
          rw [← locDiff_comp_inv k g₂]; rfl
      _ = jetMul E k (jetMul E k ((invLocDiff g₁).jet k) (LocDiff.jet k g₁))
            ((invLocDiff g₂).jet k) := by
          rw [← hq, ← jetMul_assoc]
      _ = jetMul E k ((idLocDiff E).jet k) ((invLocDiff g₂).jet k) := by
          change jetMul E k (((invLocDiff g₁).comp g₁).jet k) _ = _
          rw [locDiff_inv_comp k g₁]
      _ = (invLocDiff g₂).jet k := jetMul_one_left E k _

private def jetGroupInst (E : NS) (k : ℕ) : Group (JetGroup E k) where
  mul := jetMul E k
  mul_assoc := jetMul_assoc E k
  one := (idLocDiff E).jet k
  one_mul := jetMul_one_left E k
  mul_one := jetMul_one_right E k
  inv := jetInv E k
  inv_mul_cancel a := Quotient.inductionOn a fun g => locDiff_inv_comp k g

private def locDiffAct (E : NS) (k : ℕ) (g : LocDiff E) (s : E.S k) : E.S k :=
  ⟨((rebracket E k).symm (prolong E k g.1.toFun (E.join k 0 s.1))).2, by
    obtain ⟨hU, h0U, hτ, hτ_inv⟩ := locParam_chart_data g.1 (stdChart E) trivial
    exact prolong_mem_S hU hτ hτ_inv k (E.join k 0 s.1)
      ((mem_domBase_join E k _ 0 s.1).mpr h0U)
      (by rw [← rebracket_apply, (rebracket E k).symm_apply_apply]; exact s.2)⟩

private lemma locDiffAct_congr (E : NS) (k : ℕ) {g h : LocDiff E} (hgh : g.jet k = h.jet k)
    (s : E.S k) :
    locDiffAct E k g s = locDiffAct E k h s := by
  rw [locDiff_jet_eq_iff] at hgh
  apply Subtype.ext
  change ((rebracket E k).symm (prolong E k g.1.toFun (E.join k 0 s.1))).2 =
    ((rebracket E k).symm (prolong E k h.1.toFun (E.join k 0 s.1))).2
  rw [prolong_join_zero_snd_eq_smoothAct E k g.1.toFun.open_source g.1.zero_mem
        (locDiff_contDiffOn g) s.1,
      prolong_join_zero_snd_eq_smoothAct E k h.1.toFun.open_source h.1.zero_mem
        (locDiff_contDiffOn h) s.1]
  refine congrArg (smoothAct E k) (Prod.ext (funext fun i => ?_) rfl)
  exact hgh i (Nat.lt_succ_iff.mp i.2)

private def jetSmul (E : NS) (k : ℕ) : JetGroup E k → E.S k → E.S k :=
  fun a s => Quotient.liftOn a (fun g => locDiffAct E k g s)
    (fun _ _ h => locDiffAct_congr E k (Quotient.sound h) s)

private lemma join_locDiffAct (E : NS) (k : ℕ) (g : LocDiff E) (s : E.S k) :
    E.join k 0 (locDiffAct E k g s).1 = prolong E k g.1.toFun (E.join k 0 s.1) := by
  rw [← rebracket_apply]
  have h1 : ((rebracket E k).symm (prolong E k g.1.toFun (E.join k 0 s.1))).1 = 0 := by
    rw [rebracket_symm_prolong_fst, ← rebracket_apply, (rebracket E k).symm_apply_apply]
    exact g.2
  have hpair : (0, (locDiffAct E k g s).1) =
      (rebracket E k).symm (prolong E k g.1.toFun (E.join k 0 s.1)) :=
    Prod.ext h1.symm rfl
  rw [hpair, (rebracket E k).apply_symm_apply]

private def jetActionInst (E : NS) (k : ℕ) :
    @MulAction (JetGroup E k) (E.S k) (jetGroupInst E k).toMonoid :=
  letI : Group (JetGroup E k) := jetGroupInst E k
  { smul := jetSmul E k
    one_smul := fun s => by
      apply Subtype.ext
      change ((rebracket E k).symm (prolong E k id (E.join k 0 s.1))).2 = s.1
      rw [prolong_id, ← rebracket_apply, (rebracket E k).symm_apply_apply]
    mul_smul := fun a b s => by
      refine Quotient.inductionOn₂ a b fun (g h : LocDiff E) => ?_
      apply Subtype.ext
      change ((rebracket E k).symm
        (prolong E k (g.1.toFun ∘ h.1.toFun) (E.join k 0 s.1))).2 =
        ((rebracket E k).symm (prolong E k g.1.toFun (E.join k 0 (locDiffAct E k h s).1))).2
      rw [join_locDiffAct E k h s]
      let U := h.1.toFun.source ∩ h.1.toFun ⁻¹' g.1.toFun.source
      have hU : IsOpen U := h.1.toFun.isOpen_inter_preimage g.1.toFun.open_source
      have h0U : (0 : E.carrier) ∈ U := ⟨h.1.zero_mem, by
        change h.1.toFun 0 ∈ g.1.toFun.source; rw [h.2]; exact g.1.zero_mem⟩
      rw [prolong_comp E k hU g.1.toFun.open_source
        ((locDiff_contDiffOn h).mono inter_subset_left) (locDiff_contDiffOn g)
        inter_subset_right ((mem_domBase_join E k U 0 s.1).mpr h0U)] }

private lemma pt_jetSmul (E : NS) (k : ℕ) (g : LocDiff E) (s : E.S k) :
    E.pt k (jetSmul E k (g.jet k) s) =
      Mfd.map (M := E.self) (M' := E.self) g.1.toFun k (E.pt k s) := by
  have hmap := locParam_map_chart g.1 (stdChart E) trivial k s
  have h1 : (E.self.chart (stdChart E) k).1 (E.pt k (jetSmul E k (g.jet k) s)) =
      (E.self.chart (stdChart E) k).1
        (Mfd.map (M := E.self) (M' := E.self) g.1.toFun k (E.pt k s)) := by
    rw [stdChart_pt, hmap.2]
    exact join_locDiffAct E k g s
  have hleft1 := (E.self.chart (stdChart E) k).1.left_inv
    (pt_mem_stdSource E k (jetSmul E k (g.jet k) s))
  have hleft2 := (E.self.chart (stdChart E) k).1.left_inv hmap.1
  rw [← hleft1, ← hleft2, h1]

/-! ### Section 7: The isomorphism `Φ` and trivialisations `Ψ` -/

private lemma locParam_map_congr {E : NS} {M : Mfd.{u} E} {k : ℕ} {φ ψ : LocParam M}
    (h : (LocParam.jetSetoid k M).r φ ψ) (s : E.S k) :
    Mfd.map (M := E.self) (M' := M) φ.toFun k (E.pt k s) =
      Mfd.map (M := E.self) (M' := M) ψ.toFun k (E.pt k s) := by
  let c : atlas E.carrier M.carrier :=
    ⟨chartAt E.carrier (φ.toFun 0), chart_mem_atlas E.carrier (φ.toFun 0)⟩
  have h0φ : φ.toFun 0 ∈ c.1.source := mem_chart_source E.carrier (φ.toFun 0)
  have h0ψ : ψ.toFun 0 ∈ c.1.source := by rw [← h.1]; exact h0φ
  have hmφ := locParam_map_chart φ c h0φ k s
  have hmψ := locParam_map_chart ψ c h0ψ k s
  obtain ⟨hUφ, h0Uφ, hτφ, _⟩ := locParam_chart_data φ c h0φ
  obtain ⟨hUψ, h0Uψ, hτψ, _⟩ := locParam_chart_data ψ c h0ψ
  have hcharts : (M.chart c k).1 (Mfd.map (M := E.self) (M' := M) φ.toFun k (E.pt k s)) =
      (M.chart c k).1 (Mfd.map (M := E.self) (M' := M) ψ.toFun k (E.pt k s)) := by
    rw [hmφ.2, hmψ.2,
      prolong_join_zero_eq E k hUφ h0Uφ hτφ s.1,
      prolong_join_zero_eq E k hUψ h0Uψ hτψ s.1]
    refine congrArg (continuousMultilinearCurryFin0 ℝ (E.pow k).carrier (E.pow k).carrier)
      (congrArg (jetProlong E k 0) (Prod.ext (funext fun i => ?_) rfl))
    exact h.2 i (Nat.lt_succ_iff.mp i.2)
  rw [← (M.chart c k).1.left_inv hmφ.1, ← (M.chart c k).1.left_inv hmψ.1, hcharts]

private def assocMap {E : NS} (M : Mfd.{u} E) (k : ℕ) :
    JetFrame k M × E.S k → (M.iter k).carrier :=
  fun p => Quotient.liftOn p.1
    (fun φ => Mfd.map (M := E.self) (M' := M) φ.toFun k (E.pt k p.2))
    (fun _ _ h => locParam_map_congr h p.2)

private lemma assocMap_base {E : NS} (M : Mfd.{u} E) (k : ℕ) (φ : LocParam M) (s : E.S k) :
    M.base k (assocMap M k (φ.jet k, s)) = φ.toFun 0 := by
  let c : atlas E.carrier M.carrier :=
    ⟨chartAt E.carrier (φ.toFun 0), chart_mem_atlas E.carrier (φ.toFun 0)⟩
  have h0 : φ.toFun 0 ∈ c.1.source := mem_chart_source E.carrier (φ.toFun 0)
  have hm := locParam_map_chart φ c h0 k s
  change M.base k (Mfd.map (M := E.self) (M' := M) φ.toFun k (E.pt k s)) = φ.toFun 0
  rw [← (M.chart c k).1.left_inv hm.1, hm.2, base_chart_symm,
    rebracket_symm_prolong_fst, ← rebracket_apply, (rebracket E k).symm_apply_apply]
  exact c.1.left_inv h0

private lemma assocMap_comp {E : NS} (M : Mfd.{u} E) (k : ℕ) (φ : LocParam M) (g : LocDiff E)
    (s : E.S k) :
    assocMap M k ((φ.comp g).jet k, s) = assocMap M k (φ.jet k, jetSmul E k (g.jet k) s) := by
  let c : atlas E.carrier M.carrier :=
    ⟨chartAt E.carrier (φ.toFun 0), chart_mem_atlas E.carrier (φ.toFun 0)⟩
  have h0φ : φ.toFun 0 ∈ c.1.source := mem_chart_source E.carrier (φ.toFun 0)
  have h0comp : (φ.comp g).toFun 0 ∈ c.1.source := by
    change φ.toFun (g.1.toFun 0) ∈ c.1.source
    rw [g.2]
    exact h0φ
  have hm1 := locParam_map_chart (φ.comp g) c h0comp k s
  have hm2 := locParam_map_chart φ c h0φ k (jetSmul E k (g.jet k) s)
  obtain ⟨hUφ, h0Uφ, hτφ, _⟩ := locParam_chart_data φ c h0φ
  let Uφ := φ.toFun.source ∩ φ.toFun ⁻¹' c.1.source
  let Ug := g.1.toFun.source ∩ g.1.toFun ⁻¹' Uφ
  have hUg : IsOpen Ug := g.1.toFun.isOpen_inter_preimage hUφ
  have h0Ug : (0 : E.carrier) ∈ Ug := ⟨g.1.zero_mem, by
    change g.1.toFun 0 ∈ Uφ; rw [g.2]; exact h0Uφ⟩
  have hcharts :
      (M.chart c k).1 (Mfd.map (M := E.self) (M' := M) (φ.comp g).toFun k (E.pt k s)) =
      (M.chart c k).1
        (Mfd.map (M := E.self) (M' := M) φ.toFun k (E.pt k (jetSmul E k (g.jet k) s))) := by
    rw [hm1.2, hm2.2]
    change prolong E k ((c.1 ∘ φ.toFun) ∘ g.1.toFun) (E.join k 0 s.1) =
      prolong E k (c.1 ∘ φ.toFun) (E.join k 0 (locDiffAct E k g s).1)
    rw [join_locDiffAct]
    exact prolong_comp E k hUg hUφ ((locDiff_contDiffOn g).mono inter_subset_left) hτφ
      inter_subset_right ((mem_domBase_join E k Ug 0 s.1).mpr h0Ug)
  change Mfd.map (M := E.self) (M' := M) (φ.comp g).toFun k (E.pt k s) =
    Mfd.map (M := E.self) (M' := M) φ.toFun k (E.pt k (jetSmul E k (g.jet k) s))
  rw [← (M.chart c k).1.left_inv hm1.1, ← (M.chart c k).1.left_inv hm2.1, hcharts]

private lemma assocMap_snd_injective {E : NS} (M : Mfd.{u} E) (k : ℕ) (φ : LocParam M)
    {s₁ s₂ : E.S k} (h : assocMap M k (φ.jet k, s₁) = assocMap M k (φ.jet k, s₂)) :
    s₁ = s₂ := by
  let c : atlas E.carrier M.carrier :=
    ⟨chartAt E.carrier (φ.toFun 0), chart_mem_atlas E.carrier (φ.toFun 0)⟩
  have h0 : φ.toFun 0 ∈ c.1.source := mem_chart_source E.carrier (φ.toFun 0)
  have hm1 := locParam_map_chart φ c h0 k s₁
  have hm2 := locParam_map_chart φ c h0 k s₂
  have hprol : prolong E k (c.1 ∘ φ.toFun) (E.join k 0 s₁.1) =
      prolong E k (c.1 ∘ φ.toFun) (E.join k 0 s₂.1) := by
    rw [← hm1.2, ← hm2.2]
    exact congrArg (M.chart c k).1 h
  let U := φ.toFun.source ∩ φ.toFun ⁻¹' c.1.source
  let V := c.1.target ∩ c.1.symm ⁻¹' φ.toFun.target
  have hU : IsOpen U := φ.toFun.isOpen_inter_preimage c.1.open_source
  have hV : IsOpen V := c.1.isOpen_inter_preimage_symm φ.toFun.open_target
  have h0U : (0 : E.carrier) ∈ U := ⟨φ.zero_mem, h0⟩
  have hτ : ContDiffOn ℝ CInf (c.1 ∘ φ.toFun) U := (locParam_chart_data φ c h0).2.2.1
  have hτ_inv : ContDiffOn ℝ CInf (φ.toFun.symm ∘ c.1.symm) V := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact φ.smooth_symm.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas c.2)).mono
        inter_subset_left)
      inter_subset_right
  have hUV : MapsTo (c.1 ∘ φ.toFun) U V := fun y hy =>
    ⟨c.1.map_source hy.2, by
      change c.1.symm (c.1 (φ.toFun y)) ∈ φ.toFun.target
      rw [c.1.left_inv hy.2]
      exact φ.toFun.map_source hy.1⟩
  have hleft : EqOn ((φ.toFun.symm ∘ c.1.symm) ∘ (c.1 ∘ φ.toFun)) id U := fun y hy => by
    change φ.toFun.symm (c.1.symm (c.1 (φ.toFun y))) = y
    rw [c.1.left_inv hy.2, φ.toFun.left_inv hy.1]
  have hinv_eq : ∀ s : E.S k,
      prolong E k (φ.toFun.symm ∘ c.1.symm) (prolong E k (c.1 ∘ φ.toFun) (E.join k 0 s.1)) =
        E.join k 0 s.1 := fun s => by
    have hw : E.join k 0 s.1 ∈ domBase E k U := (mem_domBase_join E k U 0 s.1).mpr h0U
    rw [← prolong_comp E k hU hV hτ hτ_inv hUV hw,
      prolong_congr_nhds E k hU hleft hw, prolong_id]
  have hjoin : E.join k 0 s₁.1 = E.join k 0 s₂.1 := by
    rw [← hinv_eq s₁, ← hinv_eq s₂, hprol]
  rw [← rebracket_apply, ← rebracket_apply] at hjoin
  have hs := congrArg (fun w => ((rebracket E k).symm w).2) hjoin
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hs
  exact Subtype.ext hs

private def chartTriv {E : NS} (M : Mfd.{u} E) (k : ℕ) (c : atlas E.carrier M.carrier) :
    OpenPartialHomeomorph (E.carrier × (E.fib k).carrier) (M.iter k).carrier :=
  ((rebracket E k).toHomeomorph.toOpenPartialHomeomorph).trans (M.chart c k).1.symm

private lemma chartTriv_source {E : NS} (M : Mfd.{u} E) (k : ℕ) (c : atlas E.carrier M.carrier) :
    (chartTriv M k c).source = c.1.target ×ˢ E.S k := by
  ext ⟨y, s⟩
  simp only [chartTriv, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_univ, true_and, mem_preimage, mem_prod]
  change rebracket E k (y, s) ∈ (M.chart c k).1.target ↔ y ∈ c.1.target ∧ s ∈ E.S k
  rw [rebracket_apply, chart_target_join]

private lemma chartTriv_target {E : NS} (M : Mfd.{u} E) (k : ℕ) (c : atlas E.carrier M.carrier) :
    (chartTriv M k c).target = M.base k ⁻¹' c.1.source := by
  ext p
  simp only [chartTriv, OpenPartialHomeomorph.trans_target,
    Homeomorph.toOpenPartialHomeomorph_target, OpenPartialHomeomorph.symm_target,
    mem_inter_iff, preimage_univ, inter_univ]
  exact Set.ext_iff.mp (chart_source M c k) p

private lemma chartTriv_smooth {E : NS} (M : Mfd.{u} E) (k : ℕ) (c : atlas E.carrier M.carrier) :
    ContMDiffOn (IMod (E.carrier × (E.fib k).carrier)) (IMod (E.pow k).carrier) CInf
      (chartTriv M k c) (chartTriv M k c).source := by
  have h1 : ContMDiff (IMod (E.carrier × (E.fib k).carrier)) (IMod (E.pow k).carrier) CInf
      (rebracket E k) :=
    (rebracket E k).contDiff.contMDiff
  have h2 : ContMDiffOn (IMod (E.pow k).carrier) (IMod (E.pow k).carrier) CInf
      (M.chart c k).1.symm (M.chart c k).1.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (M.chart c k).2)
  exact h2.comp h1.contMDiffOn fun p hp => hp.2

private lemma chartTriv_smooth_symm {E : NS} (M : Mfd.{u} E) (k : ℕ)
    (c : atlas E.carrier M.carrier) :
    ContMDiffOn (IMod (E.pow k).carrier) (IMod (E.carrier × (E.fib k).carrier)) CInf
      (chartTriv M k c).symm (chartTriv M k c).target := by
  have h1 : ContMDiff (IMod (E.pow k).carrier) (IMod (E.carrier × (E.fib k).carrier)) CInf
      (rebracket E k).symm :=
    (rebracket E k).symm.contDiff.contMDiff
  have h2 : ContMDiffOn (IMod (E.pow k).carrier) (IMod (E.pow k).carrier) CInf
      (M.chart c k).1 (M.chart c k).1.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (M.chart c k).2)
  exact h1.comp_contMDiffOn (h2.mono fun p hp => hp.1)

private lemma chartTriv_eq_assocMap {E : NS} (M : Mfd.{u} E) (k : ℕ)
    (c : atlas E.carrier M.carrier) (y : E.carrier) (hy : y ∈ c.1.target) (s : E.S k) :
    chartTriv M k c (y, s.1) = assocMap M k ((LocParam.ofChart c y hy).jet k, s) := by
  let φ := LocParam.ofChart c y hy
  have h0 : φ.toFun 0 ∈ c.1.source := by
    change c.1.symm (y + 0) ∈ c.1.source
    rw [add_zero]
    exact c.1.map_target hy
  have hm := locParam_map_chart φ c h0 k s
  let U : Set E.carrier := (fun v : E.carrier => y + v) ⁻¹' c.1.target
  have hU : IsOpen U := c.1.open_target.preimage (continuous_const.add continuous_id)
  have h0U : (0 : E.carrier) ∈ U := by simpa [U] using hy
  have heq : EqOn (c.1 ∘ φ.toFun) (fun v => y + v) U := fun v hv => by
    change c.1 (c.1.symm (y + v)) = y + v
    exact c.1.right_inv hv
  have hprol : prolong E k (c.1 ∘ φ.toFun) (E.join k 0 s.1) = E.join k y s.1 := by
    rw [prolong_congr_nhds E k hU heq ((mem_domBase_join E k U 0 s.1).mpr h0U),
      prolong_add_left, ← rebracket_apply, ← (rebracket E k).map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add, rebracket_apply]
  have hmem_t : E.join k y s.1 ∈ (M.chart c k).1.target :=
    (chart_target_join M c k y s.1).mpr ⟨hy, s.2⟩
  have htriv_src : chartTriv M k c (y, s.1) ∈ (M.chart c k).1.source :=
    (M.chart c k).1.map_target (by change rebracket E k (y, s.1) ∈ _; rw [rebracket_apply]; exact hmem_t)
  have hcharts : (M.chart c k).1 (chartTriv M k c (y, s.1)) =
      (M.chart c k).1 (Mfd.map (M := E.self) (M' := M) φ.toFun k (E.pt k s)) := by
    rw [hm.2, hprol]
    change (M.chart c k).1 ((M.chart c k).1.symm (rebracket E k (y, s.1))) = E.join k y s.1
    rw [rebracket_apply, (M.chart c k).1.right_inv hmem_t]
  change chartTriv M k c (y, s.1) = Mfd.map (M := E.self) (M' := M) φ.toFun k (E.pt k s)
  rw [← (M.chart c k).1.left_inv htriv_src, ← (M.chart c k).1.left_inv hm.1, hcharts]

private theorem iteratedFrameBundleAssociated (E : NS) (k : ℕ) :
    IteratedFrameBundleAssociated.{u} E k := by
  letI : Group (JetGroup E k) := jetGroupInst E k
  letI : MulAction (JetGroup E k) (E.S k) := jetActionInst E k
  refine ⟨jetGroupInst E k, jetActionInst E k, isOpen_S E k, ?_, ?_, ?_, ?_⟩
  · intro g h
    rfl
  · intro g s
    exact pt_jetSmul E k g s
  · refine ⟨smoothAct E k, smoothAct_contDiff E k, fun g s => ?_⟩
    exact prolong_join_zero_snd_eq_smoothAct E k g.1.toFun.open_source g.1.zero_mem
      (locDiff_contDiffOn g) s.1
  · intro M
    refine ⟨assocMap M k, fun φ s => rfl, assocMap_base M k, ?_, ?_, ?_⟩
    · intro p
      let c : atlas E.carrier M.carrier :=
        ⟨chartAt E.carrier (M.base k p), chart_mem_atlas E.carrier (M.base k p)⟩
      have hp : p ∈ (chartTriv M k c).target := by
        rw [chartTriv_target]
        exact mem_chart_source E.carrier (M.base k p)
      have hsrc : (chartTriv M k c).symm p ∈ c.1.target ×ˢ E.S k := by
        rw [← chartTriv_source]
        exact (chartTriv M k c).map_target hp
      let y := ((chartTriv M k c).symm p).1
      let s : E.S k := ⟨((chartTriv M k c).symm p).2, hsrc.2⟩
      refine ⟨((LocParam.ofChart c y hsrc.1).jet k, s), ?_⟩
      rw [← chartTriv_eq_assocMap M k c y hsrc.1 s]
      exact (chartTriv M k c).right_inv hp
    · intro φ ψ s t
      constructor
      · intro heq
        have h0 : φ.toFun 0 = ψ.toFun 0 := by
          rw [← assocMap_base M k φ s, ← assocMap_base M k ψ t, heq]
        let g : LocDiff E :=
          ⟨{ toFun := ψ.toFun.trans φ.toFun.symm
             zero_mem := by
               simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
                 mem_inter_iff, mem_preimage]
               exact ⟨ψ.zero_mem, by rw [← h0]; exact φ.toFun.map_source φ.zero_mem⟩
             smooth :=
               φ.smooth_symm.comp (ψ.smooth.mono inter_subset_left) inter_subset_right
             smooth_symm :=
               ψ.smooth_symm.comp (φ.smooth.mono inter_subset_left) inter_subset_right },
           by
             change φ.toFun.symm (ψ.toFun 0) = 0
             rw [← h0]
             exact φ.toFun.left_inv φ.zero_mem⟩
        have hjet : ψ.jet k = (φ.comp g).jet k := by
          apply Quotient.sound
          have h0g : (φ.comp g).toFun 0 = ψ.toFun 0 := by
            change φ.toFun (g.1.toFun 0) = ψ.toFun 0
            rw [g.2, h0]
          refine ⟨h0g.symm, fun i _ => ?_⟩
          have hev : (chartAt E.carrier (ψ.toFun 0) ∘ ψ.toFun) =ᶠ[nhds 0]
              (chartAt E.carrier (ψ.toFun 0) ∘ (φ.comp g).toFun) := by
            refine Filter.eventually_of_mem (g.1.toFun.open_source.mem_nhds g.1.zero_mem)
              fun v hv => ?_
            have hv2 : ψ.toFun v ∈ φ.toFun.target := hv.2
            change chartAt E.carrier (ψ.toFun 0) (ψ.toFun v) =
              chartAt E.carrier (ψ.toFun 0) (φ.toFun (φ.toFun.symm (ψ.toFun v)))
            rw [φ.toFun.right_inv hv2]
          exact (hev.iteratedFDeriv ℝ i).eq_of_nhds
        refine ⟨g, hjet, ?_⟩
        have h1 : assocMap M k (φ.jet k, s) =
            assocMap M k (φ.jet k, jetSmul E k (g.jet k) t) := by
          rw [heq, hjet, assocMap_comp]
        exact assocMap_snd_injective M k φ h1
      · rintro ⟨g, hjet, rfl⟩
        rw [hjet, assocMap_comp]
        rfl
    · intro c
      exact ⟨chartTriv M k c, chartTriv_source M k c, chartTriv_target M k c,
        chartTriv_smooth M k c, chartTriv_smooth_symm M k c, chartTriv_eq_assocMap M k c⟩

end Mo465982

theorem OMA.solution : type_of% @OMA.S_mo_465982.main := by
  intro n k
  exact Mo465982.iteratedFrameBundleAssociated (NS.euclid n) k
