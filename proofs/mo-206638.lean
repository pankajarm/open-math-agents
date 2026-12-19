import OMAStatements.S_mo_206638
import Mathlib

-- Credit: @pankajarm
open scoped Matrix ComplexOrder
open OMA.S_mo_206638 Topology Filter

namespace MO206638Pf

section Gen
variable {H : Type} [Group H] [TopologicalSpace H]

noncomputable def crd (i : ℕ) (e : MilnorE H) : H :=
  (Quotient.out (s := milnorRawSetoid H) e).coord i

def mkE (p : MilnorRaw H) : MilnorE H := Quotient.mk (milnorRawSetoid H) p

lemma crd_mk (i : ℕ) (p : MilnorRaw H) (h : p.weight i ≠ 0) : crd i (mkE p) = p.coord i := by
  obtain ⟨hw, hc⟩ := Quotient.mk_out (s := milnorRawSetoid H) p
  exact hc i (by rw [hw]; exact h)

lemma coordOpt_eq (i : ℕ) (e : MilnorE H) :
    milnorCoordOpt i e = if milnorWeight i e ≠ 0 then some (crd i e) else none := by
  induction e using Quotient.ind with
  | _ p =>
    show (if p.weight i ≠ 0 then some (p.coord i) else none) =
      (if p.weight i ≠ 0 then some (crd i (mkE p)) else none)
    by_cases h : p.weight i ≠ 0
    · rw [if_pos h, if_pos h, crd_mk i p h]
    · rw [if_neg h, if_neg h]

lemma cont_wt (i : ℕ) : Continuous (milnorWeight i : MilnorE H → ℝ) := by
  rw [continuous_iff_le_induced]
  exact le_trans inf_le_left (iInf_le _ i)

lemma cont_coordOpt (i : ℕ) :
    @Continuous _ _ _ (optCoordTop H) (milnorCoordOpt i : MilnorE H → Option H) := by
  refine (continuous_iff_le_induced (t₂ := optCoordTop H)).2 ?_
  exact le_trans inf_le_right
    (iInf_le (fun j : ℕ => TopologicalSpace.induced (milnorCoordOpt (H := H) j) (optCoordTop H)) i)

lemma isOpen_crd (i : ℕ) {U : Set H} (hU : IsOpen U) :
    IsOpen {e : MilnorE H | milnorWeight i e ≠ 0 ∧ crd i e ∈ U} := by
  have h := @Continuous.isOpen_preimage _ _ _ (optCoordTop H) _ (cont_coordOpt i) (some '' U)
    (Or.inr ⟨U, hU, rfl⟩)
  convert h using 1
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, coordOpt_eq]
  split_ifs with hh <;> simp [hh]

lemma isOpen_wt_ne (i : ℕ) : IsOpen {e : MilnorE H | milnorWeight i e ≠ 0} :=
  isOpen_ne_fun (cont_wt i) continuous_const

lemma crd_contOn (i : ℕ) : ContinuousOn (crd i : MilnorE H → H) {e | milnorWeight i e ≠ 0} := by
  rw [continuousOn_iff']
  intro t ht
  refine ⟨_, isOpen_crd i ht, ?_⟩
  ext e
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  tauto

lemma cont_toE {X : Type} [TopologicalSpace X] (f : X → MilnorE H)
    (hw : ∀ i, Continuous fun x => milnorWeight i (f x))
    (hc : ∀ i (U : Set H), IsOpen U → IsOpen {x | milnorWeight i (f x) ≠ 0 ∧ crd i (f x) ∈ U}) :
    Continuous f := by
  have key : ∀ i, @Continuous _ _ _ (optCoordTop H) (fun x => milnorCoordOpt i (f x)) := by
    intro i
    rw [@continuous_def _ _ _ (optCoordTop H)]
    rintro s (rfl | ⟨U, hU, rfl⟩)
    · exact isOpen_univ
    · convert hc i U hU using 1
      ext x
      simp only [Set.mem_preimage, coordOpt_eq, Set.mem_ofPred_eq]
      split_ifs with hh <;> simp [hh]
  have h1 : Continuous[_, (⨅ i : ℕ, TopologicalSpace.induced (milnorWeight (H := H) i)
      inferInstance)] f :=
    continuous_iInf_rng.2 fun i => continuous_induced_rng.2 (hw i)
  have h2 : Continuous[_, (⨅ i : ℕ, TopologicalSpace.induced (milnorCoordOpt (H := H) i)
      (optCoordTop H))] f :=
    continuous_iInf_rng.2 fun i => continuous_induced_rng.2 (key i)
  exact continuous_inf_rng.2 ⟨h1, h2⟩

lemma exists_ne (e : MilnorE H) : ∃ i, milnorWeight i e ≠ 0 := by
  induction e using Quotient.ind with
  | _ p =>
    by_contra h
    push Not at h
    have h0 : p.weight = 0 := Finsupp.ext h
    have := p.sum_one
    rw [h0] at this
    simp at this

lemma act_mk (h : H) (p : MilnorRaw H) :
    milnorAct h (mkE p) = mkE ⟨p.weight, p.nonneg, p.sum_one, fun i => h * p.coord i⟩ := rfl

lemma wt_act (i : ℕ) (h : H) (e : MilnorE H) : milnorWeight i (milnorAct h e) = milnorWeight i e := by
  induction e using Quotient.ind with
  | _ p => rfl

lemma crd_act {i : ℕ} (h : H) {e : MilnorE H} (hw : milnorWeight i e ≠ 0) :
    crd i (milnorAct h e) = h * crd i e := by
  induction e using Quotient.ind with
  | _ p =>
    have hw' : p.weight i ≠ 0 := hw
    rw [show Quotient.mk (milnorRawSetoid H) p = mkE p from rfl, act_mk, crd_mk _ _ hw']
    exact crd_mk i _ hw'

lemma act_act (h k : H) (e : MilnorE H) : milnorAct h (milnorAct k e) = milnorAct (h * k) e := by
  induction e using Quotient.ind with
  | _ p => exact Quotient.sound ⟨rfl, fun i _ => (mul_assoc _ _ _).symm⟩

lemma act_one (e : MilnorE H) : milnorAct 1 e = e := by
  induction e using Quotient.ind with
  | _ p => exact Quotient.sound ⟨rfl, fun i _ => one_mul _⟩

lemma act_free (x : MilnorE H) (h k : H) (hx : milnorAct h x = milnorAct k x) : h = k := by
  obtain ⟨i, hi⟩ := exists_ne x
  have := congrArg (crd i) hx
  rw [crd_act h hi, crd_act k hi] at this
  exact mul_right_cancel this

lemma cont_act [ContinuousMul H] (h : H) : Continuous (milnorAct (H := H) h) := by
  refine cont_toE _ (fun i => by simp only [wt_act]; exact cont_wt i) (fun i U hU => ?_)
  have : {x : MilnorE H | milnorWeight i (milnorAct h x) ≠ 0 ∧ crd i (milnorAct h x) ∈ U} =
      {x | milnorWeight i x ≠ 0 ∧ crd i x ∈ (h * ·) ⁻¹' U} := by
    ext x
    simp only [Set.mem_ofPred_eq, wt_act, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rwa [crd_act h h1] at h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rwa [crd_act h h1]⟩
  rw [this]
  exact isOpen_crd i (hU.preimage (continuous_const_mul h))

lemma openQuot_of {X : Type} [TopologicalSpace X] (s : Setoid X) {ι : Type} (T : ι → X → X)
    (hT : ∀ j, Continuous (T j)) (hs : ∀ x y, s.r x y → ∃ j, T j y = x)
    (hs' : ∀ j y, s.r (T j y) y) : IsOpenQuotientMap (Quotient.mk s) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', ?_⟩
  intro U hU
  apply (isQuotientMap_quotient_mk' (s := s)).isOpen_preimage.mp
  show IsOpen (Quotient.mk s ⁻¹' (Quotient.mk s '' U))
  have : Quotient.mk s ⁻¹' (Quotient.mk s '' U) = ⋃ j, T j ⁻¹' U := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨j, hj⟩ := hs x y (Quotient.exact hxy)
      exact ⟨j, hj ▸ hx⟩
    · rintro ⟨j, hj⟩
      exact ⟨T j y, hj, Quotient.sound (hs' j y)⟩
  rw [this]
  exact isOpen_iUnion fun j => (hT j).isOpen_preimage U hU

def mkB (e : MilnorE H) : MilnorB H := Quotient.mk (milnorBaseSetoid H) e

lemma openQuot_mkB [ContinuousMul H] : IsOpenQuotientMap (mkB (H := H)) :=
  openQuot_of (milnorBaseSetoid H) (fun h => milnorAct h⁻¹) (fun h => cont_act _)
    (fun x y ⟨h, hh⟩ => ⟨h, by rw [← hh, act_act, inv_mul_cancel, act_one]⟩)
    (fun j y => ⟨j, by rw [act_act, mul_inv_cancel, act_one]⟩)

def wB (i : ℕ) (b : MilnorB H) : ℝ :=
  Quotient.lift (s := milnorBaseSetoid H) (milnorWeight i) (fun a b ⟨h, hh⟩ => by
    rw [← hh, wt_act]) b

def Vset (i : ℕ) : Set (MilnorB H) := {b | wB i b ≠ 0}

lemma isOpen_Vset [ContinuousMul H] (i : ℕ) : IsOpen (Vset (H := H) i) := by
  rw [← (openQuot_mkB (H := H)).isQuotientMap.isOpen_preimage]
  exact isOpen_wt_ne i

end Gen

end MO206638Pf

namespace MO206638Pf

section Triv
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {n : ℕ}
  (ρ : H →* Matrix.GeneralLinearGroup (Fin n) ℂ)

def ρM (h : H) : Matrix (Fin n) (Fin n) ℂ := (ρ h : Matrix (Fin n) (Fin n) ℂ)

lemma ρM_mul (a b : H) : ρM ρ (a * b) = ρM ρ a * ρM ρ b := by simp [ρM]

lemma ρM_one : ρM ρ 1 = 1 := by simp [ρM]

lemma ρM_inv_mulVec (a : H) (v : Fin n → ℂ) : ρM ρ a⁻¹ *ᵥ (ρM ρ a *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← ρM_mul, inv_mul_cancel, ρM_one, Matrix.one_mulVec]

lemma ρM_mulVec_inv (a : H) (v : Fin n → ℂ) : ρM ρ a *ᵥ (ρM ρ a⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← ρM_mul, mul_inv_cancel, ρM_one, Matrix.one_mulVec]

def qA : MilnorE H × (Fin n → ℂ) → Assoc ρ := Quotient.mk (assocSetoid ρ)

variable {ρ}

lemma openQuot_qA (hρ : Continuous (ρM ρ)) : IsOpenQuotientMap (qA ρ) :=
  openQuot_of (assocSetoid ρ) (fun h (x : MilnorE H × (Fin n → ℂ)) =>
      (milnorAct h⁻¹ x.1, ρM ρ h⁻¹ *ᵥ x.2))
    (fun h => ((cont_act _).comp continuous_fst).prodMk
      (continuous_const.matrix_mulVec continuous_snd))
    (fun x y ⟨h, h1, h2⟩ => ⟨h, by
      rw [← h1, ← h2, act_act, inv_mul_cancel, act_one]
      exact Prod.ext rfl (ρM_inv_mulVec ρ h x.2)⟩)
    (fun j y => ⟨j, by rw [act_act, mul_inv_cancel, act_one], ρM_mulVec_inv ρ j y.2⟩)

variable (ρ)

noncomputable def tFun (i : ℕ) (y : Assoc ρ) : MilnorB H × (Fin n → ℂ) :=
  (assocProj ρ y, ρM ρ (crd i (Quotient.out (s := assocSetoid ρ) y).1)⁻¹ *ᵥ
    (Quotient.out (s := assocSetoid ρ) y).2)

noncomputable def tInv (i : ℕ) (x : MilnorB H × (Fin n → ℂ)) : Assoc ρ :=
  assocMk ρ (Quotient.out (s := milnorBaseSetoid H) x.1)
    (ρM ρ (crd i (Quotient.out (s := milnorBaseSetoid H) x.1)) *ᵥ x.2)

lemma tFun_mk (i : ℕ) {e : MilnorE H} (hw : milnorWeight i e ≠ 0) (v : Fin n → ℂ) :
    tFun ρ i (assocMk ρ e v) = (mkB e, ρM ρ (crd i e)⁻¹ *ᵥ v) := by
  refine Prod.ext rfl ?_
  show ρM ρ (crd i (Quotient.out (Quotient.mk (assocSetoid ρ) (e, v))).1)⁻¹ *ᵥ
    (Quotient.out (Quotient.mk (assocSetoid ρ) (e, v))).2 = ρM ρ (crd i e)⁻¹ *ᵥ v
  obtain ⟨h, h1, h2⟩ := Quotient.mk_out (s := assocSetoid ρ) (e, v)
  set o := Quotient.out (Quotient.mk (assocSetoid ρ) (e, v))
  replace h1 : milnorAct h o.1 = e := h1
  replace h2 : ρM ρ h *ᵥ o.2 = v := h2
  have hw' : milnorWeight i o.1 ≠ 0 := by
    have := wt_act i h o.1
    rw [h1] at this
    rwa [← this]
  have hc : crd i e = h * crd i o.1 := by rw [← h1, crd_act h hw']
  rw [hc, ← h2, Matrix.mulVec_mulVec, ← ρM_mul, mul_inv_rev, inv_mul_cancel_right]

lemma tInv_mk (i : ℕ) {e : MilnorE H} (hw : milnorWeight i e ≠ 0) (w : Fin n → ℂ) :
    tInv ρ i (mkB e, w) = assocMk ρ e (ρM ρ (crd i e) *ᵥ w) := by
  obtain ⟨h, h1⟩ := Quotient.mk_out (s := milnorBaseSetoid H) e
  show assocMk ρ (Quotient.out (Quotient.mk (milnorBaseSetoid H) e))
    (ρM ρ (crd i (Quotient.out (Quotient.mk (milnorBaseSetoid H) e))) *ᵥ w) = _
  set o := Quotient.out (Quotient.mk (milnorBaseSetoid H) e)
  have hw' : milnorWeight i o ≠ 0 := by
    have := wt_act i h o
    rw [h1] at this
    rwa [← this]
  have hc : crd i e = h * crd i o := by rw [← h1, crd_act h hw']
  refine Quotient.sound ⟨h, h1, ?_⟩
  show ρM ρ h *ᵥ (ρM ρ (crd i o) *ᵥ w) = ρM ρ (crd i e) *ᵥ w
  rw [hc, Matrix.mulVec_mulVec, ← ρM_mul]

lemma contOn_quot {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {q : X → Y} (hq : IsOpenQuotientMap q) {S : Set Y} (hS : IsOpen S) (f : Y → Z) (g : X → Z)
    (hg : ContinuousOn g (q ⁻¹' S)) (hfg : ∀ x ∈ q ⁻¹' S, f (q x) = g x) :
    ContinuousOn f S := by
  intro y hy
  obtain ⟨x, rfl⟩ := hq.surjective y
  have hxS : q ⁻¹' S ∈ 𝓝 x := (hS.preimage hq.continuous).mem_nhds hy
  have h1 : ContinuousAt g x := hg.continuousAt hxS
  have h2 : ContinuousAt (f ∘ q) x :=
    h1.congr (Filter.eventuallyEq_of_mem hxS fun x' hx' => (hfg x' hx').symm)
  apply ContinuousAt.continuousWithinAt
  unfold ContinuousAt at h2 ⊢
  rw [← hq.map_nhds_eq x, Filter.tendsto_map'_iff]
  exact h2

lemma isOpen_source (i : ℕ) : IsOpen (assocProj ρ ⁻¹' Vset i) := by
  have : IsOpen (qA ρ ⁻¹' (assocProj ρ ⁻¹' Vset i)) :=
    (isOpen_wt_ne i).preimage continuous_fst
  exact (isQuotientMap_quotient_mk' (s := assocSetoid ρ)).isOpen_preimage.mp this

lemma crdPair_contOn (i : ℕ) : ContinuousOn (fun x : MilnorE H × (Fin n → ℂ) => (crd i x.1, x.2))
    {x | milnorWeight i x.1 ≠ 0} :=
  ((crd_contOn i).comp continuousOn_fst (fun _ hx => hx)).prodMk continuousOn_snd

lemma tFun_contOn (hρ : Continuous (ρM ρ)) (i : ℕ) :
    ContinuousOn (tFun ρ i) (assocProj ρ ⁻¹' Vset i) := by
  have hc : Continuous fun p : H × (Fin n → ℂ) => ρM ρ p.1⁻¹ *ᵥ p.2 :=
    (hρ.comp (continuous_inv.comp continuous_fst)).matrix_mulVec continuous_snd
  have h2 : ContinuousOn (fun x : MilnorE H × (Fin n → ℂ) => ρM ρ (crd i x.1)⁻¹ *ᵥ x.2)
      {x | milnorWeight i x.1 ≠ 0} := by
    have := hc.comp_continuousOn (crdPair_contOn (n := n) i)
    exact this
  have h1 : Continuous (fun x : MilnorE H × (Fin n → ℂ) => mkB x.1) :=
    (openQuot_mkB (H := H)).continuous.comp continuous_fst
  have h3 : ContinuousOn (fun x : MilnorE H × (Fin n → ℂ) => (mkB x.1, ρM ρ (crd i x.1)⁻¹ *ᵥ x.2))
      {x | milnorWeight i x.1 ≠ 0} := h1.continuousOn.prodMk h2
  refine contOn_quot (openQuot_qA hρ) (isOpen_source ρ i) _ _ h3 ?_
  rintro ⟨e, v⟩ hx
  exact tFun_mk ρ i hx v

lemma tInv_contOn (hρ : Continuous (ρM ρ)) (i : ℕ) :
    ContinuousOn (tInv ρ i) (Vset i ×ˢ Set.univ) := by
  have hc : Continuous fun p : H × (Fin n → ℂ) => ρM ρ p.1 *ᵥ p.2 :=
    (hρ.comp continuous_fst).matrix_mulVec continuous_snd
  have h2 : ContinuousOn (fun x : MilnorE H × (Fin n → ℂ) => ρM ρ (crd i x.1) *ᵥ x.2)
      {x | milnorWeight i x.1 ≠ 0} := by
    have := hc.comp_continuousOn (crdPair_contOn (n := n) i)
    exact this
  have h3 : ContinuousOn (fun x : MilnorE H × (Fin n → ℂ) => qA ρ (x.1, ρM ρ (crd i x.1) *ᵥ x.2))
      {x | milnorWeight i x.1 ≠ 0} :=
    (openQuot_qA hρ).continuous.comp_continuousOn (continuousOn_fst.prodMk h2)
  refine contOn_quot ((openQuot_mkB (H := H)).prodMap IsOpenQuotientMap.id)
    ((isOpen_Vset i).prod isOpen_univ) _ _ (h3.mono fun x hx => hx.1) ?_
  rintro ⟨e, w⟩ hx
  exact tInv_mk ρ i hx.1 w

noncomputable def triv (hρ : Continuous (ρM ρ)) (i : ℕ) :
    Bundle.Trivialization (Fin n → ℂ) (assocProj ρ) where
  toFun := tFun ρ i
  invFun := tInv ρ i
  source := assocProj ρ ⁻¹' Vset i
  target := Vset i ×ˢ Set.univ
  map_source' := fun y hy => ⟨hy, trivial⟩
  map_target' := by
    rintro ⟨b, w⟩ ⟨hb, -⟩
    induction b using Quotient.ind with
    | _ e =>
      rw [show Quotient.mk (milnorBaseSetoid H) e = mkB e from rfl, tInv_mk ρ i hb]
      exact hb
  left_inv' := by
    intro y hy
    induction y using Quotient.ind with
    | _ x =>
      obtain ⟨e, v⟩ := x
      have hw : milnorWeight i e ≠ 0 := hy
      rw [show Quotient.mk (assocSetoid ρ) (e, v) = assocMk ρ e v from rfl, tFun_mk ρ i hw,
        tInv_mk ρ i hw, ρM_mulVec_inv]
  right_inv' := by
    rintro ⟨b, w⟩ ⟨hb, -⟩
    induction b using Quotient.ind with
    | _ e =>
      rw [show Quotient.mk (milnorBaseSetoid H) e = mkB e from rfl, tInv_mk ρ i hb,
        tFun_mk ρ i hb, ρM_inv_mulVec]
  open_source := isOpen_source ρ i
  open_target := (isOpen_Vset i).prod isOpen_univ
  continuousOn_toFun := tFun_contOn ρ hρ i
  continuousOn_invFun := tInv_contOn ρ hρ i
  baseSet := Vset i
  open_baseSet := isOpen_Vset i
  source_eq := rfl
  target_eq := rfl
  proj_toFun := fun _ _ => rfl

lemma triv_apply (hρ : Continuous (ρM ρ)) (i : ℕ) (y : Assoc ρ) : triv ρ hρ i y = tFun ρ i y := rfl

lemma triv_symm_apply (hρ : Continuous (ρM ρ)) (i : ℕ) (x : MilnorB H × (Fin n → ℂ)) :
    (triv ρ hρ i).toOpenPartialHomeomorph.symm x = tInv ρ i x := rfl

lemma isCVB (hρ : Continuous (ρM ρ)) : IsComplexVectorBundle ρ := by
  intro b
  induction b using Quotient.ind with
  | _ e =>
    obtain ⟨i, hi⟩ := exists_ne e
    refine ⟨triv ρ hρ i, hi, fun e' he' => ?_⟩
    have hw : milnorWeight i e' ≠ 0 := he'
    have : (fun v : Fin n → ℂ => (triv ρ hρ i (assocMk ρ e' v)).2) =
        fun v => ρM ρ (crd i e')⁻¹ *ᵥ v := by
      funext v
      rw [triv_apply, tFun_mk ρ i hw]
    rw [this]
    exact (Matrix.mulVecLin (ρM ρ (crd i e')⁻¹)).isLinear

end Triv

end MO206638Pf

namespace MO206638Pf

section Forms

lemma sqrtInv {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosDef) :
    ∃ Q : Matrix (Fin n) (Fin n) ℂ, Qᴴ = Q ∧ Q * P * Q = 1 ∧ ∀ X, Commute P X → Commute Q X := by
  set f : ℝ → ℝ := fun x => x ^ (-(1 / 2 : ℝ)) with hf
  have hspec : ∀ x ∈ spectrum ℝ P, 0 < x := by
    intro x hx
    rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hP.eigenvalues_pos i
  have hfin : (spectrum ℝ P).Finite := Matrix.finite_real_spectrum
  have hsa : IsSelfAdjoint P := hP.isHermitian
  refine ⟨cfc f P, ?_, ?_, fun X hX => hX.cfc_real f⟩
  · exact (cfc_predicate f P : IsSelfAdjoint (cfc f P))
  · calc cfc f P * P * cfc f P = cfc f P * cfc (fun x => x) P * cfc f P := by
          rw [cfc_id' ℝ P]
      _ = cfc (fun x => f x * x * f x) P := by
          rw [← cfc_mul f (fun x => x) P (hfin.continuousOn _) (hfin.continuousOn _),
            ← cfc_mul _ f P (hfin.continuousOn _) (hfin.continuousOn _)]
      _ = cfc (fun _ => (1 : ℝ)) P := by
          refine cfc_congr fun x hx => ?_
          have hx0 := hspec x hx
          simp only [hf]
          rw [mul_right_comm, ← Real.rpow_add hx0]
          norm_num
          rw [Real.rpow_neg_one]
          exact inv_mul_cancel₀ hx0.ne'
      _ = 1 := cfc_const_one ℝ P

def glOf {n : ℕ} (Q R : Matrix (Fin n) (Fin n) ℂ) (h : Q * R = 1) :
    Matrix.GeneralLinearGroup (Fin n) ℂ :=
  ⟨Q, R, h, mul_eq_one_comm.mp h⟩

lemma exists_form {G : Type} [Group G] [Fintype G] {n : ℕ} (ρ : Rep G n) :
    ∃ M : InvHermForm ρ, Nonempty (OrthonormalBasis' M) := by
  classical
  set R : G → Matrix (Fin n) (Fin n) ℂ := fun g => (ρ g : Matrix (Fin n) (Fin n) ℂ) with hR
  set M : Matrix (Fin n) (Fin n) ℂ := ∑ g, (R g)ᴴ * R g with hM
  have hpd : M.PosDef := by
    have hs : M = (R 1)ᴴ * R 1 + ∑ g ∈ Finset.univ.erase 1, (R g)ᴴ * R g :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ 1)).symm
    have h1 : (R 1)ᴴ * R 1 = 1 := by simp [hR]
    rw [hs, h1]
    exact Matrix.PosDef.one.add_posSemidef
      (Matrix.posSemidef_sum _ fun g _ => Matrix.posSemidef_conjTranspose_mul_self _)
  have hinv : ∀ h : G, (R h)ᴴ * M * R h = M := by
    intro h
    rw [hM, Finset.mul_sum, Finset.sum_mul]
    have : ∀ g, (R h)ᴴ * ((R g)ᴴ * R g) * R h = (R (g * h))ᴴ * R (g * h) := by
      intro g
      simp only [hR, map_mul, Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [this]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => rfl)
  obtain ⟨Q, hQh, hQ, -⟩ := sqrtInv hpd
  refine ⟨⟨M, hpd, hinv⟩, ⟨⟨glOf Q (M * Q) (by rw [← Matrix.mul_assoc, hQ]), ?_⟩⟩⟩
  show Qᴴ * M * Q = 1
  rw [hQh, hQ]

end Forms

end MO206638Pf

namespace MO206638Pf

section Unit

abbrev UG (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

lemma uinv {n : ℕ} (u : UG n) :
    ((u⁻¹ : UG n) : Matrix (Fin n) (Fin n) ℂ) = star (u : Matrix (Fin n) (Fin n) ℂ) := rfl

lemma umul {n : ℕ} (u : UG n) :
    star (u : Matrix (Fin n) (Fin n) ℂ) * (u : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  Unitary.coe_star_mul_self u

lemma umul' {n : ℕ} (u : UG n) :
    (u : Matrix (Fin n) (Fin n) ℂ) * star (u : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  Unitary.coe_mul_star_self u

lemma intertwiner {G : Type} [Group G] {n : ℕ} (ρ1 ρ2 : G →* UG n)
    (C : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hC : ∀ g, (C : Matrix (Fin n) (Fin n) ℂ) * (ρ1 g : Matrix (Fin n) (Fin n) ℂ) =
      (ρ2 g : Matrix (Fin n) (Fin n) ℂ) * (C : Matrix (Fin n) (Fin n) ℂ)) :
    ∃ U : UG n, ∀ g, (U : Matrix (Fin n) (Fin n) ℂ) * (ρ1 g : Matrix (Fin n) (Fin n) ℂ) =
      (ρ2 g : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) := by
  set Cm : Matrix (Fin n) (Fin n) ℂ := (C : Matrix (Fin n) (Fin n) ℂ) with hCm
  have hinj : Function.Injective Cm.mulVec := by
    intro x y h
    have := congrArg (((C⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ)).mulVec h
    simpa [hCm, Matrix.mulVec_mulVec] using this
  have hP := Matrix.PosDef.conjTranspose_mul_self Cm hinj
  have hst : ∀ g, Cmᴴ * (ρ2 g : Matrix (Fin n) (Fin n) ℂ) = (ρ1 g : Matrix (Fin n) (Fin n) ℂ) * Cmᴴ := by
    intro g
    have h1 := congrArg Matrix.conjTranspose (hC g⁻¹)
    simp only [Matrix.conjTranspose_mul, map_inv, uinv] at h1
    have e1 : (star (ρ1 g : Matrix (Fin n) (Fin n) ℂ))ᴴ = (ρ1 g : Matrix (Fin n) (Fin n) ℂ) := by
      rw [← Matrix.star_eq_conjTranspose, star_star]
    have e2 : (star (ρ2 g : Matrix (Fin n) (Fin n) ℂ))ᴴ = (ρ2 g : Matrix (Fin n) (Fin n) ℂ) := by
      rw [← Matrix.star_eq_conjTranspose, star_star]
    rw [e1, e2] at h1
    exact h1.symm
  have hcomm : ∀ g, Commute (Cmᴴ * Cm) (ρ1 g : Matrix (Fin n) (Fin n) ℂ) := by
    intro g
    show Cmᴴ * Cm * (ρ1 g : Matrix (Fin n) (Fin n) ℂ) = (ρ1 g : Matrix (Fin n) (Fin n) ℂ) * (Cmᴴ * Cm)
    rw [Matrix.mul_assoc, hC g, ← Matrix.mul_assoc, hst g, Matrix.mul_assoc]
  obtain ⟨Q, hQh, hQ, hQc⟩ := sqrtInv hP
  refine ⟨⟨Cm * Q, ?_⟩, fun g => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, hQh]
    calc Q * Cmᴴ * (Cm * Q) = Q * (Cmᴴ * Cm) * Q := by simp only [Matrix.mul_assoc]
      _ = 1 := hQ
  · show Cm * Q * (ρ1 g : Matrix (Fin n) (Fin n) ℂ) = (ρ2 g : Matrix (Fin n) (Fin n) ℂ) * (Cm * Q)
    have hq : Q * (ρ1 g : Matrix (Fin n) (Fin n) ℂ) = (ρ1 g : Matrix (Fin n) (Fin n) ℂ) * Q :=
      hQc _ (hcomm g)
    rw [Matrix.mul_assoc, hq, ← Matrix.mul_assoc, hC g, Matrix.mul_assoc]

lemma expI_mem {n : ℕ} (r : ℝ) :
    Complex.exp (r * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) ∈ UG n := by
  rw [Matrix.mem_unitaryGroup_iff', star_smul, star_one, smul_mul_smul, Matrix.one_mul]
  have : star (Complex.exp (r * Complex.I)) * Complex.exp (r * Complex.I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  rw [this, one_smul]

lemma joined_expI {n : ℕ} (θ : ℝ) :
    Joined (1 : UG n) ⟨Complex.exp (θ * Complex.I) • 1, expI_mem θ⟩ := by
  have hc : Continuous fun s : unitInterval =>
      (⟨Complex.exp (((s : ℝ) * θ : ℝ) * Complex.I) • 1, expI_mem _⟩ : UG n) := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  refine ⟨Path.mk ⟨_, hc⟩ ?_ ?_⟩
  · ext : 1
    simp
  · ext : 1
    simp

end Unit

end MO206638Pf

namespace MO206638Pf

section Path2

lemma exists_theta {n : ℕ} (u : UG n) :
    ∃ θ : ℝ, -Complex.exp (θ * Complex.I) ∉ spectrum ℂ (u : Matrix (Fin n) (Fin n) ℂ) := by
  have hfin := Matrix.finite_spectrum (u : Matrix (Fin n) (Fin n) ℂ)
  set f : ℝ → ℂ := fun θ => -Complex.exp (θ * Complex.I) with hf
  have harg : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
    intro θ hθ
    rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor
    · linarith [hθ.1, Real.pi_pos]
    · linarith [hθ.2, Real.pi_gt_three]
  have hinj : Set.InjOn f (Set.Ioo 0 1 ∩ f ⁻¹' spectrum ℂ (u : Matrix (Fin n) (Fin n) ℂ)) := by
    intro a ha b hb hab
    have h1 : Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I) := neg_injective hab
    rw [← harg a ha.1, ← harg b hb.1, h1]
  have hT : (Set.Ioo (0 : ℝ) 1 ∩ f ⁻¹' spectrum ℂ (u : Matrix (Fin n) (Fin n) ℂ)).Finite :=
    Set.Finite.of_finite_image (hfin.subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2)) hinj
  obtain ⟨θ, hθ1, hθ2⟩ := ((Set.Ioo_infinite (zero_lt_one' ℝ)).sdiff hT).nonempty
  exact ⟨θ, fun h => hθ2 ⟨hθ1, h⟩⟩

open scoped Matrix.Norms.L2Operator in
lemma joined_far {n : ℕ} (u : UG n) (θ : ℝ)
    (hθ : -Complex.exp (θ * Complex.I) ∉ spectrum ℂ (u : Matrix (Fin n) (Fin n) ℂ)) :
    Joined (⟨Complex.exp (θ * Complex.I) • 1, expI_mem θ⟩ : UG n) u := by
  set c := Complex.exp (θ * Complex.I) with hcdef
  set w : UG n := ⟨c • 1, expI_mem θ⟩
  apply Unitary.joined
  rw [Unitary.norm_sub_eq, Unitary.norm_sub_one_lt_two_iff (u * star w).2]
  have hx : ((u * star w : UG n) : Matrix (Fin n) (Fin n) ℂ) = (star c) • (u : Matrix (Fin n) (Fin n) ℂ) := by
    show (u : Matrix (Fin n) (Fin n) ℂ) * star (c • (1 : Matrix (Fin n) (Fin n) ℂ)) = _
    rw [star_smul, star_one, Matrix.mul_smul, Matrix.mul_one]
  rw [hx]
  have hc : star c ≠ 0 := star_ne_zero.mpr (Complex.exp_ne_zero _)
  have hcc : c * star c = 1 := by
    rw [hcdef, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  rw [show star c • (u : Matrix (Fin n) (Fin n) ℂ) = (Units.mk0 (star c) hc) • (u : Matrix (Fin n) (Fin n) ℂ) from rfl,
    spectrum.unit_smul_eq_smul]
  rintro ⟨y, hy, hyeq⟩
  apply hθ
  have hyeq' : star c * y = -1 := hyeq
  have : y = -c := by
    calc y = c * star c * y := by rw [hcc, one_mul]
      _ = c * (star c * y) := by ring
      _ = -c := by rw [hyeq']; ring
  rwa [← this]

lemma joined_one {n : ℕ} (u : UG n) : Joined (1 : UG n) u := by
  obtain ⟨θ, hθ⟩ := exists_theta u
  exact (joined_expI θ).trans (joined_far u θ hθ)

end Path2

end MO206638Pf

namespace MO206638Pf

section Homot

variable {H : Type} [Group H]

def rmul (w : H) (e : MilnorE H) : MilnorE H :=
  Quotient.lift (s := milnorRawSetoid H)
    (fun p : MilnorRaw H => Quotient.mk (milnorRawSetoid H)
      ⟨p.weight, p.nonneg, p.sum_one, fun i => p.coord i * w⟩)
    (fun a b hab => Quotient.sound ⟨hab.1, fun i hi => by simp only [hab.2 i hi]⟩)
    e

lemma wt_rmul (i : ℕ) (w : H) (e : MilnorE H) : milnorWeight i (rmul w e) = milnorWeight i e := by
  induction e using Quotient.ind with
  | _ p => rfl

lemma crd_rmul [TopologicalSpace H] {i : ℕ} (w : H) {e : MilnorE H} (hw : milnorWeight i e ≠ 0) :
    crd i (rmul w e) = crd i e * w := by
  induction e using Quotient.ind with
  | _ p =>
    have hw' : p.weight i ≠ 0 := hw
    rw [show Quotient.mk (milnorRawSetoid H) p = mkE p from rfl, crd_mk _ _ hw']
    exact crd_mk i _ hw'

lemma act_rmul (h w : H) (e : MilnorE H) : milnorAct h (rmul w e) = rmul w (milnorAct h e) := by
  induction e using Quotient.ind with
  | _ p => exact Quotient.sound ⟨rfl, fun i _ => (mul_assoc _ _ _).symm⟩

lemma rmul_one (e : MilnorE H) : rmul 1 e = e := by
  induction e using Quotient.ind with
  | _ p => exact Quotient.sound ⟨rfl, fun i _ => mul_one _⟩

variable {G : Type} [Group G]

lemma wt_emap (i : ℕ) (φ : G →* H) (e : MilnorE G) :
    milnorWeight i (milnorEMap φ e) = milnorWeight i e := by
  induction e using Quotient.ind with
  | _ p => rfl

lemma crd_emap [TopologicalSpace H] [TopologicalSpace G] {i : ℕ} (φ : G →* H) {e : MilnorE G}
    (hw : milnorWeight i e ≠ 0) : crd i (milnorEMap φ e) = φ (crd i e) := by
  induction e using Quotient.ind with
  | _ p =>
    have hw' : p.weight i ≠ 0 := hw
    rw [show Quotient.mk (milnorRawSetoid G) p = mkE p from rfl, crd_mk _ _ hw']
    exact crd_mk i _ hw'

lemma emap_act (φ : G →* H) (g : G) (e : MilnorE G) :
    milnorEMap φ (milnorAct g e) = milnorAct (φ g) (milnorEMap φ e) := by
  induction e using Quotient.ind with
  | _ p => exact Quotient.sound ⟨rfl, fun i _ => map_mul φ _ _⟩

lemma cont_rmul_emap [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace G]
    {X : Type} [TopologicalSpace X]
    (φ : G →* H) (hφ : Continuous φ) (γ : X → H) (hγ : Continuous γ) :
    Continuous fun p : X × MilnorE G => rmul (γ p.1) (milnorEMap φ p.2) := by
  refine cont_toE _ (fun i => ?_) (fun i U hU => ?_)
  · simp only [wt_rmul, wt_emap]
    exact (cont_wt i).comp continuous_snd
  · have hS : IsOpen {p : X × MilnorE G | milnorWeight i p.2 ≠ 0} :=
      (isOpen_wt_ne i).preimage continuous_snd
    have hg : ContinuousOn (fun p : X × MilnorE G => φ (crd i p.2) * γ p.1)
        {p : X × MilnorE G | milnorWeight i p.2 ≠ 0} := by
      refine ContinuousOn.mul ?_ (hγ.comp continuous_fst).continuousOn
      exact hφ.comp_continuousOn ((crd_contOn i).comp continuousOn_snd (fun _ hx => hx))
    have := hg.isOpen_inter_preimage hS hU
    convert this using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, wt_rmul, wt_emap]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rwa [crd_rmul _ (by rwa [wt_emap]), crd_emap φ h1] at h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rwa [crd_rmul _ (by rwa [wt_emap]), crd_emap φ h1]

/-- The homotopy `(s, [e]) ↦ [Eφ(e) · γ(s)]`. -/
def homF (φ : G →* H) (γ : unitInterval → H) (p : unitInterval × MilnorB G) : MilnorB H :=
  Quotient.lift (s := milnorBaseSetoid G) (fun e => mkB (rmul (γ p.1) (milnorEMap φ e)))
    (fun a b ⟨g, hg⟩ => by
      subst hg
      refine Quotient.sound ⟨φ g, ?_⟩
      rw [emap_act, ← act_rmul]) p.2

lemma homotopic_conj [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace G]
    [IsTopologicalGroup G]
    (φ1 φ2 : G →* H) (hφ : Continuous φ1) (U : H) (hU : ∀ g, φ2 g = U * φ1 g * U⁻¹)
    (hj : Joined (1 : H) U⁻¹) :
    Homotopic (milnorBMap φ1) (milnorBMap φ2) := by
  set γ := hj.somePath
  refine ⟨homF φ1 γ, ?_, ?_, ?_⟩
  · have hq : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval) (mkB (H := G))) :=
      IsOpenQuotientMap.id.prodMap openQuot_mkB
    refine hq.isQuotientMap.continuous_iff.mpr ?_
    exact (openQuot_mkB (H := H)).continuous.comp
      (cont_rmul_emap φ1 hφ (fun s => γ s) γ.continuous)
  · intro b
    induction b using Quotient.ind with
    | _ e =>
      show mkB (rmul (γ 0) (milnorEMap φ1 e)) = mkB (milnorEMap φ1 e)
      rw [γ.source, rmul_one]
  · intro b
    induction b using Quotient.ind with
    | _ e =>
      show mkB (rmul (γ 1) (milnorEMap φ1 e)) = mkB (milnorEMap φ2 e)
      rw [γ.target]
      refine Quotient.sound ⟨U, ?_⟩
      induction e using Quotient.ind with
      | _ p => exact Quotient.sound ⟨rfl, fun i _ => by
          show U * (φ1 (p.coord i) * U⁻¹) = φ2 (p.coord i)
          rw [hU, mul_assoc]⟩

end Homot

end MO206638Pf

namespace MO206638Pf

section Theta

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {n : ℕ}
  {ρ : Rep G n} {M : InvHermForm ρ} (B : OrthonormalBasis' M)

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

abbrev PT (B : OrthonormalBasis' M) :=
  PullbackTotal (milnorBMap (toUnitary B)) (assocProj (unitaryStd n))

def Bm : Mat n := (B.basis : Mat n)
def Bi : Mat n := ((B.basis⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Mat n)

lemma Bm_Bi : Bm B * Bi B = 1 := by simp [Bm, Bi]
lemma Bi_Bm : Bi B * Bm B = 1 := by simp [Bm, Bi]

lemma phi_coe (g : G) : ((toUnitary B g : UG n) : Mat n) = Bi B * ρM ρ g * Bm B := rfl

lemma rho_Bm (g : G) : ρM ρ g * Bm B = Bm B * ((toUnitary B g : UG n) : Mat n) := by
  rw [phi_coe, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Bm_Bi, Matrix.one_mul]

lemma phi_Bi (g : G) : ((toUnitary B g : UG n) : Mat n) * Bi B = Bi B * ρM ρ g := by
  rw [phi_coe, Matrix.mul_assoc, Bm_Bi, Matrix.mul_one]

lemma ustd (u : UG n) : ρM (unitaryStd n) u = (u : Mat n) := rfl

lemma cont_ustd : Continuous (ρM (unitaryStd n)) := by
  show Continuous fun u : UG n => (u : Mat n)
  exact continuous_subtype_val

noncomputable def kOf (e : MilnorE G) (e' : MilnorE (UG n)) : UG n :=
  Classical.epsilon (fun k : UG n => milnorAct k (milnorEMap (toUnitary B) e) = e')

noncomputable def ThF (p : PT B) : Assoc ρ :=
  assocMk ρ (Quotient.out (s := milnorBaseSetoid G) p.1.1)
    (Bm B *ᵥ (((kOf B (Quotient.out (s := milnorBaseSetoid G) p.1.1)
      (Quotient.out (s := assocSetoid (unitaryStd n)) p.1.2).1)⁻¹ : UG n) : Mat n) *ᵥ
      (Quotient.out (s := assocSetoid (unitaryStd n)) p.1.2).2)

lemma ThF_eq (e : MilnorE G) (e' : MilnorE (UG n)) (v : Fin n → ℂ) (k : UG n)
    (hk : milnorAct k (milnorEMap (toUnitary B) e) = e') (hp) :
    ThF B ⟨(mkB e, assocMk (unitaryStd n) e' v), hp⟩ =
      assocMk ρ e (Bm B *ᵥ ((k⁻¹ : UG n) : Mat n) *ᵥ v) := by
  obtain ⟨g, hg⟩ := Quotient.mk_out (s := milnorBaseSetoid G) e
  obtain ⟨m, hm1, hm2⟩ := Quotient.mk_out (s := assocSetoid (unitaryStd n)) (e', v)
  show assocMk ρ (Quotient.out (Quotient.mk (milnorBaseSetoid G) e))
    (Bm B *ᵥ (((kOf B (Quotient.out (Quotient.mk (milnorBaseSetoid G) e))
      (Quotient.out (Quotient.mk (assocSetoid (unitaryStd n)) (e', v))).1)⁻¹ : UG n) : Mat n) *ᵥ
      (Quotient.out (Quotient.mk (assocSetoid (unitaryStd n)) (e', v))).2) = _
  set e0 := Quotient.out (Quotient.mk (milnorBaseSetoid G) e)
  set z := Quotient.out (Quotient.mk (assocSetoid (unitaryStd n)) (e', v))
  replace hm1 : milnorAct m z.1 = e' := hm1
  replace hm2 : (m : Mat n) *ᵥ z.2 = v := hm2
  have hk' : milnorAct (m⁻¹ * k * toUnitary B g) (milnorEMap (toUnitary B) e0) = z.1 := by
    rw [← act_act, ← act_act, ← emap_act, hg, hk, ← hm1, act_act, inv_mul_cancel, act_one]
  have hk0 : milnorAct (kOf B e0 z.1) (milnorEMap (toUnitary B) e0) = z.1 :=
    Classical.epsilon_spec (p := fun k : UG n => milnorAct k (milnorEMap (toUnitary B) e0) = z.1)
      ⟨_, hk'⟩
  have hfree := act_free _ _ _ (hk0.trans hk'.symm)
  rw [hfree]
  refine Quotient.sound ⟨g, hg, ?_⟩
  show ρM ρ g *ᵥ (Bm B *ᵥ (((m⁻¹ * k * toUnitary B g)⁻¹ : UG n) : Mat n) *ᵥ z.2) =
    Bm B *ᵥ ((k⁻¹ : UG n) : Mat n) *ᵥ v
  have hgrp : toUnitary B g * (m⁻¹ * k * toUnitary B g)⁻¹ = k⁻¹ * m := by group
  rw [Matrix.mulVec_mulVec, rho_Bm, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec (M := ((toUnitary B g : UG n) : Mat n)), ← Submonoid.coe_mul, hgrp,
    Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hm2]

noncomputable def ThI (y : Assoc ρ) : PT B :=
  ⟨(mkB (Quotient.out (s := assocSetoid ρ) y).1,
    assocMk (unitaryStd n) (milnorEMap (toUnitary B) (Quotient.out (s := assocSetoid ρ) y).1)
      (Bi B *ᵥ (Quotient.out (s := assocSetoid ρ) y).2)), rfl⟩

lemma ThI_eq (e : MilnorE G) (v : Fin n → ℂ) :
    ThI B (assocMk ρ e v) =
      ⟨(mkB e, assocMk (unitaryStd n) (milnorEMap (toUnitary B) e) (Bi B *ᵥ v)), rfl⟩ := by
  obtain ⟨g, h1, h2⟩ := Quotient.mk_out (s := assocSetoid ρ) (e, v)
  set o := Quotient.out (Quotient.mk (assocSetoid ρ) (e, v))
  replace h1 : milnorAct g o.1 = e := h1
  replace h2 : ρM ρ g *ᵥ o.2 = v := h2
  apply Subtype.ext
  refine Prod.ext (Quotient.sound ⟨g, h1⟩) ?_
  refine Quotient.sound ⟨toUnitary B g, by rw [← emap_act]; exact congrArg _ h1, ?_⟩
  show ((toUnitary B g : UG n) : Mat n) *ᵥ (Bi B *ᵥ o.2) = Bi B *ᵥ v
  rw [Matrix.mulVec_mulVec, phi_Bi, ← Matrix.mulVec_mulVec, h2]

lemma wB_bmap (i : ℕ) (b : MilnorB G) : wB i (milnorBMap (toUnitary B) b) = wB i b := by
  induction b using Quotient.ind with
  | _ e => exact wt_emap i _ e

lemma ThF_local (i : ℕ) (p : PT B) (hw : wB i p.1.1 ≠ 0) :
    ThF B p = tInv ρ i (p.1.1, Bm B *ᵥ (tFun (unitaryStd n) i p.1.2).2) := by
  obtain ⟨⟨b, z⟩, hp⟩ := p
  induction b using Quotient.ind with
  | _ e =>
  induction z using Quotient.ind with
  | _ x =>
  obtain ⟨e', v⟩ := x
  obtain ⟨k, hk⟩ := Quotient.exact hp
  replace hk : milnorAct k (milnorEMap (toUnitary B) e) = e' := hk
  have hw' : milnorWeight i e ≠ 0 := hw
  have hw2 : milnorWeight i e' ≠ 0 := by rw [← hk, wt_act, wt_emap]; exact hw'
  change ThF B ⟨(mkB e, assocMk (unitaryStd n) e' v), hp⟩ =
    tInv ρ i (mkB e, Bm B *ᵥ (tFun (unitaryStd n) i (assocMk (unitaryStd n) e' v)).2)
  refine (ThF_eq B e e' v k hk hp).trans ?_
  rw [tFun_mk _ i hw2, tInv_mk ρ i hw']
  have hc : crd i e' = k * toUnitary B (crd i e) := by
    rw [← hk, crd_act _ (by rw [wt_emap]; exact hw'), crd_emap _ hw']
  congr 1
  show _ = ρM ρ (crd i e) *ᵥ (Bm B *ᵥ (((crd i e')⁻¹ : UG n) : Mat n) *ᵥ v)
  have hgrp : toUnitary B (crd i e) * (k * toUnitary B (crd i e))⁻¹ = k⁻¹ := by group
  rw [hc]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc, rho_Bm, Matrix.mul_assoc, ← Submonoid.coe_mul, hgrp]

lemma cont_ThF : Continuous (ThF B) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, hi⟩ : ∃ i, wB i p.1.1 ≠ 0 := by
    obtain ⟨e, he⟩ := Quotient.exists_rep p.1.1
    obtain ⟨i, hi⟩ := exists_ne e
    exact ⟨i, by rw [← he]; exact hi⟩
  have hW : IsOpen {q : PT B | wB i q.1.1 ≠ 0} :=
    (isOpen_Vset i).preimage (continuous_fst.comp continuous_subtype_val)
  have hmem : p.1.2 ∈ assocProj (unitaryStd n) ⁻¹' Vset i := by
    show wB i (assocProj (unitaryStd n) p.1.2) ≠ 0
    rw [← p.2, wB_bmap]
    exact hi
  have hA : ContinuousAt (fun q : PT B => (q.1.1, Bm B *ᵥ (tFun (unitaryStd n) i q.1.2).2)) p := by
    refine ContinuousAt.prodMk (continuous_fst.comp continuous_subtype_val).continuousAt ?_
    have h1 : ContinuousAt (tFun (unitaryStd n) i) p.1.2 :=
      (tFun_contOn _ cont_ustd i).continuousAt ((isOpen_source _ i).mem_nhds hmem)
    have h2 : ContinuousAt (fun q : PT B => q.1.2) p :=
      (continuous_snd.comp continuous_subtype_val).continuousAt
    have h3 : Continuous fun x : MilnorB (UG n) × (Fin n → ℂ) => Bm B *ᵥ x.2 :=
      continuous_const.matrix_mulVec continuous_snd
    exact h3.continuousAt.comp
      (ContinuousAt.comp (g := tFun (unitaryStd n) i) (f := fun q : PT B => q.1.2) h1 h2)
  have hB : ContinuousAt (tInv ρ i) (p.1.1, Bm B *ᵥ (tFun (unitaryStd n) i p.1.2).2) :=
    (tInv_contOn ρ continuous_of_discreteTopology i).continuousAt
      (((isOpen_Vset i).prod isOpen_univ).mem_nhds ⟨hi, trivial⟩)
  refine (ContinuousAt.comp
    (f := fun q : PT B => (q.1.1, Bm B *ᵥ (tFun (unitaryStd n) i q.1.2).2)) hB hA).congr ?_
  filter_upwards [hW.mem_nhds hi] with q hq
  exact (ThF_local B i q hq).symm

lemma cont_ThI : Continuous (ThI B) := by
  refine (openQuot_qA (ρ := ρ) continuous_of_discreteTopology).isQuotientMap.continuous_iff.mpr ?_
  have : (ThI B ∘ qA ρ) = fun x : MilnorE G × (Fin n → ℂ) =>
      (⟨(mkB x.1, assocMk (unitaryStd n) (milnorEMap (toUnitary B) x.1) (Bi B *ᵥ x.2)), rfl⟩ : PT B) := by
    funext x
    exact ThI_eq B x.1 x.2
  rw [this]
  refine Continuous.subtype_mk ?_ _
  refine ((openQuot_mkB (H := G)).continuous.comp continuous_fst).prodMk ?_
  have hE := cont_rmul_emap (toUnitary B) continuous_of_discreteTopology (fun _ : Unit => (1 : UG n))
    continuous_const
  have hE' : Continuous fun x : MilnorE G => milnorEMap (toUnitary B) x := by
    have := hE.comp (continuous_const.prodMk continuous_id : Continuous fun x : MilnorE G => ((), x))
    simpa [Function.comp_def, rmul_one] using this
  exact (openQuot_qA (ρ := unitaryStd n) cont_ustd).continuous.comp
    ((hE'.comp continuous_fst).prodMk (continuous_const.matrix_mulVec continuous_snd))

noncomputable def Theta : PT B ≃ₜ Assoc ρ where
  toFun := ThF B
  invFun := ThI B
  left_inv := by
    rintro ⟨⟨b, z⟩, hp⟩
    induction b using Quotient.ind with
    | _ e =>
    induction z using Quotient.ind with
    | _ x =>
    obtain ⟨e', v⟩ := x
    obtain ⟨k, hk⟩ := Quotient.exact hp
    replace hk : milnorAct k (milnorEMap (toUnitary B) e) = e' := hk
    change ThI B (ThF B ⟨(mkB e, assocMk (unitaryStd n) e' v), hp⟩) = _
    rw [show ThF B ⟨(mkB e, assocMk (unitaryStd n) e' v), hp⟩ = _ from ThF_eq B e e' v k hk hp,
      ThI_eq]
    apply Subtype.ext
    refine Prod.ext rfl (Quotient.sound ⟨k, hk, ?_⟩)
    show (k : Mat n) *ᵥ (Bi B *ᵥ (Bm B *ᵥ ((k⁻¹ : UG n) : Mat n) *ᵥ v)) = v
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Bi B), Bi_Bm, Matrix.one_mul, ← Submonoid.coe_mul, mul_inv_cancel,
      OneMemClass.coe_one, Matrix.one_mulVec]
  right_inv := by
    intro y
    induction y using Quotient.ind with
    | _ x =>
    obtain ⟨e, v⟩ := x
    change ThF B (ThI B (assocMk ρ e v)) = assocMk ρ e v
    rw [ThI_eq]
    refine (ThF_eq B e _ _ 1 (act_one _) _).trans ?_
    congr 1
    rw [inv_one, OneMemClass.coe_one, Matrix.one_mulVec, Matrix.mulVec_mulVec, Bm_Bi,
      Matrix.one_mulVec]
  continuous_toFun := cont_ThF B
  continuous_invFun := cont_ThI B

end Theta

end MO206638Pf

namespace MO206638Pf

lemma part4 {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] (n : ℕ)
    (ρ σ : Rep G n) (hiso : RepIso ρ σ) (M : InvHermForm ρ) (B : OrthonormalBasis' M)
    (M' : InvHermForm σ) (B' : OrthonormalBasis' M') :
    Homotopic (milnorBMap (toUnitary B)) (milnorBMap (toUnitary B')) := by
  obtain ⟨A, hA⟩ := hiso
  set C : Matrix.GeneralLinearGroup (Fin n) ℂ := B'.basis⁻¹ * A * B.basis with hCdef
  have hC : ∀ g, (C : Mat n) * ((toUnitary B g : UG n) : Mat n) =
      ((toUnitary B' g : UG n) : Mat n) * (C : Mat n) := by
    intro g
    rw [phi_coe, phi_coe, hCdef]
    simp only [Units.val_mul, Bm, Bi, ρM, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (B.basis : Mat n), Units.mul_inv, Matrix.one_mul,
      ← Matrix.mul_assoc (B'.basis : Mat n), Units.mul_inv, Matrix.one_mul,
      ← Matrix.mul_assoc (A : Mat n), hA g, Matrix.mul_assoc]
  obtain ⟨U, hU⟩ := intertwiner (toUnitary B) (toUnitary B') C hC
  have hU' : ∀ g, toUnitary B' g = U * toUnitary B g * U⁻¹ := by
    intro g
    apply Subtype.ext
    show ((toUnitary B' g : UG n) : Mat n) = (U : Mat n) * ((toUnitary B g : UG n) : Mat n) *
      star (U : Mat n)
    rw [hU g, Matrix.mul_assoc, umul', Matrix.mul_one]
  exact homotopic_conj (toUnitary B) (toUnitary B') continuous_of_discreteTopology U hU'
    (joined_one U⁻¹)

lemma part5 {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] (n : ℕ)
    (ρ : Rep G n) (M : InvHermForm ρ) (B : OrthonormalBasis' M) :
    ∃ Θ : PullbackTotal (milnorBMap (toUnitary B)) (assocProj (unitaryStd n)) ≃ₜ Assoc ρ,
      (∀ p, assocProj ρ (Θ p) = p.1.1) ∧
      ∀ (e : MilnorE G) (e' : MilnorE (Matrix.unitaryGroup (Fin n) ℂ))
        (h : milnorBMap (toUnitary B) (Quotient.mk (milnorBaseSetoid G) e) =
          Quotient.mk (milnorBaseSetoid _) e'),
        ∃ L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ), ∀ v : Fin n → ℂ,
          Θ ⟨(Quotient.mk (milnorBaseSetoid G) e, assocMk (unitaryStd n) e' v), h⟩ =
            assocMk ρ e (L v) := by
  refine ⟨Theta B, ?_, ?_⟩
  · rintro ⟨⟨b, z⟩, hp⟩
    induction b using Quotient.ind with
    | _ e =>
    induction z using Quotient.ind with
    | _ x =>
    obtain ⟨e', v⟩ := x
    obtain ⟨k, hk⟩ := Quotient.exact hp
    replace hk : milnorAct k (milnorEMap (toUnitary B) e) = e' := hk
    show assocProj ρ (ThF B ⟨(mkB e, assocMk (unitaryStd n) e' v), hp⟩) = mkB e
    rw [show ThF B ⟨(mkB e, assocMk (unitaryStd n) e' v), hp⟩ = _ from ThF_eq B e e' v k hk hp]
    rfl
  · intro e e' h
    obtain ⟨k, hk⟩ := Quotient.exact h
    replace hk : milnorAct k (milnorEMap (toUnitary B) e) = e' := hk
    refine ⟨Matrix.mulVecLin (Bm B * ((k⁻¹ : UG n) : Mat n)), fun v => ?_⟩
    rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    exact ThF_eq B e e' v k hk h

end MO206638Pf

theorem OMA.solution : type_of% @OMA.S_mo_206638.main := by
  intro G _ _ _ _
  exact ⟨fun n ρ => MO206638Pf.isCVB ρ continuous_of_discreteTopology,
    fun n => MO206638Pf.isCVB (unitaryStd n) MO206638Pf.cont_ustd,
    fun n ρ => MO206638Pf.exists_form ρ,
    fun n ρ σ hiso M B M' B' => MO206638Pf.part4 n ρ σ hiso M B M' B',
    fun n ρ M B => MO206638Pf.part5 n ρ M B⟩
