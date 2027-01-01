import OMAStatements.S_mo_484813_c2
import Mathlib

namespace P484813
open MeasureTheory Filter OMA.S_mo_484813_c2
open Real (negMulLog negMulLog_nonneg negMulLog_mul concaveOn_negMulLog)


section basic
variable {X A B : Type} [MeasurableSpace X] [Fintype A] [Fintype B] (μ : Measure X) [IsProbabilityMeasure μ]

lemma ent_equiv (e : A ≃ B) (f : X → A) : ent μ (e ∘ f) = ent μ f := by
  unfold ent
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  ext x; simp

variable [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]

lemma sum_fib {f : X → A} (hf : Measurable f) {s : Set X} (hs : MeasurableSet s) :
    ∑ a, μ.real (f ⁻¹' {a} ∩ s) = μ.real s := by
  rw [← measureReal_biUnion_finset]
  · congr 1; ext x; simp
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun x hx hx' => hab ?_
    rw [← show f x = a from hx.1, ← show f x = b from hx'.1]
  · intro a _; exact (hf (measurableSet_singleton a)).inter hs

lemma ent_nonneg (f : X → A) : 0 ≤ ent μ f :=
  Finset.sum_nonneg fun _ _ => negMulLog_nonneg measureReal_nonneg measureReal_le_one

lemma condEnt_nonneg (f : X → A) (g : X → B) : 0 ≤ condEnt μ f g := by
  refine Finset.sum_nonneg fun b _ => mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun a _ => ?_)
  refine negMulLog_nonneg (by positivity) (div_le_one_of_le₀ ?_ measureReal_nonneg)
  exact measureReal_mono Set.inter_subset_right

lemma chain {f : X → A} {g : X → B} (hf : Measurable f) (hg : Measurable g) :
    ent μ (fun x => (f x, g x)) = ent μ g + condEnt μ f g := by
  unfold ent condEnt
  rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hpre : ∀ a, (fun x => (f x, g x)) ⁻¹' {(a, b)} = f ⁻¹' {a} ∩ g ⁻¹' {b} := fun a => by ext x; simp
  simp_rw [hpre]
  have hsum := sum_fib μ hf (hg (measurableSet_singleton b))
  set q := μ.real (g ⁻¹' {b}) with hq
  by_cases h0 : q = 0
  · rw [h0]
    have : ∀ a, μ.real (f ⁻¹' {a} ∩ g ⁻¹' {b}) = 0 := fun a =>
      le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq (hq.symm.trans h0)) measureReal_nonneg
    simp [this]
  · have h1 : ∀ a, negMulLog (μ.real (f ⁻¹' {a} ∩ g ⁻¹' {b})) =
        μ.real (f ⁻¹' {a} ∩ g ⁻¹' {b}) / q * negMulLog q + q * negMulLog (μ.real (f ⁻¹' {a} ∩ g ⁻¹' {b}) / q) := fun a => by
      rw [← negMulLog_mul, mul_div_cancel₀ _ h0]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, hsum, div_self h0, one_mul, ← Finset.mul_sum]

lemma condEnt_le {f : X → A} {g : X → B} (hf : Measurable f) (hg : Measurable g) : condEnt μ f g ≤ ent μ f := by
  unfold condEnt ent
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  have hw : ∑ b, μ.real (g ⁻¹' {b}) = 1 := by
    have := sum_fib μ hg MeasurableSet.univ
    simpa using this
  have h := concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun b => μ.real (g ⁻¹' {b}))
    (p := fun b => μ.real (f ⁻¹' {a} ∩ g ⁻¹' {b}) / μ.real (g ⁻¹' {b})) (fun _ _ => measureReal_nonneg) hw
    (fun b _ => by simp only [Set.mem_Ici]; positivity)
  simp only [smul_eq_mul] at h
  refine h.trans_eq ?_
  congr 1
  rw [← sum_fib μ hg (hf (measurableSet_singleton a))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Set.inter_comm (g ⁻¹' {b})]
  by_cases h0 : μ.real (g ⁻¹' {b}) = 0
  · rw [h0, zero_mul]
    exact (le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq h0) measureReal_nonneg).symm
  · rw [mul_div_cancel₀ _ h0]

lemma ent_le_pair {f : X → A} {g : X → B} (hf : Measurable f) (hg : Measurable g) :
    ent μ f ≤ ent μ (fun x => (f x, g x)) := by
  have h := chain μ hg hf
  have h2 := ent_equiv μ (Equiv.prodComm A B) (fun x => (f x, g x))
  have h3 : (Equiv.prodComm A B) ∘ (fun x => (f x, g x)) = fun x => (g x, f x) := rfl
  rw [h3, h] at h2
  linarith [condEnt_nonneg μ g f]

lemma ent_map {Y : Type} [MeasurableSpace Y] {π : X → Y} (hπ : Measurable π) {f : Y → A} (hf : Measurable f) :
    ent (μ.map π) f = ent μ (f ∘ π) := by
  unfold ent
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_measureReal_apply hπ (hf (measurableSet_singleton a))]
  rfl

end basic

section dyn
variable {X A : Type} [MeasurableSpace X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  (μ : Measure X) [IsProbabilityMeasure μ] {T : X → X}

lemma meas_name (hT : Measurable T) {f : X → A} (hf : Measurable f) (n : ℕ) : Measurable (name T f n) :=
  measurable_pi_lambda _ fun i => hf.comp (hT.iterate i)

lemma fekete (hT : MeasurePreserving T μ μ) {f : X → A} (hf : Measurable f) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun n : ℕ => ent μ (name T f n) / n) atTop (nhds L) := by
  have hsub : Subadditive fun n => ent μ (name T f n) := by
    intro m n
    have h1 : ent μ (name T f (m + n)) = ent μ (fun x => (name T f m x, name T f n (T^[m] x))) := by
      rw [← ent_equiv μ (Fin.appendEquiv m n) (fun x => (name T f m x, name T f n (T^[m] x)))]
      congr 1
      funext x
      change _ = Fin.append (name T f m x) (name T f n (T^[m] x))
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; rfl
      · rw [Fin.append_right]
        simp only [name, Fin.val_natAdd]
        rw [← Function.iterate_add_apply, add_comm]
    have hTm := hT.iterate m
    have h2 : ent μ (fun x => name T f n (T^[m] x)) = ent μ (name T f n) := by
      have := ent_map μ hTm.measurable (meas_name hT.measurable hf n)
      rw [hTm.map_eq] at this
      exact this.symm
    have h3 := chain μ (f := fun x => name T f n (T^[m] x)) (g := name T f m)
      ((meas_name hT.measurable hf n).comp hTm.measurable) (meas_name hT.measurable hf m)
    have h4 := condEnt_le μ (f := fun x => name T f n (T^[m] x)) (g := name T f m)
      ((meas_name hT.measurable hf n).comp hTm.measurable) (meas_name hT.measurable hf m)
    have h5 := ent_equiv μ (Equiv.prodComm _ _) (fun x => (name T f m x, name T f n (T^[m] x)))
    have h6 : (Equiv.prodComm _ _) ∘ (fun x => (name T f m x, name T f n (T^[m] x))) = fun x => (name T f n (T^[m] x), name T f m x) := rfl
    rw [h6, h3] at h5
    change ent μ (name T f (m + n)) ≤ _
    rw [h1]; linarith
  have h0 : ∀ n : ℕ, 0 ≤ ent μ (name T f n) / n := fun n => div_nonneg (ent_nonneg μ _) (Nat.cast_nonneg n)
  have ht := hsub.tendsto_lim ⟨0, by rintro _ ⟨n, rfl⟩; exact h0 n⟩
  exact ⟨_, ge_of_tendsto' ht h0, ht⟩

end dyn

/-- limsup of the rate -/
noncomputable def rate {X A : Type} [MeasurableSpace X] [Fintype A] (μ : Measure X) (T : X → X) (f : X → A) : ENNReal :=
  limsup (fun n : ℕ => ENNReal.ofReal (ent μ (name T f n) / n)) atTop

noncomputable def relRate {X A B : Type} [MeasurableSpace X] [Fintype A] [Fintype B] (μ : Measure X) (T : X → X) (f : X → A)
    (g : X → B) : ENNReal :=
  limsup (fun n : ℕ => ENNReal.ofReal (condEnt μ (name T f n) (name T g n) / n)) atTop

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {T : X → X}

lemma join_ent {k l : ℕ} (f : X → Fin k) (g : X → Fin l) (n : ℕ) :
    ent μ (name T (fun x => finProdFinEquiv (f x, g x)) n) = ent μ (fun x => (name T f n x, name T g n x)) := by
  rw [← ent_equiv μ ((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin k) (fun _ => Fin l)).symm.trans
    (Equiv.piCongrRight fun _ => finProdFinEquiv)) (fun x => (name T f n x, name T g n x))]
  rfl

lemma meas_join {k l : ℕ} {f : X → Fin k} {g : X → Fin l} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => finProdFinEquiv (f x, g x)) :=
  (measurable_of_countable (finProdFinEquiv : Fin k × Fin l → Fin (k * l))).comp (hf.prodMk hg)

lemma rate_join (hT : MeasurePreserving T μ μ) {k l : ℕ} {f : X → Fin k} {g : X → Fin l} (hf : Measurable f) (hg : Measurable g) :
    rate μ T (fun x => finProdFinEquiv (f x, g x)) = rate μ T g + relRate μ T f g := by
  obtain ⟨L, hL0, hL⟩ := fekete μ hT (meas_join hf hg)
  obtain ⟨L', hL0', hL'⟩ := fekete μ hT hg
  have hd : Tendsto (fun n : ℕ => condEnt μ (name T f n) (name T g n) / n) atTop (nhds (L - L')) := by
    refine (hL.sub hL').congr fun n => ?_
    rw [join_ent, chain μ (meas_name hT.measurable hf n) (meas_name hT.measurable hg n)]
    ring
  have hd0 : 0 ≤ L - L' := ge_of_tendsto' hd fun n => div_nonneg (condEnt_nonneg μ _ _) (Nat.cast_nonneg n)
  rw [rate, rate, relRate, (ENNReal.tendsto_ofReal hL).limsup_eq, (ENNReal.tendsto_ofReal hL').limsup_eq,
    (ENNReal.tendsto_ofReal hd).limsup_eq, ← ENNReal.ofReal_add hL0' hd0]
  congr 1; ring

lemma rate_le_join (hT : MeasurePreserving T μ μ) {k l : ℕ} {f : X → Fin k} {g : X → Fin l} (hf : Measurable f) (hg : Measurable g) :
    rate μ T f ≤ rate μ T (fun x => finProdFinEquiv (f x, g x)) := by
  refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [join_ent]
  gcongr
  exact ent_le_pair μ (meas_name hT.measurable hf n) (meas_name hT.measurable hg n)

lemma rate_map {Y : Type} [MeasurableSpace Y] {S : Y → Y} {π : X → Y} (hS : Measurable S) (hπ : Measurable π)
    (h : π ∘ T = S ∘ π) {l : ℕ} {β : Y → Fin l} (hβ : Measurable β) : rate (μ.map π) S β = rate μ T (β ∘ π) := by
  unfold rate
  congr 1
  funext n
  rw [ent_map μ hπ (meas_name hS hβ n)]
  congr 3
  funext x i
  have : ∀ m : ℕ, π (T^[m] x) = S^[m] (π x) := fun m =>
    (Function.Semiconj.iterate_right (f := π) (ga := T) (gb := S) (fun y => congrFun h y) m) x
  simp [name, this]

lemma formula {Y : Type} [MeasurableSpace Y] {S : Y → Y} {π : X → Y} (hT : MeasurePreserving T μ μ) (hS : Measurable S)
    (hπ : Measurable π) (h : π ∘ T = S ∘ π) : entropy μ T = entropy (μ.map π) S + relEntropy μ T π := by
  have le_ent : ∀ {k : ℕ} {f : X → Fin k}, Measurable f → rate μ T f ≤ entropy μ T := fun {k f} hf =>
    le_iSup_of_le k (le_iSup_of_le f (le_iSup_of_le hf le_rfl))
  apply le_antisymm
  · refine iSup_le fun k => iSup_le fun f => iSup_le fun hf => ?_
    have h1 : rate μ T f ≤ entropy (μ.map π) S + ⨅ (l : ℕ) (β : Y → Fin l) (_ : Measurable β), relRate μ T f (β ∘ π) := by
      simp_rw [ENNReal.add_iInf]
      refine le_iInf fun l => le_iInf fun β => le_iInf fun hβ => ?_
      refine (rate_le_join μ hT hf (hβ.comp hπ)).trans ?_
      rw [rate_join μ hT hf (hβ.comp hπ), ← rate_map μ hS hπ h hβ]
      gcongr
      exact le_iSup_of_le l (le_iSup_of_le β (le_iSup_of_le hβ le_rfl))
    refine h1.trans ?_
    gcongr
    exact le_iSup_of_le k (le_iSup_of_le f (le_iSup_of_le hf le_rfl))
  · by_cases hE : entropy μ T = ⊤
    · rw [hE]; exact le_top
    have key : ∀ {k : ℕ} {f : X → Fin k}, Measurable f → ∀ {l : ℕ} {β : Y → Fin l}, Measurable β →
        rate (μ.map π) S β + (⨅ (l : ℕ) (β : Y → Fin l) (_ : Measurable β), relRate μ T f (β ∘ π)) ≤ entropy μ T := by
      intro k f hf l β hβ
      refine le_trans ?_ (le_ent (meas_join hf (hβ.comp hπ)))
      rw [rate_join μ hT hf (hβ.comp hπ), ← rate_map μ hS hπ h hβ]
      gcongr
      exact iInf_le_of_le l (iInf_le_of_le β (iInf_le_of_le hβ le_rfl))
    have hone : Measurable (fun _ : Y => (0 : Fin 1)) := measurable_const
    have key2 : ∀ {k : ℕ} {f : X → Fin k}, Measurable f →
        entropy (μ.map π) S + (⨅ (l : ℕ) (β : Y → Fin l) (_ : Measurable β), relRate μ T f (β ∘ π)) ≤ entropy μ T := by
      intro k f hf
      have hG := le_add_self.trans (key hf hone)
      refine add_le_of_le_tsub_right_of_le hG ?_
      refine iSup_le fun l => iSup_le fun β => iSup_le fun hβ => ?_
      exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top hE hG) (key hf hβ)
    have hone' : Measurable (fun _ : X => (0 : Fin 1)) := measurable_const
    have hS' := le_self_add.trans (key2 hone')
    refine add_le_of_le_tsub_left_of_le hS' ?_
    refine iSup_le fun k => iSup_le fun f => iSup_le fun hf => ?_
    exact ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top hE hS') (key2 hf)

end P484813

open P484813 OMA.S_mo_484813_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_484813_c2.main := by
  intro X Y _ _ μ _ T S π hT hS hπ h
  have hf := formula μ hT hS hπ h
  refine ⟨hf, fun hfin => ?_⟩
  rw [hf]
  exact ENNReal.add_sub_cancel_left hfin
