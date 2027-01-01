import OMAStatements.S_arxiv_2103_07435_c2
import Mathlib

namespace GW2103

open MeasureTheory OMA.S_arxiv_2103_07435_c2

variable {X : Type} [MeasurableSpace X]

theorem meas_zpow {T : Equiv.Perm X} (h1 : Measurable T) (h2 : Measurable T.symm) (k : ℤ) :
    Measurable (T ^ k : Equiv.Perm X) := by
  have hn : ∀ n : ℕ, Measurable (T ^ n : Equiv.Perm X) := by
    intro n; rw [Equiv.Perm.coe_pow]; exact h1.iterate n
  have hn' : ∀ n : ℕ, Measurable (T⁻¹ ^ n : Equiv.Perm X) := by
    intro n; rw [Equiv.Perm.coe_pow]; exact Measurable.iterate (f := ⇑(T⁻¹)) h2 n
  cases k with
  | ofNat n => simpa using hn n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hn' _

theorem mp_zpow {T : Equiv.Perm X} {μ : Measure X} (h1 : MeasurePreserving T μ μ)
    (h2 : Measurable T.symm) (k : ℤ) : MeasurePreserving (T ^ k : Equiv.Perm X) μ μ := by
  have hi : MeasurePreserving (⇑(T⁻¹)) μ μ := by
    refine ⟨h2, ?_⟩
    conv_lhs => rw [← h1.map_eq]
    rw [Measure.map_map (show Measurable (⇑(T⁻¹)) from h2) h1.measurable]
    have : (⇑T⁻¹ ∘ ⇑T) = id := by ext x; simp
    rw [this, Measure.map_id]
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    rw [Equiv.Perm.coe_pow]; exact h1.iterate n
  | negSucc n => rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; exact hi.iterate _

/-- restricting a product measure along an injection gives a product measure -/
theorem pi_inj {κ ι : Type} [Fintype κ] [Fintype ι] (μ : Measure X) [IsProbabilityMeasure μ]
    (e : κ → ι) (he : Function.Injective e) :
    (Measure.pi fun _ : ι => μ).map (fun x j => x (e j)) = Measure.pi fun _ : κ => μ := by
  classical
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hm : Measurable (fun (x : ι → X) j => x (e j)) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply _
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun (x : ι → X) j => x (e j)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i => ⋂ j : κ, ⋂ _ : e j = i, s j) := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_iInter]
    exact ⟨fun h i j hj => hj ▸ h j, fun h j => h _ j rfl⟩
  rw [this, Measure.pi_pi]
  have h1 : ∀ j, μ (⋂ j' : κ, ⋂ _ : e j' = e j, s j') = μ (s j) := by
    intro j; congr 1; ext x
    simp only [Set.mem_iInter]
    exact ⟨fun h => h j rfl, fun h j' hj' => he hj' ▸ h⟩
  rw [← Finset.prod_congr rfl (fun j _ => h1 j),
    ← Finset.prod_image (s := Finset.univ) (g := e)
      (f := fun i => μ (⋂ j' : κ, ⋂ _ : e j' = i, s j')) (fun a _ b _ h => he h)]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  have : (⋂ j' : κ, ⋂ _ : e j' = i, s j') = Set.univ := by
    ext x; simp only [Set.mem_iInter, Set.mem_univ, iff_true]
    intro j hj; exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩) hi
  rw [this, measure_univ]

theorem meas_phi {T : Equiv.Perm X} (h1 : Measurable T) (h2 : Measurable T.symm) {κ ι : Type}
    (f : ι → κ) (k : ι → ℤ) : Measurable (fun (y : κ → X) i => (T ^ k i : Equiv.Perm X) (y (f i))) :=
  measurable_pi_lambda _ fun i => (meas_zpow h1 h2 _).comp (measurable_pi_apply _)

theorem off_inj {T : Equiv.Perm X} {μ : Measure X} [IsProbabilityMeasure μ]
    (h1 : MeasurePreserving T μ μ) (h2 : Measurable T.symm) {n : ℕ} (f : Fin n → Fin n)
    (k : Fin n → ℤ) (hf : Function.Injective f) :
    offDiagonal T μ f k = Measure.pi fun _ => μ := by
  have hm : Measurable (fun (x : Fin n → X) j => x (f j)) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply _
  have h3 := meas_phi h1.measurable h2 (fun i : Fin n => i) k
  have : offDiagonal T μ f k = ((Measure.pi fun _ : Fin n => μ).map (fun x j => x (f j))).map
      (fun (y : Fin n → X) i => (T ^ k i : Equiv.Perm X) (y i)) := by
    rw [Measure.map_map h3 hm]; rfl
  rw [this, pi_inj μ f hf]
  exact (measurePreserving_pi _ _ fun i => mp_zpow h1 h2 (k i)).map_eq

variable [StandardBorelSpace X]

theorem meas_graph {T : Equiv.Perm X} (h1 : Measurable T) (h2 : Measurable T.symm) (m : ℤ) :
    MeasurableSet {p : X × X | p.2 = (T ^ m : Equiv.Perm X) p.1} :=
  measurableSet_eq_fun measurable_snd ((meas_zpow h1 h2 m).comp measurable_fst)

theorem meas_rel {T : Equiv.Perm X} (h1 : Measurable T) (h2 : Measurable T.symm) (m : ℤ) {n : ℕ}
    (i j : Fin n) : MeasurableSet {x : Fin n → X | x j = (T ^ m : Equiv.Perm X) (x i)} :=
  measurableSet_eq_fun (measurable_pi_apply j) ((meas_zpow h1 h2 m).comp (measurable_pi_apply i))

theorem off_rel {T : Equiv.Perm X} {μ : Measure X} [IsProbabilityMeasure μ]
    (h1 : Measurable T) (h2 : Measurable T.symm) {n : ℕ} (f : Fin n → Fin n)
    (k : Fin n → ℤ) {i j : Fin n} (hf : f i = f j) :
    ∀ᵐ x ∂(offDiagonal T μ f k), x j = (T ^ (k j - k i) : Equiv.Perm X) (x i) := by
  rw [offDiagonal, ae_map_iff (meas_phi h1 h2 f k).aemeasurable (meas_rel h1 h2 _ i j)]
  refine Filter.Eventually.of_forall fun y => ?_
  simp only
  rw [hf, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]

theorem eq_of_const {ι : Type} [Fintype ι] (ν : Measure (ι → X)) [IsProbabilityMeasure ν] (p : X)
    (h : ∀ i, ∀ᵐ x ∂ν, x i = p) : ν = Measure.dirac fun _ => p := by
  have h1 : ∀ᵐ x ∂ν, x = fun _ => p := by
    filter_upwards [ae_all_iff.2 h] with x hx
    funext i; exact hx i
  calc ν = ν.map id := Measure.map_id.symm
    _ = ν.map (fun _ => fun _ => p) := Measure.map_congr h1
    _ = _ := by rw [Measure.map_const, measure_univ, one_smul]

/-- a product measure carried by the graph of a map is a point mass -/
theorem const_of_graph {T : Equiv.Perm X} {μ : Measure X} [IsProbabilityMeasure μ]
    (h1 : Measurable T) (h2 : Measurable T.symm) (m : ℤ)
    (h : ∀ᵐ p ∂(μ.prod μ), p.2 = (T ^ m : Equiv.Perm X) p.1) : ∃ p : X, ∀ᵐ x ∂μ, x = p := by
  have h3 := Measure.ae_ae_of_ae_prod h
  obtain ⟨a, ha⟩ := h3.exists
  exact ⟨(T ^ m : Equiv.Perm X) a, ha⟩

theorem joining_map {T : Equiv.Perm X} {μ : Measure X} (h1 : Measurable T) {n m : ℕ}
    {ν : Measure (Fin n → X)} (hν : IsErgodicSelfJoining T μ n ν) (e : Fin m → Fin n) :
    IsErgodicSelfJoining T μ m (ν.map fun x j => x (e j)) := by
  obtain ⟨hp, he, hm⟩ := hν
  have hme : Measurable (fun (x : Fin n → X) j => x (e j)) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply _
  refine ⟨Measure.isProbabilityMeasure_map hme.aemeasurable, ?_, fun i => ?_⟩
  · refine MeasurePreserving.ergodic_of_ergodic_semiconj (g := fun (x : Fin n → X) j => x (e j))
      ⟨hme, rfl⟩ he ?_ ?_
    all_goals first | exact (fun x => rfl) | fun_prop
  · rw [Measure.map_map (measurable_pi_apply _) hme]; exact hm (e i)

end GW2103

open GW2103 MeasureTheory OMA.S_arxiv_2103_07435_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07435_c2.main := by
  classical
  intro X _ _ μ _ T hT hT' herg h2 N
  have hmp : MeasurePreserving T μ μ := herg.toMeasurePreserving
  constructor
  · intro h n hn ν hν hpw
    obtain ⟨f, k, hfk⟩ := h n hn ν hν
    by_cases hf : Function.Injective f
    · rw [hfk, off_inj hmp hT' f k hf]
    · simp only [Function.Injective, not_forall] at hf
      obtain ⟨i, j, hij, hne⟩ := hf
      have hrel := off_rel (μ := μ) hT hT' f k hij
      rw [← hfk] at hrel
      have hp : Measurable (fun x : Fin n → X => (x i, x j)) := by fun_prop
      have h3 : ∀ᵐ p ∂(μ.prod μ), p.2 = (T ^ (k j - k i) : Equiv.Perm X) p.1 := by
        rw [← hpw i j hne, ae_map_iff hp.aemeasurable (meas_graph hT hT' _)]
        exact hrel
      obtain ⟨p, hp⟩ := const_of_graph hT hT' _ h3
      have := hν.1
      rw [eq_of_const ν p fun i => ?_, eq_of_const (Measure.pi fun _ : Fin n => μ) p fun i => ?_]
      · have h5 : (Measure.pi fun _ : Fin n => μ).map (fun x => x i) = μ :=
          (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq
        rw [← h5] at hp
        exact ae_of_ae_map (f := fun x : Fin n → X => x i) (measurable_pi_apply i).aemeasurable hp
      · rw [← hν.2.2 i] at hp
        exact ae_of_ae_map (f := fun x : Fin n → X => x i) (measurable_pi_apply i).aemeasurable hp
  · intro h n hn ν hν
    have hνp := hν.1
    -- the relation "coordinate `j` is a power of `T` applied to coordinate `i`"
    let R : Setoid (Fin n) :=
      { r := fun i j => ∃ m : ℤ, ∀ᵐ x ∂ν, x j = (T ^ m : Equiv.Perm X) (x i)
        iseqv := by
          refine ⟨fun i => ⟨0, by simp⟩, ?_, ?_⟩
          · rintro i j ⟨m, hm⟩
            refine ⟨-m, hm.mono fun x hx => ?_⟩
            rw [hx, ← Equiv.Perm.mul_apply, ← zpow_add]; simp
          · rintro i j l ⟨m, hm⟩ ⟨m', hm'⟩
            refine ⟨m' + m, ?_⟩
            filter_upwards [hm, hm'] with x hx hx'
            rw [hx', hx, ← Equiv.Perm.mul_apply, ← zpow_add] }
    let Q := Quotient R
    let rep : Q → Fin n := Quotient.out
    have hrepinj : Function.Injective rep := Quotient.out_injective
    have hpow : ∀ i : Fin n, ∃ m : ℤ, ∀ᵐ x ∂ν, x i = (T ^ m : Equiv.Perm X) (x (rep ⟦i⟧)) :=
      fun i => Quotient.mk_out (s := R) i
    choose k hk using hpow
    have : Fintype Q := Fintype.ofFinite Q
    let m := Fintype.card Q
    let ε : Fin m ≃ Q := (Fintype.equivFin Q).symm
    have hm : m ≤ N := (by simpa using Fintype.card_le_of_injective rep hrepinj : m ≤ n).trans hn
    let e : Fin m → Fin n := fun j => rep (ε j)
    have he : Function.Injective e := hrepinj.comp ε.injective
    have hme : Measurable (fun (x : Fin n → X) j => x (e j)) :=
      measurable_pi_lambda _ fun j => measurable_pi_apply _
    have hpi : ν.map (fun x j => x (e j)) = Measure.pi fun _ => μ := by
      refine h m hm _ (joining_map hT hν e) fun a b hab => ?_
      have h3 := joining_map hT hν ![e a, e b]
      obtain ⟨f, l, hfl⟩ := h2 _ h3
      have hp2 : Measurable (fun (x : Fin n → X) j => x ((![e a, e b] : Fin 2 → Fin n) j)) :=
        measurable_pi_lambda _ fun j => measurable_pi_apply _
      have hfi : Function.Injective f := by
        have h01 : f 0 ≠ f 1 := by
          intro h01
          have h4 := off_rel (μ := μ) hT hT' f l h01
          rw [← hfl, ae_map_iff hp2.aemeasurable (meas_rel hT hT' _ 0 1)] at h4
          have h5 : R.r (e a) (e b) := ⟨_, h4⟩
          have h6 : ε a = ε b := by
            have := Quotient.sound (s := R) h5
            simpa [e, rep, Q] using this
          exact hab (ε.injective h6)
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij h01 | exact absurd hij.symm h01
      rw [off_inj hmp hT' f l hfi] at hfl
      have h7 : (Measure.pi fun _ : Fin 2 => μ).map (fun x => (x 0, x 1)) = μ.prod μ :=
        (measurePreserving_finTwoArrow μ).map_eq
      rw [← h7, ← hfl, Measure.map_map (by fun_prop) hme, Measure.map_map (by fun_prop) hp2]
      rfl
    refine ⟨fun i => rep ⟦i⟧, k, ?_⟩
    let Ψ : (Fin m → X) → (Fin n → X) := fun y i => (T ^ k i : Equiv.Perm X) (y (ε.symm ⟦i⟧))
    have hΨ : Measurable Ψ := meas_phi hT hT' (fun i : Fin n => ε.symm ⟦i⟧) k
    have hcomp : (Ψ ∘ fun (x : Fin n → X) j => x (e j)) =
        fun x i => (T ^ k i : Equiv.Perm X) (x (rep ⟦i⟧)) := by
      funext x i; simp [Ψ, e]
    calc ν = ν.map id := Measure.map_id.symm
      _ = ν.map (Ψ ∘ fun (x : Fin n → X) j => x (e j)) := by
          refine Measure.map_congr ?_
          filter_upwards [ae_all_iff.2 hk] with x hx
          rw [hcomp]; funext i; exact hx i
      _ = (ν.map (fun (x : Fin n → X) j => x (e j))).map Ψ := (Measure.map_map hΨ hme).symm
      _ = ((Measure.pi fun _ : Fin n => μ).map (fun (x : Fin n → X) j => x (e j))).map Ψ := by
          rw [hpi, pi_inj μ e he]
      _ = offDiagonal T μ (fun i => rep ⟦i⟧) k := by
          rw [Measure.map_map hΨ hme, hcomp]; rfl
