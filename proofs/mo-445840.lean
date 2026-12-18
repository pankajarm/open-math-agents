import OMAStatements.S_mo_445840

namespace OMA.S_mo_445840_Proof

open OMA.S_mo_445840 Set Filter

section Part1

private lemma mem_residual_of_isOpen_dense {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) (hd : Dense U) : U ∈ residual X :=
  Filter.mem_countableGenerate_iff.mpr
    ⟨{U}, Set.singleton_subset_iff.mpr ⟨hU, hd⟩, Set.countable_singleton U, by simp⟩

private lemma hasBaireProperty_of_isOpen {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) : HasBaireProperty U := by
  refine ⟨U, hU, ?_⟩
  simp [symmDiff_self]

private lemma hasBaireProperty_compl {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : HasBaireProperty A) : HasBaireProperty Aᶜ := by
  rcases hA with ⟨U, hU, hres⟩
  refine ⟨interior Uᶜ, isOpen_interior, ?_⟩
  have hbd_open : IsOpen (Uᶜ \ interior Uᶜ)ᶜ := by
    rw [compl_sdiff, compl_compl]
    exact isOpen_interior.union hU
  have hbd_dense : Dense (Uᶜ \ interior Uᶜ)ᶜ := by
    rw [dense_iff_closure_eq, closure_compl]
    ext x
    simp only [mem_compl_iff, mem_univ, iff_true]
    intro hx
    exact (interior_subset hx).2 (interior_mono diff_subset hx)
  have hbd_res : (Uᶜ \ interior Uᶜ)ᶜ ∈ residual X :=
    mem_residual_of_isOpen_dense hbd_open hbd_dense
  refine Filter.mem_of_superset (Filter.inter_mem hres hbd_res) ?_
  intro x ⟨hx1, hx2⟩ hx_sd
  have hxAU : (x ∈ A ↔ x ∈ U) := by
    by_contra h
    exact hx1 (by simp [Set.mem_symmDiff] at *; tauto)
  have hxUI : (x ∈ Uᶜ ↔ x ∈ interior Uᶜ) := by
    constructor
    · intro hUc
      by_contra hni
      exact hx2 ⟨hUc, hni⟩
    · exact fun h => interior_subset h
  simp only [Set.mem_symmDiff, mem_compl_iff] at hx_sd
  tauto

private lemma hasBaireProperty_iUnion {X : Type*} [TopologicalSpace X]
    {A : ℕ → Set X} (hA : ∀ n, HasBaireProperty (A n)) :
    HasBaireProperty (⋃ n, A n) := by
  choose U hU hres using hA
  refine ⟨⋃ n, U n, isOpen_iUnion hU, ?_⟩
  refine Filter.mem_of_superset (countable_iInter_mem.mpr hres) ?_
  intro x hx hsd
  simp only [mem_iInter, mem_compl_iff] at hx
  simp only [Set.mem_symmDiff, mem_iUnion] at hsd
  rcases hsd with ⟨⟨n, hnA⟩, hnotU⟩ | ⟨⟨n, hnU⟩, hnotA⟩
  · exact hx n (Or.inl ⟨hnA, fun hn => hnotU ⟨n, hn⟩⟩)
  · exact hx n (Or.inr ⟨hnU, fun hn => hnotA ⟨n, hn⟩⟩)

private lemma hasBaireProperty_of_measurableSet {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} (hA : MeasurableSet A) :
    HasBaireProperty A := by
  rw [BorelSpace.measurable_eq (α := X)] at hA
  induction hA with
  | basic s hs => exact hasBaireProperty_of_isOpen hs
  | empty => exact hasBaireProperty_of_isOpen isOpen_empty
  | compl s _ ih => exact hasBaireProperty_compl ih
  | iUnion f _ ih => exact hasBaireProperty_iUnion ih

private lemma baireMeasurable_of_measurable {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {g : X → Y} (hg : Measurable g) : BaireMeasurable g :=
  fun _ hV => hasBaireProperty_of_measurableSet (hg hV.measurableSet)

private lemma quotient_inj_of_isReduction {X Y : Type*} {E : Setoid X} {F : Setoid Y}
    {g : X → Y} (hg : IsReduction E F g) :
    ∃ φ : Quotient E → Quotient F, Function.Injective φ := by
  refine ⟨Quotient.lift (fun x => Quotient.mk F (g x)) (fun x y h => Quotient.sound ((hg x y).mp h)),
    ?_⟩
  intro q₁ q₂ hq
  refine Quotient.inductionOn₂ q₁ q₂ (fun x y h => ?_) hq
  exact Quotient.sound ((hg x y).mpr (Quotient.exact h))

private lemma part1 {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (E : Setoid X) (F : Setoid Y) (h : BorelReducible E F) :
    BaireReducible E F ∧ ∃ φ : Quotient E → Quotient F, Function.Injective φ := by
  rcases h with ⟨g, hg_meas, hg_red⟩
  exact ⟨⟨g, baireMeasurable_of_measurable hg_meas, hg_red⟩, quotient_inj_of_isReduction hg_red⟩

end Part1

section Part2

private def flipHead (N : ℕ) (t : Fin N → Bool) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun x n := if h : n < N then xor (x n) (t ⟨n, h⟩) else x n
  invFun x n := if h : n < N then xor (x n) (t ⟨n, h⟩) else x n
  left_inv x := by
    ext n
    by_cases h : n < N
    · simp [h, Bool.xor_assoc]
    · simp [h]
  right_inv x := by
    ext n
    by_cases h : n < N
    · simp [h, Bool.xor_assoc]
    · simp [h]
  continuous_toFun := by
    refine continuous_pi fun n => ?_
    by_cases h : n < N
    · simp only [h, ↓reduceDIte]
      exact (continuous_of_discreteTopology (f := fun b => xor b (t ⟨n, h⟩))).comp
        (continuous_apply n)
    · simp only [h, ↓reduceDIte]
      exact continuous_apply n
  continuous_invFun := by
    refine continuous_pi fun n => ?_
    by_cases h : n < N
    · simp only [h, ↓reduceDIte]
      exact (continuous_of_discreteTopology (f := fun b => xor b (t ⟨n, h⟩))).comp
        (continuous_apply n)
    · simp only [h, ↓reduceDIte]
      exact continuous_apply n

private lemma flipHead_E0 (N : ℕ) (t : Fin N → Bool) (x : ℕ → Bool) :
    E0.r x (flipHead N t x) := by
  refine ⟨N, fun n hn => ?_⟩
  have h : ¬ n < N := not_lt.mpr hn
  simp [flipHead, h]

private lemma homeomorph_preimage_residual {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [BaireSpace X] [BaireSpace Y]
    (e : X ≃ₜ Y) {s : Set Y} (hs : s ∈ residual Y) : e ⁻¹' s ∈ residual X := by
  rcases mem_residual.mp hs with ⟨t, ht_sub, ht_gδ, ht_dense⟩
  refine mem_residual.mpr ⟨e ⁻¹' t, preimage_mono ht_sub, ht_gδ.preimage e.continuous, ?_⟩
  have heq : e ⁻¹' t = e.symm '' t := by
    ext x
    simp only [mem_preimage, mem_image]
    exact ⟨fun h => ⟨e x, h, e.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ => by rw [← hyx, e.apply_symm_apply]; exact hy⟩
  rw [heq]
  intro x
  rw [← e.symm.image_closure]
  exact ⟨e x, ht_dense (e x), e.symm_apply_apply x⟩

private lemma open_contains_cylinder {U : Set (ℕ → Bool)} (hU : IsOpen U) {x₀ : ℕ → Bool}
    (hx₀ : x₀ ∈ U) :
    ∃ N : ℕ, {x : ℕ → Bool | ∀ n < N, x n = x₀ n} ⊆ U := by
  rw [isOpen_pi_iff] at hU
  rcases hU x₀ hx₀ with ⟨I, u, hu, hsub⟩
  let N : ℕ := I.sup id + 1
  refine ⟨N, fun x hx => hsub ?_⟩
  intro i hi
  have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  rw [hx i hiN]
  exact (hu i hi).2

private lemma e0_zero_one_law {A : Set (ℕ → Bool)}
    (hB : HasBaireProperty A) (hinv : ∀ x y, E0.r x y → (x ∈ A ↔ y ∈ A)) :
    A ∈ residual (ℕ → Bool) ∨ Aᶜ ∈ residual (ℕ → Bool) := by
  rcases hB with ⟨U, hU, hres⟩
  by_cases hne : U.Nonempty
  · left
    rcases hne with ⟨x₀, hx₀⟩
    rcases open_contains_cylinder hU hx₀ with ⟨N, hcyl⟩
    have hpre : ∀ t : Fin N → Bool, (flipHead N t) ⁻¹' (symmDiff A U)ᶜ ∈ residual (ℕ → Bool) :=
      fun t => homeomorph_preimage_residual (flipHead N t) hres
    have hinter : (⋂ t : Fin N → Bool, (flipHead N t) ⁻¹' (symmDiff A U)ᶜ) ∈ residual (ℕ → Bool) :=
      countable_iInter_mem.mpr hpre
    refine Filter.mem_of_superset hinter ?_
    intro x hx
    let t : Fin N → Bool := fun i => xor (x i.1) (x₀ i.1)
    have hxt : flipHead N t x ∈ U := by
      apply hcyl
      intro n hn
      change (if h : n < N then xor (x n) (t ⟨n, h⟩) else x n) = x₀ n
      simp only [hn, ↓reduceDIte, t]
      cases x n <;> cases x₀ n <;> rfl
    have hiff : flipHead N t x ∈ A ↔ flipHead N t x ∈ U := by
      simpa using mem_iInter.mp hx t
    exact (hinv x (flipHead N t x) (flipHead_E0 N t x)).mpr (hiff.mpr hxt)
  · right
    rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    convert hres using 1
    ext x
    simp [Set.mem_symmDiff]

private lemma e0_generic_ergodicity (f : (ℕ → Bool) → (ℕ → Bool))
    (hf_baire : BaireMeasurable f) (hf_inv : ∀ x y, E0.r x y → f x = f y) :
    ∃ y₀ : ℕ → Bool, {x : ℕ → Bool | f x = y₀} ∈ residual (ℕ → Bool) := by
  have hcoord : ∀ n : ℕ, {x | f x n = true} ∈ residual (ℕ → Bool) ∨
      {x | f x n = false} ∈ residual (ℕ → Bool) := by
    intro n
    have hopen : IsOpen {y : ℕ → Bool | y n = true} := by
      have heq : {y : ℕ → Bool | y n = true} = ({y : ℕ → Bool | y n = false})ᶜ := by
        ext y; cases y n <;> simp
      rw [heq]
      exact (isClosed_eq (continuous_apply n) continuous_const).isOpen_compl
    have hB : HasBaireProperty {x | f x n = true} := hf_baire _ hopen
    have hinv : ∀ x y, E0.r x y → (x ∈ {x | f x n = true} ↔ y ∈ {x | f x n = true}) := by
      intro x y hxy
      simp [hf_inv x y hxy]
    rcases e0_zero_one_law hB hinv with h | h
    · exact Or.inl h
    · right
      convert h using 1
      ext x
      simp
  classical
  let y₀ : ℕ → Bool := fun n => if {x | f x n = true} ∈ residual (ℕ → Bool) then true else false
  refine ⟨y₀, ?_⟩
  have hres_n : ∀ n : ℕ, {x | f x n = y₀ n} ∈ residual (ℕ → Bool) := by
    intro n
    dsimp [y₀]
    split_ifs with h
    · exact h
    · exact (hcoord n).resolve_left h
  have heq : {x : ℕ → Bool | f x = y₀} = ⋂ n : ℕ, {x | f x n = y₀ n} := by
    ext x
    simp [funext_iff]
  rw [heq]
  exact countable_iInter_mem.mpr hres_n

private lemma borelEquivRel_E0 : BorelEquivRel (ℕ → Bool) E0 := by
  unfold BorelEquivRel
  have heq : {p : (ℕ → Bool) × (ℕ → Bool) | E0.r p.1 p.2} =
      ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {p : (ℕ → Bool) × (ℕ → Bool) | p.1 n = p.2 n} := by
    ext ⟨x, y⟩
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    rfl
  rw [heq]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
  have hclosed : IsClosed {p : (ℕ → Bool) × (ℕ → Bool) | p.1 n = p.2 n} :=
    isClosed_eq ((continuous_apply n).comp continuous_fst) ((continuous_apply n).comp continuous_snd)
  exact hclosed.measurableSet

private def bitNotHomeo : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun x n := !(x n)
  invFun x n := !(x n)
  left_inv x := by ext n; simp
  right_inv x := by ext n; simp
  continuous_toFun := continuous_pi fun n =>
    (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply n)
  continuous_invFun := continuous_pi fun n =>
    (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply n)

private lemma not_baireReducible_E0_eq : ¬ BaireReducible E0 (EqSetoid (ℕ → Bool)) := by
  rintro ⟨g, hg_baire, hg_red⟩
  have hg_inv : ∀ x y, E0.r x y → g x = g y := fun x y h => (hg_red x y).mp h
  rcases e0_generic_ergodicity g hg_baire hg_inv with ⟨y₀, hy₀⟩
  have hswap : bitNotHomeo ⁻¹' {x | g x = y₀} ∈ residual (ℕ → Bool) :=
    homeomorph_preimage_residual bitNotHomeo hy₀
  have hinter : ({x | g x = y₀} ∩ bitNotHomeo ⁻¹' {x | g x = y₀}) ∈ residual (ℕ → Bool) :=
    Filter.inter_mem hy₀ hswap
  have hne : ({x | g x = y₀} ∩ bitNotHomeo ⁻¹' {x | g x = y₀}).Nonempty :=
    (dense_of_mem_residual hinter).nonempty
  rcases hne with ⟨x, hx1, hx2⟩
  have hgx : g x = g (bitNotHomeo x) := hx1.trans hx2.symm
  have he0 : E0.r x (bitNotHomeo x) := (hg_red x (bitNotHomeo x)).mpr hgx
  rcases he0 with ⟨N, hN⟩
  have hcontra := hN N le_rfl
  simp [bitNotHomeo] at hcontra

private lemma not_borelReducible_E0_eq : ¬ BorelReducible E0 (EqSetoid (ℕ → Bool)) :=
  fun h => not_baireReducible_E0_eq (part1 E0 (EqSetoid (ℕ → Bool)) h).1

end Part2

section Part3

private def evenZeroSet : Set (ℕ → Bool) :=
  {x | ∀ n : ℕ, x (2 * n) = false}

private lemma isClosed_evenZeroSet : IsClosed evenZeroSet := by
  have heq : evenZeroSet = ⋂ n : ℕ, {x : ℕ → Bool | x (2 * n) = false} := by
    ext x; simp [evenZeroSet]
  rw [heq]
  exact isClosed_iInter fun n =>
    isClosed_eq (continuous_apply (2 * n)) continuous_const

private lemma dense_compl_evenZeroSet : Dense evenZeroSetᶜ := by
  rw [dense_iff_inter_open]
  intro U hU hne
  rcases hne with ⟨x₀, hx₀⟩
  rcases open_contains_cylinder hU hx₀ with ⟨N, hcyl⟩
  let x : ℕ → Bool := fun k => if k < N then x₀ k else true
  refine ⟨x, hcyl (fun n hn => by simp [x, hn]), ?_⟩
  intro hxC
  have h1 := hxC N
  have h2 : ¬ 2 * N < N := by omega
  simp [x, h2] at h1

private def sepE : Setoid (ℕ → Bool) where
  r x y := (x ∈ evenZeroSet ∧ y ∈ evenZeroSet ∧ E0.r x y) ∨ x = y
  iseqv :=
    { refl := fun _ => Or.inr rfl
      symm := fun h => by
        rcases h with ⟨hx, hy, he⟩ | rfl
        · exact Or.inl ⟨hy, hx, E0.symm he⟩
        · exact Or.inr rfl
      trans := fun h₁ h₂ => by
        rcases h₁ with ⟨hx, hy, he₁⟩ | rfl
        · rcases h₂ with ⟨_, hz, he₂⟩ | rfl
          · exact Or.inl ⟨hx, hz, E0.trans he₁ he₂⟩
          · exact Or.inl ⟨hx, hy, he₁⟩
        · exact h₂ }

private def consBool (b : Bool) (x : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | n + 1 => x n

private lemma continuous_consBool (b : Bool) : Continuous (consBool b) := by
  refine continuous_pi fun n => ?_
  cases n with
  | zero => exact continuous_const
  | succ k => exact continuous_apply k

private lemma consBool_inj (b : Bool) : Function.Injective (consBool b) := by
  intro x y h
  ext n
  have := congrFun h (n + 1)
  simpa [consBool] using this

private lemma borelEquivRel_sepE : BorelEquivRel (ℕ → Bool) sepE := by
  unfold BorelEquivRel
  have heq : {p : (ℕ → Bool) × (ℕ → Bool) | sepE.r p.1 p.2} =
      ((evenZeroSet ×ˢ evenZeroSet) ∩ {p | E0.r p.1 p.2}) ∪ {p | p.1 = p.2} := by
    ext ⟨x, y⟩
    simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_prod, and_assoc]
    rfl
  rw [heq]
  exact ((isClosed_evenZeroSet.measurableSet.prod isClosed_evenZeroSet.measurableSet).inter
    borelEquivRel_E0).union (isClosed_eq continuous_fst continuous_snd).measurableSet

private lemma borelEquivRel_eq : BorelEquivRel (ℕ → Bool) (EqSetoid (ℕ → Bool)) :=
  (isClosed_eq continuous_fst continuous_snd).measurableSet

private lemma baireReducible_sepE_eq : BaireReducible sepE (EqSetoid (ℕ → Bool)) := by
  classical
  let g : (ℕ → Bool) → (ℕ → Bool) := fun x =>
    if x ∈ evenZeroSet then consBool false (Quotient.out (Quotient.mk E0 x))
    else consBool true x
  have hred : IsReduction sepE (EqSetoid (ℕ → Bool)) g := by
    intro x y
    change ((x ∈ evenZeroSet ∧ y ∈ evenZeroSet ∧ E0.r x y) ∨ x = y) ↔ g x = g y
    by_cases hx : x ∈ evenZeroSet <;> by_cases hy : y ∈ evenZeroSet
    · simp only [hx, hy, true_and, g, ↓reduceIte]
      constructor
      · rintro (he | rfl)
        · congr 1
          exact congrArg Quotient.out (Quotient.sound he)
        · rfl
      · intro h
        left
        have hq : Quotient.mk E0 x = Quotient.mk E0 y := by
          have hout := consBool_inj false h
          rw [← Quotient.out_eq (Quotient.mk E0 x), ← Quotient.out_eq (Quotient.mk E0 y), hout]
        exact Quotient.exact hq
    · simp only [hx, hy, false_and, and_false, false_or, g, ↓reduceIte]
      constructor
      · rintro rfl; exact absurd hx hy
      · intro h
        have := congrFun h 0
        simp [consBool] at this
    · simp only [hx, hy, false_and, false_or, g, ↓reduceIte]
      constructor
      · rintro rfl; exact absurd hy hx
      · intro h
        have := congrFun h 0
        simp [consBool] at this
    · simp only [hx, hy, false_and, false_or, g, ↓reduceIte]
      exact ⟨fun h => by rw [h], fun h => consBool_inj true h⟩
  refine ⟨g, ?_, hred⟩
  intro V hV
  refine ⟨(consBool true) ⁻¹' V, hV.preimage (continuous_consBool true), ?_⟩
  have hres : evenZeroSetᶜ ∈ residual (ℕ → Bool) :=
    mem_residual_of_isOpen_dense isClosed_evenZeroSet.isOpen_compl dense_compl_evenZeroSet
  refine Filter.mem_of_superset hres ?_
  intro x hx hsd
  have hgx : g x = consBool true x := by
    have hx' : x ∉ evenZeroSet := hx
    simp [g, hx']
  simp only [Set.mem_symmDiff, mem_preimage, hgx] at hsd
  tauto

private def embedEvenZero : (ℕ → Bool) → (ℕ → Bool) := fun x n =>
  if n % 2 = 0 then false else x (n / 2)

private lemma continuous_embedEvenZero : Continuous embedEvenZero := by
  refine continuous_pi fun n => ?_
  dsimp [embedEvenZero]
  split_ifs
  · exact continuous_const
  · exact continuous_apply (n / 2)

private lemma not_borelReducible_sepE_eq : ¬ BorelReducible sepE (EqSetoid (ℕ → Bool)) := by
  rintro ⟨g, hg_meas, hg_red⟩
  apply not_borelReducible_E0_eq
  refine ⟨g ∘ embedEvenZero, hg_meas.comp continuous_embedEvenZero.measurable, ?_⟩
  intro x y
  dsimp only [Function.comp_apply]
  rw [← hg_red (embedEvenZero x) (embedEvenZero y)]
  have hxC : embedEvenZero x ∈ evenZeroSet := fun n => by
    simp [embedEvenZero]
  have hyC : embedEvenZero y ∈ evenZeroSet := fun n => by
    simp [embedEvenZero]
  constructor
  · intro ⟨N, hN⟩
    left
    refine ⟨hxC, hyC, 2 * N, fun k hk => ?_⟩
    dsimp [embedEvenZero]
    split_ifs
    · rfl
    · exact hN (k / 2) (by omega)
  · rintro (⟨_, _, N, hN⟩ | heq)
    · refine ⟨N, fun n hn => ?_⟩
      have h := hN (2 * n + 1) (by omega)
      simpa [embedEvenZero, show (2 * n + 1) / 2 = n by omega] using h
    · refine ⟨0, fun n _ => ?_⟩
      have h := congrFun heq (2 * n + 1)
      simpa [embedEvenZero, show (2 * n + 1) / 2 = n by omega] using h

end Part3

theorem main_proof : type_of% @OMA.S_mo_445840.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y _ _ _ _ _ _ E F h
    exact part1 E F h
  · exact ⟨e0_generic_ergodicity, borelEquivRel_E0, not_baireReducible_E0_eq,
      not_borelReducible_E0_eq⟩
  · exact ⟨sepE, EqSetoid (ℕ → Bool), borelEquivRel_sepE, borelEquivRel_eq,
      baireReducible_sepE_eq,
      quotient_inj_of_isReduction baireReducible_sepE_eq.choose_spec.2,
      not_borelReducible_sepE_eq⟩

end OMA.S_mo_445840_Proof

theorem OMA.solution : type_of% @OMA.S_mo_445840.main :=
  OMA.S_mo_445840_Proof.main_proof
