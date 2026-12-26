import OMAStatements.S_mo_409885
import Mathlib

namespace OMA_H_O
open NumberField MeasureTheory
open scoped NumberField.AdeleRing ENNReal

variable {K : Type} [Field K] [NumberField K]

noncomputable def f (v : InfinitePlace K) (x : (𝔸[K])ˣ) : ℝ := ‖(x : 𝔸[K]).1 v‖

lemma f_cont (v : InfinitePlace K) : Continuous (f v) := by
  unfold f
  exact continuous_norm.comp ((continuous_apply v).comp (continuous_fst.comp Units.continuous_val))

lemma f_mul (v : InfinitePlace K) (x y : (𝔸[K])ˣ) : f v (x * y) = f v x * f v y := by
  unfold f
  rw [← norm_mul]
  rfl

lemma f_one (v : InfinitePlace K) : f v (1 : (𝔸[K])ˣ) = 1 := by
  unfold f
  exact norm_one (α := v.Completion)

lemma f_pos (v : InfinitePlace K) (x : (𝔸[K])ˣ) : 0 < f v x := by
  have h := f_mul v x x⁻¹
  rw [mul_inv_cancel, f_one] at h
  have h0 : 0 ≤ f v x := norm_nonneg _
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1, zero_mul] at h
    norm_num at h
  · exact h1

noncomputable def four : Kˣ := Units.mk0 (4 : K) (by norm_num)

noncomputable def em : Kˣ →* (𝔸[K])ˣ := Units.map (algebraMap K 𝔸[K]).toMonoidHom

lemma f_four (v : InfinitePlace K) : f v (em (four : Kˣ)) = 4 := by
  have h : ((em (four : Kˣ) : (𝔸[K])ˣ) : 𝔸[K]) = (4 : 𝔸[K]) := by
    change algebraMap K 𝔸[K] (4 : K) = 4
    exact map_ofNat _ 4
  unfold f
  rw [h]
  have h2 : ((4 : 𝔸[K]).1 v) = ((4 : ℕ) : v.Completion) := rfl
  rw [h2]
  have h3 : ((4 : ℕ) : v.Completion) = ((4 : K) : v.Completion) := by
    have := map_natCast (algebraMap K v.Completion) 4
    rw [← this]
    norm_num
  rw [h3, InfinitePlace.Completion.norm_coe]
  rw [← InfinitePlace.norm_embedding_eq]
  change ‖v.embedding (4 : K)‖ = 4
  rw [map_ofNat]
  norm_num

lemma f_pow (v : InfinitePlace K) (n : ℕ) : f v (em (four : Kˣ) ^ n) = 4 ^ n := by
  induction n with
  | zero => simp [f_one]
  | succ n ih => rw [pow_succ, f_mul, ih, f_four, pow_succ]

lemma basic {ι X : Type} [Infinite ι] [TopologicalSpace X] {U : Set (ι → X)} {x : ι → X}
    (h : U ∈ nhds x) : ∃ (i : ι) (V : Set (ι → X)), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ y ∈ V, ∀ z, (∀ j, j ≠ i → z j = y j) → z ∈ V := by
  classical
  obtain ⟨W, hWU, hW, hx⟩ := mem_nhds_iff.1 h
  obtain ⟨I, u, h1, h2⟩ := isOpen_pi_iff.1 hW x hx
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset I
  refine ⟨i, (I : Set ι).pi u, isOpen_set_pi I.finite_toSet (fun a ha => (h1 a ha).1),
    fun a ha => (h1 a ha).2, h2.trans hWU, ?_⟩
  intro y hy z hz a ha
  rw [hz a (fun e => hi (e ▸ ha))]
  exact hy a ha

lemma part1 {ι : Type} [Infinite ι] :
    ¬ IsDiscrete (Set.range (fun (x : ι → Kˣ) (i : ι) => em (x i))) := by
  classical
  intro h
  obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
  have hm : (1 : ι → (𝔸[K])ˣ) ∈ Set.range (fun (x : ι → Kˣ) (i : ι) => em (x i)) :=
    ⟨1, by funext i; simp⟩
  have := h.to_subtype
  obtain ⟨U, hU, hU2⟩ := isOpen_induced_iff.1 (isOpen_discrete
    ({⟨1, hm⟩} : Set (Set.range (fun (x : ι → Kˣ) (i : ι) => em (x i)))))
  have h1U : (1 : ι → (𝔸[K])ˣ) ∈ U := by
    have : (⟨1, hm⟩ : Set.range (fun (x : ι → Kˣ) (i : ι) => em (x i))) ∈ Subtype.val ⁻¹' U := by
      rw [hU2]; rfl
    exact this
  obtain ⟨i, V, _, hV1, hVU, hV⟩ := basic (hU.mem_nhds h1U)
  have hz := hVU (hV 1 hV1 (fun j => em ((Pi.mulSingle i four : ι → Kˣ) j))
    (fun j hj => by simp [Pi.mulSingle_eq_of_ne hj]))
  have hz2 : (⟨_, ⟨Pi.mulSingle i four, rfl⟩⟩ :
      Set.range (fun (x : ι → Kˣ) (i : ι) => em (x i))) ∈ Subtype.val ⁻¹' U := hz
  rw [hU2] at hz2
  have h3 := congrFun (congrArg Subtype.val hz2) i
  have h4 := congrArg (f v) h3
  simp only [Pi.mulSingle_eq_same, Pi.one_apply] at h4
  rw [f_four, f_one] at h4
  norm_num at h4

lemma part2 {ι : Type} [Infinite ι] : ¬ WeaklyLocallyCompactSpace (ι → (𝔸[K])ˣ) := by
  classical
  intro h
  obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
  obtain ⟨C, hC, hn⟩ := exists_compact_mem_nhds (1 : ι → (𝔸[K])ˣ)
  obtain ⟨i, V, _, hV1, hVU, hV⟩ := basic hn
  obtain ⟨B, hB⟩ := (hC.image ((f_cont v).comp (continuous_apply i))).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (by norm_num : (1:ℝ) < 4)
  have hz := hVU (hV 1 hV1 (Pi.mulSingle i (em four ^ n))
    (fun j hj => by simp [Pi.mulSingle_eq_of_ne hj]))
  have := hB ⟨_, hz, rfl⟩
  simp only [Function.comp, Pi.mulSingle_eq_same] at this
  rw [f_pow] at this
  linarith

lemma part3 {ι : Type} [Infinite ι] [MeasurableSpace (ι → (𝔸[K])ˣ)] [BorelSpace (ι → (𝔸[K])ˣ)]
    (μ : Measure (ι → (𝔸[K])ˣ)) [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (U : Set (ι → (𝔸[K])ˣ)) (hU : IsOpen U) (hne : U.Nonempty) : μ U = ∞ := by
  classical
  obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, V, hVo, hV1, hVU, hV⟩ := basic (hU.mem_nhds hx)
  set c := f v (x i) with hc
  have hc0 : 0 < c := f_pos v _
  have hcont : Continuous (fun y : ι → (𝔸[K])ˣ => f v (y i)) :=
    (f_cont v).comp (continuous_apply i)
  let S : Set (ι → (𝔸[K])ˣ) := V ∩ (fun y => f v (y i)) ⁻¹' Set.Ioo (c / 2) (2 * c)
  have hS : IsOpen S := hVo.inter (isOpen_Ioo.preimage hcont)
  have hxS : x ∈ S := ⟨hV1, by constructor <;> simp only [← hc] <;> linarith⟩
  let g : ℕ → ι → (𝔸[K])ˣ := fun n => Pi.mulSingle i (em four ^ n)
  let T : ℕ → Set (ι → (𝔸[K])ˣ) := fun n => (fun y => g n * y) ⁻¹' S
  have hTo : ∀ n, IsOpen (T n) := fun n => hS.preimage (continuous_const.mul continuous_id)
  have hTm : ∀ n, μ (T n) = μ S := fun n => measure_preimage_mul μ (g n) S
  have hf : ∀ n y, f v ((g n * y) i) = 4 ^ n * f v (y i) := by
    intro n y
    simp only [g, Pi.mul_apply, Pi.mulSingle_eq_same]
    rw [f_mul, f_pow]
  have hTV : ∀ n, T n ⊆ U := by
    intro n y hy
    refine hVU (hV _ hy.1 y (fun j hj => ?_))
    simp [g, Pi.mulSingle_eq_of_ne hj]
  have key : ∀ m n y, m < n → y ∈ T m → y ∈ T n → False := by
    intro m n y hmn h1 h2
    have a := h1.2.1
    have b := h2.2.2
    simp only [hf] at a b
    have hy := f_pos v (y i)
    have : (4:ℝ) ^ (m + 1) ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hmn
    rw [pow_succ] at this
    nlinarith [mul_le_mul_of_nonneg_right this hy.le]
  have hd : Pairwise (Function.onFun Disjoint T) := by
    intro m n hmn
    refine Set.disjoint_left.2 (fun y h1 h2 => ?_)
    rcases lt_or_gt_of_ne hmn with h | h
    · exact key m n y h h1 h2
    · exact key n m y h h2 h1
  have hs := measure_iUnion (μ := μ) hd (fun n => (hTo n).measurableSet)
  simp only [hTm] at hs
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (hS.measure_pos μ ⟨x, hxS⟩).ne'] at hs
  exact top_le_iff.1 (hs ▸ measure_mono (Set.iUnion_subset hTV))

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_409885.main := by
  intro K ι _ _ _ G principal
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  refine ⟨OMA_H_O.part1, OMA_H_O.part2, ?_⟩
  intro μ _ _ U hU hne
  exact OMA_H_O.part3 μ U hU hne
