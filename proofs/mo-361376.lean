import OMAStatements.S_mo_361376
import Mathlib

namespace OMA_H_S
open OMA.S_mo_361376

lemma detbound {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ) :
    |N.det| ≤ ∏ i, ∑ j, |N i j| := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ σ : Equiv.Perm (Fin m),
      |Equiv.Perm.sign σ • ∏ i, N.transpose (σ i) i| = ∏ i, |N i (σ i)| := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h, Finset.abs_prod, Matrix.transpose_apply]
  simp only [h]
  let e : Equiv.Perm (Fin m) ↪ (Fin m → Fin m) := ⟨fun σ => σ, fun a b h => Equiv.coe_fn_injective h⟩
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun f : Fin m → Fin m => ∏ i, |N i (f i)|)
    (Finset.subset_univ (Finset.univ.map e)) (fun f _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
  rw [Finset.sum_map] at this
  exact this

lemma detpert {m : ℕ} (P Q : Matrix (Fin m) (Fin m) ℝ) (M e : ℝ) (hM : 0 ≤ M) (he : 0 ≤ e)
    (hP : ∀ i, ∑ j, |P i j| ≤ M) (hQ : ∀ i, ∑ j, |Q i j| ≤ M)
    (hD : ∀ i, ∑ j, |P i j - Q i j| ≤ e) :
    |P.det - Q.det| ≤ (m:ℝ) * M ^ (m-1) * e := by
  classical
  let H : ℕ → Matrix (Fin m) (Fin m) ℝ := fun k => Matrix.of fun i => if i.val < k then P i else Q i
  have h0 : H 0 = Q := by
    ext i j; simp [H]
  have hm : H m = P := by
    ext i j; simp [H, i.isLt]
  have step : ∀ k ∈ Finset.range m, |(H (k+1)).det - (H k).det| ≤ M ^ (m-1) * e := by
    intro k hk
    rw [Finset.mem_range] at hk
    let r : Fin m := ⟨k, hk⟩
    have h1 : H (k+1) = (H k).updateRow r (P r) := by
      ext i j
      by_cases h : i = r
      · subst h; simp [H, r]
      · have : i.val ≠ k := fun c => h (Fin.ext c)
        have e1 : (i.val < k+1) = (i.val < k) := propext (by omega)
        rw [Matrix.updateRow_ne h]; simp only [H, Matrix.of_apply, e1]
    have h2 : H k = (H k).updateRow r (Q r) := by
      ext i j
      by_cases h : i = r
      · subst h; simp [H, r]
      · rw [Matrix.updateRow_ne h]
    have h3 : (H (k+1)).det - (H k).det = ((H k).updateRow r (P r - Q r)).det := by
      have := Matrix.det_updateRow_add (H k) r (P r - Q r) (Q r)
      rw [sub_add_cancel, ← h1, ← h2] at this
      linarith
    rw [h3]
    refine (detbound _).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), mul_comm (M ^ (m-1))]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) he
    · simpa using hD r
    · have : M ^ (m-1) = ∏ _i ∈ Finset.univ.erase r, M := by
        simp [Finset.card_erase_of_mem]
      rw [this]
      refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
      intro i hi
      have hir := Finset.ne_of_mem_erase hi
      simp only [Matrix.updateRow_ne hir, H, Matrix.of_apply]
      split_ifs
      · exact hP i
      · exact hQ i
  have tel := Finset.sum_range_sub (fun k => (H k).det) m
  rw [h0, hm] at tel
  rw [← tel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum step).trans ?_)
  simp [mul_assoc]

lemma es {α β : Type} [LinearOrder α] [LinearOrder β] {n : ℕ} (f : Fin n → α) (g : Fin n → β)
    (hfg : ∀ i j, i < j → f i < f j ∨ g i < g j) (L D : ℕ)
    (hL : ∀ s : Finset (Fin n), StrictMonoOn f s → s.card ≤ L)
    (hD : ∀ s : Finset (Fin n), StrictMonoOn g s → s.card ≤ D) : n ≤ L * D := by
  classical
  have key : ∀ {γ : Type} [LinearOrder γ] (f : Fin n → γ) (L : ℕ),
      (∀ s : Finset (Fin n), StrictMonoOn f s → s.card ≤ L) →
      ∃ a : Fin n → ℕ, (∀ i, a i ∈ Finset.Icc 1 L) ∧ ∀ i j, i < j → f i < f j → a i < a j := by
    intro γ _ f L hL
    let F : Fin n → Finset (Finset (Fin n)) := fun i =>
      Finset.univ.filter fun s => StrictMonoOn f s ∧ i ∈ s ∧ ∀ x ∈ s, x ≤ i
    have hs : ∀ i, {i} ∈ F i := by
      intro i
      simp [F, StrictMonoOn]
    refine ⟨fun i => (F i).sup Finset.card, fun i => ?_, fun i j hij h => ?_⟩
    · rw [Finset.mem_Icc]
      refine ⟨?_, Finset.sup_le fun s h => hL s (Finset.mem_filter.1 h).2.1⟩
      have := Finset.le_sup (f := Finset.card) (hs i)
      simpa using this
    · obtain ⟨s, hsm, he⟩ := Finset.exists_mem_eq_sup (F i) ⟨_, hs i⟩ Finset.card
      obtain ⟨-, hmono, hi, hle⟩ := Finset.mem_filter.1 hsm
      have hj : j ∉ s := fun c => absurd (hle j c) (not_le.2 hij)
      have hlt : ∀ x ∈ s, x < j ∧ f x < f j := by
        intro x hx
        refine ⟨lt_of_le_of_lt (hle x hx) hij, ?_⟩
        rcases lt_or_eq_of_le (hle x hx) with c | c
        · exact (hmono hx hi c).trans h
        · rw [c]; exact h
      have hmem : insert j s ∈ F j := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self _ _, ?_⟩
        · intro x hx y hy hxy
          rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd hxy (lt_irrefl _)
          · exact absurd (hlt y hy).1 (not_lt.2 hxy.le)
          · exact (hlt x hx).2
          · exact hmono hx hy hxy
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact le_rfl
          · exact (hlt x hx).1.le
      have := Finset.le_sup (f := Finset.card) hmem
      rw [Finset.card_insert_of_notMem hj] at this
      simp only [he]
      omega
  obtain ⟨a, ha, ha'⟩ := key f L hL
  obtain ⟨b, hb, hb'⟩ := key g D hD
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Finset.Icc 1 L ×ˢ Finset.Icc 1 D)
    (fun i => (a i, b i)) (fun i _ => Finset.mem_product.2 ⟨ha i, hb i⟩) (by
      intro i _ j _ h
      simp only [Prod.mk.injEq] at h
      rcases lt_trichotomy i j with c | c | c
      · rcases hfg i j c with d | d
        · have := ha' i j c d; omega
        · have := hb' i j c d; omega
      · exact c
      · rcases hfg j i c with d | d
        · have := ha' j i c d; omega
        · have := hb' j i c d; omega)
  simpa using this

lemma count (n k : ℕ) (s : Finset (Fin n)) (hs : s.card = k)
    [DecidablePred fun σ : Equiv.Perm (Fin n) => StrictMonoOn σ (s : Set (Fin n))] :
    k.factorial * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => StrictMonoOn σ (s : Set (Fin n))).card
      ≤ n.factorial := by
  classical
  have := Finset.card_le_card_of_injOn
    (s := (Finset.univ : Finset (Equiv.Perm s)) ×ˢ
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => StrictMonoOn σ (s : Set (Fin n))))
    (t := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (fun p => p.2 * Equiv.Perm.ofSubtype p.1) (fun _ _ => Finset.mem_univ _) (by
      rintro ⟨t1, a⟩ h1 ⟨t2, b⟩ h2 h
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq, Finset.coe_univ, Set.mem_univ] at h1 h2
      have happ : ∀ x : s, a (t1 x) = b (t2 x) := by
        intro x
        have := Equiv.congr_fun h x.1
        simpa [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_coe] using this
      have himg : s.image a = s.image b := by
        ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨(t2 (t1.symm ⟨x, hx⟩)).1, Subtype.prop _, ?_⟩
          rw [← happ]; simp
        · rintro ⟨x, hx, rfl⟩
          refine ⟨(t1 (t2.symm ⟨x, hx⟩)).1, Subtype.prop _, ?_⟩
          rw [happ]; simp
      have hc : (s.image a).card = k := by
        rw [Finset.card_image_of_injective _ a.injective, hs]
      have u1 := Finset.orderEmbOfFin_unique hc (f := fun i => a (s.orderEmbOfFin hs i))
        (fun i => Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))
        (fun i j hij => h1 (Finset.orderEmbOfFin_mem _ _ _) (Finset.orderEmbOfFin_mem _ _ _)
          ((s.orderEmbOfFin hs).strictMono hij))
      have u2 := Finset.orderEmbOfFin_unique hc (f := fun i => b (s.orderEmbOfFin hs i))
        (fun i => himg ▸ Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem _ _ _))
        (fun i j hij => h2 (Finset.orderEmbOfFin_mem _ _ _) (Finset.orderEmbOfFin_mem _ _ _)
          ((s.orderEmbOfFin hs).strictMono hij))
      have hab : ∀ x ∈ s, a x = b x := by
        intro x hx
        have : x ∈ Set.range (s.orderEmbOfFin hs) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨i, rfl⟩ := this
        exact congrFun (u1.trans u2.symm) i
      have ht : t1 = t2 := by
        ext1 x
        apply Subtype.ext
        apply b.injective
        rw [← hab _ (t1 x).2]
        exact happ x
      subst ht
      have : a = b := mul_right_cancel h
      rw [this])
  rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_coe, Fintype.card_fin, hs] at this
  exact this

end OMA_H_S

open OMA.S_mo_361376 in
theorem OMA.solution : type_of% @OMA.S_mo_361376.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u u' hu hu'
    have sym : ∀ x y, airyKernel u u' x y = airyKernel u u' y x := by
      intro x y
      unfold airyKernel
      by_cases h : x = y
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h), ← neg_div_neg_eq]
        congr 1 <;> ring
    have cu : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
    have der : ∀ x y s : ℝ, HasDerivAt (fun s => airyKernel u u' (x+s) (y+s))
        (-(u (x+s) * u (y+s))) s := by
      intro x y s
      have a := (hu (x+s)).comp_const_add x s
      have b := (hu (y+s)).comp_const_add y s
      have a' := (hu' (x+s)).comp_const_add x s
      have b' := (hu' (y+s)).comp_const_add y s
      by_cases h : x = y
      · subst h
        have e : (fun s => airyKernel u u' (x+s) (x+s)) =
            fun s => u' (x+s) ^ 2 - (x+s) * u (x+s) ^ 2 := by
          funext t; simp [airyKernel]
        rw [e]
        have := (a'.pow 2).sub (((hasDerivAt_id s).const_add x).mul (a.pow 2))
        refine this.congr_deriv ?_
        simp only [id, Pi.pow_apply]
        push_cast
        ring
      · have e : (fun s => airyKernel u u' (x+s) (y+s)) =
            fun s => (u (x+s) * u' (y+s) - u' (x+s) * u (y+s)) / (x-y) := by
          funext t
          have : x + t ≠ y + t := fun c => h (add_right_cancel c)
          simp only [airyKernel, if_neg this]
          congr 1; ring
        rw [e]
        have := ((a.mul b').sub (a'.mul b)).div_const (x-y)
        refine this.congr_deriv ?_
        have : x - y ≠ 0 := sub_ne_zero.2 h
        field_simp
        ring
    have integ : ∀ x y R : ℝ,
        airyKernel u u' x y - airyKernel u u' (x + R) (y + R) =
          ∫ s in (0 : ℝ)..R, u (x + s) * u (y + s) := by
      intro x y R
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
        (fun s _ => der x y s) (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [intervalIntegral.integral_neg] at this
      simp only [add_zero] at this
      linarith
    refine ⟨sym, ?_, integ, ?_, ?_⟩
    · intro x
      change ContinuousAt (fun y => airyKernel u u' x y) x
      rw [← continuousWithinAt_compl_self]
      have hf : HasDerivAt (fun y => u x * u' y - u' x * u y)
          (u x * (x * u x) - u' x * u' x) x := ((hu' x).const_mul _).sub ((hu x).const_mul _)
      have t := (hasDerivAt_iff_tendsto_slope.1 hf).neg
      have ev : airyKernel u u' x x = -(u x * (x * u x) - u' x * u' x) := by
        simp only [airyKernel, if_true]; ring
      unfold ContinuousWithinAt
      show Filter.Tendsto _ _ (nhds (airyKernel u u' x x))
      rw [ev]
      refine t.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hxy : x ≠ y := fun c => hy c.symm
      have h1 : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
      have h2 : x - y ≠ 0 := sub_ne_zero.2 hxy
      simp only [airyKernel, if_neg hxy, slope_def_field]
      field_simp
      ring
    · intro x R hR
      have h := integ x x R
      have : 0 ≤ ∫ s in (0 : ℝ)..R, u (x + s) * u (x + s) :=
        intervalIntegral.integral_nonneg hR (fun s _ => mul_self_nonneg _)
      linarith
    · intro hlim m xs c
      have tl : Filter.Tendsto (fun R => ∑ i : Fin m, ∑ j : Fin m,
          c i * c j * airyKernel u u' (xs i + R) (xs j + R)) Filter.atTop (nhds 0) := by
        have := tendsto_finsetSum (Finset.univ : Finset (Fin m)) (fun i _ =>
          tendsto_finsetSum (Finset.univ : Finset (Fin m)) (fun j _ =>
            (hlim (xs i) (xs j)).const_mul (c i * c j)))
        simpa using this
      refine le_of_tendsto tl ?_
      filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with R hR
      have key : ∑ i : Fin m, ∑ j : Fin m, c i * c j * airyKernel u u' (xs i) (xs j)
          - ∑ i : Fin m, ∑ j : Fin m, c i * c j * airyKernel u u' (xs i + R) (xs j + R)
          = ∫ s in (0:ℝ)..R, (∑ i, c i * u (xs i + s)) ^ 2 := by
        have e : (fun s => (∑ i, c i * u (xs i + s)) ^ 2) =
            fun s => ∑ i, ∑ j, c i * c j * (u (xs i + s) * u (xs j + s)) := by
          funext s
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [e, intervalIntegral.integral_finsetSum
          (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_finsetSum
          (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul, ← integ]
        ring
      have : 0 ≤ ∫ s in (0:ℝ)..R, (∑ i, c i * u (xs i + s)) ^ 2 :=
        intervalIntegral.integral_nonneg hR (fun s _ => sq_nonneg _)
      linarith
  · intro m A K M C hM hC hA hK hKA n hn
    have he : 0 ≤ C * (n : ℝ) ^ (-(2 : ℝ) / 3) :=
      mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have := OMA_H_S.detpert (1 - K n) (1 - A) M _ hM he (hK n) hA (fun i => by
      refine le_trans (le_of_eq ?_) (hKA n hn i)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← abs_neg]
      congr 1
      simp only [Matrix.sub_apply]
      ring)
    simpa only [mul_assoc] using this
  · intro n σ
    refine OMA_H_S.es (fun i => σ i) (fun i => OrderDual.toDual (σ i)) ?_ _ _ ?_ ?_
    · intro i j h
      rcases lt_or_gt_of_ne (σ.injective.ne h.ne) with c | c
      · exact Or.inl c
      · exact Or.inr c
    · intro s hs
      unfold lis
      exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
    · intro s hs
      unfold lds
      exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
  · intro n k
    have sub : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => k ≤ lis σ)) ⊆
        (Finset.powersetCard k Finset.univ).biUnion (fun (s : Finset (Fin n)) =>
          Finset.univ.filter fun σ : Equiv.Perm (Fin n) => StrictMonoOn σ (s : Set (Fin n))) := by
      intro σ hσ
      have h := (Finset.mem_filter.1 hσ).2
      have : ∃ t : Finset (Fin n), StrictMonoOn σ (t : Set (Fin n)) ∧ k ≤ t.card := by
        unfold lis at h
        have hne : ((Finset.univ : Finset (Finset (Fin n))).filter
            (fun (s : Finset (Fin n)) => StrictMonoOn σ (s : Set (Fin n)))).Nonempty :=
          ⟨∅, by simp [StrictMonoOn]⟩
        obtain ⟨t, ht, e⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
        exact ⟨t, (Finset.mem_filter.1 ht).2, e ▸ h⟩
      obtain ⟨t, ht, hk⟩ := this
      obtain ⟨s, hst, hs⟩ := Finset.exists_subset_card_eq hk
      rw [Finset.mem_biUnion]
      exact ⟨s, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hs⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ht.mono (Finset.coe_subset.2 hst)⟩⟩
    refine (Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans Finset.card_biUnion_le)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun _ => n.factorial) (fun s hs =>
      OMA_H_S.count n k s (Finset.mem_powersetCard.1 hs).2)).trans ?_
    simp
