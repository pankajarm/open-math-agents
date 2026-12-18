import OMAStatements.S_mo_484045

namespace OMA_mo_484045

open scoped unitInterval NNReal
open OMA.S_mo_484045

-- ============================================================================
-- Part 1: Compact-open exponential law and homotopy invariance
-- ============================================================================

private lemma part1_exp (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [LocallyCompactSpace X] [LocallyCompactSpace Z] :
    Nonempty (C(X × Z, Y) ≃ₜ C(Z, C(X, Y))) := by
  have h1 : C(X × Z, Y) ≃ₜ C(Z × X, Y) :=
    { toFun := fun f => f.comp ⟨Prod.swap, continuous_swap⟩
      invFun := fun g => g.comp ⟨Prod.swap, continuous_swap⟩
      left_inv := fun f => by ext ⟨x, z⟩; rfl
      right_inv := fun g => by ext ⟨z, x⟩; rfl
      continuous_toFun := ContinuousMap.continuous_precomp _
      continuous_invFun := ContinuousMap.continuous_precomp _ }
  exact ⟨h1.trans Homeomorph.curry⟩

private lemma continuous_comp_right_homotopy {X Y₁ Y₂ : Type}
    [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (H : C(I × Y₁, Y₂)) :
    Continuous (fun p : I × C(X, Y₁) =>
      (⟨fun x => H (p.1, p.2 x), H.continuous.comp (continuous_const.prodMk p.2.continuous)⟩ : C(X, Y₂))) := by
  rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
  rintro _ ⟨K, hK, U, hU, rfl⟩
  rw [isOpen_iff_mem_nhds]
  rintro ⟨t₀, f₀⟩ hmem
  have hsub : ({t₀} : Set I) ×ˢ (f₀ '' K) ⊆ H ⁻¹' U := by
    rintro ⟨t, y⟩ ⟨ht, x, hx, rfl⟩
    rw [Set.mem_singleton_iff] at ht; subst ht
    exact hmem hx
  obtain ⟨V, W, hVo, hWo, htV, hfW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton (hK.image f₀.continuous)
      (hU.preimage H.continuous) hsub
  have hopen : IsOpen (V ×ˢ {f : C(X, Y₁) | Set.MapsTo f K W}) :=
    hVo.prod (ContinuousMap.isOpen_setOfPred_mapsTo hK hWo)
  have hmem' : (t₀, f₀) ∈ V ×ˢ {f : C(X, Y₁) | Set.MapsTo f K W} :=
    ⟨htV rfl, fun x hx => hfW ⟨x, hx, rfl⟩⟩
  refine Filter.mem_of_superset (hopen.mem_nhds hmem') ?_
  rintro ⟨t, f⟩ ⟨ht, hf⟩ x hx
  exact hVW ⟨ht, hf hx⟩

private lemma continuous_comp_left_homotopy {X₁ X₂ Y : Type}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
    (H : C(I × X₁, X₂)) :
    Continuous (fun p : I × C(X₂, Y) =>
      (⟨fun x => p.2 (H (p.1, x)), p.2.continuous.comp (H.continuous.comp (continuous_const.prodMk continuous_id))⟩ : C(X₁, Y))) := by
  rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
  rintro _ ⟨K, hK, U, hU, rfl⟩
  rw [isOpen_iff_mem_nhds]
  rintro ⟨t₀, f₀⟩ hmem
  have hsub : ({t₀} : Set I) ×ˢ K ⊆ H ⁻¹' (f₀ ⁻¹' U) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [Set.mem_singleton_iff] at ht; subst ht
    exact hmem hx
  obtain ⟨V, _, hVo, _, htV, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK
      ((hU.preimage f₀.continuous).preimage H.continuous) hsub
  obtain ⟨V', hV'K, hV'nhds, hV'sub⟩ :=
    exists_compact_subset hVo (htV rfl)
  let K' : Set X₂ := H '' (V' ×ˢ K)
  have hK' : IsCompact K' := (hV'K.prod hK).image H.continuous
  have hopen : IsOpen (interior V' ×ˢ {f : C(X₂, Y) | Set.MapsTo f K' U}) :=
    isOpen_interior.prod (ContinuousMap.isOpen_setOfPred_mapsTo hK' hU)
  have hmem' : (t₀, f₀) ∈ interior V' ×ˢ {f : C(X₂, Y) | Set.MapsTo f K' U} :=
    ⟨hV'nhds, by
      rintro y ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
      exact hVW ⟨hV'sub ht, hKW hx⟩⟩
  refine Filter.mem_of_superset (hopen.mem_nhds hmem') ?_
  rintro ⟨t, f⟩ ⟨ht, hf⟩ x hx
  exact hf ⟨(t, x), ⟨interior_subset ht, hx⟩, rfl⟩

private lemma part1_right (X Y₁ Y₂ : Type)
    [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (h : Nonempty (HomotopyEquiv Y₁ Y₂)) :
    Nonempty (HomotopyEquiv C(X, Y₁) C(X, Y₂)) := by
  rcases h with ⟨e⟩
  rcases e.left_inv with ⟨Hl⟩
  rcases e.right_inv with ⟨Hr⟩
  refine ⟨{
    toFun := ⟨fun f => e.toFun.comp f, ContinuousMap.continuous_postcomp e.toFun⟩
    invFun := ⟨fun g => e.invFun.comp g, ContinuousMap.continuous_postcomp e.invFun⟩
    left_inv := ⟨{
      toFun := fun p => ⟨fun x => Hl (p.1, p.2 x),
        Hl.continuous.comp (continuous_const.prodMk p.2.continuous)⟩
      continuous_toFun := continuous_comp_right_homotopy Hl.toContinuousMap
      map_zero_left := fun f => by ext x; exact Hl.map_zero_left (f x)
      map_one_left := fun f => by ext x; exact Hl.map_one_left (f x) }⟩
    right_inv := ⟨{
      toFun := fun p => ⟨fun x => Hr (p.1, p.2 x),
        Hr.continuous.comp (continuous_const.prodMk p.2.continuous)⟩
      continuous_toFun := continuous_comp_right_homotopy Hr.toContinuousMap
      map_zero_left := fun g => by ext x; exact Hr.map_zero_left (g x)
      map_one_left := fun g => by ext x; exact Hr.map_one_left (g x) }⟩ }⟩

private lemma part1_left (X₁ X₂ Y : Type)
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
    (h : Nonempty (HomotopyEquiv X₁ X₂)) :
    Nonempty (HomotopyEquiv C(X₁, Y) C(X₂, Y)) := by
  rcases h with ⟨e⟩
  rcases e.left_inv with ⟨Hl⟩
  rcases e.right_inv with ⟨Hr⟩
  refine ⟨{
    toFun := ⟨fun f => f.comp e.invFun, ContinuousMap.continuous_precomp e.invFun⟩
    invFun := ⟨fun g => g.comp e.toFun, ContinuousMap.continuous_precomp e.toFun⟩
    left_inv := ⟨{
      toFun := fun p => ⟨fun x => p.2 (Hl (p.1, x)),
        p.2.continuous.comp (Hl.continuous.comp (continuous_const.prodMk continuous_id))⟩
      continuous_toFun := continuous_comp_left_homotopy Hl.toContinuousMap
      map_zero_left := fun f => by ext x; exact congrArg f (Hl.map_zero_left x)
      map_one_left := fun f => by ext x; exact congrArg f (Hl.map_one_left x) }⟩
    right_inv := ⟨{
      toFun := fun p => ⟨fun x => p.2 (Hr (p.1, x)),
        p.2.continuous.comp (Hr.continuous.comp (continuous_const.prodMk continuous_id))⟩
      continuous_toFun := continuous_comp_left_homotopy Hr.toContinuousMap
      map_zero_left := fun g => by ext x; exact congrArg g (Hr.map_zero_left x)
      map_one_left := fun g => by ext x; exact congrArg g (Hr.map_one_left x) }⟩ }⟩

-- ============================================================================
-- Part 2: James reduced product J(K)
-- ============================================================================

private lemma jamesReduce_append (K : PointedSpace) (a b : JamesRaw K) :
    jamesReduce K (jamesRawAppend a b) = jamesReduce K a ++ jamesReduce K b := by
  unfold jamesReduce jamesRawAppend
  classical
  rw [List.ofFn_fin_append, List.filter_append]

private lemma list_prod_map_filter_one {α M : Type} [Monoid M]
    (f : α → M) (p : α → Bool) (hp : ∀ x, p x = false → f x = 1) (l : List α) :
    ((l.filter p).map f).prod = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]
    cases hpa : p a
    · simp [hp a hpa, ih]
    · simp [ih]

private lemma part2 (K : PointedSpace) :
    (∀ a b c : (JamesSpace K).carrier,
      jamesMul K (jamesMul K a b) c = jamesMul K a (jamesMul K b c)) ∧
    (∀ a : (JamesSpace K).carrier, jamesMul K (jamesOne K) a = a) ∧
    (∀ a : (JamesSpace K).carrier, jamesMul K a (jamesOne K) = a) ∧
    (∀ (M : Type) [TopologicalSpace M] [Monoid M] [ContinuousMul M]
        (f : C(K.carrier, M)), f K.pt = 1 →
      ∃! F : C((JamesSpace K).carrier, M),
        (∀ x : K.carrier, F ((jamesIncl K).toFun x) = f x) ∧
        F (jamesOne K) = 1 ∧
        (∀ a b : (JamesSpace K).carrier, F (jamesMul K a b) = F a * F b)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c
    refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound ?_
    change jamesReduce K (jamesRawAppend (jamesRawAppend a b) c) =
      jamesReduce K (jamesRawAppend a (jamesRawAppend b c))
    rw [jamesReduce_append, jamesReduce_append, jamesReduce_append, jamesReduce_append,
      List.append_assoc]
  · intro a
    refine Quotient.inductionOn a fun a => Quotient.sound ?_
    change jamesReduce K (jamesRawAppend ⟨0, Fin.elim0⟩ a) = jamesReduce K a
    rw [jamesReduce_append]
    unfold jamesReduce
    classical
    simp
  · intro a
    refine Quotient.inductionOn a fun a => Quotient.sound ?_
    change jamesReduce K (jamesRawAppend a ⟨0, Fin.elim0⟩) = jamesReduce K a
    rw [jamesReduce_append]
    unfold jamesReduce
    classical
    simp
  · intro M _ _ _ f hf
    let rawF : JamesRaw K → M := fun p => ((List.ofFn p.2).map f).prod
    have hrawF_cont : Continuous rawF := by
      rw [continuous_sigma_iff]
      intro n
      induction n with
      | zero =>
        change Continuous (fun _ : Fin 0 → K.carrier => (1 : M))
        exact continuous_const
      | succ n ih =>
        have hstep : (fun v : Fin (n + 1) → K.carrier => rawF ⟨n + 1, v⟩) =
            (fun v => f (v 0) * rawF ⟨n, fun i => v i.succ⟩) := by
          funext v
          simp only [rawF, List.ofFn_succ, List.map_cons, List.prod_cons]
        rw [hstep]
        exact (f.continuous.comp (continuous_apply 0)).mul
          (ih.comp (continuous_pi fun i => continuous_apply i.succ))
    have hrawF_wd : ∀ a b : JamesRaw K, jamesReduce K a = jamesReduce K b → rawF a = rawF b := by
      intro a b hab
      have hred : ∀ c : JamesRaw K, ((jamesReduce K c).map f).prod = rawF c := fun c => by
        unfold jamesReduce rawF
        classical
        exact list_prod_map_filter_one f (fun x => decide (x ≠ K.pt))
          (fun x hx => by
            have hxpt : x = K.pt := not_ne_iff.mp (of_decide_eq_false hx)
            rw [hxpt, hf]) (List.ofFn c.2)
      rw [← hred a, ← hred b, hab]
    let F : C((JamesSpace K).carrier, M) :=
      ⟨Quotient.lift rawF hrawF_wd, hrawF_cont.quotient_lift hrawF_wd⟩
    refine ⟨F, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x
      change ((List.ofFn (fun _ : Fin 1 => x)).map f).prod = f x
      simp
    · change ((List.ofFn (Fin.elim0 : Fin 0 → K.carrier)).map f).prod = 1
      simp
    · intro a b
      refine Quotient.inductionOn₂ a b fun a b => ?_
      change rawF (jamesRawAppend a b) = rawF a * rawF b
      simp only [rawF, jamesRawAppend, List.ofFn_fin_append, List.map_append, List.prod_append]
    · intro G ⟨hG_incl, hG_one, hG_mul⟩
      ext q
      refine Quotient.inductionOn q fun ⟨n, v⟩ => ?_
      induction n with
      | zero =>
        have hv : v = Fin.elim0 := funext fun i => i.elim0
        subst hv
        exact hG_one.trans (by change (1 : M) = ((List.ofFn (Fin.elim0 : Fin 0 → K.carrier)).map f).prod; simp)
      | succ n ih =>
        let tail : (JamesSpace K).carrier := Quotient.mk (jamesSetoid K) ⟨n, fun i => v i.succ⟩
        have hsplit : (Quotient.mk (jamesSetoid K) ⟨n + 1, v⟩ : (JamesSpace K).carrier) =
            jamesMul K ((jamesIncl K).toFun (v 0)) tail := by
          apply Quotient.sound
          change jamesReduce K ⟨n + 1, v⟩ =
            jamesReduce K (jamesRawAppend ⟨1, fun _ => v 0⟩ ⟨n, fun i => v i.succ⟩)
          rw [jamesReduce_append]
          unfold jamesReduce
          classical
          rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.filter_cons, List.filter_cons,
            List.filter_nil]
          by_cases h0 : v 0 = K.pt <;> simp [h0]
        change G (Quotient.mk (jamesSetoid K) ⟨n + 1, v⟩) = F (Quotient.mk (jamesSetoid K) ⟨n + 1, v⟩)
        rw [hsplit, hG_mul, hG_incl, ih]
        change f (v 0) * ((List.ofFn (fun i : Fin n => v i.succ)).map f).prod =
          ((List.ofFn (Fin.append (fun _ : Fin 1 => v 0) (fun i : Fin n => v i.succ))).map f).prod
        rw [List.ofFn_fin_append, List.map_append, List.prod_append]
        simp

-- ============================================================================
-- Part 3: James filtration and CW cell-counting combinatorics
-- ============================================================================

private lemma part3_filt (K : PointedSpace) :
    (∀ m n : ℕ, m ≤ n → jamesFiltration K m ⊆ jamesFiltration K n) ∧
    (⋃ m : ℕ, jamesFiltration K m) = Set.univ ∧
    jamesFiltration K 0 = {jamesOne K} ∧
    jamesFiltration K 1 = Set.range (jamesIncl K).toFun := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n hmn q ⟨k, v, hkm, hq⟩
    exact ⟨k, v, le_trans hkm hmn, hq⟩
  · ext q
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine Quotient.inductionOn q fun ⟨n, v⟩ => ⟨n, n, v, le_rfl, rfl⟩
  · ext q
    constructor
    · rintro ⟨n, v, hn0, rfl⟩
      have hn : n = 0 := Nat.eq_zero_of_le_zero hn0
      subst hn
      have hv : v = Fin.elim0 := funext fun i => i.elim0
      subst hv; rfl
    · rintro rfl
      exact ⟨0, Fin.elim0, le_rfl, rfl⟩
  · ext q
    constructor
    · rintro ⟨n, v, hn1, rfl⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
      · refine ⟨K.pt, ?_⟩
        have hv : v = Fin.elim0 := funext fun i => i.elim0
        subst hv
        exact (jamesIncl K).map_pt
      · refine ⟨v 0, ?_⟩
        have hv : (fun _ : Fin 1 => v 0) = v := funext fun i => by fin_cases i; rfl
        rw [← hv]; rfl
    · rintro ⟨x, rfl⟩
      exact ⟨1, fun _ => x, le_rfl, rfl⟩

private lemma part3_count (Cells : Type) [Fintype Cells] (dim : Cells → ℕ)
    (hpos : ∀ c : Cells, 1 ≤ dim c) :
    ∃ count : ℕ → ℕ,
      (∀ k : ℕ, Nonempty ((jamesCellsOfDim dim k) ≃ Fin (count k))) ∧
      count 0 = 1 ∧
      (∀ k : ℕ, 1 ≤ k →
        count k = ∑ c : Cells, if dim c ≤ k then count (k - dim c) else 0) := by
  classical
  have hfin : ∀ k : ℕ, ∃ n : ℕ, Nonempty (jamesCellsOfDim dim k ≃ Fin n) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · refine ⟨1, ⟨{
          toFun := fun _ => 0
          invFun := fun _ => ⟨[], rfl⟩
          left_inv := fun ⟨w, hw⟩ => by
            cases w with
            | nil => rfl
            | cons c w' =>
              exfalso
              have h1 : dim c + wordDim dim w' = 0 := hw
              have h2 := hpos c
              omega
          right_inv := fun i => by fin_cases i; rfl }⟩⟩
      · have hsub : ∀ c : {c : Cells // dim c ≤ k},
            ∃ n : ℕ, Nonempty (jamesCellsOfDim dim (k - dim c.1) ≃ Fin n) :=
          fun c => ih (k - dim c.1) (Nat.sub_lt hk (hpos c.1))
        choose cnt heq using hsub
        let e1 : jamesCellsOfDim dim k ≃
            Σ c : {c : Cells // dim c ≤ k}, jamesCellsOfDim dim (k - dim c.1) :=
          { toFun := fun ⟨w, hw⟩ =>
              match w, hw with
              | [], hw => absurd hw (by change ¬ ((0 : ℕ) = k); omega)
              | c :: w', hw =>
                have hcw : dim c + wordDim dim w' = k := hw
                ⟨⟨c, by omega⟩, ⟨w', by change wordDim dim w' = k - dim c; omega⟩⟩
            invFun := fun ⟨⟨c, hle⟩, ⟨w', hw'⟩⟩ =>
              ⟨c :: w', by
                change dim c + wordDim dim w' = k
                change wordDim dim w' = k - dim c at hw'
                omega⟩
            left_inv := fun ⟨w, hw⟩ => by
              cases w with
              | nil => exact absurd hw (by change ¬ ((0 : ℕ) = k); omega)
              | cons c w' => rfl
            right_inv := fun ⟨⟨c, hle⟩, ⟨w', hw'⟩⟩ => rfl }
        have e2 : (Σ c : {c : Cells // dim c ≤ k}, jamesCellsOfDim dim (k - dim c.1)) ≃
            (Σ c : {c : Cells // dim c ≤ k}, Fin (cnt c)) :=
          Equiv.sigmaCongrRight (fun c => Classical.choice (heq c))
        have : Fintype (Σ c : {c : Cells // dim c ≤ k}, Fin (cnt c)) := inferInstance
        exact ⟨Fintype.card (Σ c : {c : Cells // dim c ≤ k}, Fin (cnt c)),
          ⟨(e1.trans e2).trans (Fintype.equivFin _)⟩⟩
  choose count hcount using hfin
  refine ⟨count, hcount, ?_, ?_⟩
  · have e0 : jamesCellsOfDim dim 0 ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => ⟨[], rfl⟩
        left_inv := fun ⟨w, hw⟩ => by
          cases w with
          | nil => rfl
          | cons c w' =>
            exfalso
            have h1 : dim c + wordDim dim w' = 0 := hw
            have h2 := hpos c
            omega
        right_inv := fun i => by fin_cases i; rfl }
    have h := Fintype.card_eq.mpr ⟨(Classical.choice (hcount 0)).symm.trans e0⟩
    simpa using h
  · intro k hk
    let e1 : jamesCellsOfDim dim k ≃
        Σ c : {c : Cells // dim c ≤ k}, jamesCellsOfDim dim (k - dim c.1) :=
      { toFun := fun ⟨w, hw⟩ =>
          match w, hw with
          | [], hw => absurd hw (by change ¬ ((0 : ℕ) = k); omega)
          | c :: w', hw =>
            have hcw : dim c + wordDim dim w' = k := hw
            ⟨⟨c, by omega⟩, ⟨w', by change wordDim dim w' = k - dim c; omega⟩⟩
        invFun := fun ⟨⟨c, hle⟩, ⟨w', hw'⟩⟩ =>
          ⟨c :: w', by
            change dim c + wordDim dim w' = k
            change wordDim dim w' = k - dim c at hw'
            omega⟩
        left_inv := fun ⟨w, hw⟩ => by
          cases w with
          | nil => exact absurd hw (by change ¬ ((0 : ℕ) = k); omega)
          | cons c w' => rfl
        right_inv := fun ⟨⟨c, hle⟩, ⟨w', hw'⟩⟩ => rfl }
    let e2 : (Σ c : {c : Cells // dim c ≤ k}, jamesCellsOfDim dim (k - dim c.1)) ≃
        (Σ c : {c : Cells // dim c ≤ k}, Fin (count (k - dim c.1))) :=
      Equiv.sigmaCongrRight (fun c => Classical.choice (hcount (k - dim c.1)))
    have hcard : count k = Fintype.card (Σ c : {c : Cells // dim c ≤ k}, Fin (count (k - dim c.1))) := by
      have h := Fintype.card_eq.mpr ⟨((Classical.choice (hcount k)).symm.trans e1).trans e2⟩
      simpa using h
    rw [hcard, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun c : Cells => dim c ≤ k))
      (fun c => by simp) (fun c => count (k - dim c)), Finset.sum_filter]

private lemma list_unit_eq_replicate (w : List Unit) : w = List.replicate w.length () := by
  induction w with
  | nil => rfl
  | cons u w ih => cases u; simp [List.replicate_succ, ← ih]

private lemma part3_sphere (r : ℕ) (hr : 1 ≤ r) (k : ℕ) :
    Nonempty ((jamesCellsOfDim (fun _ : Unit => r) k) ≃ Fin (if r ∣ k then 1 else 0)) := by
  have hwd : ∀ w : List Unit, wordDim (fun _ : Unit => r) w = w.length * r := by
    intro w
    induction w with
    | nil => simp [wordDim]
    | cons _ w ih =>
      simp only [wordDim, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      rw [Nat.add_mul, Nat.one_mul]; omega
  by_cases hdvd : r ∣ k
  · simp only [hdvd, ite_true]
    refine ⟨{
      toFun := fun _ => 0
      invFun := fun _ => ⟨List.replicate (k / r) (), by
        change wordDim (fun _ : Unit => r) (List.replicate (k / r) ()) = k
        rw [hwd, List.length_replicate]
        exact Nat.div_mul_cancel hdvd⟩
      left_inv := fun ⟨w, hw⟩ => by
        apply Subtype.ext
        have hlen : w.length = k / r := by
          change wordDim (fun _ : Unit => r) w = k at hw
          rw [hwd] at hw
          have : w.length * r / r = k / r := congrArg (· / r) hw
          rwa [Nat.mul_div_cancel _ (by omega)] at this
        change List.replicate (k / r) () = w
        rw [← hlen]; exact (list_unit_eq_replicate w).symm
      right_inv := fun i => by fin_cases i; rfl }⟩
  · simp only [hdvd, ite_false]
    refine ⟨{
      toFun := fun ⟨w, hw⟩ => by
        exfalso; apply hdvd
        change wordDim (fun _ : Unit => r) w = k at hw
        rw [hwd] at hw
        exact ⟨w.length, by rw [← hw, mul_comm]⟩
      invFun := fun i => i.elim0
      left_inv := fun ⟨w, hw⟩ => by
        exfalso; apply hdvd
        change wordDim (fun _ : Unit => r) w = k at hw
        rw [hwd] at hw
        exact ⟨w.length, by rw [← hw, mul_comm]⟩
      right_inv := fun i => i.elim0 }⟩

-- ============================================================================
-- Part 4: Moore loop space Ω_M Z
-- ============================================================================

private lemma moore_ext {Z : PointedSpace} {a b : MooreLoop Z}
    (hlen : a.len = b.len) (hpath : ∀ t, a.path t = b.path t) : a = b := by
  cases a; cases b
  simp only at hlen hpath
  subst hlen
  congr 1
  ext t
  exact hpath t

private def iToNNReal (t : I) : ℝ≥0 := ⟨(t : ℝ), t.2.1⟩
private def iOneSubToNNReal (t : I) : ℝ≥0 := ⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2⟩

private lemma continuous_iToNNReal : Continuous iToNNReal :=
  Continuous.subtype_mk continuous_subtype_val _

private lemma continuous_iOneSubToNNReal : Continuous iOneSubToNNReal :=
  Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

private lemma continuous_mooreLen {Z : PointedSpace} :
    Continuous (fun m : MooreLoop Z => m.len) :=
  continuous_fst.comp (continuous_induced_dom (f := mooreToPair))

private lemma continuous_moorePath {Z : PointedSpace} :
    Continuous (fun m : MooreLoop Z => m.path) :=
  continuous_snd.comp (continuous_induced_dom (f := mooreToPair))

private lemma part4 (Z : PointedSpace) :
    (∀ a b c : MooreLoop Z, mooreMul (mooreMul a b) c = mooreMul a (mooreMul b c)) ∧
    (∀ a : MooreLoop Z, mooreMul (mooreOne Z) a = a) ∧
    (∀ a : MooreLoop Z, mooreMul a (mooreOne Z) = a) ∧
    Continuous (fun p : MooreLoop Z × MooreLoop Z => mooreMul p.1 p.2) ∧
    Nonempty (HomotopyEquiv (MooreLoop Z) (Path Z.pt Z.pt)) := by
  have : LocallyCompactSpace ℝ≥0 :=
    (isClosed_Ici (a := (0 : ℝ))).locallyCompactSpace
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    apply moore_ext (add_assoc a.len b.len c.len)
    intro t
    change (if t ≤ a.len + b.len then (if t ≤ a.len then a.path t else b.path (t - a.len))
        else c.path (t - (a.len + b.len))) =
      (if t ≤ a.len then a.path t else if t - a.len ≤ b.len then b.path (t - a.len)
        else c.path (t - a.len - b.len))
    by_cases h1 : t ≤ a.len
    · have h12 : t ≤ a.len + b.len := le_trans h1 le_self_add
      simp [h1, h12]
    · by_cases h2 : t ≤ a.len + b.len
      · have h2' : t - a.len ≤ b.len := tsub_le_iff_left.mpr h2
        simp [h1, h2, h2']
      · have h2' : ¬ t - a.len ≤ b.len := fun h => h2 (tsub_le_iff_left.mp h)
        simp [h1, h2, h2', tsub_tsub]
  · intro a
    apply moore_ext (zero_add a.len)
    intro t
    change (if t ≤ (0 : ℝ≥0) then Z.pt else a.path (t - 0)) = a.path t
    split_ifs with h
    · have ht0 : t = 0 := le_antisymm h zero_le
      rw [ht0, a.source]
    · simp
  · intro a
    apply moore_ext (add_zero a.len)
    intro t
    change (if t ≤ a.len then a.path t else Z.pt) = a.path t
    split_ifs with h
    · rfl
    · exact (a.stop t (le_of_not_ge h)).symm
  · rw [continuous_induced_rng]
    have hcont_len : Continuous (fun p : MooreLoop Z × MooreLoop Z => p.1.len + p.2.len) :=
      (continuous_mooreLen.comp continuous_fst).add (continuous_mooreLen.comp continuous_snd)
    have hcont_path : Continuous (fun p : MooreLoop Z × MooreLoop Z => (mooreMul p.1 p.2).path) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      have h1 : Continuous (fun q : (MooreLoop Z × MooreLoop Z) × ℝ≥0 => q.1.1.path q.2) :=
        continuous_eval.comp
          ((continuous_moorePath.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
      have h2 : Continuous (fun q : (MooreLoop Z × MooreLoop Z) × ℝ≥0 => q.1.2.path (q.2 - q.1.1.len)) :=
        continuous_eval.comp
          ((continuous_moorePath.comp (continuous_snd.comp continuous_fst)).prodMk
            (continuous_snd.sub (continuous_mooreLen.comp (continuous_fst.comp continuous_fst))))
      have hle1 : Continuous (fun q : (MooreLoop Z × MooreLoop Z) × ℝ≥0 => q.2) := continuous_snd
      have hle2 : Continuous (fun q : (MooreLoop Z × MooreLoop Z) × ℝ≥0 => q.1.1.len) :=
        continuous_mooreLen.comp (continuous_fst.comp continuous_fst)
      exact Continuous.if_le h1 h2 hle1 hle2 (fun q hq => by
        rw [hq, q.1.1.stop q.1.1.len le_rfl, tsub_self, q.1.2.source])
    exact hcont_len.prodMk hcont_path
  · -- HomotopyEquiv (MooreLoop Z) (Path Z.pt Z.pt)
    let toP : MooreLoop Z → Path Z.pt Z.pt := fun m =>
      { toFun := fun t => m.path (iToNNReal t * m.len)
        continuous_toFun := m.path.continuous.comp (continuous_iToNNReal.mul continuous_const)
        source' := by
          change m.path (0 * m.len) = Z.pt
          rw [zero_mul, m.source]
        target' := by
          change m.path (1 * m.len) = Z.pt
          rw [one_mul, m.stop m.len le_rfl] }
    have htoP_cont : Continuous toP := by
      rw [continuous_induced_rng]
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_eval.comp
        ((continuous_moorePath.comp continuous_fst).prodMk
          ((continuous_iToNNReal.comp continuous_snd).mul
            (continuous_mooreLen.comp continuous_fst)))
    let fromP : Path Z.pt Z.pt → MooreLoop Z := fun γ =>
      { len := 1
        path := ⟨fun t => γ ⟨min (t : ℝ) 1, ⟨le_min t.2 zero_le_one, min_le_right _ _⟩⟩,
          γ.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _)⟩
        source := by
          change γ ⟨min (0 : ℝ) 1, _⟩ = Z.pt
          have h0 : (⟨min (0 : ℝ) 1, ⟨le_min (le_refl 0) zero_le_one, min_le_right _ _⟩⟩ : I) = 0 := by
            ext; simp
          rw [h0, γ.source]
        stop := fun t ht => by
          change γ ⟨min (t : ℝ) 1, _⟩ = Z.pt
          have h1 : (⟨min (t : ℝ) 1, ⟨le_min t.2 zero_le_one, min_le_right _ _⟩⟩ : I) = 1 := by
            ext; exact min_eq_right ht
          rw [h1, γ.target] }
    have hfromP_cont : Continuous fromP := by
      rw [continuous_induced_rng]
      refine continuous_const.prodMk ?_
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_eval.comp
        ((continuous_induced_dom (f := Path.toContinuousMap) |>.comp continuous_fst).prodMk
          (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).min continuous_const) _))
    let F : C(MooreLoop Z, Path Z.pt Z.pt) := ⟨toP, htoP_cont⟩
    let G : C(Path Z.pt Z.pt, MooreLoop Z) := ⟨fromP, hfromP_cont⟩
    have hright : ContinuousMap.Homotopic (F.comp G) (ContinuousMap.id (Path Z.pt Z.pt)) := by
      have heq : F.comp G = ContinuousMap.id (Path Z.pt Z.pt) := by
        ext γ t
        change γ ⟨min ((t : ℝ) * 1) 1, _⟩ = γ t
        congr 1; ext; simp [min_eq_left t.2.2]
      rw [heq]
    let M1 : C(MooreLoop Z, MooreLoop Z) :=
      ⟨fun m =>
        { len := max 1 m.len
          path := (G (F m)).path
          source := (G (F m)).source
          stop := fun t ht => (G (F m)).stop t (le_trans (le_max_left 1 m.len) ht) }, by
        rw [continuous_induced_rng]
        change Continuous (fun m : MooreLoop Z => (max 1 m.len, (G (F m)).path))
        exact (continuous_const.max continuous_mooreLen).prodMk
          (continuous_moorePath.comp (G.continuous.comp F.continuous))⟩
    let M2 : C(MooreLoop Z, MooreLoop Z) :=
      ⟨fun m =>
        { len := max 1 m.len
          path := m.path
          source := m.source
          stop := fun t ht => m.stop t (le_trans (le_max_right 1 m.len) ht) }, by
        rw [continuous_induced_rng]
        exact (continuous_const.max continuous_mooreLen).prodMk continuous_moorePath⟩
    have hstep1 : ContinuousMap.Homotopic (G.comp F) M1 := ⟨{
      toFun := fun p =>
        { len := iOneSubToNNReal p.1 * 1 + iToNNReal p.1 * max 1 p.2.len
          path := (G (F p.2)).path
          source := (G (F p.2)).source
          stop := fun t ht => (G (F p.2)).stop t (by
            have h1 : (1 : ℝ≥0) ≤ iOneSubToNNReal p.1 * 1 + iToNNReal p.1 * max 1 p.2.len := by
              change (1 : ℝ) ≤ (1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * (max 1 p.2.len : ℝ)
              have hle : (1 : ℝ) ≤ (max 1 p.2.len : ℝ) := le_max_left 1 (p.2.len : ℝ)
              nlinarith [p.1.2.1]
            exact le_trans h1 ht) }
      continuous_toFun := by
        rw [continuous_induced_rng]
        have hlen : Continuous (fun p : I × MooreLoop Z =>
            iOneSubToNNReal p.1 * 1 + iToNNReal p.1 * max 1 p.2.len) :=
          ((continuous_iOneSubToNNReal.comp continuous_fst).mul continuous_const).add
          ((continuous_iToNNReal.comp continuous_fst).mul
            (continuous_const.max (continuous_mooreLen.comp continuous_snd)))
        change Continuous (fun p : I × MooreLoop Z =>
          (iOneSubToNNReal p.1 * 1 + iToNNReal p.1 * max 1 p.2.len, (G (F p.2)).path))
        exact hlen.prodMk
          (continuous_moorePath.comp (G.continuous.comp (F.continuous.comp continuous_snd)))
      map_zero_left := fun m => moore_ext (by
        apply NNReal.eq; change (1 - 0) * 1 + 0 * (max 1 m.len : ℝ) = 1; ring) (fun _ => rfl)
      map_one_left := fun m => moore_ext (by
        apply NNReal.eq; change (1 - 1) * 1 + 1 * (max 1 m.len : ℝ) = (max 1 m.len : ℝ); ring) (fun _ => rfl) }⟩
    have hstep2 : ContinuousMap.Homotopic M1 M2 := ⟨{
      toFun := fun p =>
        { len := max 1 p.2.len
          path := ⟨fun t => p.2.path
              (iOneSubToNNReal p.1 * (min t 1 * p.2.len) + iToNNReal p.1 * t),
            p.2.path.continuous.comp
              ((continuous_const.mul ((continuous_id.min continuous_const).mul continuous_const)).add
                (continuous_const.mul continuous_id))⟩
          source := by
            change p.2.path (iOneSubToNNReal p.1 * (min 0 1 * p.2.len) + iToNNReal p.1 * 0) = Z.pt
            have h0 : iOneSubToNNReal p.1 * (min 0 1 * p.2.len) + iToNNReal p.1 * 0 = 0 := by
              apply NNReal.eq; simp
            rw [h0, p.2.source]
          stop := fun t ht => by
            apply p.2.stop
            have ht1 : (1 : ℝ≥0) ≤ t := le_trans (le_max_left 1 p.2.len) ht
            have htm : (p.2.len : ℝ) ≤ (t : ℝ) := le_trans (le_max_right 1 p.2.len) ht
            have hmin : min t 1 = 1 := min_eq_right ht1
            rw [hmin, one_mul]
            change (p.2.len : ℝ) ≤ (1 - (p.1 : ℝ)) * (p.2.len : ℝ) + (p.1 : ℝ) * (t : ℝ)
            nlinarith [p.1.2.1, htm] }
      continuous_toFun := by
        rw [continuous_induced_rng]
        refine (continuous_const.max (continuous_mooreLen.comp continuous_snd)).prodMk ?_
        apply ContinuousMap.continuous_of_continuous_uncurry
        exact continuous_eval.comp
          ((continuous_moorePath.comp (continuous_snd.comp continuous_fst)).prodMk
            (((continuous_iOneSubToNNReal.comp (continuous_fst.comp continuous_fst)).mul
              ((continuous_snd.min continuous_const).mul
                (continuous_mooreLen.comp (continuous_snd.comp continuous_fst)))).add
              ((continuous_iToNNReal.comp (continuous_fst.comp continuous_fst)).mul
                continuous_snd)))
      map_zero_left := fun m => moore_ext rfl (fun t => by
        change m.path (iOneSubToNNReal 0 * (min t 1 * m.len) + iToNNReal 0 * t) =
          m.path (iToNNReal ⟨min (t : ℝ) 1, _⟩ * m.len)
        congr 1; apply NNReal.eq; change (1 - 0) * (min (t : ℝ) 1 * (m.len : ℝ)) + 0 * (t : ℝ) = min (t : ℝ) 1 * (m.len : ℝ); ring)
      map_one_left := fun m => moore_ext rfl (fun t => by
        change m.path (iOneSubToNNReal 1 * (min t 1 * m.len) + iToNNReal 1 * t) = m.path t
        congr 1; apply NNReal.eq; change (1 - 1) * (min (t : ℝ) 1 * (m.len : ℝ)) + 1 * (t : ℝ) = (t : ℝ); ring) }⟩
    have hstep3 : ContinuousMap.Homotopic M2 (ContinuousMap.id (MooreLoop Z)) := ⟨{
      toFun := fun p =>
        { len := iOneSubToNNReal p.1 * max 1 p.2.len + iToNNReal p.1 * p.2.len
          path := p.2.path
          source := p.2.source
          stop := fun t ht => p.2.stop t (by
            have h1 : p.2.len ≤ iOneSubToNNReal p.1 * max 1 p.2.len + iToNNReal p.1 * p.2.len := by
              change (p.2.len : ℝ) ≤ (1 - (p.1 : ℝ)) * (max 1 p.2.len : ℝ) + (p.1 : ℝ) * (p.2.len : ℝ)
              have hle : (p.2.len : ℝ) ≤ (max 1 p.2.len : ℝ) := le_max_right 1 (p.2.len : ℝ)
              nlinarith [p.1.2.2]
            exact le_trans h1 ht) }
      continuous_toFun := by
        rw [continuous_induced_rng]
        have hlen : Continuous (fun p : I × MooreLoop Z =>
            iOneSubToNNReal p.1 * max 1 p.2.len + iToNNReal p.1 * p.2.len) :=
          ((continuous_iOneSubToNNReal.comp continuous_fst).mul
            (continuous_const.max (continuous_mooreLen.comp continuous_snd))).add
          ((continuous_iToNNReal.comp continuous_fst).mul
            (continuous_mooreLen.comp continuous_snd))
        change Continuous (fun p : I × MooreLoop Z =>
          (iOneSubToNNReal p.1 * max 1 p.2.len + iToNNReal p.1 * p.2.len, p.2.path))
        exact hlen.prodMk (continuous_moorePath.comp continuous_snd)
      map_zero_left := fun m => moore_ext (by
        apply NNReal.eq; change (1 - 0) * (max 1 m.len : ℝ) + 0 * (m.len : ℝ) = (max 1 m.len : ℝ); ring) (fun _ => rfl)
      map_one_left := fun m => moore_ext (by
        apply NNReal.eq; change (1 - 1) * (max 1 m.len : ℝ) + 1 * (m.len : ℝ) = (m.len : ℝ); ring) (fun _ => rfl) }⟩
    exact ⟨{
      toFun := F
      invFun := G
      left_inv := (hstep1.trans hstep2).trans hstep3
      right_inv := hright }⟩

-- ============================================================================
-- Part 5: Simplicial mapping complex Map(K, L)
-- ============================================================================

private lemma simpHom_ext {K L : SimpSet} {f g : SimpHom K L}
    (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  cases f; cases g; congr 1; funext n x; exact h n x

private lemma part5_adj (A K L : SimpSet) :
    Nonempty (SimpHom (simpProd A K) L ≃ SimpHom A (simpMap K L)) := by
  refine ⟨{
    toFun := fun Φ =>
      { app := fun n a =>
          { app := fun r p => Φ.app r (A.map p.1 a, p.2)
            natural := fun g p => by
              rcases p with ⟨u, x⟩
              let u' : Fin (_ + 1) →o Fin (n + 1) := u
              change Φ.app _ (A.map (u'.comp g) a, K.map g x) =
                L.map g (Φ.app _ (A.map u' a, x))
              rw [A.map_comp]
              exact Φ.natural g (A.map u' a, x) }
        natural := fun f a => by
          apply simpHom_ext; intro r p
          rcases p with ⟨u, x⟩
          let u' : Fin (r + 1) →o Fin (_ + 1) := u
          change Φ.app r (A.map u' (A.map f a), x) = Φ.app r (A.map (f.comp u') a, x)
          rw [A.map_comp] }
    invFun := fun Ψ =>
      { app := fun n p => (Ψ.app n p.1).app n (OrderHom.id, p.2)
        natural := fun f p => by
          rcases p with ⟨a, x⟩
          have h1 := Ψ.natural f a
          have h2 : (Ψ.app _ (A.map f a)).app _ (OrderHom.id, K.map f x) =
              (Ψ.app _ a).app _ (f.comp OrderHom.id, K.map f x) :=
            congrArg (fun h : (simpMap K L).obj _ => h.app _ (OrderHom.id, K.map f x)) h1
          change (Ψ.app _ (A.map f a)).app _ (OrderHom.id, K.map f x) =
            L.map f ((Ψ.app _ a).app _ (OrderHom.id, x))
          rw [h2]
          exact (Ψ.app _ a).natural f (OrderHom.id, x) }
    left_inv := fun Φ => by
      apply simpHom_ext; intro n ⟨a, x⟩
      change Φ.app n (A.map OrderHom.id a, x) = Φ.app n (a, x)
      rw [A.map_id]
    right_inv := fun Ψ => by
      apply simpHom_ext; intro n a
      apply simpHom_ext; intro r ⟨u, x⟩
      have h1 := Ψ.natural u a
      have h2 := congrArg (fun h : (simpMap K L).obj r => h.app r (OrderHom.id, x)) h1
      exact h2 }⟩

private lemma part5_cells (K L : SimpSet) :
    Nonempty ((simpMap K L).obj 0 ≃ SimpHom K L) ∧
    ∀ (h : (simpMap K L).obj 1),
      (∀ n (x : K.obj n), simpMapEval h n (faceOne.comp (OrderHom.const _ 0)) x =
        simpMapEval ((simpMap K L).map faceOne h) n (OrderHom.const _ 0) x) ∧
      (∀ n (x : K.obj n), simpMapEval h n (faceZero.comp (OrderHom.const _ 0)) x =
        simpMapEval ((simpMap K L).map faceZero h) n (OrderHom.const _ 0) x) := by
  refine ⟨⟨{
    toFun := fun Φ =>
      { app := fun n x => Φ.app n (OrderHom.const _ 0, x)
        natural := fun f x => Φ.natural f (OrderHom.const _ 0, x) }
    invFun := fun φ =>
      { app := fun n p => φ.app n p.2
        natural := fun f p => φ.natural f p.2 }
    left_inv := fun Φ => by
      apply simpHom_ext; intro n ⟨u, x⟩
      let u' : Fin (n + 1) →o Fin 1 := u
      have hu : u' = OrderHom.const _ 0 := OrderHom.ext _ _ (funext fun i => Fin.eq_zero (u' i))
      change Φ.app n (OrderHom.const _ 0, x) = Φ.app n (u', x)
      rw [hu]
    right_inv := fun φ => by
      apply simpHom_ext; intro n x; rfl }⟩, ?_⟩
  intro h
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma main_proof : type_of% @OMA.S_mo_484045.main :=
  ⟨part1_exp, part1_right, part1_left, part2, part3_filt, part3_count, part3_sphere,
    part4, part5_adj, part5_cells⟩

end OMA_mo_484045

theorem OMA.solution : type_of% @OMA.S_mo_484045.main :=
  OMA_mo_484045.main_proof
