import OMAStatements.S_mo_134101

open OMA.S_mo_134101

-- ============================================================================
-- Section 1: Regular Open Algebra & Absorption Infrastructure (Part 1)
-- ============================================================================

private lemma reg_isRegOpen (ℙ : ForcingPoset) (U : ℙ.P → Prop) : IsRegOpen ℙ (Reg ℙ U) := by
  refine ⟨?_, ?_⟩
  · intro p q hpq hq r hrp
    exact hq r (ℙ.le_trans hrp hpq)
  · intro p hp q hqp
    obtain ⟨r, hrq, hr⟩ := hp q hqp
    obtain ⟨s, hsr, hs⟩ := hr r (ℙ.le_refl r)
    exact ⟨s, ℙ.le_trans hsr hrq, hs⟩

private lemma mem_reg_of_downClosed {ℙ : ForcingPoset} {U : ℙ.P → Prop} (hU : DownClosed ℙ U)
    {p : ℙ.P} (hp : U p) : Reg ℙ U p :=
  fun q hqp => ⟨q, ℙ.le_refl q, hU q p hqp hp⟩

private lemma reg_mono {ℙ : ForcingPoset} {U V : ℙ.P → Prop} (h : ∀ p, U p → V p)
    {p : ℙ.P} (hp : Reg ℙ U p) : Reg ℙ V p := by
  intro q hqp
  obtain ⟨r, hrq, hr⟩ := hp q hqp
  exact ⟨r, hrq, h r hr⟩

private def principalRO (ℙ : ForcingPoset) (p : ℙ.P) : (ROPos ℙ).P :=
  ⟨Reg ℙ (fun r => ℙ.le r p),
   reg_isRegOpen ℙ _,
   ⟨p, fun q hqp => ⟨q, ℙ.le_refl q, hqp⟩⟩⟩

private lemma ropos_compat_iff (ℙ : ForcingPoset) (U V : (ROPos ℙ).P) :
    Compat (ROPos ℙ) U V ↔ ∃ p : ℙ.P, U.val p ∧ V.val p := by
  constructor
  · rintro ⟨W, hWU, hWV⟩
    obtain ⟨p, hp⟩ := W.property.2
    exact ⟨p, hWU p hp, hWV p hp⟩
  · rintro ⟨p, hpU, hpV⟩
    refine ⟨principalRO ℙ p, ?_, ?_⟩
    · intro q hq
      exact U.property.1.2 q (reg_mono (fun r hr => U.property.1.1 r p hr hpU) hq)
    · intro q hq
      exact V.property.1.2 q (reg_mono (fun r hr => V.property.1.1 r p hr hpV) hq)

-- Part 1a: Canonical dense regular embedding ℙ → r.o.(ℙ)
private lemma part1a (ℙ : ForcingPoset) : AbsorbedBy ℙ ℙ := by
  refine ⟨{
    toFun := principalRO ℙ
    mono := fun hpq r hr => reg_mono (fun s hs => ℙ.le_trans hs hpq) hr
    incompat := fun {p q} hincompat hcompat => by
      obtain ⟨r, hrp, hrq⟩ := (ropos_compat_iff ℙ _ _).mp hcompat
      obtain ⟨s, hsr, hsp⟩ := hrp r (ℙ.le_refl r)
      obtain ⟨t, hts, htq⟩ := hrq s hsr
      exact hincompat ⟨t, ℙ.le_trans hts hsp, htq⟩
    maxAntichain := fun A hA U => by
      obtain ⟨p, hpU⟩ := U.property.2
      obtain ⟨a, haA, r, hrp, hra⟩ := hA.2 p
      refine ⟨a, haA, (ropos_compat_iff ℙ U (principalRO ℙ a)).mpr ⟨r, ?_, ?_⟩⟩
      · exact U.property.1.1 r p hrp hpU
      · exact fun s hsr => ⟨s, ℙ.le_refl s, ℙ.le_trans hsr hra⟩
  }⟩

-- Part 1b: ForcingProjection ℙ ℚ → AbsorbedBy ℚ ℙ
private lemma part1b (ℙ ℚ : ForcingPoset) (hπ : Nonempty (ForcingProjection ℙ ℚ)) :
    AbsorbedBy ℚ ℙ := by
  obtain ⟨π⟩ := hπ
  let f : ℚ.P → (ROPos ℙ).P := fun q =>
    ⟨Reg ℙ (fun p => ℚ.le (π.toFun p) q),
     reg_isRegOpen ℙ _,
     by
       have htop : ℚ.le q (π.toFun ℙ.top) := by rw [π.map_top]; exact ℚ.le_top q
       obtain ⟨p', _, hp'⟩ := π.lift ℙ.top q htop
       exact ⟨p', fun r hrp' => ⟨r, ℙ.le_refl r, ℚ.le_trans (π.mono hrp') hp'⟩⟩⟩
  refine ⟨{
    toFun := f
    mono := fun hq12 p hp => reg_mono (fun r hr => ℚ.le_trans hr hq12) hp
    incompat := fun {q₁ q₂} hincompat hcompat => by
      obtain ⟨p, hp1, hp2⟩ := (ropos_compat_iff ℙ _ _).mp hcompat
      obtain ⟨r, hrp, hr1⟩ := hp1 p (ℙ.le_refl p)
      obtain ⟨s, hsr, hs2⟩ := hp2 r hrp
      exact hincompat ⟨π.toFun s, ℚ.le_trans (π.mono hsr) hr1, hs2⟩
    maxAntichain := fun A hA U => by
      obtain ⟨p, hpU⟩ := U.property.2
      obtain ⟨a, haA, q, hqp, hqa⟩ := hA.2 (π.toFun p)
      obtain ⟨p', hp'p, hp'q⟩ := π.lift p q hqp
      refine ⟨a, haA, (ropos_compat_iff ℙ U (f a)).mpr ⟨p', ?_, ?_⟩⟩
      · exact U.property.1.1 p' p hp'p hpU
      · exact fun r hrp' => ⟨r, ℙ.le_refl r, ℚ.le_trans (π.mono hrp') (ℚ.le_trans hp'q hqa)⟩
  }⟩

-- Part 1c: DenseEmbedding transfers absorption
private lemma part1c (ℚ 𝔻 ℙ : ForcingPoset) (habs : AbsorbedBy ℚ 𝔻)
    (hd : Nonempty (DenseEmbedding 𝔻 ℙ)) : AbsorbedBy ℚ ℙ := by
  obtain ⟨e⟩ := habs
  obtain ⟨d⟩ := hd
  let f : ℚ.P → (ROPos ℙ).P := fun q =>
    ⟨Reg ℙ (fun p => ∃ a : 𝔻.P, ℙ.le p (d.toFun a) ∧ (e.toFun q).val a),
     reg_isRegOpen ℙ _,
     by
       obtain ⟨a, ha⟩ := (e.toFun q).property.2
       exact ⟨d.toFun a, fun r hr => ⟨r, ℙ.le_refl r, a, hr, ha⟩⟩⟩
  refine ⟨{
    toFun := f
    mono := fun hq12 p hp =>
      reg_mono (fun r ⟨a, hra, ha⟩ => ⟨a, hra, e.mono hq12 a ha⟩) hp
    incompat := fun {q₁ q₂} hincompat hcompat => by
      obtain ⟨p, hp1, hp2⟩ := (ropos_compat_iff ℙ _ _).mp hcompat
      obtain ⟨r, hrp, a₁, hra₁, ha₁⟩ := hp1 p (ℙ.le_refl p)
      obtain ⟨s, hsr, a₂, hsa₂, ha₂⟩ := hp2 r hrp
      have hcompD : Compat 𝔻 a₁ a₂ :=
        d.compat_reflect ⟨s, ℙ.le_trans hsr hra₁, hsa₂⟩
      obtain ⟨c, hc1, hc2⟩ := hcompD
      have hcompRO : Compat (ROPos 𝔻) (e.toFun q₁) (e.toFun q₂) :=
        (ropos_compat_iff 𝔻 _ _).mpr ⟨c, (e.toFun q₁).property.1.1 c a₁ hc1 ha₁,
                                         (e.toFun q₂).property.1.1 c a₂ hc2 ha₂⟩
      exact e.incompat hincompat hcompRO
    maxAntichain := fun A hA U => by
      obtain ⟨p, hpU⟩ := U.property.2
      obtain ⟨a, hap⟩ := d.dense p
      obtain ⟨q, hqA, hcomp⟩ := e.maxAntichain A hA (principalRO 𝔻 a)
      obtain ⟨b, hba, hbq⟩ := (ropos_compat_iff 𝔻 _ _).mp hcomp
      obtain ⟨c, hcb, hca⟩ := hba b (𝔻.le_refl b)
      have hcq : (e.toFun q).val c := (e.toFun q).property.1.1 c b hcb hbq
      have hdc_p : ℙ.le (d.toFun c) p := ℙ.le_trans (d.mono hca) hap
      refine ⟨q, hqA, (ropos_compat_iff ℙ U (f q)).mpr ⟨d.toFun c, ?_, ?_⟩⟩
      · exact U.property.1.1 (d.toFun c) p hdc_p hpU
      · exact fun r hr => ⟨r, ℙ.le_refl r, c, hr, hcq⟩
  }⟩

-- Part 1d: Absorption preserves chain conditions
private lemma part1d (ℚ ℙ : ForcingPoset) (K : Type) (habs : AbsorbedBy ℚ ℙ)
    (hcc : HasCC ℙ K) : HasCC ℚ K := by
  obtain ⟨e⟩ := habs
  rintro ⟨f, hf⟩
  apply hcc
  let g : K → ℙ.P := fun i => Classical.choose (e.toFun (f i)).property.2
  have hg : ∀ i, (e.toFun (f i)).val (g i) := fun i => Classical.choose_spec (e.toFun (f i)).property.2
  refine ⟨g, fun i j hij ⟨r, hri, hrj⟩ => ?_⟩
  have hcomp : Compat (ROPos ℙ) (e.toFun (f i)) (e.toFun (f j)) :=
    (ropos_compat_iff ℙ _ _).mpr ⟨r, (e.toFun (f i)).property.1.1 r (g i) hri (hg i),
                                     (e.toFun (f j)).property.1.1 r (g j) hrj (hg j)⟩
  exact e.incompat (hf i j hij) hcomp

-- ============================================================================
-- Section 2: Kripke-Levy Absorption Theorem & Col(ω, D) (Part 2)
-- ============================================================================

-- Sequence poset `SeqPoset D`: finite lists of D ordered by reverse extension (l₁ ≤ l₂ iff l₂ is a prefix of l₁)
private def seqLe {D : Type} (l₁ l₂ : List D) : Prop :=
  ∀ (n : Nat) (d : D), l₂[n]? = some d → l₁[n]? = some d

private def SeqPoset (D : Type) : ForcingPoset where
  P := List D
  le := seqLe
  le_refl := fun _ _ _ h => h
  le_trans := fun h1 h2 n d h => h1 n d (h2 n d h)
  top := []
  le_top := fun _ _ _ h => by simp at h

private lemma seqPoset_dense_colOmega (D : Type) (d₀ : D) :
    Nonempty (DenseEmbedding (SeqPoset D) (ColOmega D)) := by
  let toCol : List D → ColCond D := fun l =>
    ⟨fun n => l[n]?, ⟨l.length, fun n hn => List.getElem?_eq_none hn⟩⟩
  refine ⟨{
    toFun := toCol
    mono := fun h => h
    compat_reflect := fun {l₁ l₂ : List D} ⟨r, hr1, hr2⟩ => by
      -- Either l₁.length ≤ l₂.length (so l₂ ≤ l₁) or l₂.length ≤ l₁.length (so l₁ ≤ l₂)
      by_cases hlen : l₁.length ≤ l₂.length
      · refine ⟨l₂, ?_, fun _ _ h => h⟩
        intro n d hn
        have hn1 : n < l₁.length := by
          by_cases h : n < l₁.length
          · exact h
          · rw [List.getElem?_eq_none (by omega)] at hn; cases hn
        have hn2 : n < l₂.length := by omega
        have hr1' := hr1 n d hn
        have hr2' := hr2 n (l₂[n]'hn2) (List.getElem?_eq_getElem hn2)
        rw [List.getElem?_eq_getElem hn2]
        rw [hr1'] at hr2'
        exact hr2'.symm
      · refine ⟨l₁, fun _ _ h => h, ?_⟩
        intro n d hn
        have hn2 : n < l₂.length := by
          by_cases h : n < l₂.length
          · exact h
          · rw [List.getElem?_eq_none (by omega)] at hn; cases hn
        have hn1 : n < l₁.length := by omega
        have hr2' := hr2 n d hn
        have hr1' := hr1 n (l₁[n]'hn1) (List.getElem?_eq_getElem hn1)
        rw [List.getElem?_eq_getElem hn1]
        rw [hr2'] at hr1'
        exact hr1'.symm
    dense := fun p => by
      obtain ⟨B, hB⟩ := p.finite
      let l : List D := (List.range B).map (fun n => match p.fn n with | some d => d | none => d₀)
      refine ⟨l, fun n d hfn => ?_⟩
      have hnB : n < B := by
        by_cases h : n < B
        · exact h
        · rw [hB n (by omega)] at hfn; cases hfn
      have hlen : l.length = B := by simp [l]
      dsimp only [toCol]
      rw [List.getElem?_eq_getElem (by omega)]
      simp [l, List.getElem_range, hfn]
  }⟩

-- Evaluate a list of D into ℚ.P by walking left-to-right and strengthening whenever possible
private noncomputable def evalSeq (ℚ : ForcingPoset) {D : Type} (φ : D → ℚ.P) : List D → ℚ.P :=
  List.foldl (fun q d => @ite _ (ℚ.le (φ d) q) (Classical.propDecidable _) (φ d) q) ℚ.top

private lemma evalSeq_step_le (ℚ : ForcingPoset) {D : Type} (φ : D → ℚ.P) (q : ℚ.P) (d : D) :
    ℚ.le (@ite _ (ℚ.le (φ d) q) (Classical.propDecidable _) (φ d) q) q := by
  by_cases h : ℚ.le (φ d) q
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact ℚ.le_refl q

private lemma evalSeq_foldl_le (ℚ : ForcingPoset) {D : Type} (φ : D → ℚ.P) (l : List D) (q : ℚ.P) :
    ℚ.le (l.foldl (fun acc d => @ite _ (ℚ.le (φ d) acc) (Classical.propDecidable _) (φ d) acc) q) q := by
  induction l generalizing q with
  | nil => exact ℚ.le_refl q
  | cons d t ih =>
    simp only [List.foldl_cons]
    exact ℚ.le_trans (ih _) (evalSeq_step_le ℚ φ q d)

private lemma seqLe_iff_prefix {D : Type} {l₁ l₂ : List D} (h : seqLe l₁ l₂) :
    ∃ rest : List D, l₁ = l₂ ++ rest := by
  have hlen : l₂.length ≤ l₁.length := by
    cases l₂ with
    | nil => exact Nat.zero_le _
    | cons a t =>
      by_cases hl : (a :: t).length ≤ l₁.length
      · exact hl
      · have hlast : l₁.length < (a :: t).length := by omega
        have hsome := h l₁.length ((a :: t)[l₁.length]'hlast) (List.getElem?_eq_getElem hlast)
        rw [List.getElem?_eq_none (Nat.le_refl _)] at hsome
        cases hsome
  refine ⟨l₁.drop l₂.length, ?_⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro n hn1 hn2
    by_cases hnl2 : n < l₂.length
    · rw [List.getElem_append_left hnl2]
      have hget := h n (l₂[n]'hnl2) (List.getElem?_eq_getElem hnl2)
      rw [List.getElem?_eq_getElem hn1] at hget
      exact Option.some.inj hget
    · rw [List.getElem_append_right (by omega), List.getElem_drop]
      congr 1; omega

private lemma kripke_levy (ℚ : ForcingPoset) (D : Type) (φ : D → ℚ.P)
    (hsurj : ∀ q : ℚ.P, ∃ d : D, φ d = q) : AbsorbedBy ℚ (ColOmega D) := by
  obtain ⟨d₀, _⟩ := hsurj ℚ.top
  have hproj : Nonempty (ForcingProjection (SeqPoset D) ℚ) := by
    refine ⟨{
      toFun := evalSeq ℚ φ
      mono := fun {l₁ l₂ : List D} hle => by
        obtain ⟨rest, rfl⟩ := seqLe_iff_prefix hle
        unfold evalSeq
        rw [List.foldl_append]
        exact evalSeq_foldl_le ℚ φ rest _
      map_top := rfl
      lift := fun (l : List D) q hq => by
        obtain ⟨d, hd⟩ := hsurj q
        refine ⟨l ++ [d], ?_, ?_⟩
        · intro n x hx
          have hnl : n < l.length := by
            by_cases h : n < l.length
            · exact h
            · rw [List.getElem?_eq_none (by omega)] at hx; cases hx
          rw [List.getElem?_eq_getElem hnl] at hx
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_append_left hnl]
          exact hx
        · unfold evalSeq
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          change ℚ.le (@ite _ (ℚ.le (φ d) (evalSeq ℚ φ l)) (Classical.propDecidable _) (φ d) (evalSeq ℚ φ l)) q
          rw [hd, if_pos hq]
          exact ℚ.le_refl q
    }⟩
  exact part1c ℚ (SeqPoset D) (ColOmega D) (part1b (SeqPoset D) ℚ hproj)
    (seqPoset_dense_colOmega D d₀)

private lemma colOmega_dense_range (D : Type) (d : D) :
    IsDense (ColOmega D) (fun (p : ColCond D) => ∃ n : Nat, p.fn n = some d) := by
  intro p
  obtain ⟨B, hB⟩ := p.finite
  let q : ColCond D :=
    ⟨fun n => if n = B then some d else p.fn n,
     ⟨B + 1, fun n hn => by
       have hne : n ≠ B := by omega
       rw [if_neg hne, hB n (by omega)]⟩⟩
  refine ⟨q, fun n d' hfn => ?_, B, by simp [q]⟩
  have hne : n ≠ B := by
    intro heq; subst heq; rw [hB n (Nat.le_refl _)] at hfn; cases hfn
  simp [q, hne, hfn]

private lemma colOmega_dense_dom (D : Type) (hne : Nonempty D) (n : Nat) :
    IsDense (ColOmega D) (fun (p : ColCond D) => ∃ d : D, p.fn n = some d) := by
  obtain ⟨d₀⟩ := hne
  intro p
  cases hpn : p.fn n with
  | some d => exact ⟨p, (ColOmega D).le_refl p, d, hpn⟩
  | none =>
    obtain ⟨B, hB⟩ := p.finite
    let q : ColCond D :=
      ⟨fun k => if k = n then some d₀ else p.fn k,
       ⟨max B (n + 1), fun k hk => by
         have hne : k ≠ n := by omega
         rw [if_neg hne, hB k (by omega)]⟩⟩
    refine ⟨q, fun k d' hfk => ?_, d₀, by simp [q]⟩
    have hne : k ≠ n := by
      intro heq; subst heq; rw [hpn] at hfk; cases hfk
    simp [q, hne, hfk]

private lemma colOmega_antichain (D : Type) :
    ∃ f : D → (ColOmega D).P, IsIndexedAntichain (ColOmega D) f := by
  let f : D → ColCond D := fun d =>
    ⟨fun n => if n = 0 then some d else none,
     ⟨1, fun n hn => by have hne : n ≠ 0 := (by omega); simp [hne]⟩⟩
  refine ⟨f, fun d₁ d₂ hne ⟨r, hr1, hr2⟩ => ?_⟩
  have h1 : r.fn 0 = some d₁ := hr1 0 d₁ (by simp [f])
  have h2 : r.fn 0 = some d₂ := hr2 0 d₂ (by simp [f])
  rw [h1] at h2
  exact hne (Option.some.inj h2)

-- ============================================================================
-- Section 3: Finite-Support Product Absorption (Part 3)
-- ============================================================================

private lemma part3_factor {I : Type} (Q : I → ForcingPoset) (i : I) :
    AbsorbedBy (Q i) (FinSuppProd Q) := by
  have hproj : Nonempty (ForcingProjection (FinSuppProd Q) (Q i)) := by
    refine ⟨{
      toFun := fun p => p.coord i
      mono := fun h => h i
      map_top := rfl
      lift := fun p q hq => by
        obtain ⟨supp, hsupp⟩ := p.finite
        let p' : ProdCond Q :=
          ⟨fun j => @dite _ (j = i) (Classical.propDecidable _) (fun hji => hji ▸ q) (fun _ => p.coord j),
           ⟨i :: supp, fun j hj => by
             have hne : j ≠ i := fun h => hj (by simp [h])
             have hns : j ∉ supp := fun h => hj (List.mem_cons_of_mem _ h)
             rw [dif_neg hne, hsupp j hns]⟩⟩
        refine ⟨p', fun j => ?_, by change (Q i).le (@dite _ (i = i) (Classical.propDecidable _) _ _) q; rw [dif_pos rfl]; exact (Q i).le_refl q⟩
        by_cases hji : j = i
        · subst hji; change (Q j).le (@dite _ (j = j) (Classical.propDecidable _) _ _) _; rw [dif_pos rfl]; exact hq
        · change (Q j).le (@dite _ (j = i) (Classical.propDecidable _) _ _) _; rw [dif_neg hji]; exact (Q j).le_refl _
    }⟩
  exact part1b (FinSuppProd Q) (Q i) hproj

-- ============================================================================
-- Section 4: Concrete Separation via c.c.c. Obstruction & Cantor (Part 4)
-- ============================================================================

-- Surjection (Nat → Bool) → ColCond Bool
private def decodeOptBool (b1 b2 : Bool) : Option Bool :=
  match b1, b2 with
  | false, _ => none
  | true, b => some b

-- Simpler: find first index where f n = false, bounded by fuel? No, we need unbounded B!
-- Use Classical.choose on `∃ B, f B = false` (if none, return top)!
private noncomputable def firstFalse (f : Nat → Bool) : Nat :=
  @dite _ (∃ B : Nat, f B = false) (Classical.propDecidable _) (fun h =>
    Classical.choose (show ∃ B, f B = false ∧ ∀ k < B, f k = true from by
      obtain ⟨B, hB⟩ := h
      induction B using Nat.strongRecOn with
      | ind n ih =>
        by_cases hlt : ∃ k, k < n ∧ f k = false
        · obtain ⟨k, hkn, hk⟩ := hlt
          exact ih k hkn hk
        · exact ⟨n, hB, fun k hkn => by
            cases hfk : f k
            · exact False.elim (hlt ⟨k, hkn, hfk⟩)
            · rfl⟩))
    (fun _ => 0)

private lemma firstFalse_eq {f : Nat → Bool} {B : Nat}
    (hB : f B = false) (hlt : ∀ k < B, f k = true) : firstFalse f = B := by
  have hex : ∃ n, f n = false := ⟨B, hB⟩
  unfold firstFalse
  rw [dif_pos hex]
  have hm := Classical.choose_spec (show ∃ n, f n = false ∧ ∀ k < n, f k = true from ⟨B, hB, hlt⟩)
  generalize Classical.choose (show ∃ n, f n = false ∧ ∀ k < n, f k = true from ⟨B, hB, hlt⟩) = m at hm ⊢
  by_cases h1 : m < B
  · have := hlt m h1; rw [hm.1] at this; cases this
  · by_cases h2 : B < m
    · have := hm.2 B h2; rw [hB] at this; cases this
    · omega

private noncomputable def decodeColBool (f : Nat → Bool) : ColCond Bool :=
  let B := firstFalse f
  ⟨fun n => if n < B then decodeOptBool (f (B + 1 + 2 * n)) (f (B + 1 + 2 * n + 1)) else none,
   ⟨B, fun n hn => by have h : ¬ (n < B) := (by omega); simp [h]⟩⟩

private lemma decodeColBool_surj (p : ColCond Bool) : ∃ f : Nat → Bool, decodeColBool f = p := by
  obtain ⟨B, hB⟩ := p.finite
  let f : Nat → Bool := fun k =>
    if k < B then true
    else if k = B then false
    else
      let d := k - (B + 1)
      let n := d / 2
      if d % 2 = 0 then
        match p.fn n with
        | none => false
        | some _ => true
      else
        match p.fn n with
        | none => false
        | some b => b
  have hff : firstFalse f = B := by
    apply firstFalse_eq
    · simp [f]
    · intro k hk; simp [f, hk]
  refine ⟨f, ?_⟩
  cases p with
  | mk fn hfin =>
    dsimp only [decodeColBool]
    congr 1
    funext n
    simp only [hff]
    by_cases hnB : n < B
    · rw [if_pos hnB]
      have h1 : ¬ (B + 1 + 2 * n < B) := by omega
      have h2 : B + 1 + 2 * n ≠ B := by omega
      have h3 : ¬ (B + 1 + 2 * n + 1 < B) := by omega
      have h4 : B + 1 + 2 * n + 1 ≠ B := by omega
      have hd1 : (B + 1 + 2 * n) - (B + 1) = 2 * n := by omega
      have hd2 : (B + 1 + 2 * n + 1) - (B + 1) = 2 * n + 1 := by omega
      have hm1 : (2 * n) % 2 = 0 := by omega
      have hm2 : (2 * n + 1) % 2 ≠ 0 := by omega
      have hdiv1 : (2 * n) / 2 = n := by omega
      have hdiv2 : (2 * n + 1) / 2 = n := by omega
      simp only [f, h1, h2, h3, h4, ↓reduceIte, hd1, hd2, hm1, hm2, hdiv1, hdiv2]
      cases fn n with
      | none => rfl
      | some b => rfl
    · rw [if_neg hnB]
      exact (hB n (by omega)).symm

-- Injection ColCond Bool → Nat (base-4 encoding)
private def codeOptBool : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

private lemma codeOptBool_inj {a b : Option Bool} (h : codeOptBool a = codeOptBool b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => cases y <;> simp [codeOptBool] at h
  | some x =>
    cases b with
    | none => cases x <;> simp [codeOptBool] at h
    | some y => cases x <;> cases y <;> simp [codeOptBool] at h ⊢

private def encPrefix (fn : Nat → Option Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => encPrefix fn k + codeOptBool (fn k) * 4 ^ k

private lemma encPrefix_digit (fn : Nat → Option Bool) (B n : Nat) :
    (encPrefix fn B / 4 ^ n) % 4 = if n < B then codeOptBool (fn n) else 0 := by
  induction B with
  | zero => simp [encPrefix]
  | succ k ih =>
    simp only [encPrefix]
    by_cases hnk : n < k
    · have hlt : n < k + 1 := by omega
      have hdiv : 4 ^ n ∣ 4 ^ k := Nat.pow_dvd_pow 4 (by omega)
      have h4 : 4 * 4 ^ n ∣ 4 ^ k := by
        have : 4 ^ (n + 1) ∣ 4 ^ k := Nat.pow_dvd_pow 4 (by omega)
        simpa [Nat.pow_succ, Nat.mul_comm] using this
      obtain ⟨c, hc⟩ := h4
      have hsum : (encPrefix fn k + codeOptBool (fn k) * (4 * 4 ^ n * c)) / 4 ^ n =
          encPrefix fn k / 4 ^ n + 4 * (codeOptBool (fn k) * c) := by
        have hpos : 0 < 4 ^ n := Nat.pow_pos (by omega)
        have hmul' : codeOptBool (fn k) * (4 * 4 ^ n * c) =
            (4 * (codeOptBool (fn k) * c)) * 4 ^ n := by grind
        rw [hmul', Nat.add_mul_div_right _ _ hpos]
      rw [hc, hsum, Nat.add_mul_mod_self_left, ih, if_pos hnk, if_pos hlt]
    · by_cases hneq : n = k
      · subst hneq
        have hlt : n < n + 1 := Nat.lt_succ_self n
        have hbound : encPrefix fn n < 4 ^ n := by
          clear ih hnk hlt
          induction n with
          | zero => simp [encPrefix]
          | succ m ihm =>
            simp only [encPrefix, Nat.pow_succ]
            have hc : codeOptBool (fn m) ≤ 2 := by cases fn m with | none => decide | some b => cases b <;> decide
            have : codeOptBool (fn m) * 4 ^ m ≤ 2 * 4 ^ m := Nat.mul_le_mul_right _ hc
            omega
        have hpos : 0 < 4 ^ n := Nat.pow_pos (by omega)
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hbound, Nat.zero_add,
            if_pos hlt]
        have hc : codeOptBool (fn n) < 4 := by cases fn n with | none => decide | some b => cases b <;> decide
        exact Nat.mod_eq_of_lt hc
      · have hgt : ¬ (n < k + 1) := by omega
        have hbound : encPrefix fn (k + 1) < 4 ^ (k + 1) := by
          clear ih hnk hneq hgt
          induction (k + 1) with
          | zero => simp [encPrefix]
          | succ m ihm =>
            simp only [encPrefix, Nat.pow_succ]
            have hc : codeOptBool (fn m) ≤ 2 := by cases fn m with | none => decide | some b => cases b <;> decide
            have : codeOptBool (fn m) * 4 ^ m ≤ 2 * 4 ^ m := Nat.mul_le_mul_right _ hc
            omega
        have hpow : 4 ^ (k + 1) ≤ 4 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
        rw [show encPrefix fn k + codeOptBool (fn k) * 4 ^ k = encPrefix fn (k + 1) from rfl,
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hbound hpow), if_neg hgt]

private noncomputable def encColBool (p : ColCond Bool) : Nat :=
  encPrefix p.fn (Classical.choose p.finite)

private lemma encColBool_inj {p q : ColCond Bool} (h : encColBool p = encColBool q) : p = q := by
  have hfn : p.fn = q.fn := by
    funext n
    apply codeOptBool_inj
    have hp := encPrefix_digit p.fn (Classical.choose p.finite) n
    have hq := encPrefix_digit q.fn (Classical.choose q.finite) n
    have hp' : (encColBool p / 4 ^ n) % 4 = codeOptBool (p.fn n) := by
      unfold encColBool; rw [hp]
      by_cases hn : n < Classical.choose p.finite
      · rw [if_pos hn]
      · rw [if_neg hn, Classical.choose_spec p.finite n (by omega)]; rfl
    have hq' : (encColBool q / 4 ^ n) % 4 = codeOptBool (q.fn n) := by
      unfold encColBool; rw [hq]
      by_cases hn : n < Classical.choose q.finite
      · rw [if_pos hn]
      · rw [if_neg hn, Classical.choose_spec q.finite n (by omega)]; rfl
    rw [← hp', ← hq', h]
  cases p; cases q; cases hfn; rfl

private lemma colOmega_bool_hasCC : HasCC (ColOmega Bool) (Nat → Bool) := by
  rintro ⟨f, hf⟩
  have hfinj : ∀ s₁ s₂ : Nat → Bool, f s₁ = f s₂ → s₁ = s₂ := by
    intro s₁ s₂ heq
    apply Classical.byContradiction
    intro hne
    exact hf s₁ s₂ hne ⟨f s₁, (ColOmega Bool).le_refl _, heq ▸ (ColOmega Bool).le_refl _⟩
  let h : (Nat → Bool) → Nat := fun s => encColBool (f s)
  have hinj : ∀ s₁ s₂, h s₁ = h s₂ → s₁ = s₂ := fun s₁ s₂ heq => hfinj s₁ s₂ (encColBool_inj heq)
  -- Cantor diagonalization
  let g : Nat → Bool := fun n =>
    @dite _ (∃ s : Nat → Bool, h s = n) (Classical.propDecidable _)
      (fun hex => !(Classical.choose hex n)) (fun _ => false)
  have hhg : ∃ s : Nat → Bool, h s = h g := ⟨g, rfl⟩
  have hspec : h (Classical.choose hhg) = h g := Classical.choose_spec hhg
  have heq : Classical.choose hhg = g := hinj _ _ hspec
  have hval : g (h g) = !(g (h g)) := by
    have : g (h g) = !(Classical.choose hhg (h g)) := dif_pos hhg
    rw [heq] at this
    exact this
  cases hgh : g (h g) <;> rw [hgh] at hval <;> cases hval

-- ============================================================================
-- Main Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_134101.main := by
  refine ⟨⟨part1a, part1b, part1c, part1d⟩,
          ⟨kripke_levy, colOmega_dense_range, colOmega_dense_dom, colOmega_antichain⟩,
          ⟨fun _ Q i => part3_factor Q i, fun _ Q D φ hsurj => kripke_levy (FinSuppProd Q) D φ hsurj⟩,
          ⟨kripke_levy (ColOmega Bool) (Nat → Bool) decodeColBool decodeColBool_surj, ?_⟩⟩
  intro habs
  have hcc := part1d (ColOmega (Nat → Bool)) (ColOmega Bool) (Nat → Bool) habs colOmega_bool_hasCC
  exact hcc (colOmega_antichain (Nat → Bool))
