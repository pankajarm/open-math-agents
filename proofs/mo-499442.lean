import OMAStatements.S_mo_499442

open MeasureTheory Computability Filter
open scoped ENNReal

namespace OMA.S_mo_499442

-- ============================================================================
-- Section 1: Oracle computability helpers
-- ============================================================================

private lemma primrec_option_getD {α : Type*} [Primcodable α] (d : α) :
    Primrec (fun o : Option α => o.getD d) :=
  (Primrec.option_casesOn Primrec.id (Primrec.const d) Primrec₂.right).of_eq fun o => by
    cases o <;> rfl

private lemma primrec_option_isSome {α : Type*} [Primcodable α] :
    Primrec (fun o : Option α => o.isSome) :=
  (Primrec.option_casesOn Primrec.id (Primrec.const false) (Primrec₂.const true)).of_eq fun o => by
    cases o <;> rfl

private lemma primrec_pow2 : Primrec (fun n : ℕ => 2 ^ n) := by
  have h : Primrec (fun p : Unit × ℕ =>
      Nat.rec (motive := fun _ => ℕ) 1 (fun _ ih => ih * 2) p.2) :=
    Primrec.nat_rec' Primrec.snd (Primrec.const 1)
      (show Primrec₂ (fun (_ : Unit × ℕ) (p : ℕ × ℕ) => p.2 * 2) from
        Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2))
  have heq : (fun n : ℕ => 2 ^ n) = fun n =>
      Nat.rec (motive := fun _ => ℕ) 1 (fun _ ih => ih * 2) n := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => simp [pow_succ, ih]
  rw [heq]
  exact h.comp ((Primrec.const ()).pair Primrec.id)

private lemma compIn_of_nat {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ}
    (hf : Nat.RecursiveIn O (fun n => Part.some (f n))) : ComputableIn O f := by
  simpa [ComputableIn, RecursiveIn, Part.map_id'] using hf

private lemma natRecIn_of_compIn {α σ : Type*} [Primcodable α] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {f : α → σ} (hf : ComputableIn O f) :
    Nat.RecursiveIn O (fun n => Part.bind (Encodable.decode (α := α) n)
      fun a => Part.some (Encodable.encode (f a))) := hf

private lemma compIn_comp {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {O : Set (ℕ →. ℕ)} {f : β → γ} {g : α → β}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => f (g a)) := by
  have h := Nat.RecursiveIn.comp hf hg
  refine Nat.RecursiveIn.of_eq h fun n => ?_
  simp only [Part.bind_eq_bind]
  cases hdec : Encodable.decode (α := α) n with
  | none => simp
  | some a => simp [Encodable.encodek]

private lemma compIn_pair {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {O : Set (ℕ →. ℕ)} {f : α → β} {g : α → γ}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => (f a, g a)) := by
  have h := Nat.RecursiveIn.pair hf hg
  refine Nat.RecursiveIn.of_eq h fun n => ?_
  cases hdec : Encodable.decode (α := α) n with
  | none => simp [Seq.seq]
  | some a => simp [Seq.seq, Encodable.encode_prod_val]

private lemma compIn_nat_rec {α σ : Type*} [Primcodable α] [Primcodable σ]
    {O : Set (ℕ →. ℕ)} {f : α → σ} {g : α × ℕ × σ → σ}
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun p : α × ℕ =>
      Nat.rec (motive := fun _ => σ) (f p.1) (fun y ih => g (p.1, y, ih)) p.2) := by
  have hprec := Nat.RecursiveIn.prec hf hg
  have hdec_prod : Nat.Partrec (fun n : ℕ =>
      Part.bind (Encodable.decode (α := α × ℕ) n : Part (α × ℕ)) fun p =>
        Part.some (Nat.pair (Encodable.encode p.1) p.2)) := by
    have h1 : Computable (@id (α × ℕ)) := Computable.id
    refine Nat.Partrec.of_eq h1 fun n => ?_
    cases Encodable.decode (α := α × ℕ) n with
    | none => simp
    | some p => rcases p with ⟨a, m⟩; simp [Encodable.encode_prod_val]
  have hcomp := Nat.RecursiveIn.comp hprec hdec_prod.recursiveIn
  refine Nat.RecursiveIn.of_eq hcomp fun n => ?_
  simp only [Part.bind_eq_bind]
  cases hdec : Encodable.decode (α := α × ℕ) n with
  | none => simp
  | some p =>
    rcases p with ⟨a, m⟩
    clear hdec
    simp only [Part.coe_some, Part.bind_some, Nat.unpair_pair]
    induction m with
    | zero => simp [Encodable.encodek]
    | succ k ih =>
      dsimp only
      rw [ih]
      simp only [Part.map_some, Part.bind_some, Part.coe_some,
        show Nat.pair (Encodable.encode a) (Nat.pair k (Encodable.encode (Nat.rec (motive := fun _ => σ) (f a) (fun y ih => g (a, y, ih)) k))) =
          Encodable.encode (a, k, Nat.rec (motive := fun _ => σ) (f a) (fun y ih => g (a, y, ih)) k) from by
          simp [Encodable.encode_prod_val],
        Encodable.encodek]

-- ============================================================================
-- Section 2: Parts 1 & 2 — Atoms are Martin-Löf random
-- ============================================================================

private lemma atom_isMLRandom {α β : Type*} [MeasurableSpace α] [Primcodable β]
    (cyl : List β → Set α) (O : Set (ℕ →. ℕ)) (μ : Measure α) (x : α)
    (hx : 0 < μ {x}) : IsMLRandom cyl O μ x := by
  intro U hU hxmem
  have hle : ∀ n : ℕ, μ {x} ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    intro n
    have hxn : x ∈ U n := Set.mem_iInter.mp hxmem n
    calc μ {x} ≤ μ (U n) := measure_mono (Set.singleton_subset_iff.mpr hxn)
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ n := hU.choose_spec.2.2 n
  have htend : Tendsto (fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ n) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hzero : μ {x} ≤ 0 := ge_of_tendsto' htend hle
  exact not_lt_of_ge hzero hx

-- ============================================================================
-- Section 3: Part 3 — Atoms of computable probability measures on 2^ω are computable
-- ============================================================================

private lemma measurableSet_cantorCyl (w : List Bool) : MeasurableSet (cantorCyl w) := by
  have heq : cantorCyl w = ⋂ i : Fin w.length, (fun x : ℕ → Bool => x i.1) ⁻¹' {w[i.1]} := by
    ext x
    simp [cantorCyl]
  rw [heq]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i.1) (MeasurableSet.singleton _)

private lemma measurableSet_baireCyl (w : List ℕ) : MeasurableSet (baireCyl w) := by
  have heq : baireCyl w = ⋂ i : Fin w.length, (fun x : ℕ → ℕ => x i.1) ⁻¹' {w[i.1]} := by
    ext x
    simp [baireCyl]
  rw [heq]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i.1) (MeasurableSet.singleton _)

private def prefOf (x : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin n => x i.1)

private lemma prefOf_length (x : ℕ → Bool) (n : ℕ) : (prefOf x n).length = n := by
  simp [prefOf]

private lemma prefOf_succ (x : ℕ → Bool) (n : ℕ) :
    prefOf x (n + 1) = prefOf x n ++ [x n] := by
  rw [prefOf, prefOf, List.ofFn_succ']
  simp [List.concat_eq_append]

private lemma prefOf_getElem (x : ℕ → Bool) (n i : ℕ) (hi : i < (prefOf x n).length) :
    (prefOf x n)[i] = x i := by
  simp only [prefOf, List.getElem_ofFn]

private lemma mem_cantorCyl_prefOf (x : ℕ → Bool) (n : ℕ) : x ∈ cantorCyl (prefOf x n) := by
  intro i
  simp [prefOf]

private lemma iInter_cantorCyl_prefOf (x : ℕ → Bool) :
    (⋂ n : ℕ, cantorCyl (prefOf x n)) = {x} := by
  ext y
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hy
    funext k
    have hk := hy (k + 1) ⟨k, by rw [prefOf_length]; omega⟩
    rwa [prefOf_getElem] at hk
  · rintro rfl n
    exact mem_cantorCyl_prefOf y n

private lemma cantorCyl_append_subset (w : List Bool) (b : Bool) :
    cantorCyl (w ++ [b]) ⊆ cantorCyl w := by
  intro x hx i
  have hi : i.1 < (w ++ [b]).length := by simp [Nat.lt_succ_of_lt i.2]
  have h := hx ⟨i.1, hi⟩
  simpa [List.getElem_append_left i.2] using h

private lemma cantorCyl_prefOf_anti (x : ℕ → Bool) :
    Antitone (fun n => cantorCyl (prefOf x n)) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [prefOf_succ]
  exact cantorCyl_append_subset _ _

private lemma atom_computable_of_computableMeasure
    (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (x : ℕ → Bool)
    (hcomp : IsComputableMeasure cantorCyl ∅ μ) (hx : 0 < μ {x}) :
    Computable x := by
  obtain ⟨q, hq_in, hq_approx⟩ := hcomp
  have hq : Computable q := (recursiveIn_empty_iff.mp hq_in)
  have htend : Tendsto (fun n => μ (cantorCyl (prefOf x n))) atTop (nhds (μ {x})) := by
    rw [← iInter_cantorCyl_prefOf x]
    exact tendsto_measure_iInter_atTop
      (fun n => (measurableSet_cantorCyl _).nullMeasurableSet)
      (cantorCyl_prefOf_anti x)
      ⟨0, ne_top_of_lt (measure_lt_top μ _)⟩
  have hx_ne_top : μ {x} ≠ ⊤ := ne_top_of_lt (measure_lt_top μ _)
  have hx_pos : 0 < (μ {x}).toReal := ENNReal.toReal_pos (ne_of_gt hx) hx_ne_top
  have htend_real : Tendsto (fun n => (μ (cantorCyl (prefOf x n))).toReal) atTop
      (nhds (μ {x}).toReal) :=
    (ENNReal.continuousAt_toReal hx_ne_top).tendsto.comp htend
  have hev : ∀ᶠ n in atTop, (μ (cantorCyl (prefOf x n))).toReal < 2 * (μ {x}).toReal :=
    htend_real.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := hev.exists
  set δ : ℝ := 2 * (μ {x}).toReal - (μ (cantorCyl (prefOf x N))).toReal
  have hδ : 0 < δ := by linarith
  have htend_pow : Tendsto (fun k : ℕ => 2 * (2⁻¹ : ℝ) ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul 2
  obtain ⟨k, hk⟩ := (htend_pow.eventually (gt_mem_nhds hδ)).exists
  -- For any n ≥ N, q (prefOf x n ++ [!x n], k) < q (prefOf x n ++ [x n], k)
  have hstep_lt : ∀ n ≥ N,
      q (prefOf x n ++ [!x n], k) < q (prefOf x n ++ [x n], k) := by
    intro n hn
    have hsub_opp : cantorCyl (prefOf x n ++ [!x n]) ⊆ cantorCyl (prefOf x N) :=
      (cantorCyl_append_subset _ _).trans (cantorCyl_prefOf_anti x hn)
    have hsub_x : {x} ⊆ cantorCyl (prefOf x N) :=
      Set.singleton_subset_iff.mpr (mem_cantorCyl_prefOf x N)
    have hdisj : Disjoint (cantorCyl (prefOf x n ++ [!x n])) {x} := by
      rw [Set.disjoint_singleton_right]
      intro hmem
      have h := hmem ⟨n, by simp [prefOf_length]⟩
      simp [prefOf_length] at h
    have hsum_le : μ (cantorCyl (prefOf x n ++ [!x n])) + μ {x} ≤
        μ (cantorCyl (prefOf x N)) := by
      rw [← measure_union hdisj (MeasurableSet.singleton x)]
      exact measure_mono (Set.union_subset hsub_opp hsub_x)
    have hsum_real : (μ (cantorCyl (prefOf x n ++ [!x n]))).toReal + (μ {x}).toReal ≤
        (μ (cantorCyl (prefOf x N))).toReal := by
      rw [← ENNReal.toReal_add (ne_top_of_lt (measure_lt_top μ _)) hx_ne_top]
      exact ENNReal.toReal_mono (ne_top_of_lt (measure_lt_top μ _)) hsum_le
    have htrue_ge : (μ {x}).toReal ≤ (μ (cantorCyl (prefOf x n ++ [x n]))).toReal := by
      apply ENNReal.toReal_mono (ne_top_of_lt (measure_lt_top μ _))
      apply measure_mono
      rw [Set.singleton_subset_iff, ← prefOf_succ]
      exact mem_cantorCyl_prefOf x (n + 1)
    have ha1 := abs_le.mp (hq_approx (prefOf x n ++ [!x n]) k)
    have ha2 := abs_le.mp (hq_approx (prefOf x n ++ [x n]) k)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hq_real_lt : (q (prefOf x n ++ [!x n], k) : ℝ) / (2 : ℝ) ^ k <
        (q (prefOf x n ++ [x n], k) : ℝ) / (2 : ℝ) ^ k := by
      linarith
    have hq_cast : (q (prefOf x n ++ [!x n], k) : ℝ) < (q (prefOf x n ++ [x n], k) : ℝ) := by
      exact (div_lt_div_iff_of_pos_right h2k_pos).mp hq_real_lt
    exact_mod_cast hq_cast
  -- Define the computable step function on prefixes
  let step : List Bool → List Bool :=
    fun w => w ++ [decide (q (w ++ [false], k) < q (w ++ [true], k))]
  have hstep_comp : Computable step := by
    have hcat_f : Computable (fun w : List Bool => (w ++ [false], k)) :=
      (Primrec.list_append.comp Primrec.id (Primrec.const [false])).to_comp.pair
        (Computable.const k)
    have hcat_t : Computable (fun w : List Bool => (w ++ [true], k)) :=
      (Primrec.list_append.comp Primrec.id (Primrec.const [true])).to_comp.pair
        (Computable.const k)
    have hlt_comp : Computable (fun w : List Bool =>
        decide (q (w ++ [false], k) < q (w ++ [true], k))) := by
      have h1 : Computable (fun w => q (w ++ [false], k)) := hq.comp hcat_f
      have h2 : Computable (fun w => q (w ++ [true], k)) := hq.comp hcat_t
      have hlt_p : Primrec (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
        (Primrec.not.comp (Primrec.beq.comp
          (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 0))).of_eq fun p => by
            cases h : decide (p.1 < p.2) <;> simp_all <;> omega
      exact hlt_p.to_comp.comp (h1.pair h2)
    have hcons : Computable (fun w : List Bool =>
        [decide (q (w ++ [false], k) < q (w ++ [true], k))]) :=
      (Primrec.list_cons.to_comp).comp hlt_comp (Computable.const [])
    exact (Primrec.list_append.to_comp).comp Computable.id hcons
  have hstep_eq : ∀ n ≥ N, step (prefOf x n) = prefOf x (n + 1) := by
    intro n hn
    rw [prefOf_succ]
    simp only [step]
    congr 1
    cases hxn : x n
    · have h := hstep_lt n hn
      rw [hxn] at h
      simp only [Bool.not_false] at h
      simp [not_lt.mpr (le_of_lt h)]
    · have h := hstep_lt n hn
      rw [hxn] at h
      simp only [Bool.not_true] at h
      simp [h]
  let pref : ℕ → List Bool := fun m =>
    Nat.rec (motive := fun _ => List Bool) (prefOf x N) (fun _ ih => step ih) m
  have hpref_eq : ∀ m, pref m = prefOf x (N + m) := by
    intro m
    induction m with
    | zero => simp [pref]
    | succ m ih =>
      simp only [pref] at ih ⊢
      rw [ih, hstep_eq (N + m) (Nat.le_add_right N m), Nat.add_assoc]
  have hpref_comp : Computable pref := by
    have h_in : ComputableIn ∅ pref :=
      @compIn_comp ℕ (Unit × ℕ) (List Bool) _ _ _ ∅
        (fun p : Unit × ℕ => pref p.2) (fun n => ((), n))
        (@compIn_nat_rec Unit (List Bool) _ _ ∅
          (fun _ => prefOf x N) (fun p => step p.2.2)
          (ComputableIn.const (prefOf x N))
          (hstep_comp.comp (Computable.snd.comp Computable.snd)).computableIn)
        (compIn_pair (ComputableIn.const ()) ComputableIn.id)
    exact recursiveIn_empty_iff.mp h_in
  have hx_eq : x = fun n => (pref (n + 1))[n]?.getD false := by
    funext n
    rw [hpref_eq (n + 1)]
    have hlt : n < (prefOf x (N + (n + 1))).length := by rw [prefOf_length]; omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, prefOf_getElem]
  rw [hx_eq]
  have hget : Computable (fun p : List Bool × ℕ => p.1[p.2]?) :=
    Primrec.list_getElem?.to_comp
  have hgetD : Computable (fun o : Option Bool => o.getD false) :=
    (primrec_option_getD false).to_comp
  exact hgetD.comp (hget.comp ((hpref_comp.comp Computable.succ).pair Computable.id))

-- ============================================================================
-- Section 4: Parts 4 & 5 — Dirac measures
-- ============================================================================

private lemma dirac_cantor_computable (x : ℕ → Bool) :
    IsComputableMeasure cantorCyl {cantorOracle x} (Measure.dirac x) := by
  let check : List Bool → ℕ → Bool := fun w m =>
    Nat.rec (motive := fun _ => Bool) true
      (fun i ih => ih && decide ((if x i then (1 : ℕ) else 0) =
        bif w[i]?.getD false then 1 else 0)) m
  have hcheck_in : ComputableIn {cantorOracle x} (fun p : List Bool × ℕ => check p.1 p.2) := by
    have horacle : ComputableIn {cantorOracle x} (fun i : ℕ => if x i then (1 : ℕ) else 0) :=
      compIn_of_nat (Nat.RecursiveIn.oracle (cantorOracle x) (Set.mem_singleton _))
    have hstep : ComputableIn {cantorOracle x}
        (fun t : List Bool × ℕ × Bool =>
          t.2.2 && decide ((if x t.2.1 then (1 : ℕ) else 0) =
            bif t.1[t.2.1]?.getD false then 1 else 0)) := by
      have h1 : ComputableIn {cantorOracle x} (fun t : List Bool × ℕ × Bool => t.2.2) :=
        (Primrec.snd.comp Primrec.snd).computableIn
      have h2 : ComputableIn {cantorOracle x}
          (fun t : List Bool × ℕ × Bool => if x t.2.1 then (1 : ℕ) else 0) :=
        compIn_comp horacle (Primrec.fst.comp Primrec.snd).computableIn
      have h3 : ComputableIn {cantorOracle x}
          (fun t : List Bool × ℕ × Bool => bif t.1[t.2.1]?.getD false then (1 : ℕ) else 0) := by
        have hget : Primrec (fun t : List Bool × ℕ × Bool => t.1[t.2.1]?) :=
          Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
        have hgetD : Primrec (fun t : List Bool × ℕ × Bool => t.1[t.2.1]?.getD false) :=
          (primrec_option_getD false).comp hget
        exact (Primrec.cond hgetD (Primrec.const 1) (Primrec.const 0)).computableIn
      have heq : ComputableIn {cantorOracle x}
          (fun t : List Bool × ℕ × Bool =>
            decide ((if x t.2.1 then (1 : ℕ) else 0) =
              bif t.1[t.2.1]?.getD false then 1 else 0)) :=
        compIn_comp Primrec.beq.computableIn (compIn_pair h2 h3)
      exact compIn_comp Primrec.and.computableIn (compIn_pair h1 heq)
    exact compIn_nat_rec (ComputableIn.const true) hstep
  have hcheck_iff : ∀ (w : List Bool) (m : ℕ) (hm : m ≤ w.length),
      (check w m = true ↔ ∀ i : Fin m, x i.1 = w[i.1]'(lt_of_lt_of_le i.2 hm)) := by
    intro w m
    induction m with
    | zero => intro _; simp [check]
    | succ m ih =>
      intro hm
      simp only [check, Bool.and_eq_true, decide_eq_true_eq]
      rw [ih (Nat.le_of_succ_le hm), List.getElem?_eq_getElem hm]
      simp only [Option.getD_some]
      constructor
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i.1 < m
        · exact h1 ⟨i.1, hi⟩
        · have hieq : i.1 = m := by omega
          simp only [hieq]
          cases hx : x m <;> cases hw : w[m] <;> simp_all
      · intro h
        refine ⟨fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
        have hm' := h ⟨m, Nat.lt_succ_self m⟩
        simp only at hm'
        rw [hm']
        cases w[m] <;> rfl
  let q : List Bool × ℕ → ℕ := fun p => bif check p.1 p.1.length then 2 ^ p.2 else 0
  refine ⟨q, ?_, ?_⟩
  · have hchk : ComputableIn {cantorOracle x} (fun p : List Bool × ℕ => check p.1 p.1.length) :=
      @compIn_comp (List Bool × ℕ) (List Bool × ℕ) Bool _ _ _ {cantorOracle x}
        (fun p => check p.1 p.2) (fun p => (p.1, p.1.length)) hcheck_in
        (compIn_pair ComputableIn.fst (Primrec.list_length.comp Primrec.fst).computableIn)
    have hpow : ComputableIn {cantorOracle x} (fun p : List Bool × ℕ => 2 ^ p.2) :=
      (primrec_pow2.comp Primrec.snd).computableIn
    have hcond : Primrec (fun t : Bool × ℕ => bif t.1 then t.2 else 0) :=
      Primrec.cond Primrec.fst Primrec.snd (Primrec.const 0)
    exact compIn_comp hcond.computableIn (compIn_pair hchk hpow)
  · intro w k
    have hmem : check w w.length = true ↔ x ∈ cantorCyl w := by
      rw [hcheck_iff w w.length le_rfl]
      rfl
    by_cases hxmem : x ∈ cantorCyl w
    · have hc : check w w.length = true := hmem.mpr hxmem
      simp [q, hc, Measure.dirac_apply' x (measurableSet_cantorCyl w),
        Set.indicator_of_mem hxmem]
    · have hc : check w w.length = false := by
        cases h : check w w.length
        · rfl
        · exact absurd (hmem.mp h) hxmem
      simp [q, hc, Measure.dirac_apply' x (measurableSet_cantorCyl w),
        Set.indicator_of_notMem hxmem]

private lemma dirac_baire_computable (x : ℕ → ℕ) :
    IsComputableMeasure baireCyl {baireOracle x} (Measure.dirac x) := by
  let check : List ℕ → ℕ → Bool := fun w m =>
    Nat.rec (motive := fun _ => Bool) true
      (fun i ih => ih && decide (x i = w[i]?.getD 0)) m
  have hcheck_in : ComputableIn {baireOracle x} (fun p : List ℕ × ℕ => check p.1 p.2) := by
    have horacle : ComputableIn {baireOracle x} x :=
      compIn_of_nat (Nat.RecursiveIn.oracle (baireOracle x) (Set.mem_singleton _))
    have hstep : ComputableIn {baireOracle x}
        (fun t : List ℕ × ℕ × Bool =>
          t.2.2 && decide (x t.2.1 = t.1[t.2.1]?.getD 0)) := by
      have h1 : ComputableIn {baireOracle x} (fun t : List ℕ × ℕ × Bool => t.2.2) :=
        (Primrec.snd.comp Primrec.snd).computableIn
      have h2 : ComputableIn {baireOracle x} (fun t : List ℕ × ℕ × Bool => x t.2.1) :=
        compIn_comp horacle (Primrec.fst.comp Primrec.snd).computableIn
      have h3 : ComputableIn {baireOracle x}
          (fun t : List ℕ × ℕ × Bool => t.1[t.2.1]?.getD 0) := by
        have hget : Primrec (fun t : List ℕ × ℕ × Bool => t.1[t.2.1]?) :=
          Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
        exact ((primrec_option_getD 0).comp hget).computableIn
      have heq : ComputableIn {baireOracle x}
          (fun t : List ℕ × ℕ × Bool => decide (x t.2.1 = t.1[t.2.1]?.getD 0)) :=
        compIn_comp Primrec.beq.computableIn (compIn_pair h2 h3)
      exact compIn_comp Primrec.and.computableIn (compIn_pair h1 heq)
    exact compIn_nat_rec (ComputableIn.const true) hstep
  have hcheck_iff : ∀ (w : List ℕ) (m : ℕ) (hm : m ≤ w.length),
      (check w m = true ↔ ∀ i : Fin m, x i.1 = w[i.1]'(lt_of_lt_of_le i.2 hm)) := by
    intro w m
    induction m with
    | zero => intro _; simp [check]
    | succ m ih =>
      intro hm
      simp only [check, Bool.and_eq_true, decide_eq_true_eq]
      rw [ih (Nat.le_of_succ_le hm), List.getElem?_eq_getElem hm]
      simp only [Option.getD_some]
      constructor
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i.1 < m
        · exact h1 ⟨i.1, hi⟩
        · have hieq : i.1 = m := by omega
          simp [hieq, h2]
      · intro h
        exact ⟨fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩, h ⟨m, Nat.lt_succ_self m⟩⟩
  let q : List ℕ × ℕ → ℕ := fun p => bif check p.1 p.1.length then 2 ^ p.2 else 0
  refine ⟨q, ?_, ?_⟩
  · have hchk : ComputableIn {baireOracle x} (fun p : List ℕ × ℕ => check p.1 p.1.length) :=
      @compIn_comp (List ℕ × ℕ) (List ℕ × ℕ) Bool _ _ _ {baireOracle x}
        (fun p => check p.1 p.2) (fun p => (p.1, p.1.length)) hcheck_in
        (compIn_pair ComputableIn.fst (Primrec.list_length.comp Primrec.fst).computableIn)
    have hpow : ComputableIn {baireOracle x} (fun p : List ℕ × ℕ => 2 ^ p.2) :=
      (primrec_pow2.comp Primrec.snd).computableIn
    have hcond : Primrec (fun t : Bool × ℕ => bif t.1 then t.2 else 0) :=
      Primrec.cond Primrec.fst Primrec.snd (Primrec.const 0)
    exact compIn_comp hcond.computableIn (compIn_pair hchk hpow)
  · intro w k
    have hmem : check w w.length = true ↔ x ∈ baireCyl w := by
      rw [hcheck_iff w w.length le_rfl]
      rfl
    by_cases hxmem : x ∈ baireCyl w
    · have hc : check w w.length = true := hmem.mpr hxmem
      simp [q, hc, Measure.dirac_apply' x (measurableSet_baireCyl w),
        Set.indicator_of_mem hxmem]
    · have hc : check w w.length = false := by
        cases h : check w w.length
        · rfl
        · exact absurd (hmem.mp h) hxmem
      simp [q, hc, Measure.dirac_apply' x (measurableSet_baireCyl w),
        Set.indicator_of_notMem hxmem]

-- ============================================================================
-- Section 5: Part 7 — Pushforward preservation
-- ============================================================================

private lemma pushforward_preserves_mlRandom
    (F : (ℕ → ℕ) → (ℕ → Bool)) (μ : Measure (ℕ → ℕ)) (O : Set (ℕ →. ℕ))
    (hF : Measurable F)
    (hpull_ex : ∃ pull : List Bool × ℕ → Option (List ℕ),
      ComputableIn O pull ∧
      ∀ w, F ⁻¹' cantorCyl w =
        ⋃ k : ℕ, match pull (w, k) with | some u => baireCyl u | none => ∅)
    (x : ℕ → ℕ) (hx : IsMLRandom baireCyl O μ x) :
    IsMLRandom cantorCyl O (Measure.map F μ) (F x) := by
  obtain ⟨pull, hpull_in, hpull_eq⟩ := hpull_ex
  intro U hU hFx
  obtain ⟨e, he_in, hU_eq, hU_meas⟩ := hU
  let e' : ℕ × ℕ → Option (List ℕ) := fun p =>
    match e (p.1, (Nat.unpair p.2).1) with
    | some w => pull (w, (Nat.unpair p.2).2)
    | none => none
  have he'_in : ComputableIn O e' := by
    have h_e : ComputableIn O (fun p : ℕ × ℕ => e (p.1, (Nat.unpair p.2).1)) :=
      compIn_comp he_in (Primrec.fst.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).computableIn
    have h_j : ComputableIn O (fun p : ℕ × ℕ => (Nat.unpair p.2).2) :=
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).computableIn
    have h_w : ComputableIn O (fun p : ℕ × ℕ => (e (p.1, (Nat.unpair p.2).1)).getD []) :=
      compIn_comp (primrec_option_getD []).computableIn h_e
    have h_p : ComputableIn O (fun p : ℕ × ℕ =>
        pull ((e (p.1, (Nat.unpair p.2).1)).getD [], (Nat.unpair p.2).2)) :=
      compIn_comp hpull_in (compIn_pair h_w h_j)
    have h_isSome : ComputableIn O (fun p : ℕ × ℕ => (e (p.1, (Nat.unpair p.2).1)).isSome) :=
      compIn_comp primrec_option_isSome.computableIn h_e
    have h_sel : Primrec (fun t : Bool × Option (List ℕ) => bif t.1 then t.2 else none) :=
      Primrec.cond Primrec.fst Primrec.snd (Primrec.const none)
    have hcomp := compIn_comp h_sel.computableIn (compIn_pair h_isSome h_p)
    have heq : (fun p : ℕ × ℕ => bif (e (p.1, (Nat.unpair p.2).1)).isSome then
        pull ((e (p.1, (Nat.unpair p.2).1)).getD [], (Nat.unpair p.2).2) else none) = e' := by
      funext p
      simp only [e']
      cases e (p.1, (Nat.unpair p.2).1) <;> rfl
    rwa [heq] at hcomp
  have hpre_eq : ∀ n, F ⁻¹' U n = enumOpen baireCyl e' n := by
    intro n
    rw [hU_eq n, enumOpen, enumOpen, Set.preimage_iUnion]
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      cases hek : e (n, k) with
      | none => simp [hek] at hk
      | some w =>
        simp only [hek] at hk
        rw [hpull_eq w] at hk
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hk
        refine ⟨Nat.pair k j, ?_⟩
        simp only [e', Nat.unpair_pair, hek]
        cases hp : pull (w, j) <;> simp_all
    · rintro ⟨m, hm⟩
      refine ⟨(Nat.unpair m).1, ?_⟩
      simp only [e'] at hm
      cases hek : e (n, (Nat.unpair m).1) with
      | none => simp [hek] at hm
      | some w =>
        simp only [hek] at hm ⊢
        rw [hpull_eq w]
        refine Set.mem_iUnion.mpr ⟨(Nat.unpair m).2, ?_⟩
        cases hp : pull (w, (Nat.unpair m).2) <;> simp_all
  have hU_measSet : ∀ n, MeasurableSet (U n) := by
    intro n
    rw [hU_eq n, enumOpen]
    refine MeasurableSet.iUnion fun k => ?_
    cases e (n, k) with
    | none => exact MeasurableSet.empty
    | some w => exact measurableSet_cantorCyl w
  have htest : IsMLTest baireCyl O μ (fun n => F ⁻¹' U n) := by
    refine ⟨e', he'_in, hpre_eq, fun n => ?_⟩
    have hmap := Measure.map_apply (μ := μ) hF (hU_measSet n)
    rw [← hmap]
    exact hU_meas n
  apply hx (fun n => F ⁻¹' U n) htest
  rw [Set.mem_iInter]
  intro n
  exact Set.mem_iInter.mp hFx n

-- ============================================================================
-- Section 6: Parts 8, 9, 10, 11, 12 — Properties of baireToCantor
-- ============================================================================

private def blockStart (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => blockStart x k + x k + 1

private lemma baireToCantorAux_lt (x : ℕ → ℕ) :
    ∀ (p k r : ℕ), p < r → baireToCantorAux x k r p = true
  | 0, _, _ + 1, _ => rfl
  | _ + 1, _, 0, h => by omega
  | p + 1, k, r + 1, h => baireToCantorAux_lt x p k r (by omega)

private lemma baireToCantorAux_eq (x : ℕ → ℕ) :
    ∀ (p k : ℕ), baireToCantorAux x k p p = false
  | 0, _ => rfl
  | p + 1, k => baireToCantorAux_eq x p k

private lemma baireToCantorAux_gt (x : ℕ → ℕ) :
    ∀ (p k r : ℕ), r < p →
      baireToCantorAux x k r p = baireToCantorAux x (k + 1) (x (k + 1)) (p - r - 1)
  | 0, _, _, h => by omega
  | p + 1, k, 0, _ => by simp [baireToCantorAux]
  | p + 1, k, r + 1, h => by
    simp only [baireToCantorAux]
    rw [baireToCantorAux_gt x p k r (by omega)]
    congr 1; omega

private lemma baireToCantor_shift (x : ℕ → ℕ) (k p : ℕ) :
    baireToCantor x (blockStart x k + p) = baireToCantorAux x k (x k) p := by
  induction k generalizing p with
  | zero => simp [blockStart, baireToCantor]
  | succ k ih =>
    have h1 : blockStart x (k + 1) + p = blockStart x k + (x k + 1 + p) := by
      simp only [blockStart]; omega
    rw [h1, ih (x k + 1 + p), baireToCantorAux_gt x (x k + 1 + p) k (x k) (by omega)]
    congr 1; omega

private lemma baireToCantor_true (x : ℕ → ℕ) (k j : ℕ) (hj : j < x k) :
    baireToCantor x (blockStart x k + j) = true := by
  rw [baireToCantor_shift]
  exact baireToCantorAux_lt x j k (x k) hj

private lemma baireToCantor_false (x : ℕ → ℕ) (k : ℕ) :
    baireToCantor x (blockStart x k + x k) = false := by
  rw [baireToCantor_shift]
  exact baireToCantorAux_eq x (x k) k

-- Part 8: Injectivity
private lemma baireToCantor_injective : Function.Injective baireToCantor := by
  intro x y hxy
  have hmain : ∀ k, blockStart x k = blockStart y k ∧ x k = y k := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := baireToCantor_false x 0
        have h2 := baireToCantor_true y 0 (x 0) hlt
        simp only [blockStart, zero_add] at h1 h2
        rw [hxy] at h1; rw [h1] at h2; cases h2
      · have h1 := baireToCantor_false y 0
        have h2 := baireToCantor_true x 0 (y 0) hgt
        simp only [blockStart, zero_add] at h1 h2
        rw [hxy] at h2; rw [h1] at h2; cases h2
    | succ k ih =>
      have hbs : blockStart x (k + 1) = blockStart y (k + 1) := by
        simp [blockStart, ih.1, ih.2]
      refine ⟨hbs, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := baireToCantor_false x (k + 1)
        have h2 := baireToCantor_true y (k + 1) (x (k + 1)) hlt
        rw [hbs, hxy] at h1; rw [h1] at h2; cases h2
      · have h1 := baireToCantor_false y (k + 1)
        have h2 := baireToCantor_true x (k + 1) (y (k + 1)) hgt
        rw [hbs, hxy] at h2; rw [h1] at h2; cases h2
  funext k
  exact (hmain k).2

-- Part 9: Measurability
private lemma measurable_baireToCantorAux :
    ∀ (p k r : ℕ), Measurable (fun x : ℕ → ℕ => baireToCantorAux x k r p)
  | 0, _, 0 => measurable_const
  | 0, _, _ + 1 => measurable_const
  | p + 1, k, r + 1 => measurable_baireToCantorAux p k r
  | p + 1, k, 0 => by
    change Measurable (fun x : ℕ → ℕ => baireToCantorAux x (k + 1) (x (k + 1)) p)
    intro s hs
    have heq : (fun x : ℕ → ℕ => baireToCantorAux x (k + 1) (x (k + 1)) p) ⁻¹' s =
        ⋃ m : ℕ, ((fun x : ℕ → ℕ => x (k + 1)) ⁻¹' {m}) ∩
          ((fun x : ℕ → ℕ => baireToCantorAux x (k + 1) m p) ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨x (k + 1), rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun m =>
      ((measurable_pi_apply (k + 1)) (MeasurableSet.singleton m)).inter
        (measurable_baireToCantorAux p (k + 1) m hs)

private lemma measurable_baireToCantor : Measurable baireToCantor := by
  rw [measurable_pi_iff]
  intro n
  change Measurable (fun x : ℕ → ℕ => baireToCantorAux x 0 (x 0) n)
  intro s hs
  have heq : (fun x : ℕ → ℕ => baireToCantorAux x 0 (x 0) n) ⁻¹' s =
      ⋃ m : ℕ, ((fun x : ℕ → ℕ => x 0) ⁻¹' {m}) ∩
        ((fun x : ℕ → ℕ => baireToCantorAux x 0 m n) ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨x 0, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun m =>
    ((measurable_pi_apply 0) (MeasurableSet.singleton m)).inter
      (measurable_baireToCantorAux n 0 m hs)

-- Part 10: Turing equivalence
set_option maxHeartbeats 400000 in
private lemma baireToCantor_turingEquiv (x : ℕ → ℕ) :
    TuringEquivalent (cantorOracle (baireToCantor x)) (baireOracle x) := by
  constructor
  · -- cantorOracle (baireToCantor x) ≤ᵀ baireOracle x
    let state : ℕ → ℕ × ℕ := fun n =>
      Nat.rec (motive := fun _ => ℕ × ℕ) (0, x 0)
        (fun _ s => bif decide (s.2 = 0) then (s.1 + 1, x (s.1 + 1)) else (s.1, s.2 - 1)) n
    have hstate_eq : ∀ n m, baireToCantorAux x (state n).1 (state n).2 m =
        baireToCantor x (n + m) := by
      intro n
      induction n with
      | zero => intro m; simp [state, baireToCantor]
      | succ n ih =>
        intro m
        have h1 : n + 1 + m = n + (m + 1) := by omega
        rw [h1, ← ih (m + 1)]
        simp only [state]
        cases hr : (Nat.rec (motive := fun _ => ℕ × ℕ) (0, x 0)
            (fun _ s => bif decide (s.2 = 0) then (s.1 + 1, x (s.1 + 1)) else (s.1, s.2 - 1)) n).2 with
        | zero => simp [baireToCantorAux]
        | succ r => simp [baireToCantorAux]
    have hval : ∀ n, (if baireToCantor x n then (1 : ℕ) else 0) =
        bif decide ((state n).2 = 0) then 0 else 1 := by
      intro n
      have h := hstate_eq n 0
      simp only [add_zero] at h
      rw [← h]
      cases (state n).2 <;> simp [baireToCantorAux]
    have horacle : ComputableIn {baireOracle x} x :=
      compIn_of_nat (Nat.RecursiveIn.oracle (baireOracle x) (Set.mem_singleton _))
    have hstep : ComputableIn {baireOracle x}
        (fun t : Unit × ℕ × (ℕ × ℕ) =>
          bif decide (t.2.2.2 = 0) then (t.2.2.1 + 1, x (t.2.2.1 + 1)) else (t.2.2.1, t.2.2.2 - 1)) := by
      have hs1 : ComputableIn {baireOracle x} (fun t : Unit × ℕ × (ℕ × ℕ) => t.2.2.1) :=
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).computableIn
      have hs2 : ComputableIn {baireOracle x} (fun t : Unit × ℕ × (ℕ × ℕ) => t.2.2.2) :=
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).computableIn
      have hs1_succ : ComputableIn {baireOracle x} (fun t : Unit × ℕ × (ℕ × ℕ) => t.2.2.1 + 1) :=
        compIn_comp ComputableIn.succ hs1
      have hxs1 : ComputableIn {baireOracle x} (fun t : Unit × ℕ × (ℕ × ℕ) => x (t.2.2.1 + 1)) :=
        compIn_comp horacle hs1_succ
      have hthen := compIn_pair hs1_succ hxs1
      have helse := compIn_pair hs1 (compIn_comp Primrec.pred.computableIn hs2)
      have hcond : ComputableIn {baireOracle x} (fun t : Unit × ℕ × (ℕ × ℕ) => decide (t.2.2.2 = 0)) :=
        compIn_comp Primrec.beq.computableIn (compIn_pair hs2 (ComputableIn.const 0))
      have hite : Primrec (fun u : Bool × (ℕ × ℕ) × (ℕ × ℕ) => bif u.1 then u.2.1 else u.2.2) :=
        Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
      have h := compIn_comp hite.computableIn (compIn_pair hcond (compIn_pair hthen helse))
      exact RecursiveIn.of_eq h fun t => by simp [Nat.pred_eq_sub_one]
    have hstate_rec := compIn_nat_rec (ComputableIn.const (α := Unit) (0, x 0)) hstep
    have hstate_in : ComputableIn {baireOracle x} state := by
      have h := compIn_comp hstate_rec (compIn_pair (ComputableIn.const (α := ℕ) ()) ComputableIn.id)
      exact RecursiveIn.of_eq h fun n => rfl
    have hres_in : ComputableIn {baireOracle x} (fun n => bif decide ((state n).2 = 0) then 0 else 1) := by
      have hzero : Primrec (fun s : ℕ × ℕ => bif decide (s.2 = 0) then 0 else 1) :=
        Primrec.cond (Primrec.beq.comp Primrec.snd (Primrec.const 0))
          (Primrec.const 0) (Primrec.const 1)
      exact compIn_comp hzero.computableIn hstate_in
    rw [TuringReducible, RecursiveIn.iff_nat]
    exact Nat.RecursiveIn.of_eq hres_in fun n => by
      simp [cantorOracle, hval n]
  · -- baireOracle x ≤ᵀ cantorOracle (baireToCantor x)
    let O : Set (ℕ →. ℕ) := {cantorOracle (baireToCantor x)}
    have horacle : Nat.RecursiveIn O (cantorOracle (baireToCantor x)) :=
      Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
    -- nextFalse a = least d such that baireToCantor x (a + d) = false
    have hadd : Nat.RecursiveIn O (fun p : ℕ =>
        Part.some ((Nat.unpair p).1 + (Nat.unpair p).2)) :=
      RecursiveIn.iff_nat.mp (((Primrec.nat_add.comp Primrec.fst Primrec.snd).comp
        Primrec.unpair).to_comp.partrec.recursiveIn)
    have hquery : Nat.RecursiveIn O (fun p : ℕ =>
        cantorOracle (baireToCantor x) ((Nat.unpair p).1 + (Nat.unpair p).2)) := by
      refine Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp horacle hadd) fun p => ?_
      exact Part.bind_some ((Nat.unpair p).1 + (Nat.unpair p).2) (cantorOracle (baireToCantor x))
    have hrfind : Nat.RecursiveIn O (fun a : ℕ =>
        Nat.rfind fun d => (fun m => m = 0) <$>
          cantorOracle (baireToCantor x) (a + d)) := by
      refine Nat.RecursiveIn.of_eq (Nat.RecursiveIn.rfind hquery) fun a => ?_
      congr 1; funext d; simp [Nat.unpair_pair]
    -- At a = blockStart x k, hrfind returns Part.some (x k)
    have hrfind_block : ∀ k, (Nat.rfind fun d => (fun m => m = 0) <$>
        cantorOracle (baireToCantor x) (blockStart x k + d)) = Part.some (x k) := by
      intro k
      let g : ℕ →. Bool := fun d =>
        Part.some (decide ((if baireToCantor x (blockStart x k + d) then 1 else 0) = 0))
      have hfn : (fun d => (fun m => decide (m = 0)) <$>
          cantorOracle (baireToCantor x) (blockStart x k + d)) = g := by
        funext d
        simp [g, cantorOracle, Functor.map]
      rw [hfn, Part.eq_some_iff, Nat.mem_rfind]
      refine ⟨?_, ?_⟩
      · simp [g, baireToCantor_false x k]
      · intro d hd
        simp [g, baireToCantor_true x k d hd]
    -- Compute blockStart x k by primitive recursion on k
    have hstep_bs : Nat.RecursiveIn O (fun p : ℕ =>
        let i := (Nat.unpair (Nat.unpair p).2).2
        (Nat.rfind fun d => (fun m => m = 0) <$>
          cantorOracle (baireToCantor x) (i + d)).map (fun d => i + d + 1)) := by
      have hi : Nat.RecursiveIn O (fun p : ℕ =>
          Part.some (Nat.unpair (Nat.unpair p).2).2) :=
        RecursiveIn.iff_nat.mp (((Primrec.snd.comp Primrec.unpair).comp
          (Primrec.snd.comp Primrec.unpair)).to_comp.partrec.recursiveIn)
      have hrf := Nat.RecursiveIn.comp hrfind hi
      have hpair := Nat.RecursiveIn.pair hi hrf
      have hsum : Nat.RecursiveIn O (fun q : ℕ =>
          Part.some ((Nat.unpair q).1 + (Nat.unpair q).2 + 1)) :=
        RecursiveIn.iff_nat.mp (((Primrec.succ.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)).comp
          Primrec.unpair).to_comp.partrec.recursiveIn)
      refine Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp hsum hpair) fun p => ?_
      simp only [Part.bind_eq_bind, Functor.map, Seq.seq, Part.map_some, Part.bind_some]
      generalize hr : (Nat.rfind fun d => Part.map (fun m => decide (m = 0))
          (cantorOracle (baireToCantor x) ((Nat.unpair (Nat.unpair p).2).2 + d))) = r
      cases r using Part.induction_on with
      | hnone => simp
      | hsome d => simp [Nat.unpair_pair]
    have hprec := Nat.RecursiveIn.prec Nat.RecursiveIn.zero hstep_bs
    have hpair0 : Nat.RecursiveIn O (fun k : ℕ => Part.some (Nat.pair 0 k)) := by
      refine Nat.RecursiveIn.of_eq (Nat.RecursiveIn.pair Nat.RecursiveIn.zero
        (Nat.Primrec.id.recursiveIn)) fun k => ?_
      change (Part.some (Nat.pair 0)).bind (fun f => (Part.some k).map f) = Part.some (Nat.pair 0 k)
      simp
    have hbs_rec : Nat.RecursiveIn O (fun k : ℕ => Part.some (blockStart x k)) := by
      refine Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp hprec hpair0) fun k => ?_
      simp only [Part.bind_eq_bind, Part.bind_some, Nat.unpair_pair]
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [Part.bind_eq_bind] at ih ⊢
        rw [ih]
        simp only [Part.bind_some, Nat.unpair_pair, hrfind_block k, Part.map_some]
        rfl
    rw [TuringReducible, RecursiveIn.iff_nat]
    refine Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp hrfind hbs_rec) fun k => ?_
    simp only [Part.bind_eq_bind, Part.bind_some, baireOracle]
    exact hrfind_block k

-- Helper for Parts 11 & 12: parsing a Cantor prefix `w : List Bool` into `(u : List ℕ, m : ℕ)`
private def parseCantorAux : List Bool → ℕ → List ℕ × ℕ
  | [], m => ([], m)
  | true :: bs, m => parseCantorAux bs (m + 1)
  | false :: bs, m =>
    let res := parseCantorAux bs 0
    (m :: res.1, res.2)

private def parseCantor (w : List Bool) : List ℕ × ℕ :=
  parseCantorAux w 0

-- Track the hypothesis `m ≤ x k`!
private lemma parseCantorAux_mem_of_le (x : ℕ → ℕ) (w : List Bool) :
    ∀ (k m : ℕ), m ≤ x k →
      ((∀ i : Fin w.length, baireToCantor x (blockStart x k + m + i.1) = w[i.1]) ↔
      (∀ j : Fin (parseCantorAux w m).1.length,
        x (k + j.1) = (parseCantorAux w m).1[j.1]) ∧
      (parseCantorAux w m).2 ≤ x (k + (parseCantorAux w m).1.length)) := by
  induction w with
  | nil =>
    intro k m hm
    simp only [parseCantorAux, List.length_nil, add_zero]
    exact ⟨fun _ => ⟨fun j => Fin.elim0 j, hm⟩, fun _ i => Fin.elim0 i⟩
  | cons b bs ih =>
    intro k m hm
    cases b with
    | true =>
      simp only [parseCantorAux]
      have hhead : baireToCantor x (blockStart x k + m) = true ↔ m + 1 ≤ x k := by
        constructor
        · intro h
          by_contra hlt
          have heq : m = x k := by omega
          rw [heq, baireToCantor_false x k] at h
          cases h
        · intro h
          exact baireToCantor_true x k m (by omega)
      constructor
      · intro hall
        have h0 : baireToCantor x (blockStart x k + m) = true := by
          simpa using hall ⟨0, Nat.zero_lt_succ _⟩
        have hm1 : m + 1 ≤ x k := hhead.mp h0
        rw [← ih k (m + 1) hm1]
        intro i
        have hi := hall ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        have hidx : blockStart x k + (m + 1) + i.1 = blockStart x k + m + (i.1 + 1) := by omega
        rw [hidx]
        simpa using hi
      · intro h
        have hm1 : m + 1 ≤ x k := by
          -- Either parseCantorAux bs (m+1) has empty list (then its .2 ≥ m+1 ≤ x k),
          -- or non-empty list (then its head ≥ m+1 and equals x k).
          have hge : ∀ (l : List Bool) (r : ℕ),
              ((parseCantorAux l r).1 = [] → r ≤ (parseCantorAux l r).2) ∧
              (∀ a t, (parseCantorAux l r).1 = a :: t → r ≤ a) := by
            intro l
            induction l with
            | nil => intro r; simp [parseCantorAux]
            | cons c cs ihc =>
              intro r
              cases c with
              | true =>
                simp only [parseCantorAux]
                have := ihc (r + 1)
                exact ⟨fun h0 => Nat.le_of_succ_le (this.1 h0),
                  fun a t h0 => Nat.le_of_succ_le (this.2 a t h0)⟩
              | false =>
                simp only [parseCantorAux]
                exact ⟨fun h0 => (by cases h0), fun a t h0 => (by cases h0; exact le_rfl)⟩
          cases hlist : (parseCantorAux bs (m + 1)).1 with
          | nil =>
            have hle1 := (hge bs (m + 1)).1 hlist
            have hle2 := h.2
            simp [hlist] at hle2
            omega
          | cons a t =>
            have hle1 := (hge bs (m + 1)).2 a t hlist
            have h0 := h.1 ⟨0, by simp [hlist]⟩
            simp [hlist] at h0
            omega
        have htail := (ih k (m + 1) hm1).mpr h
        intro i
        rcases i with ⟨_ | i, hi⟩
        · simpa using hhead.mpr hm1
        · have hidx : blockStart x k + m + (i + 1) = blockStart x k + (m + 1) + i := by omega
          rw [hidx]
          simpa using htail ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    | false =>
      simp only [parseCantorAux]
      have hhead : baireToCantor x (blockStart x k + m) = false ↔ x k = m := by
        constructor
        · intro h
          by_contra hne
          have hlt : m < x k := by omega
          rw [baireToCantor_true x k m hlt] at h
          cases h
        · intro h
          rw [← h, baireToCantor_false x k]
      constructor
      · intro hall
        have h0 : baireToCantor x (blockStart x k + m) = false := by
          simpa using hall ⟨0, Nat.zero_lt_succ _⟩
        have hxk : x k = m := hhead.mp h0
        have hbs : blockStart x (k + 1) = blockStart x k + m + 1 := by
          simp [blockStart, hxk]
        have htail : ∀ i : Fin bs.length,
            baireToCantor x (blockStart x (k + 1) + 0 + i.1) = bs[i.1] := by
          intro i
          have hidx : blockStart x (k + 1) + 0 + i.1 = blockStart x k + m + (i.1 + 1) := by omega
          rw [hidx]
          simpa using hall ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        have ⟨h1, h2⟩ := (ih (k + 1) 0 (Nat.zero_le _)).mp htail
        refine ⟨?_, ?_⟩
        · intro j
          rcases j with ⟨_ | j, hj⟩
          · simpa using hxk
          · have hidx : k + (j + 1) = k + 1 + j := by omega
            rw [hidx]
            simpa using h1 ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        · have hidx : k + ((parseCantorAux bs 0).1.length + 1) =
              k + 1 + (parseCantorAux bs 0).1.length := by omega
          simpa [hidx] using h2
      · rintro ⟨h1, h2⟩
        have hxk : x k = m := by simpa using h1 ⟨0, Nat.zero_lt_succ _⟩
        have hbs : blockStart x (k + 1) = blockStart x k + m + 1 := by
          simp [blockStart, hxk]
        have htail : ∀ i : Fin bs.length,
            baireToCantor x (blockStart x (k + 1) + 0 + i.1) = bs[i.1] := by
          rw [ih (k + 1) 0 (Nat.zero_le _)]
          refine ⟨fun j => ?_, ?_⟩
          · have hidx : k + 1 + j.1 = k + (j.1 + 1) := by omega
            rw [hidx]
            simpa using h1 ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
          · have hidx : k + 1 + (parseCantorAux bs 0).1.length =
                k + ((parseCantorAux bs 0).1.length + 1) := by omega
            simpa [hidx] using h2
        intro i
        rcases i with ⟨_ | i, hi⟩
        · simpa using hhead.mpr hxk
        · have hidx : blockStart x k + m + (i + 1) = blockStart x (k + 1) + 0 + i := by omega
          rw [hidx]
          simpa using htail ⟨i, Nat.lt_of_succ_lt_succ hi⟩

private lemma baireToCantor_preimage_cantorCyl (w : List Bool) :
    baireToCantor ⁻¹' cantorCyl w =
      {x : ℕ → ℕ | x ∈ baireCyl (parseCantor w).1 ∧
        (parseCantor w).2 ≤ x (parseCantor w).1.length} := by
  ext x
  simp only [Set.mem_preimage, cantorCyl, Set.mem_setOf_eq, baireCyl, parseCantor]
  have h := parseCantorAux_mem_of_le x w 0 0 (Nat.zero_le _)
  simpa [blockStart] using h

private lemma primrec_parseCantor : Primrec parseCantor := by
  -- Express parseCantor via list_foldl on w.reverse
  -- Better: foldr-style via Nat.rec on w.length!
  let go : List Bool → ℕ → List ℕ × ℕ := fun w n =>
    Nat.rec (motive := fun _ => List ℕ × ℕ) ([], 0)
      (fun i ih =>
        match w[w.length - 1 - i]? with
        | some true => (ih.1, ih.2 + 1)
        | some false => (ih.2 :: ih.1, 0)
        | none => ih) n
  -- Actually even simpler: parseCantorAux w m can be computed by foldl on w
  -- keeping (rev_u : List ℕ, cur : ℕ), then reversing rev_u!
  let step : List ℕ × ℕ → Bool → List ℕ × ℕ :=
    fun s b => bif b then (s.1, s.2 + 1) else (s.2 :: s.1, 0)
  have hfold : ∀ (w : List Bool) (acc : List ℕ) (m : ℕ),
      let res := w.foldl step (acc, m)
      (res.1.reverse, res.2) = (acc.reverse ++ (parseCantorAux w m).1, (parseCantorAux w m).2) := by
    intro w
    induction w with
    | nil => intro acc m; simp [parseCantorAux]
    | cons b bs ih =>
      intro acc m
      cases b with
      | true =>
        simp only [List.foldl_cons, step, cond_true, parseCantorAux]
        exact ih acc (m + 1)
      | false =>
        simp only [List.foldl_cons, step, cond_false, parseCantorAux]
        have h := ih (m :: acc) 0
        simpa [List.reverse_cons, List.append_assoc] using h
  have heq : parseCantor = fun w =>
      let res := w.foldl step ([], 0)
      (res.1.reverse, res.2) := by
    funext w
    simpa [parseCantor] using (hfold w [] 0).symm
  rw [heq]
  have hstep_p : Primrec₂ step := by
    unfold step
    exact Primrec.cond Primrec.snd
      (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.pair (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
        (Primrec.const 0))
  have hfold_p : Primrec (fun w : List Bool => w.foldl step ([], 0)) :=
    Primrec.list_foldl Primrec.id (Primrec.const ([], 0))
      (show Primrec₂ (fun (_ : List Bool) (p : (List ℕ × ℕ) × Bool) => step p.1 p.2) from
        hstep_p.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact Primrec.pair (Primrec.list_reverse.comp (Primrec.fst.comp hfold_p))
    (Primrec.snd.comp hfold_p)

-- Part 11: baireToCantor preserves ML-randomness
private lemma baireToCantor_preserves_mlRandom
    (μ : Measure (ℕ → ℕ)) (O : Set (ℕ →. ℕ)) (x : ℕ → ℕ)
    (hx : IsMLRandom baireCyl O μ x) :
    IsMLRandom cantorCyl O (Measure.map baireToCantor μ) (baireToCantor x) := by
  apply pushforward_preserves_mlRandom baireToCantor μ O measurable_baireToCantor
  · refine ⟨fun p => some ((parseCantor p.1).1 ++ [(parseCantor p.1).2 + p.2]), ?_, ?_⟩
    · have h1 : Primrec (fun p : List Bool × ℕ => (parseCantor p.1).1) :=
        Primrec.fst.comp (primrec_parseCantor.comp Primrec.fst)
      have h2 : Primrec (fun p : List Bool × ℕ => (parseCantor p.1).2 + p.2) :=
        Primrec.nat_add.comp (Primrec.snd.comp (primrec_parseCantor.comp Primrec.fst)) Primrec.snd
      have h3 : Primrec (fun p : List Bool × ℕ => [(parseCantor p.1).2 + p.2]) :=
        Primrec.list_cons.comp h2 (Primrec.const [])
      exact (Primrec.option_some.comp (Primrec.list_append.comp h1 h3)).computableIn
    · intro w
      rw [baireToCantor_preimage_cantorCyl w]
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hy, hge⟩
        refine ⟨y (parseCantor w).1.length - (parseCantor w).2, ?_⟩
        intro i
        by_cases hi : i.1 < (parseCantor w).1.length
        · rw [List.getElem_append_left hi]
          exact hy ⟨i.1, hi⟩
        · have hieq : i.1 = (parseCantor w).1.length := by
            have := i.2; simp at this; omega
          simp only [hieq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
          omega
      · rintro ⟨k, hk⟩
        refine ⟨fun i => ?_, ?_⟩
        · have hi : i.1 < ((parseCantor w).1 ++ [(parseCantor w).2 + k]).length := by
            simp [Nat.lt_succ_of_lt i.2]
          have h := hk ⟨i.1, hi⟩
          simpa [List.getElem_append_left i.2] using h
        · have h := hk ⟨(parseCantor w).1.length, by simp⟩
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at h
          omega
  · exact hx

-- Part 12: baireToCantor preserves computable probability measures
private lemma baireToCantor_preserves_computableMeasure
    (μ : Measure (ℕ → ℕ)) [IsProbabilityMeasure μ] (O : Set (ℕ →. ℕ))
    (hcomp : IsComputableMeasure baireCyl O μ) :
    IsComputableMeasure cantorCyl O (Measure.map baireToCantor μ) := by
  obtain ⟨q, hq_in, hq_approx⟩ := hcomp
  -- Exact measure formula:
  -- (Measure.map baireToCantor μ (cantorCyl w)).toReal =
  --   (μ (baireCyl u)).toReal - ∑ j ∈ Finset.range m, (μ (baireCyl (u ++ [j]))).toReal
  have hmeas_eq : ∀ w : List Bool,
      (Measure.map baireToCantor μ (cantorCyl w)).toReal =
        (μ (baireCyl (parseCantor w).1)).toReal -
          ∑ j ∈ Finset.range (parseCantor w).2,
            (μ (baireCyl ((parseCantor w).1 ++ [j]))).toReal := by
    intro w
    set u := (parseCantor w).1
    set m := (parseCantor w).2
    rw [Measure.map_apply measurable_baireToCantor (measurableSet_cantorCyl w),
      baireToCantor_preimage_cantorCyl w]
    set S := ⋃ j ∈ Finset.range m, baireCyl (u ++ [j])
    have hS_meas : MeasurableSet S :=
      MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => measurableSet_baireCyl _
    have hS_sub : S ⊆ baireCyl u := by
      intro x hx
      simp only [S, Set.mem_iUnion] at hx
      obtain ⟨j, _, hj⟩ := hx
      intro i
      have hi : i.1 < (u ++ [j]).length := by simp [Nat.lt_succ_of_lt i.2]
      simpa [List.getElem_append_left i.2] using hj ⟨i.1, hi⟩
    have hdiff : {x : ℕ → ℕ | x ∈ baireCyl u ∧ m ≤ x u.length} = baireCyl u \ S := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_diff, S, Set.mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨hx, hge⟩
        refine ⟨hx, ?_⟩
        rintro ⟨j, hj, hxj⟩
        have h := hxj ⟨u.length, by simp⟩
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at h
        omega
      · rintro ⟨hx, hnot⟩
        refine ⟨hx, ?_⟩
        by_contra hlt
        push Not at hlt
        apply hnot
        refine ⟨x u.length, hlt, fun i => ?_⟩
        by_cases hi : i.1 < u.length
        · rw [List.getElem_append_left hi]; exact hx ⟨i.1, hi⟩
        · have hieq : i.1 = u.length := by have := i.2; simp at this; omega
          simp [hieq]
    have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) (fun j => baireCyl (u ++ [j])) := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      have h1 := hx₁ ⟨u.length, by simp⟩
      have h2 := hx₂ ⟨u.length, by simp⟩
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at h1 h2
      exact hne (h1.symm.trans h2)
    have hμS : μ S = ∑ j ∈ Finset.range m, μ (baireCyl (u ++ [j])) :=
      measure_biUnion_finset hdisj (fun j _ => measurableSet_baireCyl _)
    rw [hdiff, measure_diff hS_sub hS_meas.nullMeasurableSet (ne_top_of_lt (measure_lt_top μ _)),
      ENNReal.toReal_sub_of_le (measure_mono hS_sub) (ne_top_of_lt (measure_lt_top μ _)),
      hμS, ENNReal.toReal_sum (fun j _ => ne_top_of_lt (measure_lt_top μ _))]
  -- Define computable sum ∑ j < m, q (u ++ [j], s)
  let sumQ : (List ℕ × ℕ) × ℕ → ℕ := fun p =>
    Nat.rec (motive := fun _ => ℕ) 0
      (fun j ih => ih + q (p.1.1 ++ [j], p.1.2)) p.2
  have hsumQ_eq : ∀ u s m, sumQ ((u, s), m) = ∑ j ∈ Finset.range m, q (u ++ [j], s) := by
    intro u s m
    induction m with
    | zero => simp [sumQ]
    | succ m ih =>
      simp only [sumQ, Finset.sum_range_succ] at ih ⊢
      rw [ih]
  have hsumQ_in : ComputableIn O sumQ := by
    have hstep : ComputableIn O
        (fun t : (List ℕ × ℕ) × ℕ × ℕ => t.2.2 + q (t.1.1 ++ [t.2.1], t.1.2)) := by
      have harg : Primrec (fun t : (List ℕ × ℕ) × ℕ × ℕ => (t.1.1 ++ [t.2.1], t.1.2)) :=
        Primrec.pair
          (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const [])))
          (Primrec.snd.comp Primrec.fst)
      have hq' := compIn_comp hq_in harg.computableIn
      have hih : ComputableIn O (fun t : (List ℕ × ℕ) × ℕ × ℕ => t.2.2) :=
        (Primrec.snd.comp Primrec.snd).computableIn
      exact compIn_comp Primrec.nat_add.computableIn (compIn_pair hih hq')
    exact @compIn_nat_rec (List ℕ × ℕ) ℕ _ _ O (fun _ => 0)
      (fun t => t.2.2 + q (t.1.1 ++ [t.2.1], t.1.2)) (ComputableIn.const 0) hstep
  -- Define q' (w, k) using precision s = k + m + 3
  let q' : List Bool × ℕ → ℕ := fun p =>
    let u := (parseCantor p.1).1
    let m := (parseCantor p.1).2
    let s := p.2 + m + 3
    let num := q (u, s) - sumQ ((u, s), m)
    (num + 2 ^ (m + 2)) / 2 ^ (m + 3)
  refine ⟨q', ?_, ?_⟩
  · have hu : ComputableIn O (fun p : List Bool × ℕ => (parseCantor p.1).1) :=
      (Primrec.fst.comp (primrec_parseCantor.comp Primrec.fst)).computableIn
    have hm : ComputableIn O (fun p : List Bool × ℕ => (parseCantor p.1).2) :=
      (Primrec.snd.comp (primrec_parseCantor.comp Primrec.fst)).computableIn
    have hs : ComputableIn O (fun p : List Bool × ℕ => p.2 + (parseCantor p.1).2 + 3) :=
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp Primrec.snd (Primrec.snd.comp (primrec_parseCantor.comp Primrec.fst)))
        (Primrec.const 3)).computableIn
    have hqu : ComputableIn O (fun p : List Bool × ℕ =>
        q ((parseCantor p.1).1, p.2 + (parseCantor p.1).2 + 3)) :=
      compIn_comp hq_in (compIn_pair hu hs)
    have hsq : ComputableIn O (fun p : List Bool × ℕ =>
        sumQ (((parseCantor p.1).1, p.2 + (parseCantor p.1).2 + 3), (parseCantor p.1).2)) :=
      compIn_comp hsumQ_in (compIn_pair (compIn_pair hu hs) hm)
    have hnum : ComputableIn O (fun p : List Bool × ℕ =>
        q ((parseCantor p.1).1, p.2 + (parseCantor p.1).2 + 3) -
          sumQ (((parseCantor p.1).1, p.2 + (parseCantor p.1).2 + 3), (parseCantor p.1).2)) :=
      compIn_comp Primrec.nat_sub.computableIn (compIn_pair hqu hsq)
    have hround : Primrec (fun t : ℕ × ℕ => (t.1 + 2 ^ (t.2 + 2)) / 2 ^ (t.2 + 3)) :=
      Primrec.nat_div.comp
        (Primrec.nat_add.comp Primrec.fst
          (primrec_pow2.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))))
        (primrec_pow2.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 3)))
    exact @compIn_comp (List Bool × ℕ) (ℕ × ℕ) ℕ _ _ _ O
      (fun t : ℕ × ℕ => (t.1 + 2 ^ (t.2 + 2)) / 2 ^ (t.2 + 3))
      (fun p => (q ((parseCantor p.1).1, p.2 + (parseCantor p.1).2 + 3) -
        sumQ (((parseCantor p.1).1, p.2 + (parseCantor p.1).2 + 3), (parseCantor p.1).2),
        (parseCantor p.1).2))
      hround.computableIn (compIn_pair hnum hm)
  · intro w k
    rw [hmeas_eq w]
    set u := (parseCantor w).1
    set m := (parseCantor w).2
    set s := k + m + 3
    set target : ℝ := (μ (baireCyl u)).toReal -
      ∑ j ∈ Finset.range m, (μ (baireCyl (u ++ [j]))).toReal
    have htarget_nn : 0 ≤ target := by
      simp only [target, u, m]
      rw [← hmeas_eq w]
      exact ENNReal.toReal_nonneg
    set A : ℕ := q (u, s)
    set B : ℕ := ∑ j ∈ Finset.range m, q (u ++ [j], s)
    have hsum_eq : sumQ ((u, s), m) = B := hsumQ_eq u s m
    -- Error of (A - B) / 2^s from target is at most (m + 1) * (2⁻¹)^s
    have herr_AB : |((A : ℝ) - (B : ℝ)) / (2 : ℝ) ^ s - target| ≤
        ((m : ℝ) + 1) * (2⁻¹ : ℝ) ^ s := by
      have h1 : |((A : ℝ) / (2 : ℝ) ^ s - (μ (baireCyl u)).toReal)| ≤ (2⁻¹ : ℝ) ^ s :=
        hq_approx u s
      have h2 : |∑ j ∈ Finset.range m, ((q (u ++ [j], s) : ℝ) / (2 : ℝ) ^ s -
          (μ (baireCyl (u ++ [j]))).toReal)| ≤ (m : ℝ) * (2⁻¹ : ℝ) ^ s := by
        calc |∑ j ∈ Finset.range m, ((q (u ++ [j], s) : ℝ) / (2 : ℝ) ^ s -
                (μ (baireCyl (u ++ [j]))).toReal)|
            ≤ ∑ j ∈ Finset.range m, |(q (u ++ [j], s) : ℝ) / (2 : ℝ) ^ s -
                (μ (baireCyl (u ++ [j]))).toReal| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range m, (2⁻¹ : ℝ) ^ s :=
              Finset.sum_le_sum fun j _ => hq_approx (u ++ [j]) s
          _ = (m : ℝ) * (2⁻¹ : ℝ) ^ s := by simp
      have heq : ((A : ℝ) - (B : ℝ)) / (2 : ℝ) ^ s - target =
          ((A : ℝ) / (2 : ℝ) ^ s - (μ (baireCyl u)).toReal) -
          ∑ j ∈ Finset.range m, ((q (u ++ [j], s) : ℝ) / (2 : ℝ) ^ s -
            (μ (baireCyl (u ++ [j]))).toReal) := by
        simp only [target, B, Nat.cast_sum, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul]
        ring
      rw [heq]
      calc |((A : ℝ) / (2 : ℝ) ^ s - (μ (baireCyl u)).toReal) -
              ∑ j ∈ Finset.range m, ((q (u ++ [j], s) : ℝ) / (2 : ℝ) ^ s -
                (μ (baireCyl (u ++ [j]))).toReal)|
          ≤ |(A : ℝ) / (2 : ℝ) ^ s - (μ (baireCyl u)).toReal| +
            |∑ j ∈ Finset.range m, ((q (u ++ [j], s) : ℝ) / (2 : ℝ) ^ s -
              (μ (baireCyl (u ++ [j]))).toReal)| := abs_sub _ _
        _ ≤ (2⁻¹ : ℝ) ^ s + (m : ℝ) * (2⁻¹ : ℝ) ^ s := add_le_add h1 h2
        _ = ((m : ℝ) + 1) * (2⁻¹ : ℝ) ^ s := by ring
    -- Since target ≥ 0, truncating A - B at 0 only reduces distance to target
    have herr_num : |((A - B : ℕ) : ℝ) / (2 : ℝ) ^ s - target| ≤
        ((m : ℝ) + 1) * (2⁻¹ : ℝ) ^ s := by
      by_cases hle : B ≤ A
      · rw [Nat.cast_sub hle]; exact herr_AB
      · have hzero : A - B = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
        have hAB_neg : ((A : ℝ) - (B : ℝ)) / (2 : ℝ) ^ s ≤ 0 := by
          apply div_nonpos_of_nonpos_of_nonneg
          · have : (A : ℝ) < (B : ℝ) := by exact_mod_cast (lt_of_not_ge hle)
            linarith
          · positivity
        rw [hzero, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg htarget_nn]
        have h := (abs_le.mp herr_AB).1
        linarith
    -- Rounding error: |q' (w, k) / 2^k - (A - B) / 2^s| ≤ (2⁻¹)^k / 2
    have hround_err : |(q' (w, k) : ℝ) / (2 : ℝ) ^ k - ((A - B : ℕ) : ℝ) / (2 : ℝ) ^ s| ≤
        (2⁻¹ : ℝ) ^ k / 2 := by
      set N := A - B
      set d : ℕ := 2 ^ (m + 3)
      have hq'_eq : q' (w, k) = (N + 2 ^ (m + 2)) / d := by
        simp only [q', hsum_eq, N, d, u, m, s, A]
      rw [hq'_eq]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h2s_eq : (2 : ℝ) ^ s = (2 : ℝ) ^ k * (d : ℝ) := by
        simp only [s, d, Nat.cast_pow, Nat.cast_ofNat]
        rw [← pow_add, Nat.add_assoc]
      have hdiv_mod := Nat.div_add_mod (N + 2 ^ (m + 2)) d
      have hmod_lt : (N + 2 ^ (m + 2)) % d < d := Nat.mod_lt _ (by positivity)
      have hmod_cast : (((N + 2 ^ (m + 2)) % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hmod_lt
      have hdiv_cast : (d : ℝ) * (((N + 2 ^ (m + 2)) / d : ℕ) : ℝ) +
          (((N + 2 ^ (m + 2)) % d : ℕ) : ℝ) = (N : ℝ) + (2 : ℝ) ^ (m + 2) := by
        exact_mod_cast hdiv_mod
      have hd_half : (d : ℝ) = 2 * (2 : ℝ) ^ (m + 2) := by
        simp only [d, Nat.cast_pow, Nat.cast_ofNat]
        rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]
        ring
      have hbound : |(((N + 2 ^ (m + 2)) / d : ℕ) : ℝ) * (d : ℝ) - (N : ℝ)| ≤ (d : ℝ) / 2 := by
        rw [abs_le]
        constructor <;> linarith
      have heq_diff : (((N + 2 ^ (m + 2)) / d : ℕ) : ℝ) / (2 : ℝ) ^ k - (N : ℝ) / (2 : ℝ) ^ s =
          ((((N + 2 ^ (m + 2)) / d : ℕ) : ℝ) * (d : ℝ) - (N : ℝ)) / ((2 : ℝ) ^ k * (d : ℝ)) := by
        rw [h2s_eq]
        field_simp
      rw [heq_diff, abs_div, abs_of_pos (mul_pos h2k_pos hd_pos)]
      calc |(((N + 2 ^ (m + 2)) / d : ℕ) : ℝ) * (d : ℝ) - (N : ℝ)| / ((2 : ℝ) ^ k * (d : ℝ))
          ≤ ((d : ℝ) / 2) / ((2 : ℝ) ^ k * (d : ℝ)) :=
            div_le_div_of_nonneg_right hbound (le_of_lt (mul_pos h2k_pos hd_pos))
        _ = (2⁻¹ : ℝ) ^ k / 2 := by
            rw [inv_pow]
            field_simp
    -- Bound (m + 1) * (2⁻¹)^s ≤ (2⁻¹)^k / 2
    have hm_bound : ((m : ℝ) + 1) * (2⁻¹ : ℝ) ^ s ≤ (2⁻¹ : ℝ) ^ k / 2 := by
      have hm_le_pow : m + 1 ≤ 2 ^ (m + 1) := Nat.lt_two_pow_self.le
      have hm_le_real : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hm_le_pow
      have hpow_eq : (2⁻¹ : ℝ) ^ s = (2⁻¹ : ℝ) ^ k * ((2⁻¹ : ℝ) ^ (m + 1) * (2⁻¹ : ℝ) ^ 2) := by
        simp only [s, ← pow_add]
        congr 1
      rw [hpow_eq]
      have hinv : (2 : ℝ) ^ (m + 1) * (2⁻¹ : ℝ) ^ (m + 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc ((m : ℝ) + 1) * ((2⁻¹ : ℝ) ^ k * ((2⁻¹ : ℝ) ^ (m + 1) * (2⁻¹ : ℝ) ^ 2))
          ≤ (2 : ℝ) ^ (m + 1) * ((2⁻¹ : ℝ) ^ k * ((2⁻¹ : ℝ) ^ (m + 1) * (2⁻¹ : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hm_le_real (by positivity)
        _ = ((2 : ℝ) ^ (m + 1) * (2⁻¹ : ℝ) ^ (m + 1)) * ((2⁻¹ : ℝ) ^ k * (2⁻¹ : ℝ) ^ 2) := by ring
        _ = (2⁻¹ : ℝ) ^ k / 4 := by rw [hinv]; norm_num; ring
        _ ≤ (2⁻¹ : ℝ) ^ k / 2 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k]
    calc |(q' (w, k) : ℝ) / (2 : ℝ) ^ k - target|
        = |((q' (w, k) : ℝ) / (2 : ℝ) ^ k - ((A - B : ℕ) : ℝ) / (2 : ℝ) ^ s) +
            (((A - B : ℕ) : ℝ) / (2 : ℝ) ^ s - target)| := by ring_nf
      _ ≤ |(q' (w, k) : ℝ) / (2 : ℝ) ^ k - ((A - B : ℕ) : ℝ) / (2 : ℝ) ^ s| +
          |((A - B : ℕ) : ℝ) / (2 : ℝ) ^ s - target| := abs_add_le _ _
      _ ≤ (2⁻¹ : ℝ) ^ k / 2 + ((m : ℝ) + 1) * (2⁻¹ : ℝ) ^ s := add_le_add hround_err herr_num
      _ ≤ (2⁻¹ : ℝ) ^ k / 2 + (2⁻¹ : ℝ) ^ k / 2 := add_le_add le_rfl hm_bound
      _ = (2⁻¹ : ℝ) ^ k := by ring

-- ============================================================================
-- Section 7: Part 13 — σ-finite measures on ω^ω reduce to probability measures
-- ============================================================================

private lemma sigmaFinite_equiv_prob (μ : Measure (ℕ → ℕ)) (hσ : SigmaFinite μ) (hμ0 : μ ≠ 0) :
    ∃ μ' : Measure (ℕ → ℕ),
      IsProbabilityMeasure μ' ∧ μ ≪ μ' ∧ μ' ≪ μ ∧ (∀ x, 0 < μ {x} ↔ 0 < μ' {x}) := by
  let A : ℕ → Set (ℕ → ℕ) := spanningSets μ
  let c : ℕ → ℝ≥0∞ := fun n => (2 : ℝ≥0∞)⁻¹ ^ (n + 1) / (μ (A n) + 1)
  have hc_pos : ∀ n, 0 < c n := by
    intro n
    apply ENNReal.div_pos
    · exact ne_of_gt (ENNReal.pow_pos (by norm_num) _)
    · exact ENNReal.add_ne_top.mpr ⟨ne_of_lt (measure_spanningSets_lt_top μ n), ENNReal.one_ne_top⟩
  have hc_le : ∀ n, c n * μ (A n) ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
    intro n
    simp only [c]
    rw [div_eq_mul_inv, mul_assoc, mul_comm (μ (A n) + 1)⁻¹]
    calc (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (μ (A n) * (μ (A n) + 1)⁻¹)
        ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * 1 := by
          gcongr
          rw [← div_eq_mul_inv]
          exact ENNReal.div_le_of_le_mul (by simpa using (le_self_add : μ (A n) ≤ μ (A n) + 1))
      _ = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := mul_one _
  let ν : Measure (ℕ → ℕ) := Measure.sum (fun n => c n • μ.restrict (A n))
  have hν_univ_le : ν Set.univ ≤ 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    calc ∑' n, (c n • μ.restrict (A n)) Set.univ
        = ∑' n, c n * μ (A n) := by
          congr 1; funext n
          simp [Measure.smul_apply]
      _ ≤ ∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := ENNReal.tsum_le_tsum hc_le
      _ = 1 := by
          rw [show (fun n => (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) = (fun n => (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ n)
            by funext n; rw [pow_succ']]
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
          norm_num
          exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hν_ne_top : ν Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hν_univ_le
  have hν_ne_zero : ν Set.univ ≠ 0 := by
    intro h0
    apply hμ0
    rw [Measure.measure_univ_eq_zero.symm]
    rw [← iUnion_spanningSets μ]
    apply measure_iUnion_null
    intro n
    rw [Measure.sum_apply _ MeasurableSet.univ] at h0
    have hn0 : (c n • μ.restrict (A n)) Set.univ = 0 :=
      (ENNReal.tsum_eq_zero.mp h0) n
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, mul_eq_zero] at hn0
    exact hn0.resolve_left (ne_of_gt (hc_pos n))
  let μ' : Measure (ℕ → ℕ) := (ν Set.univ)⁻¹ • ν
  have hprob : IsProbabilityMeasure μ' := by
    constructor
    simp [μ', Measure.smul_apply, ENNReal.inv_mul_cancel hν_ne_zero hν_ne_top]
  have h_ac1 : μ ≪ μ' := by
    intro s hs
    simp only [μ', Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hs
    have hνs : ν s = 0 := hs.resolve_left (ENNReal.inv_ne_zero.mpr hν_ne_top)
    have hsplit : s = ⋃ n, s ∩ A n := by
      rw [← Set.inter_iUnion, iUnion_spanningSets μ, Set.inter_univ]
    rw [hsplit]
    apply measure_iUnion_null
    intro n
    have hle : (c n • μ.restrict (A n)) s ≤ ν s := by
      exact Measure.le_sum (fun m => c m • μ.restrict (A m)) n s
    rw [hνs, nonpos_iff_eq_zero] at hle
    simp only [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hle
    have hrest := hle.resolve_left (ne_of_gt (hc_pos n))
    rw [Measure.restrict_apply' (measurableSet_spanningSets μ n)] at hrest
    exact hrest
  have h_ac2 : μ' ≪ μ := by
    intro s hs
    simp only [μ', Measure.smul_apply, smul_eq_mul]
    have hνs : ν s = 0 := by
      have hmeas : ν (toMeasurable μ s) = 0 := by
        rw [Measure.sum_apply _ (measurableSet_toMeasurable μ s)]
        rw [ENNReal.tsum_eq_zero]
        intro n
        simp only [Measure.smul_apply, smul_eq_mul]
        rw [Measure.restrict_apply (measurableSet_toMeasurable μ s),
          measure_mono_null Set.inter_subset_left (by rwa [measure_toMeasurable]), mul_zero]
      exact measure_mono_null (subset_toMeasurable μ s) hmeas
    simp [hνs]
  refine ⟨μ', hprob, h_ac1, h_ac2, fun x => ?_⟩
  constructor
  · intro hx
    by_contra h
    have h0 : μ' {x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
    exact ne_of_gt hx (h_ac1 h0)
  · intro hx
    by_contra h
    have h0 : μ {x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
    exact ne_of_gt hx (h_ac2 h0)

-- ============================================================================
-- Main Theorem
-- ============================================================================

end OMA.S_mo_499442

open OMA.S_mo_499442

theorem OMA.solution : type_of% @OMA.S_mo_499442.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun μ O x hx => atom_isMLRandom cantorCyl O μ x hx
  · exact fun μ O x hx => atom_isMLRandom baireCyl O μ x hx
  · exact fun μ _ x hc hx => atom_computable_of_computableMeasure μ x hc hx
  · exact fun x O =>
      ⟨atom_isMLRandom cantorCyl O (Measure.dirac x) x (by simp),
       dirac_cantor_computable x⟩
  · exact fun x O =>
      ⟨atom_isMLRandom baireCyl O (Measure.dirac x) x (by simp),
       dirac_baire_computable x⟩
  · exact fun _ _ x => measure_singleton x
  · exact fun F μ O hF hpull x hx => pushforward_preserves_mlRandom F μ O hF hpull x hx
  · exact baireToCantor_injective
  · exact measurable_baireToCantor
  · exact baireToCantor_turingEquiv
  · exact fun μ O x hx => baireToCantor_preserves_mlRandom μ O x hx
  · exact fun μ _ O hc => baireToCantor_preserves_computableMeasure μ O hc
  · exact fun μ hσ h0 => sigmaFinite_equiv_prob μ hσ h0
