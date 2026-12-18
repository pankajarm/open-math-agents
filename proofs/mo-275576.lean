import OMAStatements.S_mo_275576

open Encodable Denumerable

namespace OMA.P_mo_275576

open OMA.S_mo_275576

lemma sat_neg (E : Member) (p : Fml) (f : Functions) (ρ : ℕ → ℕ) :
    sat E (neg p) f ρ ↔ ¬ sat E p f ρ := by
  rfl

lemma sat_conj (E : Member) (p q : Fml) (f : Functions) (ρ : ℕ → ℕ) :
    sat E (conj p q) f ρ ↔ sat E p f ρ ∧ sat E q f ρ := by
  simp only [conj, neg, impl, sat, bot]
  tauto

lemma sat_ex (E : Member) (i : ℕ) (p : Fml) (f : Functions) (ρ : ℕ → ℕ) :
    sat E (ex i p) f ρ ↔ ∃ x, sat E p f (Function.update ρ i x) := by
  simp only [ex, neg, impl, all, sat, bot, encode_ofNat]
  exact Classical.not_forall_not

lemma sat_all (E : Member) (i : ℕ) (p : Fml) (f : Functions) (ρ : ℕ → ℕ) :
    sat E (all i p) f ρ ↔ ∀ x, sat E p f (Function.update ρ i x) := by
  simp only [all, sat, encode_ofNat]

lemma sat_impl (E : Member) (p q : Fml) (f : Functions) (ρ : ℕ → ℕ) :
    sat E (impl p q) f ρ ↔ (sat E p f ρ → sat E q f ρ) := by
  rfl

lemma sat_mem (E : Member) (i j : ℕ) (f : Functions) (ρ : ℕ → ℕ) :
    sat E (mem i j) f ρ ↔ E (ρ i) (ρ j) := by
  simp only [mem, atom, sat, encode_ofNat, encodek, Option.getD_some, evalAtom]

lemma sat_graph (E : Member) (s out : ℕ) (args : List ℕ) (f : Functions) (ρ : ℕ → ℕ) :
    sat E (graph s out args) f ρ ↔ f (s, args.map ρ) = ρ out := by
  simp only [graph, atom, sat, encode_ofNat, encodek, Option.getD_some, evalAtom]

lemma sat_reduct (E : Member) (p : Fml) (f : Functions) (ρ : ℕ → ℕ) :
    sat E (reduct p) f ρ ↔ sat E p (fun _ => 0) ρ := by
  rfl

lemma sat_base (E : Member) (n : ℕ) (p : Fml) (f : Functions) (ρ : ℕ → ℕ) :
    sat E (base n p) f ρ ↔ sat E p (fun _ => 0) (fun i => if i < n then ρ i else 0) := by
  simp only [base, sat, encode_ofNat]

lemma sat_selectAt (E : Member) (i : ℕ) (p : Fml) (f : Functions) (ρ : ℕ → ℕ) :
    sat E (selectAt i p) f ρ ↔
      sat E p f (Function.update (fun j => ρ (j + 1)) i (ρ 0)) := by
  simp only [selectAt, sat, encode_ofNat]

lemma map_range_succ (xs : List ℕ) (x : ℕ) :
    ((List.range xs.length).map Nat.succ).map
      (Function.update (fun j => if j = 0 then 0 else xs.getD (j - 1) 0) 0 x) = xs := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_range]
    rw [Function.update_of_ne (Nat.succ_ne_zero k)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]

lemma sat_base_selectAt_shift (E : Member) (f : Functions) (i : ℕ) (p : Fml) (xs : List ℕ) (x : ℕ) :
    sat E (base (xs.length + 1) (selectAt i p)) f
      (Function.update (fun j => if j = 0 then 0 else xs.getD (j - 1) 0) 0 x) ↔
    sat E p (fun _ => 0) (Function.update (fun j => xs.getD j 0) i x) := by
  rw [sat_base, sat_selectAt]
  apply iff_of_eq
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    by_cases hlt : j < xs.length
    · have hlt' : j + 1 < xs.length + 1 := Nat.succ_lt_succ hlt
      simp [hlt']
    · have hlt' : ¬ (j + 1 < xs.length + 1) := by omega
      simp only [hlt', ↓reduceIte]
      symm
      exact List.getD_eq_default xs 0 (by omega)

lemma skolem_witness (E : Member) (f : Functions) (hsat : SatTheory extended E f)
    (i : ℕ) (p : Fml) (xs : List ℕ)
    (hex : ∃ x, sat E p (fun _ => 0) (Function.update (fun j => xs.getD j 0) i x)) :
    witnessAt E f i p xs := by
  let ρ : ℕ → ℕ := fun j => if j = 0 then 0 else xs.getD (j - 1) 0
  have hsk := hsat (true, (0, (xs.length, selectAt i p))) ρ
  simp only [extended, Bool.cond_true, OMA.S_mo_275576.skolem] at hsk
  rw [sat_impl, sat_ex, sat_all] at hsk
  have hex' : ∃ x, sat E (base (xs.length + 1) (selectAt i p)) f (Function.update ρ 0 x) := by
    rcases hex with ⟨x, hx⟩
    exact ⟨x, (sat_base_selectAt_shift E f i p xs x).mpr hx⟩
  have hall := hsk hex' (f (encode (selectAt i p), xs))
  rw [sat_impl, sat_graph] at hall
  have hgraph : f (encode (selectAt i p), ((List.range xs.length).map Nat.succ).map
      (Function.update ρ 0 (f (encode (selectAt i p), xs)))) =
      Function.update ρ 0 (f (encode (selectAt i p), xs)) 0 := by
    rw [Function.update_self, map_range_succ]
  exact (sat_base_selectAt_shift E f i p xs (f (encode (selectAt i p), xs))).mp (hall hgraph)

lemma exists_extended_model (E : Member) (hZFC : IsZFC E) :
    ∃ f : Functions, SatTheory extended E f := by
  classical
  let f : Functions := fun p =>
    let q : Fml := ofNat Fml p.1
    let xs : List ℕ := p.2
    let ρ : ℕ → ℕ := fun j => if j = 0 then 0 else xs.getD (j - 1) 0
    if h : ∃ x, sat E (base (xs.length + 1) q) (fun _ => 0) (Function.update ρ 0 x) then
      Classical.choose h
    else 0
  refine ⟨f, fun q ρ => ?_⟩
  cases hq : q.1 with
  | false =>
    simp only [extended, hq, Bool.cond_false, sat_reduct]
    exact hZFC q.2 ρ
  | true =>
    simp only [extended, hq, Bool.cond_true, OMA.S_mo_275576.skolem]
    rw [sat_impl, sat_ex, sat_all]
    intro hex x
    rw [sat_impl, sat_graph, Function.update_self]
    intro hfx
    let n := q.2.2.1
    let p := q.2.2.2
    let xs : List ℕ := (List.range n).map (fun k => ρ (k + 1))
    have hxs_len : xs.length = n := by simp [xs]
    have hmap : ((List.range n).map Nat.succ).map (Function.update ρ 0 x) = xs := by
      simp only [xs, List.map_map]
      apply List.map_congr_left
      intro k _
      exact Function.update_of_ne (Nat.succ_ne_zero k) _ _
    let ρ' : ℕ → ℕ := fun j => if j = 0 then 0 else xs.getD (j - 1) 0
    have hbase_eq : ∀ y, sat E (base (n + 1) p) f (Function.update ρ 0 y) ↔
        sat E (base (xs.length + 1) p) (fun _ => 0) (Function.update ρ' 0 y) := by
      intro y
      rw [sat_base, sat_base, hxs_len]
      apply iff_of_eq
      congr 1
      ext j
      by_cases hj : j < n + 1
      · simp only [hj, ↓reduceIte]
        cases j with
        | zero => simp
        | succ k =>
          rw [Function.update_of_ne (Nat.succ_ne_zero k), Function.update_of_ne (Nat.succ_ne_zero k)]
          simp only [ρ', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hk : k < xs.length := by omega
          simp [xs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      · simp [hj]
    have hex' : ∃ y, sat E (base (xs.length + 1) p) (fun _ => 0) (Function.update ρ' 0 y) := by
      rcases hex with ⟨y, hy⟩
      exact ⟨y, (hbase_eq y).mp hy⟩
    rw [hmap] at hfx
    have hfx' : x = Classical.choose hex' := by
      rw [← hfx]
      dsimp only [f]
      rw [ofNat_encode]
      exact dif_pos hex'
    rw [hfx']
    exact (hbase_eq (Classical.choose hex')).mpr (Classical.choose_spec hex')

-- Primrec / Computable proof for `extended`
lemma primrec_pair : Primrec₂ Nat.Partrec.Code.pair := by
  rw [Primrec₂, ← Primrec.encode_iff]
  have h : (fun p : Fml × Fml => encode (Nat.Partrec.Code.pair p.1 p.2)) =
      fun p => 4 + 4 * Nat.pair (encode p.1) (encode p.2) := by
    ext ⟨a, b⟩
    change Nat.Partrec.Code.encodeCode (a.pair b) = 4 + 4 * Nat.pair (Nat.Partrec.Code.encodeCode a) (Nat.Partrec.Code.encodeCode b)
    simp [Nat.Partrec.Code.encodeCode]
    ring
  rw [h]
  exact Primrec.nat_add.comp (Primrec.const 4)
    (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec.encode.comp ((Primrec.encode.comp Primrec.fst).pair (Primrec.encode.comp Primrec.snd))))

lemma primrec_comp : Primrec₂ Nat.Partrec.Code.comp := by
  rw [Primrec₂, ← Primrec.encode_iff]
  have h : (fun p : Fml × Fml => encode (Nat.Partrec.Code.comp p.1 p.2)) =
      fun p => 6 + 4 * Nat.pair (encode p.1) (encode p.2) := by
    ext ⟨a, b⟩
    change Nat.Partrec.Code.encodeCode (a.comp b) = 6 + 4 * Nat.pair (Nat.Partrec.Code.encodeCode a) (Nat.Partrec.Code.encodeCode b)
    simp [Nat.Partrec.Code.encodeCode]
    ring
  rw [h]
  exact Primrec.nat_add.comp (Primrec.const 6)
    (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec.encode.comp ((Primrec.encode.comp Primrec.fst).pair (Primrec.encode.comp Primrec.snd))))

lemma primrec_prec : Primrec₂ Nat.Partrec.Code.prec := by
  rw [Primrec₂, ← Primrec.encode_iff]
  have h : (fun p : Fml × Fml => encode (Nat.Partrec.Code.prec p.1 p.2)) =
      fun p => 5 + 4 * Nat.pair (encode p.1) (encode p.2) := by
    ext ⟨a, b⟩
    change Nat.Partrec.Code.encodeCode (a.prec b) = 5 + 4 * Nat.pair (Nat.Partrec.Code.encodeCode a) (Nat.Partrec.Code.encodeCode b)
    simp [Nat.Partrec.Code.encodeCode]
    ring
  rw [h]
  exact Primrec.nat_add.comp (Primrec.const 5)
    (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec.encode.comp ((Primrec.encode.comp Primrec.fst).pair (Primrec.encode.comp Primrec.snd))))

lemma primrec_rfind' : Primrec Nat.Partrec.Code.rfind' := by
  rw [← Primrec.encode_iff]
  have h : (fun a : Fml => encode (Nat.Partrec.Code.rfind' a)) =
      fun a => 7 + 4 * encode a := by
    ext a
    change Nat.Partrec.Code.encodeCode a.rfind' = 7 + 4 * Nat.Partrec.Code.encodeCode a
    simp [Nat.Partrec.Code.encodeCode]
    ring
  rw [h]
  exact Primrec.nat_add.comp (Primrec.const 7)
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)

lemma primrec_ofNat_fml : Primrec (ofNat Fml) := by
  rw [← Primrec.encode_iff]
  exact Primrec.id.of_eq fun n => by simp

lemma primrec_encode_fml : Primrec (encode : Fml → ℕ) :=
  Primrec.encode

lemma primrec_impl : Primrec₂ impl := primrec_pair
lemma primrec_neg : Primrec neg := primrec_impl.comp Primrec.id (Primrec.const bot)
lemma primrec_conj : Primrec₂ conj :=
  primrec_neg.comp (primrec_impl.comp Primrec.fst (primrec_neg.comp Primrec.snd))
lemma primrec_iffF : Primrec₂ iffF :=
  primrec_conj.comp (primrec_impl.comp Primrec.fst Primrec.snd)
    (primrec_impl.comp Primrec.snd Primrec.fst)
lemma primrec_all : Primrec₂ all :=
  primrec_prec.comp (primrec_ofNat_fml.comp Primrec.fst) Primrec.snd
lemma primrec_ex : Primrec₂ ex :=
  primrec_neg.comp (primrec_all.comp Primrec.fst (primrec_neg.comp Primrec.snd))
lemma primrec_atom : Primrec₂ atom :=
  primrec_comp.comp (primrec_ofNat_fml.comp Primrec.fst)
    (primrec_ofNat_fml.comp (Primrec.encode.comp Primrec.snd))
lemma primrec_equals : Primrec₂ equals :=
  primrec_atom.comp (Primrec.const 0)
    (Primrec.list_cons.comp Primrec.fst (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
lemma primrec_mem : Primrec₂ mem :=
  primrec_atom.comp (Primrec.const 1)
    (Primrec.list_cons.comp Primrec.fst (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
lemma primrec_base : Primrec₂ base :=
  primrec_rfind'.comp (primrec_pair.comp (primrec_ofNat_fml.comp Primrec.fst) Primrec.snd)
lemma primrec_reduct : Primrec reduct :=
  primrec_rfind'.comp (primrec_comp.comp (Primrec.const Nat.Partrec.Code.zero) Primrec.id)

lemma primrec_separation : Primrec₂ separation := by
  unfold separation separationBody
  have hbody : Primrec₂ separationBody := by
    unfold separationBody
    refine primrec_all.comp (Primrec.const 0) ?_
    refine primrec_iffF.comp
      (primrec_mem.comp (Primrec.const 0) (Primrec.succ.comp Primrec.fst))
      (primrec_conj.comp
        (primrec_mem.comp (Primrec.const 0) Primrec.fst)
        (primrec_base.comp Primrec.fst Primrec.snd))
  exact primrec_ex.comp (Primrec.succ.comp Primrec.fst) hbody

lemma primrec_replacement : Primrec₂ replacement := by
  unfold replacement
  have hb : Primrec₂ base := primrec_base
  have h2 : Primrec (fun p : ℕ × Fml => p.1 + 2) :=
    Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
  have h1 : Primrec (fun p : ℕ × Fml => p.1 + 1) :=
    Primrec.succ.comp Primrec.fst
  have hunique : Primrec (fun p : ℕ × Fml =>
      all (p.1 + 2) (impl (equals (p.1 + 2) 1) (all 1 (impl (base p.1 p.2) (equals 1 (p.1 + 2)))))) :=
    primrec_all.comp h2
      (primrec_impl.comp
        (primrec_equals.comp h2 (Primrec.const 1))
        (primrec_all.comp (Primrec.const 1)
          (primrec_impl.comp hb (primrec_equals.comp (Primrec.const 1) h2))))
  have hlhs : Primrec (fun p : ℕ × Fml =>
      all 0 (impl (mem 0 p.1) (ex 1 (conj (base p.1 p.2)
        (all (p.1 + 2) (impl (equals (p.1 + 2) 1) (all 1 (impl (base p.1 p.2) (equals 1 (p.1 + 2)))))))))) :=
    primrec_all.comp (Primrec.const 0)
      (primrec_impl.comp
        (primrec_mem.comp (Primrec.const 0) Primrec.fst)
        (primrec_ex.comp (Primrec.const 1) (primrec_conj.comp hb hunique)))
  have hrhs : Primrec (fun p : ℕ × Fml =>
      ex (p.1 + 1) (all 1 (iffF (mem 1 (p.1 + 1)) (ex 0 (conj (mem 0 p.1) (base p.1 p.2)))))) :=
    primrec_ex.comp h1
      (primrec_all.comp (Primrec.const 1)
        (primrec_iffF.comp
          (primrec_mem.comp (Primrec.const 1) h1)
          (primrec_ex.comp (Primrec.const 0)
            (primrec_conj.comp (primrec_mem.comp (Primrec.const 0) Primrec.fst) hb))))
  exact primrec_impl.comp hlhs hrhs

lemma primrec_zfc : Primrec zfc := by
  unfold zfc
  have hfin : Primrec (fun q : ℕ × (ℕ × Fml) => finiteZFC.getD q.2.1 (impl bot bot)) :=
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.const finiteZFC) (Primrec.fst.comp Primrec.snd))
      (Primrec.const (impl bot bot))).of_eq fun q => by simp [List.getD_eq_getElem?_getD]
  have hsep : Primrec (fun q : ℕ × (ℕ × Fml) => separation (q.2.1 + 2) q.2.2) :=
    primrec_separation.comp
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2))
      (Primrec.snd.comp Primrec.snd)
  have hrep : Primrec (fun q : ℕ × (ℕ × Fml) => replacement (q.2.1 + 2) q.2.2) :=
    primrec_replacement.comp
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2))
      (Primrec.snd.comp Primrec.snd)
  have hcond1 : Primrec (fun q : ℕ × (ℕ × Fml) =>
      cond (q.1 == 1) (separation (q.2.1 + 2) q.2.2) (replacement (q.2.1 + 2) q.2.2)) :=
    Primrec.cond (Primrec.beq.comp Primrec.fst (Primrec.const 1)) hsep hrep
  exact Primrec.cond (Primrec.beq.comp Primrec.fst (Primrec.const 0)) hfin hcond1

lemma primrec_list_range_succ : Primrec (fun n : ℕ => (List.range n).map Nat.succ) := by
  have hrec : ∀ n, (List.range (n + 1)).map Nat.succ = (List.range n).map Nat.succ ++ [n + 1] := by
    intro n; simp [List.range_succ]
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × List ℕ) => p.2 ++ [p.1 + 1]) :=
    Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const []))
  have hp : Primrec (fun n : ℕ => Nat.rec (motive := fun _ => List ℕ) [] (fun k l => l ++ [k + 1]) n) :=
    Primrec.nat_rec' Primrec.id (Primrec.const ([] : List ℕ)) hstep
  refine hp.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih =>
    change Nat.rec (motive := fun _ => List ℕ) [] (fun k l => l ++ [k + 1]) (k + 1) =
      (List.range (k + 1)).map Nat.succ
    rw [hrec, ← ih]

lemma primrec_skolem : Primrec₂ OMA.S_mo_275576.skolem := by
  unfold OMA.S_mo_275576.skolem
  have hb : Primrec (fun p : ℕ × Fml => base (p.1 + 1) p.2) :=
    primrec_base.comp (Primrec.succ.comp Primrec.fst) Primrec.snd
  have hgraph : Primrec (fun p : ℕ × Fml =>
      graph (encode p.2) 0 ((List.range p.1).map Nat.succ)) := by
    unfold graph
    refine primrec_atom.comp
      (Primrec.nat_add.comp (primrec_encode_fml.comp Primrec.snd) (Primrec.const 2))
      (Primrec.list_cons.comp (Primrec.const 0) (primrec_list_range_succ.comp Primrec.fst))
  exact primrec_impl.comp
    (primrec_ex.comp (Primrec.const 0) hb)
    (primrec_all.comp (Primrec.const 0) (primrec_impl.comp hgraph hb))

lemma computable_extended : Computable extended := by
  have hp : Primrec extended := by
    unfold extended
    exact Primrec.cond Primrec.fst
      (primrec_skolem.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (primrec_reduct.comp (primrec_zfc.comp Primrec.snd))
  exact hp.to_comp

lemma computesWitnesses_of_sat (E : Member) (f : Functions) (hsat : SatTheory extended E f) :
    ComputesWitnesses E f := by
  have hZFC : IsZFC E := fun q ρ => by
    have h := hsat (false, q) ρ
    simpa [extended, sat_reduct] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Regularity
    intro a ⟨b, hba⟩
    apply skolem_witness E f hsat 1 (regularAt 0 1 2) [a]
    have hreg := hZFC (0, (6, bot)) (fun j => ([a] : List ℕ).getD j 0)
    simp only [zfc, beq_self_eq_true, Bool.cond_true, finiteZFC, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hreg
    rw [sat_impl, sat_ex, sat_ex] at hreg
    apply hreg
    refine ⟨b, ?_⟩
    rw [sat_mem]
    simpa using hba
  · -- Separation
    intro a p xs
    apply skolem_witness E f hsat (xs.length + 3) (separationBody (xs.length + 2) p) (0 :: xs ++ [0, a])
    have hsep := hZFC (1, (xs.length, p)) (fun j => (0 :: xs ++ [0, a]).getD j 0)
    simp only [zfc, beq_self_eq_true, Bool.cond_true, Bool.cond_false,
      show (1 == 0) = false by rfl, separation] at hsep
    rw [sat_ex] at hsep
    exact hsep
  · -- Pairing
    intro a b
    apply skolem_witness E f hsat 2 (pairAt 2 0 1 3) [a, b]
    have hpair := hZFC (0, (2, bot)) (fun j => ([a, b] : List ℕ).getD j 0)
    simp only [zfc, beq_self_eq_true, Bool.cond_true, finiteZFC, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hpair
    rw [sat_ex] at hpair
    exact hpair
  · -- Union
    intro a
    apply skolem_witness E f hsat 1 (unionAt 1 0 2 3) [a]
    have hunion := hZFC (0, (3, bot)) (fun j => ([a] : List ℕ).getD j 0)
    simp only [zfc, beq_self_eq_true, Bool.cond_true, finiteZFC, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hunion
    rw [sat_ex] at hunion
    exact hunion
  · -- Powerset
    intro a
    apply skolem_witness E f hsat 1 (powerAt 1 0 2 3) [a]
    have hpow := hZFC (0, (4, bot)) (fun j => ([a] : List ℕ).getD j 0)
    simp only [zfc, beq_self_eq_true, Bool.cond_true, finiteZFC, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hpow
    rw [sat_ex] at hpow
    exact hpow
  · -- Well-ordering
    intro a
    apply skolem_witness E f hsat 1 wellOrderAt [a]
    have hwo := hZFC (0, (7, bot)) (fun j => ([a] : List ℕ).getD j 0)
    simp only [zfc, beq_self_eq_true, Bool.cond_true, finiteZFC, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hwo
    rw [sat_ex] at hwo
    exact hwo

end OMA.P_mo_275576

theorem OMA.solution : type_of% @OMA.S_mo_275576.main := by
  rintro ⟨E₀, hZFC₀⟩ A hPA
  rcases OMA.P_mo_275576.exists_extended_model E₀ hZFC₀ with ⟨f₀, hsat₀⟩
  rcases hPA OMA.S_mo_275576.extended OMA.P_mo_275576.computable_extended ⟨E₀, f₀, hsat₀⟩ with
    ⟨E, f, hsat, hmem, hf_comp⟩
  refine ⟨E, f, ?_, hmem, (Primrec.beq.comp Primrec.fst Primrec.snd).to_comp, hf_comp,
    OMA.P_mo_275576.computesWitnesses_of_sat E f hsat⟩
  intro q ρ
  have h := hsat (false, q) ρ
  simpa [OMA.S_mo_275576.extended, OMA.P_mo_275576.sat_reduct] using h
