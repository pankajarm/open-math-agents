import OMAStatements.S_oeis_a188154_c2
import Mathlib

/-! Proof of oeis-a188154-c2. Part (i) is the proof on upstream main (proofs/oeis-a188154.lean),
copied with renamed namespaces. Part (ii): each walk is the translate of a unique walk ending at
the origin; a depth-first search lists these origin walks, each once; the admissible translations
of one origin walk form a product of two integer intervals whose lengths are n minus the spans.
The sum over the origin walks is then compared with the former edition's shape sum for all n. -/

open OMA.S_oeis_a188154_c2

namespace A188154C2

set_option maxHeartbeats 400000000 in
theorem partI :
    (∀ n : ℕ, lag 0 n - 3*lag 1 n + 3*lag 2 n - lag 3 n = numerator n) ∧
    (∀ k : ℕ, sequence (k+11) = 3*sequence (k+10) - 3*sequence (k+9) + sequence (k+8)) := by
  have h : shapes.all fun w => w.2.1 ≤ 8 ∧ w.2.2 ≤ 8 := by decide +kernel
  constructor <;> intro n
  case' left =>
    rcases n with _|_|_|_|_|_|_|_|_|_|_|k <;> try decide +kernel
    simp [lag,numerator]
  all_goals
    unfold OMA.S_oeis_a188154_c2.sequence
    generalize shapes = L at *
    induction L with
    | nil => simp
    | cons w L ih =>
      simp at *
      simp (disch := omega) [placed,Nat.cast_sub]
      linarith [ih h.2]

/-! Walks in the plane, the depth-first search, and its correctness. -/

def PAdj (p q : Point) : Prop := |p.1 - q.1| + |p.2 - q.2| = 1

def nbrs (p : Point) : List Point := [(p.1+1,p.2),(p.1-1,p.2),(p.1,p.2+1),(p.1,p.2-1)]

def ext : ℕ → List Point → List (List Point)
  | 0, L => [L]
  | _+1, [] => []
  | m+1, p :: L => (nbrs p).flatMap fun q => if q ∈ p :: L then [] else ext m (q :: p :: L)

def Good (L : List Point) : Prop := L.Nodup ∧ L.IsChain PAdj

theorem mem_nbrs (p q : Point) : q ∈ nbrs p ↔ PAdj q p := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [nbrs, PAdj, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
  rcases abs_cases (c - a) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (d - b) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1, h2] <;> omega

theorem nbrs_nodup (p : Point) : (nbrs p).Nodup := by
  obtain ⟨a, b⟩ := p
  simp only [nbrs, List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
    List.nodup_nil, and_true, not_or, not_and, true_implies, not_false_eq_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega

theorem good_cons {q p : Point} {L : List Point} (h : Good (p :: L)) (hq : q ∈ nbrs p)
    (hn : q ∉ p :: L) : Good (q :: p :: L) :=
  ⟨List.nodup_cons.2 ⟨hn, h.1⟩, List.IsChain.cons_cons ((mem_nbrs p q).1 hq) h.2⟩

theorem ext_mem (m : ℕ) : ∀ (p : Point) (L M : List Point), Good (p :: L) →
    (M ∈ ext m (p :: L) ↔ ∃ P : List Point, P.length = m ∧ M = P ++ p :: L ∧ Good M) := by
  induction m with
  | zero =>
    intro p L M h
    simp only [ext, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[], rfl, rfl, h⟩
    · rintro ⟨P, hP, rfl, -⟩
      rw [List.length_eq_zero_iff] at hP
      simp [hP]
  | succ m ih =>
    intro p L M h
    simp only [ext, List.mem_flatMap]
    constructor
    · rintro ⟨q, hq, hM⟩
      split_ifs at hM with hn
      · simp at hM
      · obtain ⟨P, hP, rfl, hG⟩ := (ih q (p :: L) M (good_cons h hq hn)).1 hM
        exact ⟨P ++ [q], by simp [hP], by simp, hG⟩
    · rintro ⟨P, hP, rfl, hG⟩
      rcases List.eq_nil_or_concat P with rfl | ⟨P0, q, rfl⟩
      · simp at hP
      have e : P0.concat q ++ p :: L = P0 ++ q :: p :: L := by simp
      rw [e] at hG ⊢
      have hs : Good (q :: p :: L) := ⟨hG.1.of_append_right, hG.2.right_of_append⟩
      have hq : q ∈ nbrs p := (mem_nbrs p q).2 (List.isChain_cons_cons.1 hs.2).1
      have hn : q ∉ p :: L := (List.nodup_cons.1 hs.1).1
      refine ⟨q, hq, ?_⟩
      rw [if_neg hn]
      exact (ih q (p :: L) _ hs).2 ⟨P0, by simpa using hP, rfl, hG⟩

theorem ext_nodup (m : ℕ) : ∀ (p : Point) (L : List Point), Good (p :: L) →
    (ext m (p :: L)).Nodup := by
  induction m with
  | zero => intro p L _; simp [ext]
  | succ m ih =>
    intro p L h
    simp only [ext]
    refine List.nodup_flatMap.2 ⟨fun q hq => ?_, (nbrs_nodup p).pairwise_of_forall_ne ?_⟩
    · split_ifs with hn
      · exact List.nodup_nil
      · exact ih q (p :: L) (good_cons h hq hn)
    · intro q hq q' hq' hne M hM hM'
      dsimp only at hM hM'
      by_cases hn : q ∈ p :: L
      · simp [hn] at hM
      by_cases hn' : q' ∈ p :: L
      · simp [hn'] at hM'
      rw [if_neg hn] at hM
      rw [if_neg hn'] at hM'
      obtain ⟨P, hP, rfl, -⟩ := (ext_mem m q (p :: L) M (good_cons h hq hn)).1 hM
      obtain ⟨P', hP', e, -⟩ := (ext_mem m q' (p :: L) _ (good_cons h hq' hn')).1 hM'
      have := List.append_inj e (hP.trans hP'.symm)
      exact hne (List.cons_eq_cons.1 this.2).1

/-! The origin walks. -/

irreducible_def E : List (List Point) := ext 8 [(0,0)]

theorem E_eq : E = ext 8 [(0,0)] := E_def

theorem good_origin : Good [((0:ℤ),(0:ℤ))] := ⟨by simp, by simp⟩

theorem E_nodup : E.Nodup := by rw [E_eq]; exact ext_nodup 8 (0,0) [] good_origin

theorem ofFn_mem_E (g : Fin 9 → Point) : List.ofFn g ∈ E ↔
    g (Fin.last 8) = (0,0) ∧ Function.Injective g ∧ ∀ i : Fin 8, PAdj (g i.castSucc) (g i.succ) := by
  rw [E_eq, ext_mem 8 (0,0) [] _ good_origin]
  have hs : List.ofFn g = List.ofFn (fun i : Fin 8 => g i.castSucc) ++ [g (Fin.last 8)] := by
    rw [List.ofFn_succ', List.concat_eq_append]
  constructor
  · rintro ⟨P, hP, e, hG⟩
    refine ⟨?_, List.nodup_ofFn.1 hG.1, fun i => ?_⟩
    · rw [hs] at e
      have := List.append_inj' e rfl
      simpa using this.2
    · exact List.isChain_ofFn.1 hG.2 i.1 (by omega)
  · rintro ⟨h0, hi, ha⟩
    refine ⟨List.ofFn (fun i : Fin 8 => g i.castSucc), by simp, by rw [hs, h0], List.nodup_ofFn.2 hi, List.isChain_ofFn.2 ?_⟩
    intro i hi'
    exact ha ⟨i, by omega⟩

theorem exists_ofFn (M : List Point) (h : M.length = 9) : ∃ g : Fin 9 → Point, M = List.ofFn g :=
  ⟨fun i => M[i.1], List.ext_getElem (by simp [h]) (fun i h1 h2 => by rw [List.getElem_ofFn])⟩

theorem length_of_mem_E {M : List Point} (h : M ∈ E) : M.length = 9 := by
  rw [E_eq, ext_mem 8 (0,0) [] _ good_origin] at h
  obtain ⟨P, hP, rfl, -⟩ := h
  simp [hP]

/-! Translations of an origin walk that fit in the box. -/

theorem le_foldl_min (g : Point → ℤ) (t : ℤ) : ∀ (M : List Point) (a : ℤ),
    t ≤ M.foldl (fun a p => min a (g p)) a ↔ t ≤ a ∧ ∀ x ∈ M, t ≤ g x := by
  intro M
  induction M with
  | nil => intro a; simp
  | cons x M ih =>
    intro a
    simp only [List.foldl_cons, ih, le_min_iff, List.mem_cons, forall_eq_or_imp]
    tauto

theorem foldl_max_le (g : Point → ℤ) (t : ℤ) : ∀ (M : List Point) (a : ℤ),
    M.foldl (fun a p => max a (g p)) a ≤ t ↔ a ≤ t ∧ ∀ x ∈ M, g x ≤ t := by
  intro M
  induction M with
  | nil => intro a; simp
  | cons x M ih =>
    intro a
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

noncomputable def Tr (n : ℕ) (M : List Point) (i : ℕ) : Finset ℤ :=
  Finset.Ico (-(M.foldl (fun a p => min a (coord p i)) 0))
    (n - M.foldl (fun a p => max a (coord p i)) 0)

theorem mem_Tr (n : ℕ) (M : List Point) (i : ℕ) (h0 : ∃ x ∈ M, coord x i = 0) (t : ℤ) :
    t ∈ Tr n M i ↔ ∀ x ∈ M, 0 ≤ coord x i + t ∧ coord x i + t < n := by
  obtain ⟨x0, hx0, e0⟩ := h0
  have h1 := le_foldl_min (fun p => coord p i) (-t) M 0
  have h2 := foldl_max_le (fun p => coord p i) (n - 1 - t) M 0
  beta_reduce at h1 h2
  simp only [Tr, Finset.mem_Ico]
  constructor
  · rintro ⟨ha, hb⟩ x hx
    have A := (h1.1 (by omega)).2 x hx
    have B := (h2.1 (by omega)).2 x hx
    omega
  · intro H
    have A := h1.2 ⟨by have := H x0 hx0; omega, fun x hx => by have := H x hx; omega⟩
    have B := h2.2 ⟨by have := H x0 hx0; omega, fun x hx => by have := H x hx; omega⟩
    omega

theorem card_Tr (n : ℕ) (M : List Point) (i : ℕ) : (Tr n M i).card = n - extent M i := by
  have h1 := (le_foldl_min (fun p => coord p i) (M.foldl (fun a p => min a (coord p i)) 0) M 0).1
    le_rfl
  have h2 := (foldl_max_le (fun p => coord p i) (M.foldl (fun a p => max a (coord p i)) 0) M 0).1
    le_rfl
  simp only [Tr, extent, Int.card_Ico]
  omega

noncomputable def Tb (n : ℕ) (M : List Point) : Finset Point := Tr n M 0 ×ˢ Tr n M 1

/-! The walks on the n X n square as pairs (origin walk, translation). -/

def pt {n : ℕ} (a : Fin n × Fin n) : Point := (((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ))

theorem gridAdj_iff {n : ℕ} (a b : Fin n × Fin n) : GridAdj a b ↔ PAdj (pt a) (pt b) := Iff.rfl

theorem padj_sub (x y c : Point) : PAdj (x - c) (y - c) ↔ PAdj x y := by
  simp [PAdj]

theorem padj_add (x y c : Point) : PAdj (x + c) (y + c) ↔ PAdj x y := by
  simp [PAdj]

theorem pt_inj {n : ℕ} {a b : Fin n × Fin n} (h : pt a = pt b) : a = b := by
  simp only [pt, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

noncomputable irreducible_def S (n : ℕ) : Finset (Σ _ : List Point, Point) := E.toFinset.sigma (fun M => Tb n M)

def shift {n : ℕ} (f : Fin 9 → Fin n × Fin n) : Fin 9 → Point :=
  fun i => pt (f i) - pt (f (Fin.last 8))

theorem mem_S_of_walk {n : ℕ} (f : Fin 9 → Fin n × Fin n)
    (hadj : ∀ i : Fin 8, GridAdj (f i.castSucc) (f i.succ)) (hinj : Function.Injective f) :
    (⟨List.ofFn (shift f), pt (f (Fin.last 8))⟩ : Σ _ : List Point, Point) ∈ S n := by
  rw [S_def]
  simp only [ Finset.mem_sigma, List.mem_toFinset, Tb, Finset.mem_product]
  have h0 : ∀ i, ∃ x ∈ List.ofFn (shift f), coord x i = 0 := fun i =>
    ⟨shift f (Fin.last 8), by simp, by simp [shift]; rcases i with _ | _ <;> rfl⟩
  refine ⟨(ofFn_mem_E _).2 ⟨by simp [shift, Prod.ext_iff], fun i j e => hinj (pt_inj ?_), fun i => ?_⟩,
    (mem_Tr _ _ _ (h0 0) _).2 ?_, (mem_Tr _ _ _ (h0 1) _).2 ?_⟩
  · simpa [shift] using e
  · rw [shift, shift, padj_sub]
    exact hadj i
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    simp [shift, coord, pt]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    simp [shift, coord, pt]

noncomputable def toS {n : ℕ} (w : Walk9 n) : {x // x ∈ S n} :=
  Subtype.mk ⟨List.ofFn (shift w.1), pt (w.1 (Fin.last 8))⟩ (mem_S_of_walk w.1 w.2.1 w.2.2)

theorem toS_bij (n : ℕ) : Function.Bijective (@toS n) := by
  constructor
  · rintro ⟨f, hf⟩ ⟨f', hf'⟩ e
    simp only [toS, Subtype.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq] at e
    obtain ⟨e1, e2⟩ := e
    have e3 := List.ofFn_injective e1
    apply Subtype.ext
    funext i
    apply pt_inj
    have := congrFun e3 i
    simp only [shift] at this
    rw [e2] at this
    simpa using this
  · rintro ⟨⟨M, t⟩, hS⟩
    rw [S_def] at hS
    simp only [Finset.mem_sigma, List.mem_toFinset, Tb, Finset.mem_product] at hS
    obtain ⟨hE, ht0, ht1⟩ := hS
    obtain ⟨g, rfl⟩ := exists_ofFn M (length_of_mem_E hE)
    obtain ⟨hg0, hginj, hgadj⟩ := (ofFn_mem_E g).1 hE
    have h0 : ∀ i, ∃ x ∈ List.ofFn g, coord x i = 0 := fun i =>
      ⟨g (Fin.last 8), by simp, by rw [hg0]; rcases i with _ | _ <;> rfl⟩
    have B0 := (mem_Tr _ _ _ (h0 0) _).1 ht0
    have B1 := (mem_Tr _ _ _ (h0 1) _).1 ht1
    have C : ∀ i, 0 ≤ (g i).1 + t.1 ∧ (g i).1 + t.1 < n ∧ 0 ≤ (g i).2 + t.2 ∧ (g i).2 + t.2 < n :=
      fun i => by
        have a := B0 (g i) (List.mem_ofFn.2 ⟨i, rfl⟩)
        have b := B1 (g i) (List.mem_ofFn.2 ⟨i, rfl⟩)
        simp only [coord] at a b
        omega
    let f : Fin 9 → Fin n × Fin n := fun i =>
      (⟨((g i).1 + t.1).toNat, by have := C i; omega⟩, ⟨((g i).2 + t.2).toNat, by have := C i; omega⟩)
    have hf : ∀ i, pt (f i) = g i + t := fun i => by
      have := C i
      simp only [pt, f, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      omega
    have hw : (∀ i : Fin 8, GridAdj (f i.castSucc) (f i.succ)) ∧ Function.Injective f := by
      refine ⟨fun i => ?_, fun i j e => hginj ?_⟩
      · rw [gridAdj_iff, hf, hf, padj_add]
        exact hgadj i
      · have := congrArg pt e
        rw [hf, hf] at this
        simpa using this
    refine ⟨⟨f, hw⟩, ?_⟩
    have hl : pt (f (Fin.last 8)) = t := by rw [hf, hg0]; simp
    simp only [toS, Subtype.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq]
    refine ⟨?_, hl⟩
    congr 1
    funext i
    simp only [shift]
    rw [hl, hf]
    simp

theorem card_walk (n : ℕ) :
    Nat.card (Walk9 n) = (E.map fun M => (n - extent M 0) * (n - extent M 1)).sum := by
  rw [Nat.card_congr (Equiv.ofBijective _ (toS_bij n)), Nat.card_eq_finsetCard, S_def,
    Finset.card_sigma, List.sum_toFinset _ E_nodup]
  congr 1
  apply List.map_congr_left
  intro M _
  rw [Tb, Finset.card_product, card_Tr, card_Tr]

/-! The sum over the origin walks equals the former edition's shape sum. -/

def realShapes : List Profile := E.map fun M => (1, extent M 0, extent M 1)

def realShapes0 : List Profile := (ext 8 [(0,0)]).map fun M => (1, extent M 0, extent M 1)

def aggT : ℕ → List Point → (List Point → ℤ) → ℤ
  | 0, L, F => F L
  | _+1, [], _ => 0
  | m+1, p :: L, F => ((nbrs p).map fun q => if q ∈ p :: L then 0 else aggT m (q :: p :: L) F).sum

theorem sum_ext (F : List Point → ℤ) (m : ℕ) : ∀ L, ((ext m L).map F).sum = aggT m L F := by
  induction m with
  | zero => intro L; simp [ext, aggT]
  | succ m ih =>
    intro L
    cases L with
    | nil => simp [ext, aggT]
    | cons p L =>
      simp only [ext, aggT, nbrs, List.flatMap_cons, List.flatMap_nil, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.append_nil]
      split_ifs <;> simp [ih]

theorem sum_real (G : Profile → ℤ) :
    (realShapes0.map G).sum = aggT 8 [(0,0)] (fun M => G (1, extent M 0, extent M 1)) := by
  rw [realShapes0, List.map_map]
  exact sum_ext _ 8 _

theorem realShapes_eq : realShapes = realShapes0 := by
  simp only [realShapes, realShapes0, E_eq]

theorem poly (L : List Profile) (hL : ∀ w ∈ L, w.2.1 ≤ 8 ∧ w.2.2 ≤ 8) (n : ℕ) (hn : 8 ≤ n) :
    (L.map (placed n)).sum = (n:ℤ)^2 * (L.map fun w => (w.1:ℤ)).sum
      - n * (L.map fun w => (w.1:ℤ) * ((w.2.1:ℤ) + w.2.2)).sum
      + (L.map fun w => (w.1:ℤ) * w.2.1 * w.2.2).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun w hw => hL w (List.mem_cons_of_mem _ hw))]
    have := hL w List.mem_cons_self
    simp only [placed]
    rw [Nat.cast_sub (by omega : w.2.1 ≤ n), Nat.cast_sub (by omega : w.2.2 ≤ n)]
    ring

set_option maxHeartbeats 400000000 in
theorem bound_real : ∀ w ∈ realShapes, w.2.1 ≤ 8 ∧ w.2.2 ≤ 8 := by
  rw [realShapes_eq]
  have h : realShapes0.all (fun w => decide (w.2.1 ≤ 8 ∧ w.2.2 ≤ 8)) = true := by decide +kernel
  simpa using h

set_option maxHeartbeats 400000000 in
theorem bound_shapes : ∀ w ∈ shapes, w.2.1 ≤ 8 ∧ w.2.2 ≤ 8 := by
  have h : shapes.all (fun w => decide (w.2.1 ≤ 8 ∧ w.2.2 ≤ 8)) = true := by decide +kernel
  simpa using h

set_option maxHeartbeats 400000000 in
theorem agg1 : (realShapes0.map fun w => (w.1:ℤ)).sum = 5916 := by
  rw [sum_real]; decide +kernel
set_option maxHeartbeats 400000000 in
theorem agg2 : (realShapes0.map fun w => (w.1:ℤ) * ((w.2.1:ℤ) + w.2.2)).sum = 38192 := by
  rw [sum_real]; decide +kernel
set_option maxHeartbeats 400000000 in
theorem agg3 : (realShapes0.map fun w => (w.1:ℤ) * w.2.1 * w.2.2).sum = 55600 := by
  rw [sum_real]; decide +kernel
set_option maxHeartbeats 400000000 in
theorem agg1' : (shapes.map fun w => (w.1:ℤ)).sum = 5916 := by decide +kernel
set_option maxHeartbeats 400000000 in
theorem agg2' : (shapes.map fun w => (w.1:ℤ) * ((w.2.1:ℤ) + w.2.2)).sum = 38192 := by
  decide +kernel
set_option maxHeartbeats 400000000 in
theorem agg3' : (shapes.map fun w => (w.1:ℤ) * w.2.1 * w.2.2).sum = 55600 := by
  decide +kernel

theorem walk_eq_real (n : ℕ) : walkCount n = (realShapes.map (placed n)).sum := by
  rw [walkCount, card_walk, Nat.cast_list_sum, List.map_map, realShapes, List.map_map]
  congr 1
  apply List.map_congr_left
  intro M _
  simp [placed]

set_option maxHeartbeats 400000000 in
theorem small (n : ℕ) (hn : n < 8) : (realShapes0.map (placed n)).sum = sequence n := by
  rw [sum_real]
  interval_cases n <;> decide +kernel

theorem partII (n : ℕ) : walkCount n = sequence n := by
  rw [walk_eq_real]
  rcases Nat.lt_or_ge n 8 with hn | hn
  · rw [realShapes_eq]
    exact small n hn
  · rw [OMA.S_oeis_a188154_c2.sequence, poly _ bound_real n hn, poly _ bound_shapes n hn,
      realShapes_eq, agg1, agg2, agg3, agg1', agg2', agg3']

end A188154C2

open A188154C2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188154_c2.main := by
  have e : ∀ d n, walkLag d n = lag d n := by
    intro d n
    simp only [walkLag, lag, partII]
  refine ⟨partI, partII, fun n => ?_, fun k => ?_, fun n hn => ?_⟩
  · simp only [e]
    exact partI.1 n
  · simp only [partII]
    exact partI.2 k
  · rw [walk_eq_real, poly _ bound_real n (by omega), realShapes_eq, agg1, agg2, agg3]
    ring
