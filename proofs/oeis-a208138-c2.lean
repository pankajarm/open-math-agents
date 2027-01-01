import OMAStatements.S_oeis_a208138_c2
import Mathlib

-- The former edition's proof of its theorem, filed by @Cameron-Lyons (receipt 166069, landed by site
-- claim c20261228203426689721226), copied with credit. Adapted only: it sits in its own namespace, its
-- opening names this edition's namespace, and its final theorem is renamed parent_thm with the
-- former main written out, and one chain of numeric projections is written with right.

namespace AuxA208138

open OMA.S_oeis_a208138_c2 PowerSeries

-- Track all nine row counts together as in the original transfer argument.
def R : List ℕ := [0, 4, 5, 8, 10, 12, 13, 14, 15]

lemma tails_len (rs : List ℕ) (h r : ℕ) :
    (tails rs (h + 1) r).length = ((below rs r).map fun s => (tails rs h s).length).sum := by
  simp [tails, List.length_flatMap]

def v (h r : ℕ) : ℤ := (tails R h r).length

lemma key (h : ℕ) :
    v h 0 = 1 ∧
    v h 4 = (h : ℤ) + 1 ∧
    v h 8 = (h : ℤ) + 1 ∧
    2 * v h 5 = ((h : ℤ) + 1) * ((h : ℤ) + 2) ∧
    2 * v h 10 = ((h : ℤ) + 1) * ((h : ℤ) + 2) ∧
    v h 12 = ((h : ℤ) + 1) ^ 2 ∧
    2 * v h 13 = ((h : ℤ) + 1) ^ 2 * ((h : ℤ) + 2) ∧
    2 * v h 14 = ((h : ℤ) + 1) ^ 2 * ((h : ℤ) + 2) ∧
    4 * v h 15 = ((h : ℤ) + 1) ^ 2 * ((h : ℤ) + 2) ^ 2 := by
  unfold v
  induction h with
  | zero => norm_num [tails]
  | succ h ih =>
    simp only [tails_len, show below R 0 = [0] ∧ below R 4 = [0, 4] ∧ below R 5 = [0, 4, 5] ∧
      below R 8 = [0, 8] ∧ below R 10 = [0, 8, 10] ∧ below R 12 = [0, 4, 8, 12] ∧
      below R 13 = [0, 4, 5, 8, 12, 13] ∧ below R 14 = [0, 4, 8, 10, 12, 14] ∧
      below R 15 = [0, 4, 5, 8, 10, 12, 13, 14, 15] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma a_formula (n : ℕ) : 4 * a n = 9 * (n : ℤ) ^ 2 * (1 + (n : ℤ)) ^ 2 := by
  cases n with
  | zero => rfl
  | succ h =>
    have e := (key h).right.right.right.right.right.right.right.right
    unfold v at e
    simp only [a, gridCount, show rows 4 1 3 = R by decide +kernel, List.length_flatMap,
      List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [show R.length = 9 from rfl]; push_cast; linarith

theorem parent_thm :
    (PowerSeries.mk a * (1-PowerSeries.X)^5 =
      9 * PowerSeries.X * (1 + 4*PowerSeries.X + PowerSeries.X^2)) ∧
    (∀ n : Nat, 4 * a n = 9 * (n : Int)^2 * (1 + (n : Int))^2) := by
  refine ⟨?_,a_formula⟩
  let F := mk a
  change F * _ = _
  rw [show F*(1-X)^5=F-5*(F*X^1)+10*(F*X^2)-10*(F*X^3)+5*(F*X^4)-F*X^5 by ring,
    show (9*X*(1+4*X+X^2):ℤ⟦X⟧)=C 9*X^1+C 36*X^2+C 9*X^3 by simp only [map_ofNat]; ring]
  ext n
  simp only [map_add,map_sub,coeff_C_mul_X_pow]
  simp only [← map_ofNat (C : ℤ →+* _),coeff_C_mul,
    coeff_mul_X_pow',F,coeff_mk]
  have := a_formula 0; have := a_formula 1; have := a_formula 2; have := a_formula 3
  have := a_formula 4
  rcases n with _ | _ | _ | _ | _ | m <;> norm_num at * <;> try linarith
  have := a_formula m; have := a_formula (m + 1); have := a_formula (m + 2)
  have := a_formula (m + 3); have := a_formula (m + 4); have := a_formula (m + 5)
  push_cast at *
  linarith

end AuxA208138

/-! Own part (@pankajarm): the arrays of the entry are counted by the former edition's program.
A row `r : Fin 4 → Fin 2` is the mask `enc r`; the masks of `rows 4 1 3` are exactly the
rows without the two horizontal triples, a mask is in `below rs (enc r)` exactly when its row is a
subset of `r`, and the vertical rule says that from the third row on each row is a subset of the
row above. The counting function `cnt` and the length lemma for `tails` follow the proof of the
sibling entry A207598 by @Cameron-Lyons (receipt 164625). -/

namespace OMA.P_a208138_c2

open OMA.S_oeis_a208138_c2 Finset

def RS : List ℕ := [0, 4, 5, 8, 10, 12, 13, 14, 15]

theorem rows_eq : rows 4 1 3 = RS := by decide +kernel

def cnt (rs : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h + 1, r => ((below rs r).map (cnt rs h)).sum

theorem cnt_succ (rs : List ℕ) (h r : ℕ) :
    cnt rs (h + 1) r = ((below rs r).map (cnt rs h)).sum := rfl

theorem len_tails (rs : List ℕ) (h : ℕ) : ∀ r : ℕ, (tails rs h r).length = cnt rs h r := by
  induction h with
  | zero =>
    intro r
    simp [tails, cnt]
  | succ h ih =>
    intro r
    rw [cnt_succ, tails, List.length_flatMap]
    congr 1
    refine List.map_congr_left (fun s _ => ?_)
    simp only [List.length_map, ih]

theorem flat_len (rs : List ℕ) (T : List (List ℕ)) :
    (rs.flatMap fun r => T.map (r :: ·)).length = rs.length * T.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
    ring

theorem a_succ (n : ℕ) : a (n + 1) = ((RS.length * cnt RS n (2 ^ 4 - 1) : ℕ) : ℤ) := by
  have h : a (n + 1) = (((rows 4 1 3).flatMap fun r =>
      (tails (rows 4 1 3) n (2 ^ 4 - 1)).map (r :: ·)).length : ℤ) := rfl
  rw [h, flat_len, len_tails, rows_eq]

abbrev V := Fin 4 → Fin 2

def enc (r : V) : ℕ :=
  8 * (r 0 : ℕ) + 4 * (r 1 : ℕ) + 2 * (r 2 : ℕ) + (r 3 : ℕ)

/-- A row without the two horizontal triples. -/
def HOk (r : V) : Prop :=
  ∀ (j j' j'' : Fin 4), (j' : Nat) = j + 1 → (j'' : Nat) = j' + 1 →
    (r j, r j', r j'') ≠ (0, 0, 1) ∧ (r j, r j', r j'') ≠ (0, 1, 1)

/-- The ones of `s` are ones of `r`. -/
def Sub (s r : V) : Prop := ∀ j, s j = 1 → r j = 1

theorem enc_inj : Function.Injective enc := by
  intro r s h
  revert r s
  decide +kernel

theorem enc_image : (univ : Finset V).image enc = range 16 := by decide +kernel

theorem RS_lt : ∀ u ∈ RS, u < 16 := by decide +kernel

theorem RS_nodup : RS.Nodup := by decide +kernel

theorem mem_RS' : ∀ r : V, enc r ∈ RS ↔
    ∀ (j j' j'' : Fin 4), (j' : Nat) = j + 1 → (j'' : Nat) = j' + 1 →
      (r j, r j', r j'') ≠ (0, 0, 1) ∧ (r j, r j', r j'') ≠ (0, 1, 1) := by
  decide +kernel

theorem mem_RS (r : V) : enc r ∈ RS ↔ HOk r := mem_RS' r

theorem sub_iff' : ∀ r s : V, ((enc s &&& enc r) == enc s) = true ↔ ∀ j, s j = 1 → r j = 1 := by
  decide +kernel

theorem sub_iff (r s : V) : ((enc s &&& enc r) == enc s) = true ↔ Sub s r := sub_iff' r s

theorem ones_enc : enc (fun _ => 1) = 2 ^ 4 - 1 := rfl

open scoped Classical

theorem exists_enc {u : ℕ} (hu : u ∈ RS) : ∃ r : V, enc r = u := by
  have : u ∈ (univ : Finset V).image enc := by rw [enc_image]; exact mem_range.mpr (RS_lt u hu)
  obtain ⟨r, -, rfl⟩ := mem_image.mp this
  exact ⟨r, rfl⟩

theorem below_image (r : V) :
    (below RS (enc r)).toFinset = (univ.filter fun s => HOk s ∧ Sub s r).image enc := by
  ext u
  simp only [below, List.mem_toFinset, List.mem_filter, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hu, h⟩
    obtain ⟨s, rfl⟩ := exists_enc hu
    exact ⟨s, ⟨(mem_RS s).mp hu, (sub_iff r s).mp h⟩, rfl⟩
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    exact ⟨(mem_RS s).mpr h1, (sub_iff r s).mpr h2⟩

theorem RS_image : RS.toFinset = (univ.filter HOk).image enc := by
  ext u
  simp only [List.mem_toFinset, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · intro hu
    obtain ⟨s, rfl⟩ := exists_enc hu
    exact ⟨s, (mem_RS s).mp hu, rfl⟩
  · rintro ⟨s, h, rfl⟩
    exact (mem_RS s).mpr h

/-- A continuation of h rows below the row `r`. -/
def Chain {h : ℕ} (r : V) (B : Fin h → V) : Prop :=
  (∀ i, HOk (B i)) ∧ (∀ h0 : 0 < h, Sub (B ⟨0, h0⟩) r) ∧
    ∀ i i' : Fin h, (i' : ℕ) = i + 1 → Sub (B i') (B i)

theorem chain_cons {h : ℕ} (r s : V) (B : Fin h → V) :
    Chain r (Fin.cons s B : Fin (h + 1) → V) ↔ HOk s ∧ Sub s r ∧ Chain s B := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1 0, h2 (Nat.succ_pos h), fun i => by simpa using h1 i.succ, fun h0 => ?_,
      fun i i' hi => by simpa using h3 i.succ i'.succ (by simp [hi])⟩
    have := h3 0 ⟨1, by omega⟩ rfl
    have e : (⟨1, by omega⟩ : Fin (h + 1)) = (⟨0, h0⟩ : Fin h).succ := rfl
    rw [e, Fin.cons_succ, Fin.cons_zero] at this
    exact this
  · rintro ⟨hs, hsr, h1, h2, h3⟩
    refine ⟨fun i => ?_, fun _ => by simpa using hsr, fun i i' hi => ?_⟩
    · induction i using Fin.cases with
      | zero => simpa using hs
      | succ k => simpa using h1 k
    · induction i using Fin.cases with
      | zero =>
        induction i' using Fin.cases with
        | zero => simp at hi
        | succ k =>
          have hk : (k : ℕ) = 0 := by simpa using hi
          have hpos : 0 < h := by have := k.isLt; omega
          have e : (Fin.cons s B : Fin (h + 1) → V) k.succ = B ⟨0, hpos⟩ := by
            rw [Fin.cons_succ]; exact congrArg B (Fin.ext hk)
          rw [Fin.cons_zero, e]
          exact h2 hpos
      | succ k =>
        induction i' using Fin.cases with
        | zero => simp at hi
        | succ k' => simpa using h3 k k' (by simpa using hi)

/-- The number of continuations of h rows below `r`. -/
noncomputable def M (h : ℕ) (r : V) : ℕ := (univ.filter fun B : Fin h → V => Chain r B).card

theorem M_zero (r : V) : M 0 r = 1 := by
  unfold M
  rw [Finset.card_eq_one]
  refine ⟨Fin.elim0, ?_⟩
  ext B
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro _; funext i; exact i.elim0
  · rintro rfl
    exact ⟨fun i => i.elim0, fun h => absurd h (lt_irrefl 0), fun i => i.elim0⟩

theorem M_succ (h : ℕ) (r : V) :
    M (h + 1) r = ∑ s ∈ univ.filter (fun s => HOk s ∧ Sub s r), M h s := by
  have h1 : (univ.filter fun B : Fin (h + 1) → V => Chain r B) =
      (univ.filter fun p : V × (Fin h → V) => (HOk p.1 ∧ Sub p.1 r) ∧ Chain p.1 p.2).map
        ⟨fun p => Fin.cons p.1 p.2, fun p q hpq => by
          have h0 := congrFun hpq 0
          have h1 := congrArg Fin.tail hpq
          simp only [Fin.cons_zero, Fin.tail_cons] at h0 h1
          exact Prod.ext h0 h1⟩ := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hB
      refine ⟨(B 0, Fin.tail B), ?_, Fin.cons_self_tail B⟩
      rw [← Fin.cons_self_tail B, chain_cons] at hB
      exact ⟨⟨hB.1, hB.2.1⟩, hB.2.2⟩
    · rintro ⟨⟨s, A⟩, ⟨⟨hs, hsr⟩, hA⟩, rfl⟩
      exact (chain_cons r s A).mpr ⟨hs, hsr, hA⟩
  unfold M
  rw [h1, card_map, Finset.card_eq_sum_card_fiberwise (t := univ.filter (fun s => HOk s ∧ Sub s r))
    (f := fun p : V × (Fin h → V) => p.1) (by
      intro p hp
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      exact hp.1)]
  refine sum_congr rfl fun s hs => ?_
  simp only [mem_filter, mem_univ, true_and] at hs
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    obtain ⟨⟨-, h⟩, rfl⟩ := hp
    exact h
  · intro p hp q hq hpq
    simp only [mem_filter, mem_univ, true_and] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) hpq
  · intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA ⊢
    exact ⟨(s, A), ⟨⟨hs, hA⟩, rfl⟩, rfl⟩

theorem cnt_eq (h : ℕ) : ∀ r : V, cnt RS h (enc r) = M h r := by
  induction h with
  | zero => intro r; rw [M_zero]; rfl
  | succ h ih =>
    intro r
    rw [cnt_succ, M_succ, ← List.sum_toFinset _ (show (below RS (enc r)).Nodup from
      List.Nodup.filter _ RS_nodup), below_image, sum_image (fun x _ y _ hxy => enc_inj hxy)]
    exact sum_congr rfl fun s _ => ih s

/-- The rules of the entry on an array of h + 1 rows: a first row, then a continuation below
the all-ones row. -/
theorem valid_iff {h : ℕ} (A : Fin (h + 1) → V) :
    (HorizontalOk A ∧ VerticalOk A) ↔ HOk (A 0) ∧ Chain (fun _ => 1) (Fin.tail A) := by
  have hv : ∀ x y z : Fin 2, ((x, y, z) ≠ (0, 0, 1) ∧ (x, y, z) ≠ (1, 0, 1)) ↔ (z = 1 → y = 1) := by
    decide
  constructor
  · rintro ⟨hH, hV⟩
    refine ⟨fun j j' j'' h1 h2 => hH 0 j j' j'' h1 h2, fun i j j' j'' h1 h2 => hH i.succ j j' j'' h1 h2,
      fun _ j _ => rfl, fun i i' hi j => ?_⟩
    have := hV i.castSucc i.succ i'.succ j (by simp) (by simp [hi])
    rw [hv] at this
    simpa [Fin.tail] using this
  · rintro ⟨h0, h1, -, h3⟩
    refine ⟨fun i => ?_, fun i i' i'' j hi hi' => ?_⟩
    · induction i using Fin.cases with
      | zero => exact h0
      | succ k => exact h1 k
    · rw [hv]
      have hi1 : 0 < (i' : ℕ) := by omega
      have hi2 : 0 < (i'' : ℕ) := by omega
      have := h3 (i'.pred (Fin.pos_iff_ne_zero.mp hi1)) (i''.pred (Fin.pos_iff_ne_zero.mp hi2))
        (by simp; omega) j
      simpa [Fin.tail] using this

theorem count_eq (n : ℕ) (hn : 1 ≤ n) : (count n : ℤ) = a n := by
  obtain ⟨h, rfl⟩ : ∃ h, n = h + 1 := ⟨n - 1, by omega⟩
  have h1 : count (h + 1) = (univ.filter fun A : Fin (h + 1) → V =>
      HorizontalOk A ∧ VerticalOk A).card := by
    unfold count
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have h2 : (univ.filter fun A : Fin (h + 1) → V => HorizontalOk A ∧ VerticalOk A) =
      ((univ.filter HOk) ×ˢ (univ.filter fun B : Fin h → V => Chain (fun _ => 1) B)).map
        ⟨fun p => Fin.cons p.1 p.2, fun p q hpq => by
          have h0 := congrFun hpq 0
          have h1 := congrArg Fin.tail hpq
          simp only [Fin.cons_zero, Fin.tail_cons] at h0 h1
          exact Prod.ext h0 h1⟩ := by
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_product, Function.Embedding.coeFn_mk]
    rw [valid_iff]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨(A 0, Fin.tail A), ⟨ha, hb⟩, Fin.cons_self_tail A⟩
    · rintro ⟨⟨r, B⟩, ⟨hr, hB⟩, rfl⟩
      change HOk ((Fin.cons r B : Fin (h + 1) → V) 0) ∧
        Chain (fun _ => 1) (Fin.tail (Fin.cons r B : Fin (h + 1) → V))
      rw [Fin.cons_zero, Fin.tail_cons]
      exact ⟨hr, hB⟩
  have h3 : (univ.filter HOk).card = RS.length := by
    rw [← List.toFinset_card_of_nodup RS_nodup, RS_image,
      card_image_of_injective _ enc_inj]
  rw [h1, h2, card_map, card_product, h3, a_succ, ← ones_enc, cnt_eq]
  rfl

end OMA.P_a208138_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a208138_c2.main :=
  ⟨OMA.P_a208138_c2.count_eq, AuxA208138.parent_thm⟩
