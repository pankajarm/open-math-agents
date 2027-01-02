import OMAStatements.S_oeis_a152933_c2
import Mathlib

/-
Proof of oeis-a152933-c2.
Part (i) is the proof of the former edition now on upstream main (proofs/oeis-a152933.lean,
merged in Ixionnyu PR 402713, shortening agchua PR 27405), copied with the namespace renamed.
Parts (ii) and (iii): a transfer-matrix count of the edge covers.
-/

namespace OMA.P152933c2

open OMA.S_oeis_a152933_c2

theorem part_i : (∀ n : ℕ, 3 ≤ n → a n = 67 * a (n - 1) + 9 * a (n - 2)) ∧
    PowerSeries.mk a * (1 - 67 * PowerSeries.X - 9 * PowerSeries.X ^ 2) =
      9 * PowerSeries.X * (2 - PowerSeries.X) := by
  open Nat PowerSeries in
    let r := √(4525 : ℝ)
    have hs : r ^ 2 = 4525 := Real.sq_sqrt (by norm_num)
    have h0 : r ≠ 0 := by positivity
    have E (k : ℕ) : a (k + 1) = (9 + 594 / r) * ((67 + r) / 2) ^ k + (9 - 594 / r) * ((67 - r) / 2) ^ k := by
      norm_num [a, RR, SS, lamb, delt, dd, aa, bb, cc, lucR, fibR, fib_add_two]
      rw [show 2 * ((67 + r) * (1 / 2)) - 46 - 21 = r by ring]; field_simp; ring
    have R (k : ℕ) : a (k + 3) = 67 * a (k + 2) + 9 * a (k + 1) := by
      rw [E, E, E]
      linear_combination ((9 + 594 / r) * ((67 + r) / 2) ^ k + (9 - 594 / r) * ((67 - r) / 2) ^ k) / 4 * hs
    have a1 : a 1 = 18 := by rw [show 1 = 0 + 1 from rfl, E]; ring
    have a2 : a 2 = 1197 := by rw [show 2 = 1 + 1 from rfl, E]; field_simp; ring
    refine ⟨fun n hn => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simpa using R k
    ring_nf
    ext (_ | _ | _ | m) <;>
      simp (disch := omega) [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow, coeff_succ_mul_X,
        coeff_X, a1, a2, show a 0 = 0 from if_pos rfl] <;> try norm_num
    linarith [R m]

lemma a_one_two : a 1 = 18 ∧ a 2 = 1197 := by
  let r := √(4525 : ℝ)
  have hs : r ^ 2 = 4525 := Real.sq_sqrt (by norm_num)
  have h0 : r ≠ 0 := by positivity
  have E (k : ℕ) : a (k + 1) = (9 + 594 / r) * ((67 + r) / 2) ^ k + (9 - 594 / r) * ((67 - r) / 2) ^ k := by
    norm_num [a, RR, SS, lamb, delt, dd, aa, bb, cc, lucR, fibR, Nat.fib_add_two]
    rw [show 2 * ((67 + r) * (1 / 2)) - 46 - 21 = r by ring]; field_simp; ring
  refine ⟨?_, ?_⟩
  · rw [show 1 = 0 + 1 from rfl, E]; ring
  · rw [show 2 = 1 + 1 from rfl, E]; field_simp; ring

def cnt {α : Type*} [DecidableEq α] (E : Finset (Sym2 α)) (V : Finset α) (t : α → Bool) : ℕ :=
  (E.powerset.filter fun S => ∀ v ∈ V, t v = true ∨ ∃ e ∈ S, v ∈ e).card

section gen
variable {α : Type*} [DecidableEq α]

lemma cnt_congr {E : Finset (Sym2 α)} {V : Finset α} {t t' : α → Bool}
    (h : ∀ v ∈ V, t v = t' v) : cnt E V t = cnt E V t' := by
  unfold cnt; congr 1; apply Finset.filter_congr; intro S _
  exact forall₂_congr fun v hv => by rw [h v hv]

lemma cnt_empty (V : Finset α) (t : α → Bool) :
    cnt (∅ : Finset (Sym2 α)) V t = if ∀ v ∈ V, t v = true then 1 else 0 := by
  unfold cnt; rw [Finset.powerset_empty, Finset.filter_singleton]
  by_cases h : ∀ v ∈ V, t v = true
  · rw [if_pos (fun v hv => Or.inl (h v hv)), if_pos h]; rfl
  · rw [if_neg, if_neg h]; · rfl
    simpa using h

lemma cnt_insert {E : Finset (Sym2 α)} {V : Finset α} {t : α → Bool} {e : Sym2 α} (he : e ∉ E) :
    cnt (insert e E) V t = cnt E V t + cnt E V (fun v => t v || decide (v ∈ e)) := by
  unfold cnt
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_powerset_insert he]
  congr 1
  refine Finset.sum_congr rfl fun S _ => if_congr ?_ rfl rfl
  simp only [Finset.mem_insert, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro H v hv; rcases H v hv with h | ⟨e', h1, h2⟩
    · exact Or.inl (Or.inl h)
    · rcases h1 with rfl | h1
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨e', h1, h2⟩
  · intro H v hv; rcases H v hv with (h | h) | ⟨e', h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨e, Or.inl rfl, h⟩
    · exact Or.inr ⟨e', Or.inr h1, h2⟩

lemma cnt_insert_pair {E : Finset (Sym2 α)} {V : Finset α} {t : α → Bool} {a b : α}
    (he : s(a, b) ∉ E) :
    cnt (insert s(a, b) E) V t = cnt E V t + cnt E V (fun v => t v || (decide (v = a) || decide (v = b))) := by
  rw [cnt_insert he]; congr 1; apply cnt_congr; intro v _; simp [Sym2.mem_iff]

lemma cnt_avoid (E : Finset (Sym2 α)) (V₁ V₂ : Finset α) (t : α → Bool)
    (h : ∀ e ∈ E, ∀ v ∈ V₁, v ∉ e) :
    cnt E (V₁ ∪ V₂) t = cnt (∅ : Finset (Sym2 α)) V₁ t * cnt E V₂ t := by
  rw [cnt_empty]
  split_ifs with h1
  · rw [one_mul]; unfold cnt; congr 1; apply Finset.filter_congr; intro S _
    simp only [Finset.mem_union]
    exact ⟨fun H v hv => H v (Or.inr hv), fun H v hv => hv.elim (fun hv => Or.inl (h1 v hv)) (H v)⟩
  · rw [zero_mul]; unfold cnt; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS H; push Not at h1; obtain ⟨v, hv, hf⟩ := h1
    rcases H v (Finset.mem_union_left _ hv) with h2 | ⟨e, he, hve⟩
    · simp_all
    · exact h e (Finset.mem_powerset.1 hS he) v hv hve

lemma cnt_union (E₁ E₂ : Finset (Sym2 α)) (V₁ V₂ : Finset α) (t : α → Bool)
    (hE : Disjoint E₁ E₂) (h₁ : ∀ e ∈ E₁, ∀ v ∈ V₂, v ∉ e) (h₂ : ∀ e ∈ E₂, ∀ v ∈ V₁, v ∉ e) :
    cnt (E₁ ∪ E₂) (V₁ ∪ V₂) t = cnt E₁ V₁ t * cnt E₂ V₂ t := by
  induction E₁ using Finset.induction_on generalizing t with
  | empty => rw [Finset.empty_union]; exact cnt_avoid E₂ V₁ V₂ t h₂
  | insert e E ha ih =>
    have hd : Disjoint E E₂ := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hE
    have he2 : e ∉ E₂ := Finset.disjoint_left.1 hE (Finset.mem_insert_self _ _)
    have h₁' : ∀ e ∈ E, ∀ v ∈ V₂, v ∉ e := fun e' he' => h₁ e' (Finset.mem_insert_of_mem he')
    rw [Finset.insert_union, cnt_insert (by simp [ha, he2]), cnt_insert ha, ih t hd h₁', ih _ hd h₁',
      add_mul]
    congr 2; apply cnt_congr; intro v hv
    have := h₁ e (Finset.mem_insert_self _ _) v hv
    simp [this]

def symEmb {β : Type*} (f : α ↪ β) : Sym2 α ↪ Sym2 β := ⟨Sym2.map f, Sym2.map.injective f.injective⟩

lemma cnt_map {β : Type*} [DecidableEq β] (f : α ↪ β) (E : Finset (Sym2 α)) (V : Finset α)
    (t : β → Bool) : cnt (E.map (symEmb f)) (V.map f) t = cnt E V (t ∘ f) := by
  induction E using Finset.induction_on generalizing t with
  | empty => simp [cnt_empty]
  | insert e E ha ih =>
    rw [Finset.map_insert, cnt_insert (by simpa using ha), cnt_insert ha, ih, ih]
    congr 1; apply cnt_congr; intro v _
    simp [symEmb, Sym2.mem_map, f.injective.eq_iff]
end gen


def hexE : Finset (Sym2 ℕ) := {s(0,1), s(1,2), s(2,3), s(3,4), s(4,5), s(5,0)}
def sh : ℕ ↪ ℕ := ⟨(· + 7), add_left_injective 7⟩

def EE : ℕ → Finset (Sym2 ℕ)
  | 0 => ∅
  | 1 => hexE
  | (k+2) => insert s(3,6) (insert s(6,7) (hexE ∪ (EE (k+1)).map (symEmb sh)))

lemma mem_map_sh (E : Finset (Sym2 ℕ)) (u v : ℕ) :
    s(u, v) ∈ E.map (symEmb sh) ↔ 7 ≤ u ∧ 7 ≤ v ∧ s(u - 7, v - 7) ∈ E := by
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨z, hz, h⟩
    revert hz h
    refine Sym2.inductionOn z ?_
    intro a b hz h
    simp only [symEmb, sh, Function.Embedding.coeFn_mk, Sym2.map_pair_eq, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using hz
    · simp only [Nat.add_sub_cancel, le_add_iff_nonneg_left, zero_le, true_and]
      rwa [Sym2.eq_swap]
  · rintro ⟨hu, hv, h⟩
    exact ⟨_, h, by simp only [symEmb, sh, Function.Embedding.coeFn_mk, Sym2.map_pair_eq]; congr 1 <;> omega⟩


lemma chainRel_sub (u v : ℕ) (hu : 7 ≤ u) (hv : 7 ≤ v) : chainRel (u - 7) (v - 7) ↔ chainRel u v := by
  unfold chainRel hexRel pathRel; omega

lemma hexE_lt : ∀ e ∈ hexE, ∀ x ∈ e, x < 6 := by
  intro e he x hx
  simp only [hexE, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hx <;> omega

lemma mem_EE (k u v : ℕ) : s(u, v) ∈ EE (k + 1) ↔
    u < 7 * k + 6 ∧ v < 7 * k + 6 ∧ u ≠ v ∧ (chainRel u v ∨ chainRel v u) := by
  induction k generalizing u v with
  | zero =>
    show s(u, v) ∈ hexE ↔ _
    by_cases h : u < 6 ∧ v < 6
    · obtain ⟨hu, hv⟩ := h; interval_cases u <;> interval_cases v <;> decide
    · constructor
      · intro hm
        exact absurd ⟨hexE_lt _ hm u (Sym2.mem_mk_left _ _), hexE_lt _ hm v (Sym2.mem_mk_right _ _)⟩ h
      · intro hr; exact absurd ⟨by omega, by omega⟩ h
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 from rfl, EE]
    simp only [Finset.mem_insert, Finset.mem_union, mem_map_sh, ih]
    by_cases hb : u ≤ 7 ∧ v ≤ 7
    · obtain ⟨hu, hv⟩ := hb
      interval_cases u <;> interval_cases v <;> simp [chainRel, hexRel, pathRel, hexE] <;> omega
    by_cases ha : 7 ≤ u ∧ 7 ≤ v
    · obtain ⟨hu, hv⟩ := ha
      have h1 : ¬ s(u, v) = s(3, 6) := by simp only [Sym2.eq_iff]; omega
      have h2 : ¬ s(u, v) = s(6, 7) := by simp only [Sym2.eq_iff]; omega
      have h3 : s(u, v) ∉ hexE := fun hm => by have := hexE_lt _ hm u (Sym2.mem_mk_left _ _); omega
      simp only [h1, h2, h3, false_or, hu, hv, true_and, chainRel_sub u v hu hv, chainRel_sub v u hv hu]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by omega, by omega, by omega, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by omega, by omega, by omega, h4⟩
    · have h1 : ¬ s(u, v) = s(3, 6) := by simp only [Sym2.eq_iff]; omega
      have h2 : ¬ s(u, v) = s(6, 7) := by simp only [Sym2.eq_iff]; omega
      have h3 : s(u, v) ∉ hexE := fun hm => by
        have := hexE_lt _ hm u (Sym2.mem_mk_left _ _)
        have := hexE_lt _ hm v (Sym2.mem_mk_right _ _); omega
      simp only [h1, h2, h3, false_or]
      constructor
      · rintro ⟨hu, hv, -⟩; omega
      · rintro ⟨-, -, -, h4⟩; exfalso; unfold chainRel hexRel pathRel at h4; omega

lemma map_ge (E : Finset (Sym2 ℕ)) : ∀ e ∈ E.map (symEmb sh), ∀ x ∈ e, 7 ≤ x := by
  intro e he x hx
  obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 he
  obtain ⟨y, -, rfl⟩ := Sym2.mem_map.1 hx
  simp [sh]

lemma range_split (k : ℕ) :
    Finset.range (7 * (k + 1) + 6) = Finset.range 7 ∪ (Finset.range (7 * k + 6)).map sh := by
  ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_map, sh,
    Function.Embedding.coeFn_mk]
  constructor
  · intro h; by_cases hx : x < 7
    · exact Or.inl hx
    · exact Or.inr ⟨x - 7, by omega, by omega⟩
  · rintro (h | ⟨y, hy, rfl⟩) <;> omega

lemma split (k : ℕ) (t : ℕ → Bool) :
    cnt (hexE ∪ (EE (k + 1)).map (symEmb sh)) (Finset.range (7 * (k + 1) + 6)) t =
      cnt hexE (Finset.range 7) t * cnt (EE (k + 1)) (Finset.range (7 * k + 6)) (t ∘ sh) := by
  rw [range_split, cnt_union, cnt_map]
  · refine Finset.disjoint_left.2 fun e h1 h2 => ?_
    revert h1 h2; refine Sym2.inductionOn e fun a b h1 h2 => ?_
    have := hexE_lt _ h1 a (Sym2.mem_mk_left _ _)
    have := map_ge _ _ h2 a (Sym2.mem_mk_left _ _)
    omega
  · intro e he v hv hve
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hv
    have := hexE_lt _ he _ hve
    simp [sh] at this; omega
  · intro e he v hv hve
    have := map_ge _ _ he v hve
    simp at hv; omega

def X (k : ℕ) (b : Bool) : ℕ := cnt (EE (k + 1)) (Finset.range (7 * k + 6)) (fun v => b && decide (v = 0))

lemma shift_X (k : ℕ) (t : ℕ → Bool) (c : Bool) (h : ∀ v, t (v + 7) = (c && decide (v = 0))) :
    cnt (EE (k + 1)) (Finset.range (7 * k + 6)) (t ∘ sh) = X k c :=
  cnt_congr fun v _ => h v

lemma step (k : ℕ) (b : Bool) : X (k + 1) b =
    cnt hexE (Finset.range 7) (fun v => b && decide (v = 0)) * X k false
    + cnt hexE (Finset.range 7) (fun v => (b && decide (v = 0)) || (decide (v = 6) || decide (v = 7))) * X k true
    + (cnt hexE (Finset.range 7) (fun v => (b && decide (v = 0)) || (decide (v = 3) || decide (v = 6))) * X k false
    + cnt hexE (Finset.range 7) (fun v => (b && decide (v = 0)) || (decide (v = 3) || decide (v = 6))
        || (decide (v = 6) || decide (v = 7))) * X k true) := by
  have h67 : s(6, 7) ∉ hexE ∪ (EE (k + 1)).map (symEmb sh) := by
    rw [Finset.mem_union, mem_map_sh]; simp [hexE]
  have h36 : s(3, 6) ∉ insert s(6, 7) (hexE ∪ (EE (k + 1)).map (symEmb sh)) := by
    rw [Finset.mem_insert, Finset.mem_union, mem_map_sh]; simp [hexE]
  unfold X
  rw [show EE (k + 1 + 1) = insert s(3, 6) (insert s(6, 7) (hexE ∪ (EE (k + 1)).map (symEmb sh)))
    from rfl, cnt_insert_pair h36, cnt_insert_pair h67, cnt_insert_pair h67, split, split, split,
    split, shift_X _ _ false, shift_X _ _ true, shift_X _ _ false, shift_X _ _ true]
  all_goals try rfl
  all_goals intro v; cases b <;> simp

lemma X_succ (k : ℕ) : X (k + 1) false = 21 * X k false + 39 * X k true ∧
    X (k + 1) true = 25 * X k false + 46 * X k true := by
  rw [step, step]
  have e1 : cnt hexE (Finset.range 7) (fun v => false && decide (v = 0)) = 0 := by decide
  have e2 : cnt hexE (Finset.range 7) (fun v => (false && decide (v = 0)) || (decide (v = 6) || decide (v = 7))) = 18 := by decide
  have e3 : cnt hexE (Finset.range 7) (fun v => (false && decide (v = 0)) || (decide (v = 3) || decide (v = 6))) = 21 := by decide
  have e4 : cnt hexE (Finset.range 7) (fun v => (false && decide (v = 0)) || (decide (v = 3) || decide (v = 6))
        || (decide (v = 6) || decide (v = 7))) = 21 := by decide
  have f1 : cnt hexE (Finset.range 7) (fun v => true && decide (v = 0)) = 0 := by decide
  have f2 : cnt hexE (Finset.range 7) (fun v => (true && decide (v = 0)) || (decide (v = 6) || decide (v = 7))) = 21 := by decide
  have f3 : cnt hexE (Finset.range 7) (fun v => (true && decide (v = 0)) || (decide (v = 3) || decide (v = 6))) = 25 := by decide
  have f4 : cnt hexE (Finset.range 7) (fun v => (true && decide (v = 0)) || (decide (v = 3) || decide (v = 6))
        || (decide (v = 6) || decide (v = 7))) = 25 := by decide
  rw [e1, e2, e3, e4, f1, f2, f3, f4]; constructor <;> ring

lemma X_zero : X 0 false = 18 ∧ X 0 true = 21 := by
  constructor <;> decide

lemma X_rec (k : ℕ) : X (k + 2) false = 67 * X (k + 1) false + 9 * X k false := by
  have h1 := (X_succ (k + 1)).1; have h2 := X_succ k
  rw [show k + 2 = k + 1 + 1 from rfl, h1, h2.1, h2.2]; ring

lemma edges_map (j : ℕ) :
    (chainGraph (j + 1)).edgeFinset.map (symEmb Fin.valEmbedding) = EE (j + 1) := by
  ext z
  refine Sym2.inductionOn z fun u v => ?_
  rw [mem_EE]
  simp only [Finset.mem_map, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨w, hw, hwz⟩
    revert hw hwz
    refine Sym2.inductionOn w fun x y hw hwz => ?_
    rw [SimpleGraph.mem_edgeSet, chainGraph, SimpleGraph.fromRel_adj] at hw
    simp only [symEmb, Function.Embedding.coeFn_mk, Sym2.map_mk, Fin.valEmbedding_apply,
      Sym2.eq_iff] at hwz
    have hx := x.isLt; have hy := y.isLt
    rcases hwz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by omega, by omega, fun h => hw.1 (Fin.ext h), hw.2⟩
    · exact ⟨by omega, by omega, fun h => hw.1 (Fin.ext h.symm), hw.2.symm⟩
  · rintro ⟨hu, hv, hne, hr⟩
    refine ⟨s(⟨u, by omega⟩, ⟨v, by omega⟩), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeSet, chainGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => hne (congrArg Fin.val h), hr⟩
    · simp [symEmb]

lemma univ_map (j : ℕ) :
    (Finset.univ : Finset (Fin (7 * (j + 1) - 1))).map Fin.valEmbedding = Finset.range (7 * j + 6) := by
  ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨y, rfl⟩; have := y.isLt; omega
  · intro h; exact ⟨⟨x, by omega⟩, rfl⟩

lemma card_eq_X (j : ℕ) : (edgeCovers (j + 1)).card = X j false := by
  have h1 : (edgeCovers (j + 1)).card =
      cnt (chainGraph (j + 1)).edgeFinset Finset.univ (fun _ => false) := by
    unfold edgeCovers cnt; congr 1; ext S; simp
  rw [h1, show (fun _ : Fin (7 * (j + 1) - 1) => false) = (fun _ : ℕ => false) ∘ Fin.valEmbedding
    from rfl, ← cnt_map, edges_map, univ_map]
  unfold X; apply cnt_congr; intro v _; simp

lemma X_one : X 1 false = 1197 := by
  rw [(X_succ 0).1, X_zero.1, X_zero.2]

end OMA.P152933c2

open OMA.P152933c2 OMA.S_oeis_a152933_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a152933_c2.main := by
  have hi := part_i
  have hA : ∀ j : ℕ, ((edgeCovers (j + 1)).card : ℝ) = a (j + 1) ∧
      ((edgeCovers (j + 2)).card : ℝ) = a (j + 2) := by
    intro j
    induction j with
    | zero =>
      rw [card_eq_X, card_eq_X, X_zero.1, X_one, a_one_two.1, a_one_two.2]; norm_num
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [show j + 1 + 2 = j + 3 from rfl, card_eq_X, show j + 2 = j + 1 + 1 from rfl,
        show j + 1 + 1 + 1 = (j + 1) + 2 from rfl, X_rec, hi.1 (j + 3) (by omega)]
      rw [← card_eq_X, ← card_eq_X]
      push_cast
      rw [← ih.1, ← ih.2]
  refine ⟨hi, fun k hk => ?_, ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (hA j).1
  · rw [card_eq_X, X_zero.1]
  · rw [card_eq_X, X_one]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show j + 3 - 1 = j + 2 from rfl, show j + 3 - 2 = j + 1 from rfl,
      show j + 3 = (j + 1) + 2 from rfl, card_eq_X, X_rec, ← card_eq_X, ← card_eq_X]
