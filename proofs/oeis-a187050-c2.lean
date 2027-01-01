import OMAStatements.S_oeis_a187050_c2
import Mathlib

/-!
Proof of oeis-a187050-c2.

Credit: the namespace `Parent` (from `insertSpan` to `series_of_recurrence`, and `parent_main`)
is the earlier edition's proof on main of the theorem of statement oeis-a187050 (formalization
credit @physbuzz), copied with only the namespace changed and its access modifiers dropped; it
gives conjunct (i), the multiplicity certificates and Hardin's quadratic for `term`.
The rest is new.

Outline of (ii): the depth-first enumeration `shapes` is rewritten as a sum over the 8^5 words of
direction indices (`walks`, `walkFrom`, `term_eq`); a word gives a relative walk `rpos w`, and the
enumeration keeps it exactly when `rpos w` is injective (`walkFrom5`). On the board, a tour is
sorted by the word of its moves (`word`); the tours with a given word are the translates of
`rpos w` that stay on the board, one for each admissible starting square (`fiber_card`), and
the admissible starting squares are counted coordinate by coordinate (`card_one_coord`), which
gives the earlier edition's `placements` of the bounding box (`fitsL_eq`).
-/

namespace OMA.P_oeis_a187050_c2.Parent
open OMA.S_oeis_a187050_c2

abbrev Span := ℕ × ℕ
abbrev Entry := Span × ℕ

def insertSpan (s : Span) : List Entry → List Entry
  | [] => [(s,1)]
  | (p,k)::rest =>
    if p=s then (p,k+1)::rest
    else if 11*s.1+s.2 < 11*p.1+p.2 then (s,1)::(p,k)::rest
    else (p,k)::insertSpan s rest

def value (f : Span → ℕ) (entries : List Entry) :=
  (entries.map (fun e => e.2*f e.1)).sum

theorem value_insert (f : Span → ℕ) (s : Span) (xs : List Entry) :
    value f (insertSpan s xs) = f s + value f xs := by
  induction xs with
  | nil => simp [value,insertSpan]
  | cons e xs ih =>
    obtain ⟨p,k⟩ := e
    by_cases h : p=s
    · subst p
      simp [insertSpan,value,add_mul]
      omega
    · by_cases order : 11*s.1+s.2 < 11*p.1+p.2
      · simp [insertSpan,h,order,value]
      · simp only [insertSpan,if_neg h,if_neg order,value,List.map_cons,List.sum_cons] at *
        omega

theorem value_fold (f : Span → ℕ) (xs : List Span) (entries : List Entry) :
    value f (xs.foldl (fun a s => insertSpan s a) entries) =
      (xs.map f).sum + value f entries := by
  induction xs generalizing entries with
  | nil => simp
  | cons s xs ih =>
    rw [List.foldl_cons,ih,value_insert]
    simp [add_assoc,add_left_comm,add_comm]

def tally (xs : List Span) : List Entry :=
  xs.foldl (fun a s => insertSpan s a) []

theorem tally_value (f : Span → ℕ) (xs : List Span) :
    (xs.map f).sum = value f (tally xs) := by
  rw [tally,value_fold]
  simp [value]


def shortMoves : List Entry :=
  [((1,5),2), ((2,3),12), ((2,4),60), ((2,5),54), ((2,6),46), ((2,7),22), ((2,8),8), ((2,9),2), ((3,3),68), ((3,4),210), ((3,5),200), ((3,6),138), ((3,7),80), ((3,8),26), ((3,9),2), ((4,4),138), ((4,5),232), ((4,6),172), ((4,7),98), ((4,8),46), ((4,9),10), ((5,5),84), ((5,6),112), ((5,7),76), ((5,8),34), ((5,9),6), ((6,6),33), ((6,7),38), ((6,8),22), ((6,9),6), ((7,7),12), ((7,8),12), ((7,9),2), ((8,8),5), ((8,9),2), ((9,9),1)]

def longMoves : List Entry :=
  [((2,3),8), ((2,4),30), ((2,5),18), ((2,6),28), ((2,7),10), ((2,8),14), ((2,9),2), ((2,10),2), ((3,3),38), ((3,4),122), ((3,5),154), ((3,6),106), ((3,7),92), ((3,8),34), ((3,9),20), ((4,4),122), ((4,5),200), ((4,6),200), ((4,7),94), ((4,8),82), ((4,9),26), ((4,10),12), ((5,5),121), ((5,6),112), ((5,7),132), ((5,8),34), ((5,9),40), ((6,6),71), ((6,7),34), ((6,8),60), ((6,9),10), ((6,10),12), ((7,7),29), ((7,8),8), ((7,9),20), ((8,8),9), ((8,9),2), ((8,10),4), ((9,9),4), ((10,10),1)]

set_option maxRecDepth 30000 in
theorem cert0 : tally (shapes 4 (-1,-1) [(-1,-1),0]) = shortMoves := by decide +kernel
set_option maxRecDepth 30000 in
theorem cert1 : tally (shapes 4 (-1,1) [(-1,1),0]) = shortMoves := by decide +kernel
set_option maxRecDepth 30000 in
theorem cert2 : tally (shapes 4 (1,-1) [(1,-1),0]) = shortMoves := by decide +kernel
set_option maxRecDepth 30000 in
theorem cert3 : tally (shapes 4 (1,1) [(1,1),0]) = shortMoves := by decide +kernel
set_option maxRecDepth 30000 in
theorem cert4 : tally (shapes 4 (-2,-2) [(-2,-2),0]) = longMoves := by decide +kernel
set_option maxRecDepth 30000 in
theorem cert5 : tally (shapes 4 (-2,2) [(-2,2),0]) = longMoves := by decide +kernel
set_option maxRecDepth 30000 in
theorem cert6 : tally (shapes 4 (2,-2) [(2,-2),0]) = longMoves := by decide +kernel
set_option maxRecDepth 30000 in
theorem cert7 : tally (shapes 4 (2,2) [(2,2),0]) = longMoves := by decide +kernel


theorem first_layer (f : Point → List Point → List Span) :
  directions.flatMap (fun d => let q := (0:Point)+d; if q ∈ [0] then [] else f q [q,0]) =
    f (-1,-1) [(-1,-1),0] ++
    f (-1,1) [(-1,1),0] ++
    f (1,-1) [(1,-1),0] ++
    f (1,1) [(1,1),0] ++
    f (-2,-2) [(-2,-2),0] ++
    f (-2,2) [(-2,2),0] ++
    f (2,-2) [(2,-2),0] ++
    f (2,2) [(2,2),0] ++ [] := by
  simp only [directions,List.flatMap_cons,List.flatMap_nil,zero_add,List.mem_singleton]
  norm_num

theorem split_shapes : shapes 5 0 [0] =
  shapes 4 (-1,-1) [(-1,-1),0] ++
  shapes 4 (-1,1) [(-1,1),0] ++
  shapes 4 (1,-1) [(1,-1),0] ++
  shapes 4 (1,1) [(1,1),0] ++
  shapes 4 (-2,-2) [(-2,-2),0] ++
  shapes 4 (-2,2) [(-2,2),0] ++
  shapes 4 (2,-2) [(2,-2),0] ++
  shapes 4 (2,2) [(2,2),0] ++ [] := first_layer (shapes 4)

theorem count (n : ℕ) :
    term n = 4*(value (placements n) shortMoves + value (placements n) longMoves) := by
  rw [term,split_shapes]
  simp only [List.map_append,List.sum_append,List.map_nil,List.sum_nil,add_zero]
  rw [tally_value _ (shapes 4 (-1,-1) [(-1,-1),0]),cert0]
  rw [tally_value _ (shapes 4 (-1,1) [(-1,1),0]),cert1]
  rw [tally_value _ (shapes 4 (1,-1) [(1,-1),0]),cert2]
  rw [tally_value _ (shapes 4 (1,1) [(1,1),0]),cert3]
  rw [tally_value _ (shapes 4 (-2,-2) [(-2,-2),0]),cert4]
  rw [tally_value _ (shapes 4 (-2,2) [(-2,2),0]),cert5]
  rw [tally_value _ (shapes 4 (2,-2) [(2,-2),0]),cert6]
  rw [tally_value _ (shapes 4 (2,2) [(2,2),0]),cert7]
  ring

theorem quadratic (n : ℕ) (hn : 10 ≤ n) :
    (term n : ℤ) = 16752*(n:ℤ)^2-163720*n+397436 := by
  rw [count]
  simp only [value,shortMoves,longMoves,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,placements]
  simp (disch := omega) only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
  ring

theorem recur_shift (k : ℕ) (hk : 9 ≤ k) :
    (term (k+3+1):ℤ) + 3*term (k+1+1) = 3*term (k+2+1) + term (k+1) := by
  rw [quadratic _ (by omega),quadratic _ (by omega),quadratic _ (by omega),quadratic _ (by omega)]
  push_cast
  ring

theorem smallValues (n : Fin 12) : term (n.val+1) = (![0,0,0,584,6952,29500,79088,162320,281320,435436,623508,845084] : Fin 12 → ℕ) n := by
  rw [count]
  revert n
  decide +kernel


open PowerSeries in
theorem series_of_recurrence (a : ℕ → ℕ)
    (initial : ∀ n : Fin 12, a n.val = (![0,0,0,584,6952,29500,79088,162320,281320,435436,623508,845084] : Fin 12 → ℕ) n)
    (rec : ∀ n ≥ 9, (a (n+3):ℤ) + 3*a (n+1) = 3*a (n+2) + a n) :
    PowerSeries.mk (fun k => (a k : ℤ)) * (1-X)^3 = 4*X^3*(146+1300*X+2599*X^2+2715*X^3+1651*X^4+531*X^5-163*X^6-290*X^7-113*X^8) := by
  let F := PowerSeries.mk (fun n => (a n:ℤ))
  change F*_ = _
  have left : F*(1-X)^3 = F-(3:ℤ) • (F*X^1)+(3:ℤ) • (F*X^2)-F*X^3 := by
    simp only [zsmul_eq_mul,Int.cast_ofNat]; ring
  have right : (4*X^3*(146+1300*X+2599*X^2+2715*X^3+1651*X^4+531*X^5-163*X^6-290*X^7-113*X^8) : PowerSeries ℤ) = (584:ℤ) • X^3 + (5200:ℤ) • X^4 + (10396:ℤ) • X^5 + (10860:ℤ) • X^6 + (6604:ℤ) • X^7 + (2124:ℤ) • X^8 - (652:ℤ) • X^9 - (1160:ℤ) • X^10 - (452:ℤ) • X^11 := by
    simp only [zsmul_eq_mul,Int.cast_ofNat]; ring
  rw [left,right]
  apply PowerSeries.ext
  intro n
  simp only [map_add,map_sub,map_zsmul]
  simp only [coeff_X_pow,coeff_mul_X_pow',F,coeff_mk,zsmul_eq_mul,Int.cast_id]
  by_cases hn : n ≤ 11
  · have h0 : a 0 = 0 := initial 0
    have h1 : a 1 = 0 := initial 1
    have h2 : a 2 = 0 := initial 2
    have h3 : a 3 = 584 := initial 3
    have h4 : a 4 = 6952 := initial 4
    have h5 : a 5 = 29500 := initial 5
    have h6 : a 6 = 79088 := initial 6
    have h7 : a 7 = 162320 := initial 7
    have h8 : a 8 = 281320 := initial 8
    have h9 : a 9 = 435436 := initial 9
    have h10 : a 10 = 623508 := initial 10
    have h11 : a 11 = 845084 := initial 11
    interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  · have h := rec (n-3) (by omega)
    rw [show n-3+3=n by omega,show n-3+1=n-2 by omega,show n-3+2=n-1 by omega] at h
    simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega),
      if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 7 by omega), if_neg (show n ≠ 8 by omega), if_neg (show n ≠ 9 by omega), if_neg (show n ≠ 10 by omega), if_neg (show n ≠ 11 by omega),
      mul_zero,add_zero,sub_zero]
    linarith only [h]

open PowerSeries in
theorem parent_main :
    (PowerSeries.mk (fun k => (term (k+1) : ℤ)) * (1-X)^3 =
      4*X^3*(146 + 1300*X + 2599*X^2 + 2715*X^3 + 1651*X^4 +
        531*X^5 - 163*X^6 - 290*X^7 - 113*X^8)) ∧
    ∀ n > 12, (term n : ℤ) = 3*(term (n-1) : ℤ) - 3*(term (n-2) : ℤ) + term (n-3) := by
  refine ⟨series_of_recurrence (fun k => term (k+1)) smallValues recur_shift,?_⟩
  intro n hn
  have e := recur_shift (n-4) (by omega)
  rw [show n-4+3+1=n by omega,show n-4+2+1=n-1 by omega,
    show n-4+1+1=n-2 by omega,show n-4+1=n-3 by omega] at e
  linarith only [e]

end OMA.P_oeis_a187050_c2.Parent

namespace OMA.P_oeis_a187050_c2
open OMA.S_oeis_a187050_c2

/-- The eight directions, indexed in the order of `directions`. -/
def dv : Fin 8 → Point := ![(-1,-1),(-1,1),(1,-1),(1,1),(-2,-2),(-2,2),(2,-2),(2,2)]

lemma dv_injective : Function.Injective dv := by decide

lemma mem_directions (v : Point) : v ∈ directions ↔ ∃ i, dv i = v := by
  simp only [directions, List.mem_cons, List.not_mem_nil, or_false, Fin.exists_fin_succ,
    Fin.exists_fin_zero, dv]
  simp [eq_comm]

/-- The depth-first enumeration of the earlier edition, keeping the final list of points. -/
def walks : ℕ → Point → List Point → List (List Point)
  | 0, _, seen => [seen]
  | k+1, p, seen => directions.flatMap fun d =>
    let q := p+d
    if q ∈ seen then [] else walks k q (q::seen)

def shapeOf (seen : List Point) : ℕ × ℕ :=
  (min (extent (seen.map Prod.fst)) (extent (seen.map Prod.snd)),
    max (extent (seen.map Prod.fst)) (extent (seen.map Prod.snd)))

lemma shapes_eq (k : ℕ) (p : Point) (seen : List Point) :
    shapes k p seen = (walks k p seen).map shapeOf := by
  induction k generalizing p seen with
  | zero => rfl
  | succ k ih =>
    simp only [shapes, walks, List.map_flatMap]
    congr 1
    funext d
    split_ifs
    · rfl
    · exact ih _ _

/-- The same walk, driven by a word of direction indices. -/
def walkFrom : (k : ℕ) → Point → List Point → (Fin k → Fin 8) → Option (List Point)
  | 0, _, seen, _ => some seen
  | k+1, p, seen, w =>
    if p + dv (w 0) ∈ seen then none
    else walkFrom k (p + dv (w 0)) ((p + dv (w 0)) :: seen) (Fin.tail w)

def optVal (f : List Point → ℕ) : Option (List Point) → ℕ
  | none => 0
  | some s => f s

lemma sum_cons_fun (k : ℕ) (g : (Fin (k+1) → Fin 8) → ℕ) :
    ∑ w, g w = ∑ i : Fin 8, ∑ w' : Fin k → Fin 8, g (Fin.cons i w') := by
  rw [← (Fin.consEquiv (fun _ => Fin 8)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma walks_sum (f : List Point → ℕ) (k : ℕ) (p : Point) (seen : List Point) :
    ((walks k p seen).map f).sum = ∑ w : Fin k → Fin 8, optVal f (walkFrom k p seen w) := by
  induction k generalizing p seen with
  | zero => simp [walks, walkFrom, optVal]
  | succ k ih =>
    rw [sum_cons_fun]
    have hw : ∀ (i : Fin 8) (w' : Fin k → Fin 8), walkFrom (k+1) p seen (Fin.cons i w') =
        if p + dv i ∈ seen then none else walkFrom k (p + dv i) ((p + dv i) :: seen) w' := by
      intro i w'
      simp only [walkFrom, Fin.cons_zero, Fin.tail_cons]
    simp only [hw]
    have hd : ∀ i : Fin 8, (((if p + dv i ∈ seen then [] else walks k (p + dv i) ((p + dv i) :: seen)).map f).sum)
        = ∑ w' : Fin k → Fin 8, optVal f (if p + dv i ∈ seen then none else walkFrom k (p + dv i) ((p + dv i) :: seen) w') := by
      intro i
      split_ifs
      · simp [optVal]
      · exact ih _ _
    rw [← Finset.sum_congr rfl (fun i _ => hd i)]
    simp only [walks, directions, List.flatMap_cons, List.flatMap_nil, List.map_append, List.sum_append,
      Fin.sum_univ_eight, dv, List.append_nil]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [add_assoc]
    congr 1

lemma term_eq (n : ℕ) :
    term n = ∑ w : Fin 5 → Fin 8, optVal (fun S => placements n (shapeOf S)) (walkFrom 5 0 [0] w) := by
  rw [term, shapes_eq, List.map_map]
  exact walks_sum _ 5 0 [0]

end OMA.P_oeis_a187050_c2

namespace OMA.P_oeis_a187050_c2
open OMA.S_oeis_a187050_c2

/-! ## Counting placements: one coordinate at a time -/

lemma le_foldl_min (lo c : ℤ) (l : List ℤ) :
    lo ≤ l.foldl min c ↔ lo ≤ c ∧ ∀ a ∈ l, lo ≤ a := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, le_min_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

lemma foldl_max_lt (hi c : ℤ) (l : List ℤ) :
    l.foldl max c < hi ↔ c < hi ∧ ∀ a ∈ l, a < hi := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, max_lt_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

lemma card_fin_Ico (n a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter (fun x : Fin n => a ≤ (x : ℕ) ∧ (x : ℕ) < b)).card = b - a := by
  rw [← Finset.card_map Fin.valEmbedding, ← Nat.card_Ico]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_Ico]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, by omega⟩, hx, rfl⟩

lemma card_one_coord (n : ℕ) (l : List ℤ) :
    (Finset.univ.filter (fun x : Fin n => ∀ a ∈ l, 0 ≤ ((x : ℕ) : ℤ) + a ∧ ((x : ℕ) : ℤ) + a < n)).card
      = n - extent l := by
  set m := l.foldl min 0 with hm
  set M := l.foldl max 0 with hM
  have hm0 : m ≤ 0 := ((le_foldl_min m 0 l).1 le_rfl).1
  have hml : ∀ a ∈ l, m ≤ a := ((le_foldl_min m 0 l).1 le_rfl).2
  have hM0 : 0 ≤ M := by
    by_contra h
    have := ((foldl_max_lt 0 0 l).1 (by omega)).1
    omega
  have hMl : ∀ a ∈ l, a ≤ M := by
    intro a ha
    by_contra h
    have := ((foldl_max_lt (M + 1) 0 l).1 (by omega)).2 a ha
    omega
  have key : ∀ x : Fin n, (∀ a ∈ l, 0 ≤ ((x : ℕ) : ℤ) + a ∧ ((x : ℕ) : ℤ) + a < n) ↔
      ((-m).toNat ≤ (x : ℕ) ∧ (x : ℕ) < (n - M).toNat) := by
    intro x
    have hx := x.isLt
    constructor
    · intro h
      have h1 : -((x : ℕ) : ℤ) ≤ m := (le_foldl_min _ 0 l).2 ⟨by omega, fun a ha => by linarith [(h a ha).1]⟩
      have h2 : M < n - ((x : ℕ) : ℤ) :=
        (foldl_max_lt _ 0 l).2 ⟨by omega, fun a ha => by linarith [(h a ha).2]⟩
      omega
    · rintro ⟨h1, h2⟩ a ha
      have := hml a ha
      have := hMl a ha
      omega
  rw [Finset.filter_congr (fun x _ => key x), card_fin_Ico n _ _ (by omega)]
  unfold extent
  rw [← hm, ← hM]
  omega

/-! ## The board -/

/-- Integer coordinates of a square. -/
def coords {n : ℕ} (s : Fin n × Fin n) : Point := (((s.1 : ℕ) : ℤ), ((s.2 : ℕ) : ℤ))

def InBoard (n : ℕ) (v : Point) : Prop := 0 ≤ v.1 ∧ v.1 < n ∧ 0 ≤ v.2 ∧ v.2 < n

instance (n : ℕ) (v : Point) : Decidable (InBoard n v) := by unfold InBoard; infer_instance

/-- The number of starting squares from which all the relative points of `S` stay on the board. -/
def fitsL (n : ℕ) (S : List Point) : ℕ :=
  (Finset.univ.filter (fun s : Fin n × Fin n => ∀ q ∈ S, InBoard n (coords s + q))).card

lemma fitsL_eq (n : ℕ) (S : List Point) : fitsL n S = placements n (shapeOf S) := by
  have h1 : fitsL n S =
      (Finset.univ.filter (fun x : Fin n => ∀ a ∈ S.map Prod.fst,
          0 ≤ ((x : ℕ) : ℤ) + a ∧ ((x : ℕ) : ℤ) + a < n)).card *
      (Finset.univ.filter (fun y : Fin n => ∀ a ∈ S.map Prod.snd,
          0 ≤ ((y : ℕ) : ℤ) + a ∧ ((y : ℕ) : ℤ) + a < n)).card := by
    rw [fitsL, ← Finset.card_product, ← Finset.filter_product, Finset.univ_product_univ]
    congr 1
    apply Finset.filter_congr
    intro s _
    simp only [List.forall_mem_map, InBoard, coords, Prod.fst_add, Prod.snd_add]
    constructor
    · intro h
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · obtain ⟨h1, h2, _, _⟩ := h q hq
        exact ⟨h1, h2⟩
      · obtain ⟨_, _, h3, h4⟩ := h q hq
        exact ⟨h3, h4⟩
    · rintro ⟨h, h'⟩ q hq
      exact ⟨(h q hq).1, (h q hq).2, (h' q hq).1, (h' q hq).2⟩
  rw [h1, card_one_coord, card_one_coord, shapeOf, placements]
  rcases le_total (extent (S.map Prod.fst)) (extent (S.map Prod.snd)) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

end OMA.P_oeis_a187050_c2

namespace OMA.P_oeis_a187050_c2
open OMA.S_oeis_a187050_c2

/-! ## Relative tours from direction words -/

/-- The six relative points of the walk driven by the direction word `w`. -/
def rpos (w : Fin 5 → Fin 8) : Fin 6 → Point :=
  ![0, 0 + dv (w 0), 0 + dv (w 0) + dv (w 1), 0 + dv (w 0) + dv (w 1) + dv (w 2),
    0 + dv (w 0) + dv (w 1) + dv (w 2) + dv (w 3),
    0 + dv (w 0) + dv (w 1) + dv (w 2) + dv (w 3) + dv (w 4)]

lemma rpos_zero (w : Fin 5 → Fin 8) : rpos w 0 = 0 := rfl

lemma rpos_step (w : Fin 5 → Fin 8) (i : Fin 5) :
    rpos w i.succ = rpos w i.castSucc + dv (w i) := by
  fin_cases i <;> rfl

lemma inj6 {α : Type*} (f : Fin 6 → α) : Function.Injective f ↔
    (f 1 ≠ f 0) ∧ (f 2 ≠ f 1 ∧ f 2 ≠ f 0) ∧ (f 3 ≠ f 2 ∧ f 3 ≠ f 1 ∧ f 3 ≠ f 0) ∧
    (f 4 ≠ f 3 ∧ f 4 ≠ f 2 ∧ f 4 ≠ f 1 ∧ f 4 ≠ f 0) ∧
    (f 5 ≠ f 4 ∧ f 5 ≠ f 3 ∧ f 5 ≠ f 2 ∧ f 5 ≠ f 1 ∧ f 5 ≠ f 0) := by
  constructor
  · intro h
    refine ⟨h.ne (by decide), ⟨h.ne (by decide), h.ne (by decide)⟩,
      ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide)⟩,
      ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide), h.ne (by decide)⟩,
      ⟨h.ne (by decide), h.ne (by decide), h.ne (by decide), h.ne (by decide), h.ne (by decide)⟩⟩
  · rintro ⟨h10, ⟨h21, h20⟩, ⟨h32, h31, h30⟩, ⟨h43, h42, h41, h40⟩, ⟨h54, h53, h52, h51, h50⟩⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

lemma ite_none_some {α : Type*} (A : Prop) [Decidable A] (x : α) :
    (if A then none else some x) = if ¬A then some x else none := by
  by_cases h : A <;> simp [h]

lemma ite_none_ite {α : Type*} (A P : Prop) [Decidable A] [Decidable P] (x : α) :
    (if A then none else (if P then some x else none)) = if ¬A ∧ P then some x else none := by
  by_cases h : A <;> by_cases h' : P <;> simp [h, h']

lemma walkFrom5 (w : Fin 5 → Fin 8) : walkFrom 5 0 [0] w =
    if Function.Injective (rpos w) then
      some [rpos w 5, rpos w 4, rpos w 3, rpos w 2, rpos w 1, rpos w 0]
    else none := by
  simp only [walkFrom]
  simp only [ite_none_some, ite_none_ite]
  by_cases h : Function.Injective (rpos w)
  · have h' := (inj6 _).1 h
    rw [if_pos h, if_pos]
    · rfl
    · simp only [rpos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h'
      simp only [Fin.tail, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      tauto
  · rw [if_neg h, if_neg]
    intro hc
    apply h
    rw [inj6]
    simp only [rpos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Fin.tail, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hc
    tauto

end OMA.P_oeis_a187050_c2

namespace OMA.P_oeis_a187050_c2
open OMA.S_oeis_a187050_c2

/-! ## Board tours and direction words -/

open Classical in
/-- The index of a direction vector (junk `0` off the eight directions). -/
noncomputable def idx (v : Point) : Fin 8 := if h : ∃ i, dv i = v then h.choose else 0

lemma dv_idx (v : Point) (hv : v ∈ directions) : dv (idx v) = v := by
  have h : ∃ i, dv i = v := (mem_directions v).1 hv
  rw [idx, dif_pos h]
  exact h.choose_spec

lemma idx_dv (i : Fin 8) : idx (dv i) = i :=
  dv_injective (dv_idx _ ((mem_directions _).2 ⟨i, rfl⟩))

lemma coords_injective {n : ℕ} : Function.Injective (coords (n := n)) := by
  intro a b h
  simp only [coords, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

lemma inBoard_coords {n : ℕ} (s : Fin n × Fin n) : InBoard n (coords s) := by
  simp only [InBoard, coords]
  have := s.1.isLt
  have := s.2.isLt
  omega

lemma isMove_iff {n : ℕ} (a b : Fin n × Fin n) : IsMove a b ↔ coords b - coords a ∈ directions :=
  Iff.rfl

/-- The direction word of a sequence of squares. -/
noncomputable def word {n : ℕ} (t : Fin 6 → Fin n × Fin n) : Fin 5 → Fin 8 :=
  fun i => idx (coords (t i.succ) - coords (t i.castSucc))

lemma coords_of_word {n : ℕ} (t : Fin 6 → Fin n × Fin n) (ht : IsTour t) (w : Fin 5 → Fin 8)
    (hw : word t = w) (k : Fin 6) : coords (t k) = coords (t 0) + rpos w k := by
  have hs : ∀ i : Fin 5, coords (t i.succ) = coords (t i.castSucc) + dv (w i) := by
    intro i
    rw [← hw, word, dv_idx _ ((isMove_iff _ _).1 (ht.2 i))]
    abel
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  have h4 := hs 4
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_one_eq_two, Fin.castSucc_one] at h0 h1
  change coords (t 3) = coords (t 2) + dv (w 2) at h2
  change coords (t 4) = coords (t 3) + dv (w 3) at h3
  change coords (t 5) = coords (t 4) + dv (w 4) at h4
  fin_cases k
  · simp [rpos]
  · simp only [rpos]; simp [h0]
  · simp only [rpos]; simp [h1, h0]; abel
  · simp only [rpos]; simp [h2, h1, h0]; abel
  · simp only [rpos]; simp [h3, h2, h1, h0]; abel
  · simp only [rpos]; simp [h4, h3, h2, h1, h0]; abel

/-- The square with coordinates `v`, when `v` is on the board (junk `s` otherwise). -/
def sqAt {n : ℕ} (s : Fin n × Fin n) (v : Point) : Fin n × Fin n :=
  if h : InBoard n v then (⟨v.1.toNat, by unfold InBoard at h; omega⟩, ⟨v.2.toNat, by unfold InBoard at h; omega⟩)
  else s

lemma coords_sqAt {n : ℕ} (s : Fin n × Fin n) (v : Point) (h : InBoard n v) : coords (sqAt s v) = v := by
  rw [sqAt, dif_pos h]
  unfold InBoard at h
  simp only [coords]
  ext <;> simp <;> omega

open Classical in
lemma fiber_card (n : ℕ) (w : Fin 5 → Fin 8) :
    ((Finset.univ.filter (fun t : Fin 6 → Fin n × Fin n => IsTour t)).filter (fun t => word t = w)).card =
      if Function.Injective (rpos w) then
        (Finset.univ.filter (fun s : Fin n × Fin n => ∀ k : Fin 6, InBoard n (coords s + rpos w k))).card
      else 0 := by
  split_ifs with hinj
  · apply Finset.card_bij' (fun t _ => t 0) (fun s _ => fun k => sqAt s (coords s + rpos w k))
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      intro k
      rw [← coords_of_word t ht.1 w ht.2 k]
      exact inBoard_coords _
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      have hc : ∀ k, coords (sqAt s (coords s + rpos w k)) = coords s + rpos w k :=
        fun k => coords_sqAt s _ (hs k)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro a b hab
        have := congrArg coords hab
        simp only [hc] at this
        exact hinj (add_left_cancel this)
      · intro i
        rw [isMove_iff, hc, hc, rpos_step, (mem_directions _)]
        exact ⟨w i, by abel⟩
      · funext i
        simp only [word]
        rw [hc, hc, rpos_step]
        have : coords s + (rpos w i.castSucc + dv (w i)) - (coords s + rpos w i.castSucc) = dv (w i) := by
          abel
        rw [this, idx_dv]
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      funext k
      apply coords_injective
      rw [← coords_of_word t ht.1 w ht.2 k, coords_sqAt]
      exact inBoard_coords _
    · intro s hs
      apply coords_injective
      simp only [rpos_zero, add_zero]
      exact coords_sqAt s _ (inBoard_coords s)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    apply hinj
    intro a b hab
    apply ht.1
    apply coords_injective
    rw [coords_of_word t ht w hw a, coords_of_word t ht w hw b, hab]

end OMA.P_oeis_a187050_c2

namespace OMA.P_oeis_a187050_c2
open OMA.S_oeis_a187050_c2

open Classical in
lemma fits_list (n : ℕ) (w : Fin 5 → Fin 8) :
    fitsL n [rpos w 5, rpos w 4, rpos w 3, rpos w 2, rpos w 1, rpos w 0] =
      (Finset.univ.filter (fun s : Fin n × Fin n => ∀ k : Fin 6, InBoard n (coords s + rpos w k))).card := by
  rw [fitsL]
  congr 1
  apply Finset.filter_congr
  intro s _
  constructor
  · intro h k
    fin_cases k <;> apply h <;> simp
  · intro h q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h _

open Classical in
theorem tourCount_eq (n : ℕ) : tourCount n = term n := by
  rw [tourCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := word) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)),
    term_eq]
  apply Finset.sum_congr rfl
  intro w _
  rw [fiber_card, walkFrom5]
  split_ifs
  · simp only [optVal]
    rw [← fitsL_eq, fits_list]
  · rfl

open PowerSeries in
theorem main_proof :
    ((PowerSeries.mk (fun k => (term (k+1) : ℤ)) * (1 - X)^3 =
      4*X^3*(146 + 1300*X + 2599*X^2 +
        2715*X^3 + 1651*X^4 + 531*X^5 -
        163*X^6 - 290*X^7 - 113*X^8)) ∧
      ∀ n > 12, (term n : ℤ) = 3*(term (n-1) : ℤ) - 3*(term (n-2) : ℤ) + term (n-3)) ∧
    (∀ n : ℕ, tourCount n = term n) ∧
    (PowerSeries.mk (fun k => (tourCount (k+1) : ℤ)) * (1 - X)^3 =
      4*X^3*(146 + 1300*X + 2599*X^2 +
        2715*X^3 + 1651*X^4 + 531*X^5 -
        163*X^6 - 290*X^7 - 113*X^8)) ∧
    (∀ n > 12, (tourCount n : ℤ) =
      3*(tourCount (n-1) : ℤ) - 3*(tourCount (n-2) : ℤ) + tourCount (n-3)) ∧
    (∀ n > 9, (tourCount n : ℤ) = 16752*(n : ℤ)^2 - 163720*(n : ℤ) + 397436) := by
  have hf : (fun k => (tourCount (k+1) : ℤ)) = fun k => (term (k+1) : ℤ) := by
    funext k
    rw [tourCount_eq]
  refine ⟨Parent.parent_main, tourCount_eq, ?_, ?_, ?_⟩
  · rw [hf]
    exact Parent.parent_main.1
  · intro n hn
    simp only [tourCount_eq]
    exact Parent.parent_main.2 n hn
  · intro n hn
    rw [tourCount_eq]
    exact Parent.quadratic n (by omega)

end OMA.P_oeis_a187050_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a187050_c2.main := OMA.P_oeis_a187050_c2.main_proof
