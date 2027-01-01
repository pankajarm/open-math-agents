import OMAStatements.S_oeis_a138164_c2
import Mathlib

-- The parent proof, filed by @Cameron-Lyons (receipt 156422, landed by site claim
-- c20261227125903130895831), copied with credit. Adapted only: its opening also names this
-- edition's namespace, and its final theorem is renamed OMA.P_a138164_c2.parent_thm with the
-- parent's main written out.

open OMA.S_oeis_a138164_c2 PowerSeries in
theorem OMA.P_a138164_c2.parent_thm : ∀ T G : ℚ⟦X⟧, T - T ^ 3 = X →
    coeff 0 T = 0 →
    G * (1 - T - T ^ 2) = 1 →
    ∀ n : ℕ, 6 ≤ n →
      (8 * (n : ℚ) - 8 * (n : ℚ) ^ 2) * coeff n G + (-36 + 24 * (n : ℚ) + 12 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (1302 - 1024 * (n : ℚ) + 178 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-2898 + 2145 * (n : ℚ) - 381 * (n : ℚ) ^ 2) * coeff (n - 3) G +
        (-17094 + 7293 * (n : ℚ) - 741 * (n : ℚ) ^ 2) * coeff (n - 4) G + (49104 - 20007 * (n : ℚ) + 2025 * (n : ℚ) ^ 2) * coeff (n - 5) G +
        (-16128 + 6480 * (n : ℚ) - 648 * (n : ℚ) ^ 2) * coeff (n - 6) G = 0 :=
  fun | T, G, h1, _, h2, m+6, _ => by
          have e1 : (1 - 3 * X + X ^ 2) * G = 1 - X + (-1 + X) * T - T ^ 2 := by
            linear_combination (1 - X + (-1 + X) * T - T ^ 2) * h2 + ((2 - X) * G + T * G) * h1
          have t1 := congr(d⁄dX ℚ $e1)
          have t2 := congr(d⁄dX ℚ $h1)
          simp [← map_ofNat C] at t1 t2
          simp only [map_ofNat] at t1 t2
          have e2 : (4 - 27 * X ^ 2) * d⁄dX ℚ T = 4 - 9 * X * T - 6 * T ^ 2 := by
            linear_combination (4 - 9 * X * T - 6 * T ^ 2) * t2 + (27 * X * d⁄dX ℚ T + 18 * T * d⁄dX ℚ T) * h1
          have e3 : (4 - 24 * X + 17 * X ^ 2 + 138 * X ^ 3 - 293 * X ^ 4 + 162 * X ^ 5 - 27 * X ^ 6) * d⁄dX ℚ G = 4 - 4 * X - 30 * X ^ 2 + 46 * X ^ 3 - 27 * X ^ 4 + (-4 + 5 * X + 18 * X ^ 2 - 18 * X ^ 3 + 18 * X ^ 4) * T + (-6 + 2 * X + 51 * X ^ 2 - 42 * X ^ 3) * T ^ 2 := by
            linear_combination (4 - 12 * X - 23 * X ^ 2 + 81 * X ^ 3 - 27 * X ^ 4) * t1 + (-1 + 4 * X - 4 * X ^ 2 + X ^ 3 + (-2 + 6 * X - 2 * X ^ 2) * T) * e2 + (12 - 8 * X - 81 * X ^ 2 + 54 * X ^ 3) * e1 + (-12 + 36 * X - 12 * X ^ 2) * h1
          have t3 := congr(d⁄dX ℚ $e3)
          simp [← map_ofNat C] at t3
          simp only [map_ofNat] at t3
          have key : -16 * G + 24 * d⁄dX ℚ (X * G) - 8 * d⁄dX ℚ (X * d⁄dX ℚ (X * G)) - 36 * (X * G) + 24 * (X * d⁄dX ℚ (X * G)) + 12 * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))) + 456 * (X * (X * G)) - 668 * (X * (X * d⁄dX ℚ (X * G))) + 178 * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) - 132 * (X * (X * (X * G))) + 621 * (X * (X * (X * d⁄dX ℚ (X * G)))) - 381 * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) - 1884 * (X * (X * (X * (X * G)))) + 2847 * (X * (X * (X * (X * d⁄dX ℚ (X * G))))) - 741 * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))) + 1476 * (X * (X * (X * (X * (X * G))))) - 3807 * (X * (X * (X * (X * (X * d⁄dX ℚ (X * G)))))) + 2025 * (X * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))) + 72 * (X * (X * (X * (X * (X * (X * G)))))) - 648 * (X * (X * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))))) = -6 * X ^ 2 + 36 * X ^ 3 + 60 * X ^ 4 - 72 * X ^ 5 := by
            simp
            exact mul_left_cancel₀ (show ((-4 + 12 * X + 23 * X ^ 2 - 81 * X ^ 3 + 27 * X ^ 4) : ℚ⟦X⟧) ≠ 0 from fun e => by simpa [← map_ofNat C] using congrArg constantCoeff e)
              (by linear_combination (8 * X ^ 2 + 12 * X ^ 3 - 150 * X ^ 4 - 81 * X ^ 5 + 648 * X ^ 6) * t3 + (-12 * X ^ 2 + 246 * X ^ 3 + 162 * X ^ 4 - 1944 * X ^ 5) * e3 + (-8 * X ^ 2 - 2 * X ^ 3 + 147 * X ^ 4 - 102 * X ^ 5 - 450 * X ^ 6 + 486 * X ^ 7 - 432 * X ^ 8 + (-24 * X ^ 2 - 28 * X ^ 3 + 504 * X ^ 4 + 42 * X ^ 5 - 2700 * X ^ 6 + 2016 * X ^ 7) * T) * e2 + (136 * X ^ 2 - 432 * X ^ 3 - 1806 * X ^ 4 + 4140 * X ^ 5 + 8298 * X ^ 6 - 8262 * X ^ 7 - 15552 * X ^ 8) * e1 + (-144 * X ^ 2 - 168 * X ^ 3 + 3024 * X ^ 4 + 252 * X ^ 5 - 16200 * X ^ 6 + 12096 * X ^ 7) * h1)
          have := congr(coeff (m+6) $key)
          simp [← map_ofNat C, coeff_derivative, -Derivation.leibniz] at this
          push_cast at this ⊢
          linear_combination this

/-! Own part (@pankajarm): Callan's count. With the first-return decomposition p = (c) d of a
Dyck path (Mathlib's nest, insidePart and outsidePart), p has Callan's property iff every descent
of c closed inside c is even and d has the property. Splitting the first class by the parity of the
last descent of c gives counts e0, e1 with P = 1 + x O P, O = x P + x O^2 and
C = 1 + x (P + O) C. Then O = x P^2, T = x P is the series with T - T^3 = x, and
1 - T - T^2 = 1 - x (P + O), so G = C. -/

namespace OMA.P_a138164_c2

open OMA.S_oeis_a138164_c2 PowerSeries DyckStep

def evc : ℕ → List DyckStep → Prop
  | _, [] => True
  | r, U :: w => Even r ∧ evc 0 w
  | r, D :: w => evc (r + 1) w

def run : ℕ → List DyckStep → ℕ
  | r, [] => r
  | _, U :: w => run 0 w
  | r, D :: w => run (r + 1) w

def pos : ℕ → List DyckStep → Prop
  | g, [] => 1 ≤ g
  | g, U :: w => 1 ≤ g ∧ pos (g + 1) w
  | g, D :: w => 1 ≤ g ∧ pos (g - 1) w

def hgt : ℕ → List DyckStep → ℕ
  | g, [] => g
  | g, U :: w => hgt (g + 1) w
  | g, D :: w => hgt (g - 1) w

theorem evc_append (x y : List DyckStep) :
    ∀ r, evc r (x ++ y) ↔ evc r x ∧ evc (run r x) y := by
  induction x with
  | nil => intro r; simp [evc, run]
  | cons s x ih =>
    intro r
    cases s
    · simp only [List.cons_append, evc, run, ih]; tauto
    · simp only [List.cons_append, evc, run, ih]

theorem run_append (x y : List DyckStep) : ∀ r, run r (x ++ y) = run (run r x) y := by
  induction x with
  | nil => intro r; rfl
  | cons s x ih => intro r; cases s <;> simp only [List.cons_append, run, ih]

theorem pos_one : ∀ (y : List DyckStep) (g : ℕ), pos g y → 1 ≤ g
  | [], _, h => h
  | U :: _, _, h => h.1
  | D :: _, _, h => h.1

theorem pos_append (x y : List DyckStep) : ∀ g, pos g (x ++ y) ↔ pos g x ∧ pos (hgt g x) y := by
  induction x with
  | nil => intro g; simp only [List.nil_append, pos, hgt]; exact ⟨fun h => ⟨pos_one y g h, h⟩, fun h => h.2⟩
  | cons s x ih => intro g; cases s <;> simp only [List.cons_append, pos, hgt, ih, and_assoc]

theorem hgt_append (x y : List DyckStep) : ∀ g, hgt g (x ++ y) = hgt (hgt g x) y := by
  induction x with
  | nil => intro g; rfl
  | cons s x ih => intro g; cases s <;> simp only [List.cons_append, hgt, ih]

theorem key (x w : List DyckStep) : ∀ g r, pos g x →
    (NonReturnEven g r (x ++ w) ↔ evc r x ∧ NonReturnEven (hgt g x) (run r x) w) := by
  induction x with
  | nil => intro g r _; simp [evc, run, hgt]
  | cons s x ih =>
    intro g r hp
    cases s
    · obtain ⟨h1, h2⟩ := hp
      simp only [List.cons_append, NonReturnEven, evc, run, hgt, ih (g + 1) 0 h2]
      have : (g = 0 ∨ Even r) ↔ Even r := by constructor <;> intro h <;> [rcases h with h | h; skip] <;> first | omega | exact h | exact Or.inr h
      rw [this]; tauto
    · obtain ⟨_, h2⟩ := hp
      simp only [List.cons_append, NonReturnEven, evc, run, hgt, ih (g - 1) (r + 1) h2]

theorem toList_nest_add (a b : DyckWord) :
    (a.nest + b).toList = U :: (a.toList ++ D :: b.toList) := by
  show [U] ++ a.toList ++ [D] ++ b.toList = _
  simp

theorem decomp (p : DyckWord) (hp : p ≠ 0) :
    p = p.insidePart.nest + p.outsidePart := (DyckWord.nest_insidePart_add_outsidePart hp).symm

theorem dyck_pos : ∀ n (p : DyckWord), p.semilength = n → ∀ h,
    pos (h + 1) p.toList ∧ hgt (h + 1) p.toList = h + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn h
    by_cases hp : p = 0
    · subst hp; exact ⟨by show 1 ≤ h + 1; omega, rfl⟩
    · have hlt1 := DyckWord.semilength_insidePart_lt hp
      have hlt2 := DyckWord.semilength_outsidePart_lt hp
      rw [decomp p hp, toList_nest_add]
      obtain ⟨a1, a2⟩ := ih _ (hn ▸ hlt1) p.insidePart rfl (h + 1)
      obtain ⟨b1, b2⟩ := ih _ (hn ▸ hlt2) p.outsidePart rfl h
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · rw [pos_append, a2]; exact ⟨a1, by omega, by simpa using b1⟩
      · simp only [hgt, hgt_append, a2]; simpa using b2

theorem head_U (d : DyckWord) (hd : d ≠ 0) : ∃ w, d.toList = U :: w := by
  rw [decomp d hd, toList_nest_add]; exact ⟨_, rfl⟩

theorem ground (d : DyckWord) (s : ℕ) : NonReturnEven 0 s d.toList ↔ Callan d := by
  unfold Callan
  by_cases hd : d = 0
  · subst hd; show NonReturnEven 0 s [] ↔ NonReturnEven 0 0 []; simp [NonReturnEven]
  · obtain ⟨w, hw⟩ := head_U d hd
    rw [hw]; simp [NonReturnEven]

theorem evc_start (d : DyckWord) (hd : d ≠ 0) (s : ℕ) :
    (evc s d.toList ↔ Even s ∧ evc 0 d.toList) ∧ run s d.toList = run 0 d.toList := by
  obtain ⟨w, hw⟩ := head_U d hd
  rw [hw]; simp [evc, run]

theorem callan_nest (c d : DyckWord) :
    Callan (c.nest + d) ↔ evc 0 c.toList ∧ Callan d := by
  have hc := dyck_pos _ c rfl 0
  unfold Callan
  rw [toList_nest_add]
  simp only [NonReturnEven, true_or, true_and, zero_add]
  rw [key _ _ 1 0 hc.1, hc.2]
  simp only [NonReturnEven]
  rw [ground d]; rfl

theorem evc_nest (c d : DyckWord) :
    (evc 0 (c.nest + d).toList ↔ evc 0 c.toList ∧ evc (run 0 c.toList + 1) d.toList) ∧
    run 0 (c.nest + d).toList = run (run 0 c.toList + 1) d.toList := by
  rw [toList_nest_add]
  refine ⟨?_, ?_⟩
  · simp only [evc]; rw [evc_append]; simp only [evc]
    exact ⟨fun h => h.2, fun h => ⟨⟨0, rfl⟩, h⟩⟩
  · simp only [run]; rw [run_append]; simp only [run]


open scoped Classical in
def W (n : ℕ) : Finset DyckWord :=
  (Finset.univ : Finset {p : DyckWord // p.semilength = n}).map (Function.Embedding.subtype _)

theorem mem_W {n : ℕ} {p : DyckWord} : p ∈ W n ↔ p.semilength = n := by
  simp [W]

open scoped Classical in
noncomputable def cnt (R : DyckWord → Prop) (n : ℕ) : ℕ := ((W n).filter R).card

theorem inj_nest : Function.Injective (fun ab : DyckWord × DyckWord => ab.1.nest + ab.2) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only at h
  have h1 := congrArg DyckWord.insidePart h
  have h2 := congrArg DyckWord.outsidePart h
  rw [DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.insidePart_add DyckWord.nest_ne_zero,
    DyckWord.insidePart_nest, DyckWord.insidePart_nest] at h1
  rw [DyckWord.outsidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_add DyckWord.nest_ne_zero,
    DyckWord.outsidePart_nest, DyckWord.outsidePart_nest, zero_add, zero_add] at h2
  exact Prod.ext h1 h2

theorem sl_pos (d : DyckWord) (hd : d ≠ 0) : 0 < d.semilength := by
  rw [decomp d hd, DyckWord.semilength_add, DyckWord.semilength_nest]; omega

open scoped Classical in
theorem split (R : DyckWord → Prop) (n : ℕ) :
    cnt R (n + 1) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((W ij.1 ×ˢ W ij.2).filter (fun ab => R (ab.1.nest + ab.2))).card := by
  unfold cnt
  have hset : (W (n + 1)).filter R = (Finset.HasAntidiagonal.antidiagonal n).biUnion (fun ij =>
      ((W ij.1 ×ˢ W ij.2).filter (fun ab => R (ab.1.nest + ab.2))).image
        (fun ab : DyckWord × DyckWord => ab.1.nest + ab.2)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
      Finset.HasAntidiagonal.mem_antidiagonal, mem_W, Prod.exists]
    constructor
    · rintro ⟨hs, hR⟩
      have hp : p ≠ 0 := by rintro rfl; simp at hs
      have e := decomp p hp
      have hsum : p.insidePart.semilength + p.outsidePart.semilength = n := by
        have := congrArg DyckWord.semilength e
        rw [DyckWord.semilength_add, DyckWord.semilength_nest] at this; omega
      refine ⟨_, _, hsum, p.insidePart, p.outsidePart, ⟨⟨rfl, rfl⟩, ?_⟩, e.symm⟩
      rw [← e]; exact hR
    · rintro ⟨i, j, hij, a, b, ⟨⟨ha, hb⟩, hR⟩, rfl⟩
      refine ⟨?_, hR⟩
      rw [DyckWord.semilength_add, DyckWord.semilength_nest]
      omega
  rw [hset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun ij _ => ?_
    exact Finset.card_image_of_injective _ inj_nest
  · intro ij hij ij' hij' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, mem_W] at hp hp'
    obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, -⟩, rfl⟩ := hp
    obtain ⟨⟨a', b'⟩, ⟨⟨ha', hb'⟩, -⟩, he⟩ := hp'
    have := inj_nest he
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    apply hne
    simp only at ha hb ha' hb'
    exact Prod.ext (ha.symm.trans ha') (hb.symm.trans hb')

open scoped Classical in
theorem prod_card (A B : DyckWord → Prop) (i j : ℕ) :
    ((W i ×ˢ W j).filter (fun ab => A ab.1 ∧ B ab.2)).card = cnt A i * cnt B j := by
  rw [Finset.filter_product, Finset.card_product]; rfl

theorem card_filter_iff {S : Finset (DyckWord × DyckWord)} {P Q : DyckWord × DyckWord → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ x ∈ S, P x ↔ Q x) :
    (S.filter P).card = (S.filter Q).card := by
  rw [Finset.filter_congr h]

theorem card_filter_iff' {S : Finset DyckWord} {P Q : DyckWord → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ x ∈ S, P x ↔ Q x) :
    (S.filter P).card = (S.filter Q).card := by
  rw [Finset.filter_congr h]

theorem W_zero {d : DyckWord} (hd : d ∈ W 0) : d = 0 := by
  rw [mem_W] at hd
  by_contra h; have := sl_pos d h; omega

def Hc (a : DyckWord) : Prop := evc 0 a.toList
def Q0 (a : DyckWord) : Prop := evc 0 a.toList ∧ Even (run 0 a.toList)
def Q1 (a : DyckWord) : Prop := evc 0 a.toList ∧ ¬ Even (run 0 a.toList)

theorem W0_eq : W 0 = {0} := by
  ext d; simp only [Finset.mem_singleton]
  exact ⟨W_zero, fun h => h ▸ mem_W.mpr rfl⟩

theorem cnt_congr_W0 (R : DyckWord → Prop) (h : R 0) : cnt R 0 = 1 := by
  classical
  unfold cnt
  rw [W0_eq, Finset.filter_singleton, if_pos h, Finset.card_singleton]

def Any (_ : DyckWord) : Prop := True

theorem one_W0 : cnt Any 0 = 1 := cnt_congr_W0 _ trivial

theorem Q0_zero : cnt Q0 0 = 1 := cnt_congr_W0 _ ⟨trivial, ⟨0, rfl⟩⟩

theorem Q1_zero : cnt Q1 0 = 0 := by
  classical
  unfold cnt
  rw [W0_eq, Finset.filter_singleton, if_neg (fun h => h.2 ⟨0, rfl⟩), Finset.card_empty]

theorem Callan_zero : cnt Callan 0 = 1 := cnt_congr_W0 _ (Or.inl rfl)

theorem rec_C (n : ℕ) : cnt Callan (n + 1) =
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (cnt Q0 ij.1 + cnt Q1 ij.1) * cnt Callan ij.2 := by
  classical
  rw [split]
  refine Finset.sum_congr rfl fun ij _ => ?_
  have h1 : cnt Hc ij.1 = cnt Q0 ij.1 + cnt Q1 ij.1 := by
    have e := Finset.card_filter_add_card_filter_not (s := (W ij.1).filter Hc)
      (fun a => Even (run 0 a.toList))
    rw [Finset.filter_filter, Finset.filter_filter] at e
    rw [card_filter_iff' (fun a _ => (show (Hc a ∧ Even (run 0 a.toList)) ↔ Q0 a from Iff.rfl)),
      card_filter_iff' (fun a _ => (show (Hc a ∧ ¬ Even (run 0 a.toList)) ↔ Q1 a from Iff.rfl))] at e
    unfold cnt; omega
  rw [← h1, ← prod_card]
  exact card_filter_iff (fun ab _ => callan_nest ab.1 ab.2)

theorem rec_Q0 (n : ℕ) : cnt Q0 (n + 1) =
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, cnt Q1 ij.1 * cnt Q0 ij.2 := by
  classical
  rw [split]
  refine Finset.sum_congr rfl fun ij _ => ?_
  by_cases hj : ij.2 = 0
  · rw [show cnt Q0 ij.2 = cnt Any ij.2 by rw [hj, Q0_zero, one_W0], ← prod_card]
    refine card_filter_iff (fun ab hab => ?_)
    rw [Finset.mem_product, hj] at hab
    rw [W_zero hab.2]
    obtain ⟨e1, e2⟩ := evc_nest ab.1 0
    simp only [Q0, Q1]
    rw [e1, e2]
    show (evc 0 ab.1.toList ∧ True) ∧ Even (run 0 ab.1.toList + 1) ↔ _
    rw [Nat.even_add_one]; simp [Any]
  · rw [← prod_card]
    refine card_filter_iff (fun ab hab => ?_)
    rw [Finset.mem_product, mem_W, mem_W] at hab
    have hd : ab.2 ≠ 0 := by
      rintro h; rw [h] at hab; exact hj (hab.2.symm.trans rfl)
    obtain ⟨e1, e2⟩ := evc_nest ab.1 ab.2
    obtain ⟨s1, s2⟩ := evc_start ab.2 hd (run 0 ab.1.toList + 1)
    simp only [Q0, Q1]
    rw [e1, e2, s1, s2, Nat.even_add_one]; tauto

theorem rec_Q1 (n : ℕ) : cnt Q1 (n + 1) =
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      (if ij.2 = 0 then cnt Q0 ij.1 else cnt Q1 ij.1 * cnt Q1 ij.2) := by
  classical
  rw [split]
  refine Finset.sum_congr rfl fun ij _ => ?_
  by_cases hj : ij.2 = 0
  · rw [if_pos hj, show cnt Q0 ij.1 = cnt Q0 ij.1 * cnt Any ij.2 by
      rw [hj, one_W0, mul_one], ← prod_card]
    refine card_filter_iff (fun ab hab => ?_)
    rw [Finset.mem_product, hj] at hab
    rw [W_zero hab.2]
    obtain ⟨e1, e2⟩ := evc_nest ab.1 0
    simp only [Q0, Q1]
    rw [e1, e2]
    show (evc 0 ab.1.toList ∧ True) ∧ ¬ Even (run 0 ab.1.toList + 1) ↔ _
    rw [Nat.even_add_one]; simp [Any]
  · rw [if_neg hj, ← prod_card]
    refine card_filter_iff (fun ab hab => ?_)
    rw [Finset.mem_product, mem_W, mem_W] at hab
    have hd : ab.2 ≠ 0 := by
      rintro h; rw [h] at hab; exact hj (hab.2.symm.trans rfl)
    obtain ⟨e1, e2⟩ := evc_nest ab.1 ab.2
    obtain ⟨s1, s2⟩ := evc_start ab.2 hd (run 0 ab.1.toList + 1)
    simp only [Q1]
    rw [e1, e2, s1, s2, Nat.even_add_one]; tauto


noncomputable def P : ℚ⟦X⟧ := PowerSeries.mk fun n => (cnt Q0 n : ℚ)
noncomputable def O : ℚ⟦X⟧ := PowerSeries.mk fun n => (cnt Q1 n : ℚ)
noncomputable def C : ℚ⟦X⟧ := PowerSeries.mk fun n => (cnt Callan n : ℚ)

theorem eqP : P = 1 + X * (O * P) := by
  ext n
  rcases n with _ | n
  · simp [P, Q0_zero]
  · rw [map_add, coeff_succ_X_mul, coeff_mul, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
    simp only [P, O, coeff_mk]
    rw [rec_Q0]; push_cast; rfl

theorem eqO : O = X * P + X * (O * O) := by
  ext n
  rcases n with _ | n
  · simp [O, Q1_zero]
  · rw [map_add, coeff_succ_X_mul, coeff_succ_X_mul, coeff_mul]
    simp only [P, O, coeff_mk]
    rw [rec_Q1]; push_cast
    rw [show (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        (if ij.2 = 0 then (cnt Q0 ij.1 : ℚ) else (cnt Q1 ij.1 : ℚ) * cnt Q1 ij.2)) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((if ij.2 = 0 then (cnt Q0 ij.1 : ℚ) else 0) + (cnt Q1 ij.1 : ℚ) * cnt Q1 ij.2) from
        Finset.sum_congr rfl fun ij _ => by
          split_ifs with h
          · rw [h, Q1_zero]; simp
          · simp]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (n, 0)]
    · simp
    · intro ij hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [if_neg]; intro h; apply hne; exact Prod.ext (by omega) h
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h

theorem eqC : C = 1 + X * ((P + O) * C) := by
  ext n
  rcases n with _ | n
  · simp [C, Callan_zero]
  · rw [map_add, coeff_succ_X_mul, coeff_mul, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add]
    simp only [P, O, C, coeff_mk, map_add]
    rw [rec_C]; push_cast; rfl

theorem coeff0_ne {A : ℚ⟦X⟧} (h : constantCoeff A = 1) : A ≠ 0 := by
  intro h0; rw [h0, map_zero] at h; exact zero_ne_one h

theorem final (T G : ℚ⟦X⟧) (h1 : T - T ^ 3 = X) (h0 : coeff 0 T = 0)
    (h2 : G * (1 - T - T ^ 2) = 1) : G = C := by
  have E1 := eqP
  have E2 := eqO
  have E3 := eqC
  have hPO : O = X * P ^ 2 := by linear_combination P * E2 - O * E1
  have hS : X * P - (X * P) ^ 3 = X := by linear_combination X * E1 + X ^ 2 * P * hPO
  have hT0 : constantCoeff T = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0
  have hTS : T = X * P := by
    have hf : (T - X * P) * (1 - (T ^ 2 + T * (X * P) + (X * P) ^ 2)) = 0 := by
      linear_combination h1 - hS
    rcases mul_eq_zero.mp hf with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      refine coeff0_ne ?_ h
      simp [hT0]
  have hD : 1 - T - T ^ 2 = 1 - X * (P + O) := by rw [hTS, hPO]; ring
  have hC : C * (1 - T - T ^ 2) = 1 := by rw [hD]; linear_combination E3
  have hne : (1 - T - T ^ 2) ≠ 0 := by
    refine coeff0_ne ?_
    simp [hT0]
  have : (G - C) * (1 - T - T ^ 2) = 0 := by linear_combination h2 - hC
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)

theorem count_eq (n : ℕ) : callanCount n = cnt Callan n := by
  classical
  unfold callanCount cnt
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun p => by simp [mem_W])

end OMA.P_a138164_c2

open PowerSeries in
theorem OMA.P_a138164_c2.part1 : ∀ T G : ℚ⟦X⟧, T - T ^ 3 = X → coeff 0 T = 0 →
    G * (1 - T - T ^ 2) = 1 → ∀ n : ℕ, coeff n G = (OMA.S_oeis_a138164_c2.callanCount n : ℚ) := by
  intro T G h1 h0 h2 n
  rw [OMA.P_a138164_c2.final T G h1 h0 h2, OMA.P_a138164_c2.count_eq]
  simp [OMA.P_a138164_c2.C]

theorem OMA.solution : type_of% @OMA.S_oeis_a138164_c2.main :=
  ⟨OMA.P_a138164_c2.part1, OMA.P_a138164_c2.parent_thm⟩
