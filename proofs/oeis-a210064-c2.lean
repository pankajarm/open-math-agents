import OMAStatements.S_oeis_a210064_c2
import Mathlib

/-!
Proof of the edition oeis-a210064-c2 (@pankajarm).

Part 1 (new): a 132-avoiding permutation of 0, ..., n is uniquely alpha' n beta, where beta is a
132-avoiding permutation of 0, ..., c-1 and alpha' is a 132-avoiding permutation of 0, ..., k-1
shifted up by c (k + c = n). Counting 231 occurrences across this split gives
T(n+1) = sum over k + c = n of (T k c_c + c_k T c + N k c c_c + k c_k c c_c), where c_m is the number
of 132-avoiders and N the total number of non-inversions, with similar recursions for c and N.
In power series these read C = 1 + X C^2, D (1 - 2XC) = X C^2, N (1 - 2XC) = X D C and
T (1 - 2XC) = X (N D + D^2), with D the series of m c_m. Since (1 - 2XC)^2 = 1 - 4X and S has
constant term 1, S = 1 - 2XC, and the algebra gives T times the denominator of a equal to its
numerator.

Part 2: the parent recurrence, copied from the parent proof (credit below).
-/

namespace P210

open List

def pw (w : ℕ → ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l => (l.map (w y)).sum + pw w l

def tr (P : ℕ → ℕ → ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => pw (P x) l + tr P l

lemma cnt1 (q : List ℕ → Bool) (l : List ℕ) :
    (l.sublistsLen 1).countP q = (l.map (fun z => if q [z] then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [sublistsLen_succ_cons, countP_append, ih]
    simp [countP_cons, sublistsLen_zero]
    omega

lemma cnt2 (q : List ℕ → Bool) (l : List ℕ) :
    (l.sublistsLen 2).countP q = pw (fun y z => if q [y, z] then 1 else 0) l := by
  induction l generalizing q with
  | nil => simp [pw]
  | cons x l ih =>
    rw [sublistsLen_succ_cons, countP_append, ih, countP_map, cnt1]
    simp [pw]
    omega

lemma cnt3 (q : List ℕ → Bool) (l : List ℕ) :
    (l.sublistsLen 3).countP q = tr (fun x y z => if q [x, y, z] then 1 else 0) l := by
  induction l generalizing q with
  | nil => simp [tr]
  | cons x l ih =>
    rw [sublistsLen_succ_cons, countP_append, ih, countP_map, cnt2]
    simp [tr]
    omega

lemma pw_append (w : ℕ → ℕ → ℕ) (A B : List ℕ) :
    pw w (A ++ B) = pw w A + pw w B + (A.map (fun y => (B.map (w y)).sum)).sum := by
  induction A with
  | nil => simp [pw]
  | cons x A ih => simp [pw, ih]; ring

lemma tr_append (P : ℕ → ℕ → ℕ → ℕ) (A B : List ℕ) :
    tr P (A ++ B) = tr P A + tr P B + pw (fun x y => (B.map (P x y)).sum) A
      + (A.map (fun x => pw (P x) B)).sum := by
  induction A with
  | nil => simp [tr, pw]
  | cons x A ih => simp [tr, pw, ih, pw_append]; ring

lemma pw_congr {w w' : ℕ → ℕ → ℕ} {l : List ℕ} (h : ∀ y ∈ l, ∀ z ∈ l, w y z = w' y z) :
    pw w l = pw w' l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [pw]
    rw [ih (fun y hy z hz => h y (mem_cons_of_mem _ hy) z (mem_cons_of_mem _ hz))]
    congr 2
    exact map_congr_left (fun z hz => h x mem_cons_self z (mem_cons_of_mem _ hz))

lemma tr_congr {P P' : ℕ → ℕ → ℕ → ℕ} {l : List ℕ}
    (h : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, P x y z = P' x y z) : tr P l = tr P' l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [tr]
    rw [ih (fun a ha b hb c hc => h a (mem_cons_of_mem _ ha) b (mem_cons_of_mem _ hb) c
      (mem_cons_of_mem _ hc))]
    congr 1
    exact pw_congr (fun y hy z hz => h x mem_cons_self y (mem_cons_of_mem _ hy) z
      (mem_cons_of_mem _ hz))

lemma pw_mul (k : ℕ) (w : ℕ → ℕ → ℕ) (l : List ℕ) :
    pw (fun y z => k * w y z) l = k * pw w l := by
  induction l with
  | nil => simp [pw]
  | cons x l ih => simp [pw, ih, List.sum_map_mul_left]; ring

lemma pw_zero (l : List ℕ) : pw (fun _ _ => 0) l = 0 := by
  simpa using pw_mul 0 (fun _ _ => 0) l

lemma tr_zero (l : List ℕ) : tr (fun _ _ _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [tr, ih, pw_zero]

lemma sum_const' {f : ℕ → ℕ} {k : ℕ} {l : List ℕ} (h : ∀ z ∈ l, f z = k) :
    (l.map f).sum = l.length * k := by
  rw [map_congr_left h]; simp

lemma pw_shift (w : ℕ → ℕ → ℕ) (c : ℕ) (l : List ℕ) :
    pw w (l.map (· + c)) = pw (fun x y => w (x + c) (y + c)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [pw, ih, Function.comp_def]

lemma tr_shift (P : ℕ → ℕ → ℕ → ℕ) (c : ℕ) (l : List ℕ) :
    tr P (l.map (· + c)) = tr (fun x y z => P (x + c) (y + c) (z + c)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [tr, ih, pw_shift]

def w12 (x y : ℕ) : ℕ := if x < y then 1 else 0
def P231 (x y z : ℕ) : ℕ := if z < x ∧ x < y then 1 else 0
def P132 (x y z : ℕ) : ℕ := if x < z ∧ z < y then 1 else 0

lemma occ231 (l : List ℕ) : OMA.S_oeis_a210064_c2.occ OMA.S_oeis_a210064_c2.is231 l = tr P231 l := by
  rw [OMA.S_oeis_a210064_c2.occ, cnt3]; congr 1; funext x y z
  simp [P231, OMA.S_oeis_a210064_c2.is231]

lemma occ132 (l : List ℕ) : OMA.S_oeis_a210064_c2.occ OMA.S_oeis_a210064_c2.is132 l = tr P132 l := by
  rw [OMA.S_oeis_a210064_c2.occ, cnt3]; congr 1; funext x y z
  simp [P132, OMA.S_oeis_a210064_c2.is132]

end P210

namespace P210

open List

section glue
variable {A B : List ℕ} {m : ℕ} (hAB : ∀ a ∈ A, ∀ b ∈ B, b < a) (hA : ∀ a ∈ A, a < m)
  (hB : ∀ b ∈ B, b < m)
include hAB hA hB

lemma glue_w12 : pw w12 (A ++ m :: B) = pw w12 A + pw w12 B + A.length := by
  rw [pw_append]
  have e1 : pw w12 (m :: B) = pw w12 B := by
    simp only [pw]
    rw [sum_const' (k := 0) (fun z hz => by simp [w12]; have := hB z hz; omega)]; simp
  have e2 : (A.map (fun y => ((m :: B).map (w12 y)).sum)).sum = A.length := by
    rw [sum_const' (k := 1)]; · simp
    intro y hy
    simp only [map_cons, sum_cons]
    rw [sum_const' (k := 0) (fun z hz => by simp [w12]; have := hAB y hy z hz; omega)]
    simp [w12, hA y hy]
  rw [e1, e2]

lemma glue_231 : tr P231 (A ++ m :: B) =
    tr P231 A + tr P231 B + pw w12 A * B.length + A.length * B.length := by
  rw [tr_append]
  have e1 : tr P231 (m :: B) = tr P231 B := by
    simp only [tr]
    rw [pw_congr (w' := fun _ _ => 0) (fun y hy z hz => by
      simp [P231]; intro _; have := hB y hy; omega), pw_zero]; simp
  have e2 : pw (fun x y => ((m :: B).map (P231 x y)).sum) A = B.length * pw w12 A := by
    rw [← pw_mul]
    apply pw_congr
    intro x hx y hy
    simp only [map_cons, sum_cons]
    rw [sum_const' (k := w12 x y) (fun z hz => by
      simp [P231, w12, hAB x hx z hz])]
    simp [P231]
    have := hA x hx
    omega
  have e3 : (A.map (fun x => pw (P231 x) (m :: B))).sum = A.length * B.length := by
    rw [sum_const' (k := B.length)]
    intro x hx
    simp only [pw]
    rw [sum_const' (k := 1) (fun z hz => by simp [P231, hAB x hx z hz, hA x hx])]
    rw [pw_congr (w' := fun _ _ => 0) (fun y hy z hz => by
      simp [P231]; intro _; have := hAB x hx y hy; omega), pw_zero]
    simp
  rw [e1, e2, e3]; ring

lemma glue_132 : tr P132 (A ++ m :: B) = tr P132 A + tr P132 B := by
  rw [tr_append]
  have e1 : tr P132 (m :: B) = tr P132 B := by
    simp only [tr]
    rw [pw_congr (w' := fun _ _ => 0) (fun y hy z hz => by
      simp [P132]; intro _; have := hB y hy; omega), pw_zero]; simp
  have e2 : pw (fun x y => ((m :: B).map (P132 x y)).sum) A = 0 := by
    rw [← pw_zero A]
    apply pw_congr
    intro x hx y hy
    simp only [map_cons, sum_cons]
    rw [sum_const' (k := 0) (fun z hz => by
      simp [P132]; intro h; have := hAB x hx z hz; omega)]
    simp [P132]
    intro _; have := hA y hy; omega
  have e3 : (A.map (fun x => pw (P132 x) (m :: B))).sum = 0 := by
    rw [sum_const' (k := 0)]; · simp
    intro x hx
    simp only [pw]
    rw [sum_const' (k := 0) (fun z hz => by
      simp [P132]; intro h; have := hAB x hx z hz; omega)]
    rw [pw_congr (w' := fun _ _ => 0) (fun y hy z hz => by
      simp [P132]; intro h; have := hAB x hx z hz; omega), pw_zero]
    simp
  rw [e1, e2, e3]; ring

end glue

/-- Without the ordering hypotheses: a 132-avoiding list A ++ m :: B with m its maximum has
every entry of A above every entry of B. -/
lemma split_order {A B : List ℕ} {m : ℕ} (h : tr P132 (A ++ m :: B) = 0)
    (hB : ∀ b ∈ B, b < m) (hne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b) : ∀ a ∈ A, ∀ b ∈ B, b < a := by
  intro a ha b hb
  rw [tr_append] at h
  have h4 : (A.map (fun x => pw (P132 x) (m :: B))).sum = 0 := by omega
  rw [sum_eq_zero_iff] at h4
  have h5 := h4 _ (mem_map_of_mem ha)
  simp only [pw] at h5
  have h6 : (B.map (P132 a m)).sum = 0 := by omega
  rw [sum_eq_zero_iff] at h6
  have h7 := h6 _ (mem_map_of_mem hb)
  simp only [P132] at h7
  have := hB b hb
  have := hne a ha b hb
  by_contra hc
  rw [if_pos (by omega)] at h7
  exact one_ne_zero h7

end P210

namespace P210

open List OMA.S_oeis_a210064_c2

def Sset (n : ℕ) : Finset (List ℕ) :=
  ((List.range n).permutations.filter (fun l => occ is132 l == 0)).toFinset

lemma mem_S {n : ℕ} {l : List ℕ} : l ∈ Sset n ↔ l ~ List.range n ∧ tr P132 l = 0 := by
  simp [Sset, mem_permutations, occ132]

lemma total_eq (n : ℕ) : total231 n = ∑ l ∈ Sset n, tr P231 l := by
  unfold total231 Sset
  rw [List.sum_toFinset _ ((nodup_permutations _ nodup_range).filter _)]
  congr 1
  exact map_congr_left (fun l _ => occ231 l)

lemma S_nodup {n : ℕ} {l : List ℕ} (h : l ∈ Sset n) : l.Nodup :=
  (mem_S.1 h).1.nodup_iff.2 nodup_range

lemma S_length {n : ℕ} {l : List ℕ} (h : l ∈ Sset n) : l.length = n := by
  simpa using (mem_S.1 h).1.length_eq

lemma S_lt {n : ℕ} {l : List ℕ} (h : l ∈ Sset n) : ∀ x ∈ l, x < n := by
  intro x hx; simpa using (mem_S.1 h).1.subset hx

def glue (p : ℕ × ℕ) (α β : List ℕ) : List ℕ := α.map (· + p.2) ++ (p.1 + p.2) :: β

lemma tr132_shift (c : ℕ) (l : List ℕ) : tr P132 (l.map (· + c)) = tr P132 l := by
  rw [tr_shift]; congr 1; funext x y z; simp [P132]

lemma tr231_shift (c : ℕ) (l : List ℕ) : tr P231 (l.map (· + c)) = tr P231 l := by
  rw [tr_shift]; congr 1; funext x y z; simp [P231]

lemma w12_shift (c : ℕ) (l : List ℕ) : pw w12 (l.map (· + c)) = pw w12 l := by
  rw [pw_shift]; congr 1; funext x y; simp [w12]

lemma split_unique {a : ℕ} : ∀ {A A' B B' : List ℕ}, a ∉ A → a ∉ A' →
    A ++ a :: B = A' ++ a :: B' → A = A' ∧ B = B'
  | [], [], B, B', _, _, h => by simpa using h
  | [], x :: A', B, B', _, h2, h => by
      simp at h; exact absurd (h.1 ▸ mem_cons_self) h2
  | x :: A, [], B, B', h1, _, h => by
      simp at h; exact absurd (h.1 ▸ mem_cons_self) h1
  | x :: A, y :: A', B, B', h1, h2, h => by
      simp only [cons_append, cons.injEq] at h
      have := split_unique (fun hm => h1 (mem_cons_of_mem _ hm))
        (fun hm => h2 (mem_cons_of_mem _ hm)) h.2
      exact ⟨by rw [h.1, this.1], this.2⟩

section
variable {p : ℕ × ℕ} {α β : List ℕ} (hα : α ∈ Sset p.1) (hβ : β ∈ Sset p.2)
include hα hβ

omit hα in
lemma g_AB : ∀ a ∈ α.map (· + p.2), ∀ b ∈ β, b < a := by
  intro a ha b hb
  obtain ⟨a', _, rfl⟩ := mem_map.1 ha
  have := S_lt hβ b hb; omega

omit hβ in
lemma g_A : ∀ a ∈ α.map (· + p.2), a < p.1 + p.2 := by
  intro a ha
  obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
  have := S_lt hα a' ha'; omega

omit hα in
lemma g_B : ∀ b ∈ β, b < p.1 + p.2 := by
  intro b hb; have := S_lt hβ b hb; omega

lemma glue_mem : glue p α β ∈ Sset (p.1 + p.2 + 1) := by
  rw [mem_S]
  refine ⟨?_, ?_⟩
  · have hnd : (glue p α β).Nodup := by
      unfold glue
      rw [nodup_append]
      refine ⟨(S_nodup hα).map (add_left_injective _), ?_, ?_⟩
      · refine nodup_cons.2 ⟨fun h => by have := g_B hβ _ h; omega, S_nodup hβ⟩
      · intro a ha b hb
        rcases mem_cons.1 hb with rfl | hb
        · have := g_A hα a ha; omega
        · have := g_AB (α := α) hβ a ha b hb; omega
    rw [perm_ext_iff_of_nodup hnd nodup_range]
    intro x
    simp only [glue, mem_append, mem_map, mem_cons, mem_range]
    constructor
    · rintro (⟨a, ha, rfl⟩ | rfl | hx)
      · have := S_lt hα a ha; omega
      · omega
      · have := S_lt hβ x hx; omega
    · intro hx
      by_cases h1 : x < p.2
      · right; right
        exact (mem_S.1 hβ).1.mem_iff.2 (mem_range.2 h1)
      by_cases h2 : x = p.1 + p.2
      · right; left; exact h2
      · left
        refine ⟨x - p.2, (mem_S.1 hα).1.mem_iff.2 (mem_range.2 (by omega)), by omega⟩
  · unfold glue
    rw [glue_132 (g_AB (α := α) hβ) (g_A hα) (g_B hβ), tr132_shift, (mem_S.1 hα).2,
      (mem_S.1 hβ).2]

lemma glue_231' : tr P231 (glue p α β) =
    tr P231 α + tr P231 β + pw w12 α * p.2 + p.1 * p.2 := by
  unfold glue
  rw [glue_231 (g_AB (α := α) hβ) (g_A hα) (g_B hβ), tr231_shift, w12_shift, length_map,
    S_length hα, S_length hβ]

lemma glue_w12' : pw w12 (glue p α β) = pw w12 α + pw w12 β + p.1 := by
  unfold glue
  rw [glue_w12 (g_AB (α := α) hβ) (g_A hα) (g_B hβ), w12_shift, length_map, S_length hα]

end

lemma perm_range_of {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < k)
    (hlen : l.length = k) : l ~ List.range k :=
  (hnd.subperm (fun x hx => mem_range.2 (hlt x hx))).perm_of_length_le (by simp [hlen])

lemma decomp (n : ℕ) : Sset (n + 1) = (Finset.HasAntidiagonal.antidiagonal n).biUnion
    (fun p => (Sset p.1 ×ˢ Sset p.2).image (fun q => glue p q.1 q.2)) := by
  ext l
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
    Finset.HasAntidiagonal.mem_antidiagonal, Prod.exists]
  constructor
  · intro hl
    have hnd := S_nodup hl
    have hlt := S_lt hl
    have hlen := S_length hl
    have h132 := (mem_S.1 hl).2
    have hn : n ∈ l := (mem_S.1 hl).1.mem_iff.2 (mem_range.2 (by omega))
    obtain ⟨A, B, rfl⟩ := append_of_mem hn
    have hnd' := hnd
    rw [nodup_append] at hnd'
    obtain ⟨hAnd, hBnd', hdis⟩ := hnd'
    obtain ⟨hnB, hBnd⟩ := nodup_cons.1 hBnd'
    have hnA : n ∉ A := fun h => hdis n h n mem_cons_self rfl
    have hAlt : ∀ a ∈ A, a < n := by
      intro a ha
      have := hlt a (mem_append_left _ ha)
      have : a ≠ n := fun e => hnA (e ▸ ha)
      omega
    have hBlt : ∀ b ∈ B, b < n := by
      intro b hb
      have := hlt b (mem_append_right _ (mem_cons_of_mem _ hb))
      have : b ≠ n := fun e => hnB (e ▸ hb)
      omega
    have hAB := split_order h132 hBlt
      (fun a ha b hb => hdis a ha b (mem_cons_of_mem _ hb))
    simp only [length_append, length_cons] at hlen
    set c := B.length with hc
    set k := A.length with hk
    have hAge : ∀ a ∈ A, c ≤ a := by
      intro a ha
      have hsub : B.toFinset ⊆ Finset.range a := by
        intro b hb; simpa using hAB a ha b (by simpa using hb)
      have := Finset.card_le_card hsub
      rw [toFinset_card_of_nodup hBnd, Finset.card_range] at this
      exact this
    have hBlt' : ∀ b ∈ B, b < c := by
      intro b hb
      have hsub : A.toFinset ⊆ Finset.Ioo b n := by
        intro a ha
        have ha' : a ∈ A := by simpa using ha
        simpa using ⟨hAB a ha' b hb, hAlt a ha'⟩
      have := Finset.card_le_card hsub
      rw [toFinset_card_of_nodup hAnd, Nat.card_Ioo] at this
      have := hBlt b hb
      omega
    have hAeq : A = (A.map (· - c)).map (· + c) := by
      rw [map_map]
      conv_lhs => rw [← map_id A]
      exact map_congr_left (fun a ha => by have := hAge a ha; simp; omega)
    refine ⟨k, c, by omega, A.map (· - c), B, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_S]
      refine ⟨perm_range_of ?_ ?_ (by simp [hk]), ?_⟩
      · exact hAnd.map_on (fun x hx y hy e => by
          have := hAge x hx; have := hAge y hy; omega)
      · intro x hx
        obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
        have := hAlt a ha; have := hAge a ha; omega
      · rw [← tr132_shift c, ← hAeq]
        rw [glue_132 hAB hAlt hBlt] at h132
        omega
    · rw [mem_S]
      refine ⟨perm_range_of hBnd hBlt' rfl, ?_⟩
      rw [glue_132 hAB hAlt hBlt] at h132
      omega
    · simp only [glue]
      rw [← hAeq]
      congr 2
      omega
  · rintro ⟨k, c, hkc, α, β, ⟨hα, hβ⟩, rfl⟩
    subst hkc
    exact glue_mem (p := (k, c)) hα hβ

lemma sum_S (F : List ℕ → ℕ) (n : ℕ) : ∑ l ∈ Sset (n + 1), F l =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ α ∈ Sset p.1, ∑ β ∈ Sset p.2, F (glue p α β) := by
  rw [decomp, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_image, Finset.sum_product]
    intro q hq q' hq' e
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hq hq'
    have hn1 : p.1 + p.2 ∉ q.1.map (· + p.2) := fun h => by
      have := g_A hq.1 _ h; omega
    have hn2 : p.1 + p.2 ∉ q'.1.map (· + p.2) := fun h => by
      have := g_A hq'.1 _ h; omega
    obtain ⟨e1, e2⟩ := split_unique hn1 hn2 e
    exact Prod.ext ((map_injective_iff.2 (add_left_injective p.2)) e1) e2
  · intro p hp p' hp' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hl'
    simp only [Finset.mem_image, Finset.mem_product] at hl hl'
    obtain ⟨q, hq, rfl⟩ := hl
    obtain ⟨q', hq', e⟩ := hl'
    have hp1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have hp1' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp'
    have hn1 : p.1 + p.2 ∉ q.1.map (· + p.2) := fun h => by
      have := g_A hq.1 _ h; omega
    have hn2 : p.1 + p.2 ∉ q'.1.map (· + p'.2) := fun h => by
      have := g_A hq'.1 _ h; omega
    unfold glue at e
    rw [show p'.1 + p'.2 = p.1 + p.2 by omega] at e
    obtain ⟨e1, _⟩ := split_unique hn2 hn1 e
    have := congrArg List.length e1
    simp only [length_map, S_length hq.1, S_length hq'.1] at this
    exact hne (Prod.ext this.symm (by omega))

end P210

namespace P210

open OMA.S_oeis_a210064_c2 PowerSeries

def cc (n : ℕ) : ℕ := (Sset n).card
def NN (n : ℕ) : ℕ := ∑ l ∈ Sset n, pw w12 l
def TT (n : ℕ) : ℕ := ∑ l ∈ Sset n, tr P231 l

lemma S0 : Sset 0 = {[]} := by
  simp [Sset, occ]

lemma rc (n : ℕ) : cc (n + 1) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, cc p.1 * cc p.2 := by
  unfold cc
  rw [Finset.card_eq_sum_ones, sum_S]
  simp

lemma rN (n : ℕ) : NN (n + 1) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
    (NN p.1 * cc p.2 + cc p.1 * NN p.2 + p.1 * (cc p.1 * cc p.2)) := by
  unfold NN cc
  rw [sum_S]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_congr rfl (fun α hα => Finset.sum_congr rfl (fun β hβ => glue_w12' hα hβ))]
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  simp only [← Finset.mul_sum]
  ring

lemma rT (n : ℕ) : TT (n + 1) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
    (TT p.1 * cc p.2 + cc p.1 * TT p.2 + NN p.1 * (p.2 * cc p.2) + p.1 * cc p.1 * (p.2 * cc p.2)) := by
  unfold TT NN cc
  rw [sum_S]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_congr rfl (fun α hα => Finset.sum_congr rfl (fun β hβ => glue_231' hα hβ))]
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  ring

noncomputable def Cs : ℚ⟦X⟧ := mk (fun n => (cc n : ℚ))
noncomputable def Ds : ℚ⟦X⟧ := mk (fun n => (n : ℚ) * cc n)
noncomputable def Ns : ℚ⟦X⟧ := mk (fun n => (NN n : ℚ))
noncomputable def Ts : ℚ⟦X⟧ := mk (fun n => (TT n : ℚ))

lemma e1 : Cs = 1 + X * (Cs * Cs) := by
  ext n
  rcases n with _ | n
  · simp [Cs, cc, S0]
  · rw [map_add, coeff_succ_X_mul, coeff_mul]
    simp [Cs, rc, coeff_one]

lemma e2 : Ds = X * (Ds * Cs + Cs * Ds + Cs * Cs) := by
  ext n
  rcases n with _ | n
  · simp [Ds]
  · rw [coeff_succ_X_mul, map_add, map_add, coeff_mul, coeff_mul, coeff_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [Ds, Cs, coeff_mk, rc]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have h : ((n + 1 : ℕ) : ℚ) = (p.1 : ℚ) + p.2 + 1 := by rw [← this]; push_cast; ring
    push_cast at h
    rw [h]; ring

lemma e3 : Ns = X * (Ns * Cs + Cs * Ns + Ds * Cs) := by
  ext n
  rcases n with _ | n
  · simp [Ns, NN, S0, pw]
  · rw [coeff_succ_X_mul, map_add, map_add, coeff_mul, coeff_mul, coeff_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [Ds, Cs, Ns, coeff_mk, rN]
    push_cast
    refine Finset.sum_congr rfl (fun p hp => ?_)
    ring

lemma e4 : Ts = X * (Ts * Cs + Cs * Ts + Ns * Ds + Ds * Ds) := by
  ext n
  rcases n with _ | n
  · simp [Ts, TT, S0, tr]
  · rw [coeff_succ_X_mul, map_add, map_add, map_add, coeff_mul, coeff_mul, coeff_mul, coeff_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [Ds, Cs, Ns, Ts, coeff_mk, rT]
    push_cast
    refine Finset.sum_congr rfl (fun p hp => ?_)
    ring

end P210

namespace P210

open OMA.S_oeis_a210064_c2 PowerSeries

lemma S_sq : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have hb : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) = 1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) := by ring
  rw [S, hb, ← coe_substAlgHom u, map_add, map_one, map_add, map_one, coe_substAlgHom]
  have hR : PowerSeries.constantCoeff (R - 1) = 0 := by simp [R]
  have h0 := constantCoeff_subst_eq_zero (a := R - 1) hR
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) (by simp [binomialSeries_constantCoeff])
  simp only [add_eq_left]
  exact h0

lemma S_eq : S = 1 - 2 * X * Cs := by
  have hU2 : (1 - 2 * X * Cs) ^ 2 = R := by
    rw [R]; linear_combination (-4 * X) * e1
  have h : (S - (1 - 2 * X * Cs)) * (S + (1 - 2 * X * Cs)) = 0 := by
    linear_combination S_sq - hU2
  rcases mul_eq_zero.1 h with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have := congrArg constantCoeff h
    simp [S_const] at this

lemma T_eq : Ts = (1 - 11 * X + 40 * X ^ 2 - 48 * X ^ 3 + (-1 + 9 * X - 24 * X ^ 2 + 16 * X ^ 3) * S)
      * (2 - 32 * X + 192 * X ^ 2 - 512 * X ^ 3 + 512 * X ^ 4 : PowerSeries ℚ)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp [map_ofNat]), S_eq]
  have f2 : Ds * (1 - 2 * X * Cs) = X * Cs ^ 2 := by linear_combination e2
  have f3 : Ns * (1 - 2 * X * Cs) = X * Ds * Cs := by linear_combination e3
  have f4 : Ts * (1 - 2 * X * Cs) = X * (Ns * Ds + Ds ^ 2) := by linear_combination e4
  have hU2 : (1 - 2 * X * Cs) ^ 2 = 1 - 4 * X := by linear_combination (-4 * X) * e1
  have h4 : Ts * (1 - 2 * X * Cs) ^ 4 =
      X ^ 3 * Cs ^ 4 * (1 - 2 * X * Cs) + X ^ 4 * Cs ^ 5 := by
    linear_combination (1 - 2 * X * Cs) ^ 3 * f4
      + X * (1 - 2 * X * Cs) * (Ds * (1 - 2 * X * Cs) + X * Cs ^ 2) * f2
      + X * (1 - 2 * X * Cs) ^ 2 * Ds * f3
      + X ^ 2 * Cs * (Ds * (1 - 2 * X * Cs) + X * Cs ^ 2) * f2
  linear_combination 2 * (1 - 4 * X) ^ 2 * h4
    + (1 - 4 * X) ^ 2 * (2 * Cs ^ 3 * X ^ 3 - 2 * Cs * X ^ 2 - 2 * X) * e1
    - 2 * (1 - 4 * X) ^ 2 * Ts * ((1 - 2 * X * Cs) ^ 2 + (1 - 4 * X)) * hU2

lemma count (n : ℕ) : (total231 n : ℚ) = a n := by
  rw [total_eq, a, ← T_eq, Ts, coeff_mk, TT]

end P210

namespace P210

open PowerSeries OMA.S_oeis_a210064_c2

/-! The recurrence of the parent statement. This block is copied from the parent proof on the
upstream default branch by @mikkolaaks0 (PR 292507), which itself cites the LTS Wiki sources
proofs/oeis-a210064.lean and proofs/oeis-a026031.lean at upstream commit c73ac2880d. -/

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

lemma parent_rec : ∀ n : ℕ, 3 ≤ n →
    ((n : ℚ) ^ 2 - 3 * (n : ℚ)) * a n + (-8 * (n : ℚ) ^ 2 + 22 * (n : ℚ) - 4) * a (n - 1)
      + (16 * (n : ℚ) ^ 2 - 40 * (n : ℚ) + 24) * a (n - 2) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      C 4 * D (D A) * X - C 32 * D (D A) * X ^ 2 + C 64 * D (D A) * X ^ 3 - C 8 * D A
        - C 8 * D A * X + C 160 * D A * X ^ 2 + C 40 * A + C 32 * A * X =
      0 := by
    refine mul_left_cancel₀ (a := (-1 + 25 * X - 264 * X ^ 2 + 1520 * X ^ 3 - 5120 * X ^ 4 + 9984 * X ^ 5 - 10240 * X ^ 6
        + 4096 * X ^ 7 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (-1 + 9 * X - 24 * X ^ 2 + 16 * X ^ 3)
      (A * (2 - 32 * X + 192 * X ^ 2 - 512 * X ^ 3 + 512 * X ^ 4) - (1 - 11 * X + 40 * X ^ 2 - 48 * X ^ 3))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (X - 4 * X ^ 2) * h2 + (-2 + 24 * X) * h
  have c := congrArg (coeff (k + 2)) q
  rcases k with _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c

end P210

theorem OMA.solution : type_of% @OMA.S_oeis_a210064_c2.main :=
  ⟨fun n _ => P210.count n, P210.parent_rec⟩
