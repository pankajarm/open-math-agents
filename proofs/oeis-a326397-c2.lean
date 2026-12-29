import OMAStatements.S_oeis_a326397_c2

/-
Proof of the corrected edition of A326397.

Outline. Cut every seating at person 0: it becomes an arrangement 0, p, where p is an order of
1, ..., n-1, and the n rotations of a seating give the same arrangement (cA_eq). The count of
arrangements by kept pairs is found by building p one person at a time, in the order n-1, n-2,
..., 1, exactly as List.permutations' does (lemma ins). Inserting person t into a gap removes
the pair of that gap and adds two pairs. An arrangement of 0, t+1, ..., n-1 has a state
(k, u, v, w): k kept pairs along the path t+1, ..., n-1, 0; u, v, w say whether t+1 sits next
to t+2, whether t+1 sits next to 0, and whether 0 sits next to n-1. The gaps come in seven
kinds (lemma cls) and the number of gaps of each kind is determined by the state (lemma
gapsum), so the numbers of arrangements in each state obey a linear recurrence (N_rec, NF).
On the diagonals k = e - d, d ≤ 3, the recurrence has polynomial solutions (CF), and the last
insertion gives the row of the triangle (cC_eq). The mean comes from the first moments of the
same recurrence (tot). Reflection halves every count (half).
-/
namespace Seat

/-- consecutive pairs of the chain a, p, z -/
def ch (a : ℕ) (p : List ℕ) (z : ℕ) : List (ℕ × ℕ) := (a :: p).zip (p ++ [z])

lemma ch_nil (a z : ℕ) : ch a [] z = [(a, z)] := rfl
lemma ch_cons (a y : ℕ) (ys : List ℕ) (z : ℕ) : ch a (y :: ys) z = (a, y) :: ch y ys z := rfl

/-- inserting t into every gap of a chain changes an additive weight in a local way -/
lemma ins {A : Type*} [AddCommGroup A] (φ : ℕ × ℕ → A) (t : ℕ) : ∀ (p : List ℕ) (a z : ℕ),
    (List.permutations'Aux t p).map (fun q => ((ch a q z).map φ).sum) =
    (ch a p z).map (fun g => ((ch a p z).map φ).sum - φ g + φ (g.1, t) + φ (t, g.2))
  | [], a, z => by
      simp [ch_nil, ch_cons, List.permutations'Aux]
  | y :: ys, a, z => by
      have ih := ins φ t ys y z
      simp only [List.permutations'Aux, List.map_cons, List.map_map, ch_cons, List.sum_cons]
      congr 1
      · abel
      · have h1 : ((fun q => ((ch a q z).map φ).sum) ∘ List.cons y) =
            (fun s => φ (a, y) + s) ∘ (fun q => ((ch y q z).map φ).sum) := by
          funext q; simp [ch_cons]
        rw [h1, ← List.map_map, ih, List.map_map]
        apply List.map_congr_left
        intro g _
        simp only [Function.comp]; abel

lemma ch_ne : ∀ (p : List ℕ) (a z : ℕ), p ≠ [] → (a :: p).Nodup → z ∉ p →
    ∀ g ∈ ch a p z, g.1 ≠ g.2
  | [], _, _, h, _, _ => absurd rfl h
  | [y], a, z, _, hn, hz => by
      intro g hg
      simp only [ch_cons, ch_nil, List.mem_cons, List.not_mem_nil, or_false] at hg
      simp only [List.nodup_cons, List.mem_singleton] at hn
      simp only [List.mem_singleton] at hz
      rcases hg with rfl | rfl
      · exact hn.1
      · exact fun h => hz h.symm
  | y :: y' :: ys, a, z, _, hn, hz => by
      intro g hg
      rw [ch_cons] at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · intro h; simp only at h; exact (List.nodup_cons.1 hn).1 (h ▸ List.mem_cons_self)
      · exact ch_ne (y' :: ys) y z (by simp) (List.nodup_cons.1 hn).2
          (fun h => hz (List.mem_cons_of_mem _ h)) g hg

lemma ch_fst (a : ℕ) (p : List ℕ) (z : ℕ) : (ch a p z).map Prod.fst = a :: p := by
  unfold ch; rw [List.map_fst_zip]; simp
lemma ch_snd (a : ℕ) (p : List ℕ) (z : ℕ) : (ch a p z).map Prod.snd = p ++ [z] := by
  unfold ch; rw [List.map_snd_zip]; simp
lemma ch_len (a : ℕ) (p : List ℕ) (z : ℕ) : (ch a p z).length = p.length + 1 := by
  simp [ch]

lemma sum_ind {α : Type*} (P : α → Prop) [DecidablePred P] (l : List α) :
    (l.map (fun g => if P g then (1 : ℤ) else 0)).sum = l.countP (fun g => decide (P g)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : P a
    · simp [h, ih]; ring
    · simp [h, ih]

lemma sum_fst_eq (c : ℕ) (a : ℕ) (p : List ℕ) (z : ℕ) (hn : (a :: p).Nodup) (hc : c ∈ a :: p) :
    ((ch a p z).map (fun g => if g.1 = c then (1 : ℤ) else 0)).sum = 1 := by
  rw [sum_ind]
  have : (ch a p z).countP (fun g => decide (g.1 = c)) = ((ch a p z).map Prod.fst).count c := by
    rw [List.count, List.countP_map]; congr 1
  rw [this, ch_fst, List.count_eq_one_of_mem hn hc]; simp

lemma sum_snd_eq (c : ℕ) (a : ℕ) (p : List ℕ) (z : ℕ) (hn : (p ++ [z]).Nodup) (hc : c ∈ p ++ [z]) :
    ((ch a p z).map (fun g => if g.2 = c then (1 : ℤ) else 0)).sum = 1 := by
  rw [sum_ind]
  have : (ch a p z).countP (fun g => decide (g.2 = c)) = ((ch a p z).map Prod.snd).count c := by
    rw [List.count, List.countP_map]; congr 1
  rw [this, ch_snd, List.count_eq_one_of_mem hn hc]; simp

end Seat

namespace Seat

def iK (n x y : ℕ) : ℤ :=
  if (x ≠ 0 ∧ y ≠ 0 ∧ (x + 1 = y ∨ y + 1 = x)) ∨ (x = 0 ∧ y = n - 1) ∨
    (x = n - 1 ∧ y = 0) then 1 else 0
def iU (m x y : ℕ) : ℤ :=
  if (x = m ∧ y = m + 1) ∨ (x = m + 1 ∧ y = m) then 1 else 0
def iV (m x y : ℕ) : ℤ :=
  if (x = 0 ∧ y = m) ∨ (x = m ∧ y = 0) then 1 else 0
def iD (n x y : ℕ) : ℤ :=
  if (x = 0 ∧ y = n - 1) ∨ (x = n - 1 ∧ y = 0) then 1 else 0
def mm (t x y : ℕ) : ℤ :=
  (if x = t + 1 then 1 else 0) + (if y = t + 1 then 1 else 0)
def zz (x y : ℕ) : ℤ := (if x = 0 then 1 else 0) + (if y = 0 then 1 else 0)

def phi (n m : ℕ) (g : ℕ × ℕ) : ℤ × ℤ × ℤ × ℤ :=
  (iK n g.1 g.2, iU m g.1 g.2, iV m g.1 g.2, iD n g.1 g.2)

/-- the state of the arrangement 0, p at level m -/
def st (n m : ℕ) (p : List ℕ) : ℤ × ℤ × ℤ × ℤ := ((ch 0 p 0).map (phi n m)).sum

def sK (n : ℕ) (p : List ℕ) : ℤ := ((ch 0 p 0).map (fun g => iK n g.1 g.2)).sum
def sU (m : ℕ) (p : List ℕ) : ℤ := ((ch 0 p 0).map (fun g => iU m g.1 g.2)).sum
def sV (m : ℕ) (p : List ℕ) : ℤ := ((ch 0 p 0).map (fun g => iV m g.1 g.2)).sum
def sD (n : ℕ) (p : List ℕ) : ℤ := ((ch 0 p 0).map (fun g => iD n g.1 g.2)).sum

lemma sum4 {α : Type*} (f : α → ℤ × ℤ × ℤ × ℤ) : ∀ l : List α, (l.map f).sum =
    ((l.map fun g => (f g).1).sum, (l.map fun g => (f g).2.1).sum,
      (l.map fun g => (f g).2.2.1).sum, (l.map fun g => (f g).2.2.2).sum)
  | [] => rfl
  | a :: l => by
      simp only [List.map_cons, List.sum_cons, sum4 f l]; rfl

lemma st_eq (n m : ℕ) (p : List ℕ) : st n m p = (sK n p, sU m p, sV m p, sD n p) := by
  unfold st; rw [sum4]; rfl

/-- the seven kinds of gap -/
lemma cls (n t x y : ℕ) (ht : 1 ≤ t) (hn : t + 4 ≤ n) (hx : x = 0 ∨ (t + 1 ≤ x ∧ x < n))
    (hy : y = 0 ∨ (t + 1 ≤ y ∧ y < n)) (hxy : x ≠ y) :
    (iK n x y = 0 ∧ iU (t + 1) x y = 0 ∧ iV (t + 1) x y = 1 ∧ iD n x y = 0 ∧
        mm t x y = 1 ∧ zz x y = 1) ∨
    (iK n x y = 1 ∧ iU (t + 1) x y = 1 ∧ iV (t + 1) x y = 0 ∧ iD n x y = 0 ∧
        mm t x y = 1 ∧ zz x y = 0) ∨
    (iK n x y = 1 ∧ iU (t + 1) x y = 0 ∧ iV (t + 1) x y = 0 ∧ iD n x y = 1 ∧
        mm t x y = 0 ∧ zz x y = 1) ∨
    (iK n x y = 0 ∧ iU (t + 1) x y = 0 ∧ iV (t + 1) x y = 0 ∧ iD n x y = 0 ∧
        mm t x y = 1 ∧ zz x y = 0) ∨
    (iK n x y = 0 ∧ iU (t + 1) x y = 0 ∧ iV (t + 1) x y = 0 ∧ iD n x y = 0 ∧
        mm t x y = 0 ∧ zz x y = 1) ∨
    (iK n x y = 1 ∧ iU (t + 1) x y = 0 ∧ iV (t + 1) x y = 0 ∧ iD n x y = 0 ∧
        mm t x y = 0 ∧ zz x y = 0) ∨
    (iK n x y = 0 ∧ iU (t + 1) x y = 0 ∧ iV (t + 1) x y = 0 ∧ iD n x y = 0 ∧
        mm t x y = 0 ∧ zz x y = 0) := by
  have hc : (x = 0 ∧ y = t + 1) ∨ (x = t + 1 ∧ y = 0) ∨ (x = t + 1 ∧ y = t + 2) ∨
      (x = t + 2 ∧ y = t + 1) ∨ (x = 0 ∧ y = n - 1) ∨ (x = n - 1 ∧ y = 0) ∨
      (x = t + 1 ∧ y ≠ 0 ∧ y ≠ t + 2) ∨ (y = t + 1 ∧ x ≠ 0 ∧ x ≠ t + 2) ∨
      (x = 0 ∧ y ≠ t + 1 ∧ y ≠ n - 1) ∨ (y = 0 ∧ x ≠ t + 1 ∧ x ≠ n - 1) ∨
      (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ t + 1 ∧ y ≠ t + 1 ∧ (x + 1 = y ∨ y + 1 = x)) ∨
      (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ t + 1 ∧ y ≠ t + 1 ∧ x + 1 ≠ y ∧ y + 1 ≠ x) := by omega
  unfold iK iU iV iD mm zz
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h
  · left; simp (disch := omega) only [if_pos, if_neg]; simp
  · left; simp (disch := omega) only [if_pos, if_neg]; simp
  · right; left; simp (disch := omega) only [if_pos, if_neg]; simp
  · right; left; simp (disch := omega) only [if_pos, if_neg]; simp
  · right; right; left; simp (disch := omega) only [if_pos, if_neg]; simp
  · right; right; left; simp (disch := omega) only [if_pos, if_neg]; simp
  · right; right; right; left; simp (disch := omega) only [if_pos, if_neg]; simp
  · right; right; right; left; simp (disch := omega) only [if_pos, if_neg]; simp
  · right; right; right; right; left; simp (disch := omega) only [if_pos, if_neg]; simp
  · right; right; right; right; left; simp (disch := omega) only [if_pos, if_neg]; simp
  · right; right; right; right; right; left; simp (disch := omega) only [if_pos, if_neg]; simp
  · right; right; right; right; right; right; simp (disch := omega) only [if_pos, if_neg]; simp

/-- the pair weights at the new level -/
lemma newphi (n t x y : ℕ) (ht : 1 ≤ t) (hn : t + 4 ≤ n) (hx : x = 0 ∨ (t + 1 ≤ x ∧ x < n))
    (hy : y = 0 ∨ (t + 1 ≤ y ∧ y < n)) :
    phi n t (x, y) = (iK n x y, 0, 0, iD n x y) ∧
    phi n t (x, t) + phi n t (t, y) = (mm t x y, mm t x y, zz x y, 0) := by
  have e1 : iU t x y = 0 := by unfold iU; rw [if_neg (by omega)]
  have e2 : iV t x y = 0 := by unfold iV; rw [if_neg (by omega)]
  have e3 : iD n x t = 0 := by unfold iD; rw [if_neg (by omega)]
  have e4 : iD n t y = 0 := by unfold iD; rw [if_neg (by omega)]
  have e5 : iK n x t + iK n t y = mm t x y := by
    unfold iK mm
    split_ifs <;> omega
  have e6 : iU t x t + iU t t y = mm t x y := by
    unfold iU mm
    split_ifs <;> omega
  have e7 : iV t x t + iV t t y = zz x y := by
    unfold iV zz
    split_ifs <;> omega
  simp only [phi, Prod.mk_add_mk, e1, e2, e3, e4, e5, e6, e7, add_zero, and_self]

end Seat

namespace Seat

/-- the people m, m+1, ..., n-1 -/
def R (n m : ℕ) : List ℕ := List.range' m (n - m)

lemma R_succ (n t : ℕ) (h : t < n) : R n t = t :: R n (t + 1) := by
  unfold R
  have h1 : n - t = (n - (t + 1)) + 1 := by omega
  rw [h1, List.range'_succ]

structure Lev (n M : ℕ) (p : List ℕ) : Prop where
  nd : p.Nodup
  mem : ∀ x, x ∈ p ↔ M ≤ x ∧ x < n
  len : p.length = n - M

lemma lev_of_mem (n M : ℕ) (p : List ℕ) (h : p ∈ (R n M).permutations') : Lev n M p := by
  have hp : p.Perm (R n M) := List.mem_permutations'.1 h
  refine ⟨(hp.nodup_iff).2 (List.nodup_range' ..), fun x => ?_, ?_⟩
  · rw [hp.mem_iff]; unfold R; rw [List.mem_range'_1]; omega
  · rw [hp.length_eq]; simp [R]

lemma gap_facts {n t : ℕ} {p : List ℕ} (hL : Lev n (t + 1) p) (hn : t + 4 ≤ n) :
    (0 :: p).Nodup ∧ (p ++ [0]).Nodup ∧ ∀ g ∈ ch 0 p 0, (g.1 = 0 ∨ (t + 1 ≤ g.1 ∧ g.1 < n)) ∧
      (g.2 = 0 ∨ (t + 1 ≤ g.2 ∧ g.2 < n)) ∧ g.1 ≠ g.2 := by
  have h0 : 0 ∉ p := fun h => by have := (hL.mem 0).1 h; omega
  have hne : p ≠ [] := by
    intro h; have := hL.len; rw [h] at this; simp at this; omega
  have hnd : (0 :: p).Nodup := List.nodup_cons.2 ⟨h0, hL.nd⟩
  refine ⟨hnd, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hL.nd, List.nodup_singleton 0, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb; intro h; subst h; exact h0 ha
  · intro g hg
    have hz := List.of_mem_zip (show (g.1, g.2) ∈ (0 :: p).zip (p ++ [0]) from hg)
    refine ⟨?_, ?_, ch_ne p 0 0 hne hnd h0 g hg⟩
    · rcases List.mem_cons.1 hz.1 with h | h
      · left; exact h
      · right; exact (hL.mem _).1 h
    · rcases List.mem_append.1 hz.2 with h | h
      · right; exact (hL.mem _).1 h
      · left; simpa using h

lemma aux_st {n t : ℕ} {p : List ℕ} (hL : Lev n (t + 1) p) (ht : 1 ≤ t) (hn : t + 4 ≤ n) :
    (List.permutations'Aux t p).map (st n t) = (ch 0 p 0).map (fun g =>
      (sK n p - iK n g.1 g.2 + mm t g.1 g.2, mm t g.1 g.2, zz g.1 g.2, sD n p - iD n g.1 g.2)) := by
  obtain ⟨-, -, hg⟩ := gap_facts hL hn
  have h1 := ins (phi n t) t p 0 0
  have h2 : (fun q => ((ch 0 q 0).map (phi n t)).sum) = st n t := rfl
  rw [h2] at h1
  rw [h1]
  have hU : sU t p = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨g, hgm, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, b, c⟩ := hg g hgm
    have := (newphi n t g.1 g.2 ht hn a b).1
    simp only [phi, Prod.mk.injEq] at this
    exact this.2.1
  have hV : sV t p = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨g, hgm, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, b, c⟩ := hg g hgm
    have := (newphi n t g.1 g.2 ht hn a b).1
    simp only [phi, Prod.mk.injEq] at this
    exact this.2.2.1
  apply List.map_congr_left
  intro g hgm
  obtain ⟨a, b, c⟩ := hg g hgm
  obtain ⟨e1, e2⟩ := newphi n t g.1 g.2 ht hn a b
  have e1' : phi n t g = (iK n g.1 g.2, 0, 0, iD n g.1 g.2) := e1
  have e3 : ((ch 0 p 0).map (phi n t)).sum = (sK n p, 0, 0, sD n p) := by
    have := st_eq n t p
    rw [hU, hV] at this
    exact this
  rw [add_assoc, e2, e1', e3]
  simp

lemma lin6 {α : Type*} (f1 f2 f3 f4 f5 f6 : α → ℤ) (d0 d1 d2 d3 d4 d5 d6 : ℚ) :
    ∀ l : List α, (l.map (fun g => d0 + f1 g * d1 + f2 g * d2 + f3 g * d3 + f4 g * d4 +
      f5 g * d5 + f6 g * d6)).sum = l.length * d0 + ((l.map f1).sum : ℤ) * d1 +
      ((l.map f2).sum : ℤ) * d2 + ((l.map f3).sum : ℤ) * d3 + ((l.map f4).sum : ℤ) * d4 +
      ((l.map f5).sum : ℤ) * d5 + ((l.map f6).sum : ℤ) * d6
  | [] => by simp
  | a :: l => by
      simp only [List.map_cons, List.sum_cons, lin6 f1 f2 f3 f4 f5 f6 d0 d1 d2 d3 d4 d5 d6 l,
        List.length_cons]
      push_cast; ring

lemma gapsum {n t : ℕ} {p : List ℕ} (hL : Lev n (t + 1) p) (ht : 1 ≤ t) (hn : t + 4 ≤ n)
    (ψ : ℤ → ℤ → ℤ → ℤ → ℚ) :
    ((ch 0 p 0).map (fun g => ψ (iK n g.1 g.2) (mm t g.1 g.2) (zz g.1 g.2) (iD n g.1 g.2))).sum =
      (sV (t + 1) p : ℚ) * ψ 0 1 1 0 + sU (t + 1) p * ψ 1 1 0 0 + sD n p * ψ 1 0 1 1 +
      (2 - sU (t + 1) p - sV (t + 1) p) * ψ 0 1 0 0 + (2 - sV (t + 1) p - sD n p) * ψ 0 0 1 0 +
      (sK n p - sU (t + 1) p - sD n p) * ψ 1 0 0 0 +
      (((n - (t + 1) : ℕ) : ℚ) - 3 + sV (t + 1) p - sK n p + sU (t + 1) p + sD n p) * ψ 0 0 0 0 := by
  obtain ⟨hnd, hnd', hg⟩ := gap_facts hL hn
  have hpt : ∀ g ∈ ch 0 p 0, ψ (iK n g.1 g.2) (mm t g.1 g.2) (zz g.1 g.2) (iD n g.1 g.2) =
      ψ 0 0 0 0 + iK n g.1 g.2 * (ψ 1 0 0 0 - ψ 0 0 0 0) +
      iU (t + 1) g.1 g.2 * (ψ 1 1 0 0 - ψ 0 1 0 0 - ψ 1 0 0 0 + ψ 0 0 0 0) +
      iV (t + 1) g.1 g.2 * (ψ 0 1 1 0 - ψ 0 1 0 0 - ψ 0 0 1 0 + ψ 0 0 0 0) +
      iD n g.1 g.2 * (ψ 1 0 1 1 - ψ 0 0 1 0 - ψ 1 0 0 0 + ψ 0 0 0 0) +
      mm t g.1 g.2 * (ψ 0 1 0 0 - ψ 0 0 0 0) + zz g.1 g.2 * (ψ 0 0 1 0 - ψ 0 0 0 0) := by
    intro g hgm
    obtain ⟨a, b, c⟩ := hg g hgm
    rcases cls n t g.1 g.2 ht hn a b c with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ |
      ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ |
      ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ <;>
    · rw [h1, h2, h3, h4, h5, h6]; push_cast; ring
  rw [List.map_congr_left hpt, lin6]
  have hm : ((ch 0 p 0).map (fun g => mm t g.1 g.2)).sum = 2 := by
    unfold mm
    rw [List.sum_map_add, sum_fst_eq (t + 1) 0 p 0 hnd
      (List.mem_cons_of_mem _ ((hL.mem _).2 ⟨le_refl _, by omega⟩)),
      sum_snd_eq (t + 1) 0 p 0 hnd' (List.mem_append_left _ ((hL.mem _).2 ⟨le_refl _, by omega⟩))]
    rfl
  have hz : ((ch 0 p 0).map (fun g => zz g.1 g.2)).sum = 2 := by
    unfold zz
    rw [List.sum_map_add, sum_fst_eq 0 0 p 0 hnd List.mem_cons_self,
      sum_snd_eq 0 0 p 0 hnd' (List.mem_append_right _ (List.mem_singleton_self 0))]
    rfl
  have e1 : ((ch 0 p 0).map fun g => iK n g.1 g.2).sum = sK n p := rfl
  have e2 : ((ch 0 p 0).map fun g => iU (t + 1) g.1 g.2).sum = sU (t + 1) p := rfl
  have e3 : ((ch 0 p 0).map fun g => iV (t + 1) g.1 g.2).sum = sV (t + 1) p := rfl
  have e4 : ((ch 0 p 0).map fun g => iD n g.1 g.2).sum = sD n p := rfl
  rw [hm, hz, e1, e2, e3, e4, ch_len, hL.len]
  push_cast; ring

def ind (s : ℤ × ℤ × ℤ × ℤ) (k u v w : ℤ) : ℚ := if s = (k, u, v, w) then 1 else 0

def psi (k w k' u' v' w' : ℤ) (a1 a2 a3 a4 : ℤ) : ℚ :=
  ind (k - a1 + a2, a2, a3, w - a4) k' u' v' w'

def push (e : ℕ) (k u v w k' u' v' w' : ℤ) : ℚ :=
  v * psi k w k' u' v' w' 0 1 1 0 + u * psi k w k' u' v' w' 1 1 0 0 +
  w * psi k w k' u' v' w' 1 0 1 1 + (2 - u - v) * psi k w k' u' v' w' 0 1 0 0 +
  (2 - v - w) * psi k w k' u' v' w' 0 0 1 0 + (k - u - w) * psi k w k' u' v' w' 1 0 0 0 +
  ((e : ℚ) - 3 + v - k + u + w) * psi k w k' u' v' w' 0 0 0 0

lemma aux_sum {n t : ℕ} {p : List ℕ} (hL : Lev n (t + 1) p) (ht : 1 ≤ t) (hn : t + 4 ≤ n)
    (k' u' v' w' : ℤ) :
    ((List.permutations'Aux t p).map (fun q => ind (st n t q) k' u' v' w')).sum =
      push (n - (t + 1)) (sK n p) (sU (t + 1) p) (sV (t + 1) p) (sD n p) k' u' v' w' := by
  have h1 : (List.permutations'Aux t p).map (fun q => ind (st n t q) k' u' v' w') =
      ((List.permutations'Aux t p).map (st n t)).map (fun s => ind s k' u' v' w') := by
    rw [List.map_map]; rfl
  rw [h1, aux_st hL ht hn, List.map_map]
  exact gapsum hL ht hn (psi (sK n p) (sD n p) k' u' v' w')

lemma sum_flatMap' {α β : Type*} (f : α → List β) (g : β → ℚ) : ∀ l : List α,
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum
  | [] => by simp
  | a :: l => by simp [List.flatMap_cons, sum_flatMap' f g l]

/-- number of arrangements at level m in a given state -/
def N (n m : ℕ) (k u v w : ℤ) : ℚ :=
  (((R n m).permutations').map (fun p => ind (st n m p) k u v w)).sum

lemma N_succ {n t : ℕ} (ht : 1 ≤ t) (hn : t + 4 ≤ n) (k' u' v' w' : ℤ) :
    N n t k' u' v' w' = (((R n (t + 1)).permutations').map (fun p =>
      push (n - (t + 1)) (sK n p) (sU (t + 1) p) (sV (t + 1) p) (sD n p) k' u' v' w')).sum := by
  unfold N
  rw [R_succ n t (by omega), List.permutations', sum_flatMap']
  congr 1
  apply List.map_congr_left
  intro p hp
  exact aux_sum (lev_of_mem n (t + 1) p hp) ht hn k' u' v' w'

end Seat

namespace Seat

/-- one insertion step on the table of state counts -/
def step (e : ℕ) (f : ℤ → ℤ → ℤ → ℤ → ℚ) (k u v w : ℤ) : ℚ :=
  if u = 1 ∧ v = 1 then f (k - 1) 0 1 w + f (k - 1) 1 1 w
  else if u = 1 ∧ v = 0 then
    f k 1 0 w + f k 1 1 w + 2 * f (k - 1) 0 0 w + f (k - 1) 0 1 w + f (k - 1) 1 0 w
  else if u = 0 ∧ v = 1 then
    (if w = 0 then f (k + 1) 0 0 1 + f (k + 1) 0 1 1 + f (k + 1) 1 0 1 + f (k + 1) 1 1 1 else 0) +
    (2 - w) * f k 0 0 w + (1 - w) * f k 0 1 w + (2 - w) * f k 1 0 w + (1 - w) * f k 1 1 w
  else if u = 0 ∧ v = 0 then
    (k + 1 - w) * f (k + 1) 0 0 w + (k + 1 - w) * f (k + 1) 0 1 w + (k - w) * f (k + 1) 1 0 w +
    (k - w) * f (k + 1) 1 1 w + ((e : ℚ) - 3 - k + w) * f k 0 0 w +
    ((e : ℚ) - 2 - k + w) * f k 0 1 w + ((e : ℚ) - 2 - k + w) * f k 1 0 w +
    ((e : ℚ) - 1 - k + w) * f k 1 1 w
  else 0

set_option maxHeartbeats 4000000 in
lemma step_ind (e : ℕ) (k u v w : ℤ) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (hw : w = 0 ∨ w = 1) (k' u' v' w' : ℤ) :
    step e (ind (k, u, v, w)) k' u' v' w' = push e k u v w k' u' v' w' := by
  have hu' : u' = 0 ∨ u' = 1 ∨ (u' ≠ 0 ∧ u' ≠ 1) := by omega
  have hv' : v' = 0 ∨ v' = 1 ∨ (v' ≠ 0 ∧ v' ≠ 1) := by omega
  have hw' : w' = 0 ∨ w' = 1 ∨ (w' ≠ 0 ∧ w' ≠ 1) := by omega
  have hk' : k' = k + 1 ∨ k' = k ∨ k' = k - 1 ∨ (k' ≠ k + 1 ∧ k' ≠ k ∧ k' ≠ k - 1) := by omega
  rcases hu' with rfl | rfl | hu' <;> rcases hv' with rfl | rfl | hv' <;>
  simp (disch := omega) only [step, push, psi, ind, Prod.mk.injEq, if_pos, if_neg, true_and,
    and_true, false_and, and_false, if_true, if_false, and_self, mul_zero, add_zero, zero_add] <;>
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
  rcases hw' with rfl | rfl | hw' <;> rcases hk' with rfl | rfl | rfl | hk' <;>
  · try simp (disch := omega) only [if_pos, if_neg, true_and, and_true, false_and, and_false,
      if_true, if_false, and_self]
    try simp
    try ring

lemma step_add (e : ℕ) (f g : ℤ → ℤ → ℤ → ℤ → ℚ) (k u v w : ℤ) :
    step e (fun a b c d => f a b c d + g a b c d) k u v w = step e f k u v w + step e g k u v w := by
  unfold step; split_ifs <;> ring

lemma step_zero (e : ℕ) (k u v w : ℤ) : step e (fun _ _ _ _ => 0) k u v w = 0 := by
  unfold step; split_ifs <;> ring

lemma step_sum {α : Type*} (e : ℕ) (G : α → ℤ → ℤ → ℤ → ℤ → ℚ) (k u v w : ℤ) : ∀ l : List α,
    step e (fun a b c d => (l.map (fun p => G p a b c d)).sum) k u v w =
      (l.map (fun p => step e (G p) k u v w)).sum
  | [] => by simp only [List.map_nil, List.sum_nil]; exact step_zero e k u v w
  | x :: l => by
      simp only [List.map_cons, List.sum_cons]
      rw [step_add, step_sum e G k u v w l]

def Bits (n m : ℕ) : Prop := ∀ p ∈ (R n m).permutations',
  (sU m p = 0 ∨ sU m p = 1) ∧ (sV m p = 0 ∨ sV m p = 1) ∧ (sD n p = 0 ∨ sD n p = 1)

lemma sD_nonneg (n : ℕ) (q : List ℕ) : 0 ≤ sD n q := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  unfold iD; split_ifs <;> norm_num

lemma bits_succ {n t : ℕ} (ht : 1 ≤ t) (hn : t + 4 ≤ n) (hB : Bits n (t + 1)) : Bits n t := by
  intro q hq
  rw [R_succ n t (by omega), List.permutations', List.mem_flatMap] at hq
  obtain ⟨p, hp, hq⟩ := hq
  have hL := lev_of_mem n (t + 1) p hp
  have h1 : st n t q ∈ (List.permutations'Aux t p).map (st n t) := List.mem_map_of_mem hq
  rw [aux_st hL ht hn] at h1
  obtain ⟨g, hg, h2⟩ := List.mem_map.1 h1
  rw [st_eq] at h2
  simp only [Prod.mk.injEq] at h2
  obtain ⟨-, -, hgf⟩ := gap_facts hL hn
  obtain ⟨a, b, c⟩ := hgf g hg
  have hD0 := sD_nonneg n q
  obtain ⟨-, -, hw⟩ := hB p hp
  have hc := cls n t g.1 g.2 ht hn a b c
  omega

lemma N_rec {n t : ℕ} (ht : 1 ≤ t) (hn : t + 4 ≤ n) (hB : Bits n (t + 1)) (k' u' v' w' : ℤ) :
    N n t k' u' v' w' = step (n - (t + 1)) (N n (t + 1)) k' u' v' w' := by
  rw [N_succ ht hn]
  have h1 : N n (t + 1) = fun a b c d =>
      (((R n (t + 1)).permutations').map (fun p => ind (st n (t + 1) p) a b c d)).sum := rfl
  rw [h1, step_sum]
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨hu, hv, hw⟩ := hB p hp
  rw [st_eq, step_ind _ _ _ _ _ hu hv hw]

def base (k u v w : ℤ) : ℚ :=
  2 * ind (3, 1, 1, 1) k u v w + 2 * ind (1, 0, 1, 0) k u v w + 2 * ind (2, 1, 0, 1) k u v w

/-- the table of state counts for e people besides person 0 -/
def F : ℕ → ℤ → ℤ → ℤ → ℤ → ℚ
  | 0 => fun _ _ _ _ => 0
  | (e + 1) => if e = 2 then base else step e (F e)

lemma F_succ (e : ℕ) (he : 3 ≤ e) : F (e + 1) = step e (F e) := by
  show (if e = 2 then base else step e (F e)) = _
  rw [if_neg (by omega)]

lemma perms3 (a b c : ℕ) : [a, b, c].permutations' =
    [[a, b, c], [b, a, c], [b, c, a], [a, c, b], [c, a, b], [c, b, a]] := rfl

lemma st3 (n m a b c : ℕ) : st n m [a, b, c] =
    phi n m (0, a) + (phi n m (a, b) + (phi n m (b, c) + (phi n m (c, 0) + 0))) := rfl

lemma base_st (m : ℕ) (hm : 1 ≤ m) :
    st (m + 3) m [m, m + 1, m + 2] = (3, 1, 1, 1) ∧ st (m + 3) m [m + 1, m, m + 2] = (2, 1, 0, 1) ∧
    st (m + 3) m [m + 1, m + 2, m] = (1, 0, 1, 0) ∧ st (m + 3) m [m, m + 2, m + 1] = (1, 0, 1, 0) ∧
    st (m + 3) m [m + 2, m, m + 1] = (2, 1, 0, 1) ∧ st (m + 3) m [m + 2, m + 1, m] = (3, 1, 1, 1) := by
  simp only [st3, phi, iK, iU, iV, iD]
  simp (disch := omega) only [if_pos, if_neg]
  have hm0 : m ≠ 0 := by omega
  simp [hm0]

lemma R3 (m : ℕ) : R (m + 3) m = [m, m + 1, m + 2] := by
  unfold R
  have : m + 3 - m = 3 := by omega
  rw [this]; rfl

lemma base_N (m : ℕ) (hm : 1 ≤ m) (k u v w : ℤ) : N (m + 3) m k u v w = base k u v w := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := base_st m hm
  unfold N base
  rw [R3, perms3]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2, h3, h4, h5, h6]
  ring

lemma base_bits (m : ℕ) (hm : 1 ≤ m) : Bits (m + 3) m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := base_st m hm
  intro p hp
  rw [R3, perms3] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [st_eq] at h1; simp only [Prod.mk.injEq] at h1; omega
  · rw [st_eq] at h2; simp only [Prod.mk.injEq] at h2; omega
  · rw [st_eq] at h3; simp only [Prod.mk.injEq] at h3; omega
  · rw [st_eq] at h4; simp only [Prod.mk.injEq] at h4; omega
  · rw [st_eq] at h5; simp only [Prod.mk.injEq] at h5; omega
  · rw [st_eq] at h6; simp only [Prod.mk.injEq] at h6; omega

/-- the state counts of the arrangements of 0, m, ..., n-1 are given by the table F -/
theorem NF (e : ℕ) (he : 3 ≤ e) : ∀ n m : ℕ, 1 ≤ m → n = m + e →
    Bits n m ∧ ∀ k u v w, N n m k u v w = F e k u v w := by
  induction e, he using Nat.le_induction with
  | base =>
    intro n m hm hn; subst hn
    exact ⟨base_bits m hm, fun k u v w => base_N m hm k u v w⟩
  | succ e he ih =>
    intro n m hm hn
    obtain ⟨hB, hN⟩ := ih n (m + 1) (by omega) (by omega)
    refine ⟨bits_succ hm (by omega) hB, fun k u v w => ?_⟩
    rw [N_rec hm (by omega) hB, F_succ e he]
    have h1 : N n (m + 1) = F e := by funext a b c d; exact hN a b c d
    have h2 : n - (m + 1) = e := by omega
    rw [h1, h2]

end Seat

namespace Seat

def P0 (x : ℚ) (u v w : ℤ) : ℚ :=
  if u = 0 ∧ v = 0 ∧ w = 0 then 0 else
  if u = 0 ∧ v = 0 ∧ w = 1 then 0 else
  if u = 0 ∧ v = 1 ∧ w = 0 then 0 else
  if u = 0 ∧ v = 1 ∧ w = 1 then 0 else
  if u = 1 ∧ v = 0 ∧ w = 0 then 0 else
  if u = 1 ∧ v = 0 ∧ w = 1 then 0 else
  if u = 1 ∧ v = 1 ∧ w = 0 then 0 else
  if u = 1 ∧ v = 1 ∧ w = 1 then 2 else
  0

def S0 (e : ℕ) (u v w : ℤ) : ℚ :=
  0

def G0 (e : ℕ) (u v w : ℤ) : ℚ := if e ≤ 0 then S0 e u v w else P0 (e : ℚ) u v w

def P1 (x : ℚ) (u v w : ℤ) : ℚ :=
  if u = 0 ∧ v = 0 ∧ w = 0 then 0 else
  if u = 0 ∧ v = 0 ∧ w = 1 then 0 else
  if u = 0 ∧ v = 1 ∧ w = 0 then 0 else
  if u = 0 ∧ v = 1 ∧ w = 1 then 0 else
  if u = 1 ∧ v = 0 ∧ w = 0 then 0 else
  if u = 1 ∧ v = 0 ∧ w = 1 then 2 * x - 4 else
  if u = 1 ∧ v = 1 ∧ w = 0 then 0 else
  if u = 1 ∧ v = 1 ∧ w = 1 then 0 else
  0

def S1 (e : ℕ) (u v w : ℤ) : ℚ :=
  0

def G1 (e : ℕ) (u v w : ℤ) : ℚ := if e ≤ 1 then S1 e u v w else P1 (e : ℚ) u v w

def P2 (x : ℚ) (u v w : ℤ) : ℚ :=
  if u = 0 ∧ v = 0 ∧ w = 0 then 0 else
  if u = 0 ∧ v = 0 ∧ w = 1 then 2 * x - 6 else
  if u = 0 ∧ v = 1 ∧ w = 0 then 2 else
  if u = 0 ∧ v = 1 ∧ w = 1 then 2 * x - 6 else
  if u = 1 ∧ v = 0 ∧ w = 0 then 2 * x - 6 else
  if u = 1 ∧ v = 0 ∧ w = 1 then 4 * x ^ 2 - 26 * x + 42 else
  if u = 1 ∧ v = 1 ∧ w = 0 then 2 * x - 6 else
  if u = 1 ∧ v = 1 ∧ w = 1 then 1 * x ^ 2 - 7 * x + 12 else
  0

def S2 (e : ℕ) (u v w : ℤ) : ℚ :=
  0

def G2 (e : ℕ) (u v w : ℤ) : ℚ := if e ≤ 2 then S2 e u v w else P2 (e : ℚ) u v w

def P3 (x : ℚ) (u v w : ℤ) : ℚ :=
  if u = 0 ∧ v = 0 ∧ w = 0 then 2 * x - 8 else
  if u = 0 ∧ v = 0 ∧ w = 1 then 8 * x ^ 2 - 64 * x + 128 else
  if u = 0 ∧ v = 1 ∧ w = 0 then 8 * x - 28 else
  if u = 0 ∧ v = 1 ∧ w = 1 then 4 * x ^ 2 - 32 * x + 64 else
  if u = 1 ∧ v = 0 ∧ w = 0 then 8 * x ^ 2 - 64 * x + 128 else
  if u = 1 ∧ v = 0 ∧ w = 1 then (25 / 3 : ℚ) * x ^ 3 - 109 * x ^ 2 + (1424 / 3 : ℚ) * x - 688 else
  if u = 1 ∧ v = 1 ∧ w = 0 then 4 * x ^ 2 - 32 * x + 64 else
  if u = 1 ∧ v = 1 ∧ w = 1 then (4 / 3 : ℚ) * x ^ 3 - 18 * x ^ 2 + (242 / 3 : ℚ) * x - 120 else
  0

def S3 (e : ℕ) (u v w : ℤ) : ℚ :=
  0

def G3 (e : ℕ) (u v w : ℤ) : ℚ := if e ≤ 3 then S3 e u v w else P3 (e : ℚ) u v w

/-- the closed form of the table F on the top diagonals -/
def Gt (e : ℕ) (k u v w : ℤ) : ℚ :=
  if (e : ℤ) < k then 0 else
  if k = (e : ℤ) - 0 then G0 e u v w else
  if k = (e : ℤ) - 1 then G1 e u v w else
  if k = (e : ℤ) - 2 then G2 e u v w else
  if k = (e : ℤ) - 3 then G3 e u v w else
  0

end Seat

namespace Seat

lemma step_congr (e : ℕ) (f g : ℤ → ℤ → ℤ → ℤ → ℚ) (k u v w : ℤ) (hw : w = 0 ∨ w = 1)
    (h : ∀ κ a b c, k - 1 ≤ κ → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
      f κ a b c = g κ a b c) :
    step e f k u v w = step e g k u v w := by
  have h1 : ∀ κ a b, k - 1 ≤ κ → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → f κ a b w = g κ a b w :=
    fun κ a b hκ ha hb => h κ a b w hκ ha hb hw
  have h2 : ∀ κ a b, k - 1 ≤ κ → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → f κ a b 1 = g κ a b 1 :=
    fun κ a b hκ ha hb => h κ a b 1 hκ ha hb (Or.inr rfl)
  have z : (0 : ℤ) = 0 ∨ (0 : ℤ) = 1 := Or.inl rfl
  have o : (1 : ℤ) = 0 ∨ (1 : ℤ) = 1 := Or.inr rfl
  unfold step
  rw [h1 (k - 1) 0 1 (by omega) z o, h1 (k - 1) 1 1 (by omega) o o, h1 (k - 1) 0 0 (by omega) z z,
    h1 (k - 1) 1 0 (by omega) o z, h1 k 0 0 (by omega) z z, h1 k 0 1 (by omega) z o,
    h1 k 1 0 (by omega) o z, h1 k 1 1 (by omega) o o, h1 (k + 1) 0 0 (by omega) z z,
    h1 (k + 1) 0 1 (by omega) z o, h1 (k + 1) 1 0 (by omega) o z, h1 (k + 1) 1 1 (by omega) o o,
    h2 (k + 1) 0 0 (by omega) z z, h2 (k + 1) 0 1 (by omega) z o, h2 (k + 1) 1 0 (by omega) o z,
    h2 (k + 1) 1 1 (by omega) o o]

lemma gs_zero (e : ℕ) (k u v w : ℤ) (hk : (e : ℤ) + 1 < k) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (hw : w = 0 ∨ w = 1) : Gt (e + 1) k u v w = step e (Gt e) k u v w := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
  · simp (disch := omega) only [step, Gt, if_pos, if_neg, true_and, and_true, false_and, and_false, if_true, if_false, and_self]
    try simp

set_option maxHeartbeats 1000000 in
lemma gs0 (e : ℕ) (he : 3 ≤ e) (u v w : ℤ) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (hw : w = 0 ∨ w = 1) :
    Gt (e + 1) ((e : ℤ) + 1 - 0) u v w = step e (Gt e) ((e : ℤ) + 1 - 0) u v w := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
  · simp (maxSteps := 4000000) (disch := omega) only [step, Gt, G0, P0, S0, if_pos, if_neg, true_and, and_true, false_and, and_false, if_true, if_false, and_self]
    try (push_cast; ring)

set_option maxHeartbeats 1000000 in
lemma gs1 (e : ℕ) (he : 3 ≤ e) (u v w : ℤ) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (hw : w = 0 ∨ w = 1) :
    Gt (e + 1) ((e : ℤ) + 1 - 1) u v w = step e (Gt e) ((e : ℤ) + 1 - 1) u v w := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
  · simp (maxSteps := 4000000) (disch := omega) only [step, Gt, G0, P0, S0, G1, P1, S1, if_pos, if_neg, true_and, and_true, false_and, and_false, if_true, if_false, and_self]
    try (push_cast; ring)

set_option maxHeartbeats 1000000 in
lemma gs2 (e : ℕ) (he : 3 ≤ e) (u v w : ℤ) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (hw : w = 0 ∨ w = 1) :
    Gt (e + 1) ((e : ℤ) + 1 - 2) u v w = step e (Gt e) ((e : ℤ) + 1 - 2) u v w := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
  · simp (maxSteps := 4000000) (disch := omega) only [step, Gt, G0, P0, S0, G1, P1, S1, G2, P2, S2, if_pos, if_neg, true_and, and_true, false_and, and_false, if_true, if_false, and_self]
    try (push_cast; ring)

set_option maxHeartbeats 4000000 in
lemma gs3 (e : ℕ) (he : 3 ≤ e) (u v w : ℤ) (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (hw : w = 0 ∨ w = 1) :
    Gt (e + 1) ((e : ℤ) + 1 - 3) u v w = step e (Gt e) ((e : ℤ) + 1 - 3) u v w := by
  by_cases hbig : 4 ≤ e
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    · simp (maxSteps := 4000000) (disch := omega) only [step, Gt, G0, P0, S0, G1, P1, S1, G2, P2, S2, G3, P3, S3, if_pos, if_neg, true_and, and_true, false_and, and_false, if_true, if_false, and_self]
      try (push_cast; ring)
  · interval_cases e <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
      norm_num [step, Gt, G0, P0, S0, G1, P1, S1, G2, P2, S2, G3, P3, S3]

end Seat

namespace Seat

lemma F3 : F 3 = base := by
  show (if (2 : ℕ) = 2 then base else step 2 (F 2)) = base
  rw [if_pos rfl]

/-- the table F agrees with the closed form on the top four diagonals -/
theorem CF (e : ℕ) (he : 3 ≤ e) : ∀ k u v w : ℤ, (e : ℤ) - 3 ≤ k → (u = 0 ∨ u = 1) →
    (v = 0 ∨ v = 1) → (w = 0 ∨ w = 1) → F e k u v w = Gt e k u v w := by
  induction e, he using Nat.le_induction with
  | base =>
    intro k u v w hk hu hv hw
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 3 < k := by omega
    rw [F3]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    rcases hk' with rfl | rfl | rfl | rfl | hk' <;>
    · simp (disch := omega) only [base, ind, Gt, G0, P0, S0, G1, P1, S1, G2, P2, S2, G3, P3, S3,
        Prod.mk.injEq, Nat.cast_ofNat, if_pos, if_neg, true_and, and_true, false_and, and_false,
        if_true, if_false, and_self, mul_zero, add_zero, zero_add]
      try norm_num
  | succ e he ih =>
    intro k u v w hk hu hv hw
    rw [F_succ e he, step_congr e (F e) (Gt e) k u v w hw
      (fun κ a b c hκ ha hb hc => ih κ a b c (by push_cast at hk; omega) ha hb hc)]
    have hk' : (e : ℤ) + 1 < k ∨ k = (e : ℤ) + 1 - 0 ∨ k = (e : ℤ) + 1 - 1 ∨ k = (e : ℤ) + 1 - 2 ∨
        k = (e : ℤ) + 1 - 3 := by push_cast at hk; omega
    rcases hk' with h | rfl | rfl | rfl | rfl
    · exact (gs_zero e k u v w h hu hv hw).symm
    · exact (gs0 e he u v w hu hv hw).symm
    · exact (gs1 e he u v w hu hv hw).symm
    · exact (gs2 e he u v w hu hv hw).symm
    · exact (gs3 e he u v w hu hv hw).symm

lemma perms_len (l : List ℕ) : l.permutations'.length = l.length.factorial := by
  rw [← (List.permutations_perm_permutations' l).length_eq, List.length_permutations]

lemma perms_nodup (l : List ℕ) (h : l.Nodup) : l.permutations'.Nodup :=
  ((List.permutations_perm_permutations' l).nodup_iff).1 (List.nodup_permutations l h)

lemma sum_affine {α : Type*} (c d : ℚ) (f : α → ℚ) : ∀ L : List α,
    (L.map (fun p => c * f p + d)).sum = c * (L.map f).sum + d * L.length
  | [] => by simp
  | a :: L => by
      simp only [List.map_cons, List.sum_cons, sum_affine c d f L, List.length_cons]
      push_cast; ring

/-- total number of kept path pairs, and of arrangements with 0 next to m, at level m -/
def TK (n m : ℕ) : ℚ := (((R n m).permutations').map (fun p => (sK n p : ℚ))).sum
def TV (n m : ℕ) : ℚ := (((R n m).permutations').map (fun p => (sV m p : ℚ))).sum

lemma aux_tot {n t : ℕ} {p : List ℕ} (hL : Lev n (t + 1) p) (ht : 1 ≤ t) (hn : t + 4 ≤ n) :
    ((List.permutations'Aux t p).map (fun q => (sK n q : ℚ))).sum =
      ((n - (t + 1) : ℕ) : ℚ) * sK n p + 2 ∧
    ((List.permutations'Aux t p).map (fun q => (sV t q : ℚ))).sum = 0 * (sK n p : ℚ) + 2 := by
  have h1 : (List.permutations'Aux t p).map (fun q => (sK n q : ℚ)) =
      ((List.permutations'Aux t p).map (st n t)).map (fun s => (s.1 : ℚ)) := by
    rw [List.map_map]; apply List.map_congr_left; intro q _; simp [st_eq]
  have h2 : (List.permutations'Aux t p).map (fun q => (sV t q : ℚ)) =
      ((List.permutations'Aux t p).map (st n t)).map (fun s => (s.2.2.1 : ℚ)) := by
    rw [List.map_map]; apply List.map_congr_left; intro q _; simp [st_eq]
  constructor
  · rw [h1, aux_st hL ht hn, List.map_map]
    refine (gapsum hL ht hn (fun a1 a2 _ _ => ((sK n p - a1 + a2 : ℤ) : ℚ))).trans ?_
    push_cast; ring
  · rw [h2, aux_st hL ht hn, List.map_map]
    refine (gapsum hL ht hn (fun _ _ a3 _ => ((a3 : ℤ) : ℚ))).trans ?_
    push_cast; ring

lemma tot_succ {n t : ℕ} (ht : 1 ≤ t) (hn : t + 4 ≤ n) :
    TK n t = ((n - (t + 1) : ℕ) : ℚ) * TK n (t + 1) + 2 * ((n - (t + 1)).factorial : ℚ) ∧
    TV n t = 2 * ((n - (t + 1)).factorial : ℚ) := by
  have hlen : ((R n (t + 1)).permutations').length = (n - (t + 1)).factorial := by
    rw [perms_len]; simp [R]
  have e1 : ((R n (t + 1)).permutations').map (fun p =>
      ((List.permutations'Aux t p).map (fun q => (sK n q : ℚ))).sum) =
      ((R n (t + 1)).permutations').map (fun p => ((n - (t + 1) : ℕ) : ℚ) * sK n p + 2) :=
    List.map_congr_left (fun p hp => (aux_tot (lev_of_mem n (t + 1) p hp) ht hn).1)
  have e2 : ((R n (t + 1)).permutations').map (fun p =>
      ((List.permutations'Aux t p).map (fun q => (sV t q : ℚ))).sum) =
      ((R n (t + 1)).permutations').map (fun p => 0 * (sK n p : ℚ) + 2) :=
    List.map_congr_left (fun p hp => (aux_tot (lev_of_mem n (t + 1) p hp) ht hn).2)
  constructor
  · unfold TK
    rw [R_succ n t (by omega), List.permutations', sum_flatMap', e1, sum_affine, hlen]
  · unfold TV
    rw [R_succ n t (by omega), List.permutations', sum_flatMap', e2, sum_affine, hlen]
    ring

lemma tot (e : ℕ) (he : 3 ≤ e) : ∀ n m : ℕ, 1 ≤ m → n = m + e →
    TK n m = 2 * (e.factorial : ℚ) ∧ TV n m = 2 * ((e - 1).factorial : ℚ) := by
  induction e, he using Nat.le_induction with
  | base =>
    intro n m hm hn; subst hn
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := base_st m hm
    rw [st_eq] at h1 h2 h3 h4 h5 h6
    simp only [Prod.mk.injEq] at h1 h2 h3 h4 h5 h6
    unfold TK TV
    rw [R3, perms3]
    obtain ⟨a1, -, c1, -⟩ := h1
    obtain ⟨a2, -, c2, -⟩ := h2
    obtain ⟨a3, -, c3, -⟩ := h3
    obtain ⟨a4, -, c4, -⟩ := h4
    obtain ⟨a5, -, c5, -⟩ := h5
    obtain ⟨a6, -, c6, -⟩ := h6
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a1, a2, a3, a4, a5, a6,
      c1, c2, c3, c4, c5, c6]
    norm_num [Nat.factorial]
  | succ e he ih =>
    intro n m hm hn
    obtain ⟨hK, hV⟩ := ih n (m + 1) (by omega) (by omega)
    obtain ⟨h1, h2⟩ := tot_succ (n := n) (t := m) hm (by omega)
    have h3 : n - (m + 1) = e := by omega
    rw [h3] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [h1, hK, Nat.factorial_succ]; push_cast; ring
    · rw [h2]; simp

end Seat

namespace Seat
open OMA.S_oeis_a326397_c2

/-- kept pairs of the arrangement 0, p, counted as in the statement -/
def sh (n : ℕ) (p : List ℕ) : ℕ := (ch 0 p 0).countP (fun ab => oldPair n ab.1 ab.2)

lemma old_eq (n x y : ℕ) (hn : 4 ≤ n) (hx : x = 0 ∨ (0 + 1 ≤ x ∧ x < n))
    (hy : y = 0 ∨ (0 + 1 ≤ y ∧ y < n)) (hxy : x ≠ y) :
    (if oldPair n x y = true then (1 : ℤ) else 0) = iK n x y + iV 1 x y := by
  have hx' : (x + 1) % n = if x + 1 = n then 0 else x + 1 := by
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hy' : (y + 1) % n = if y + 1 = n then 0 else y + 1 := by
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  unfold oldPair iK iV
  rw [hx', hy']
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

lemma sh_eq {n : ℕ} {p : List ℕ} (hL : Lev n 1 p) (hn : 4 ≤ n) :
    (sh n p : ℤ) = sK n p + sV 1 p := by
  obtain ⟨-, -, hg⟩ := gap_facts (t := 0) hL (by omega)
  have h1 : (sh n p : ℤ) =
      ((ch 0 p 0).map (fun g => if oldPair n g.1 g.2 = true then (1 : ℤ) else 0)).sum := by
    rw [sum_ind]; unfold sh; simp
  have h2 : (ch 0 p 0).map (fun g => if oldPair n g.1 g.2 = true then (1 : ℤ) else 0) =
      (ch 0 p 0).map (fun g => iK n g.1 g.2 + iV 1 g.1 g.2) := by
    apply List.map_congr_left
    intro g hgm
    obtain ⟨a, b, c⟩ := hg g hgm
    exact old_eq n g.1 g.2 hn a b c
  rw [h1, h2, List.sum_map_add]; rfl

lemma kept_cons (n x : ℕ) (s : List ℕ) :
    kept n (x :: s) = (ch x s x).countP (fun ab => oldPair n ab.1 ab.2) := by
  unfold kept ch
  rw [List.rotate_cons_succ, List.rotate_zero]

lemma kept_rotate (n : ℕ) (q : List ℕ) (i : ℕ) : kept n (q.rotate i) = kept n q := by
  unfold kept
  rw [List.rotate_rotate, add_comm, ← List.rotate_rotate]
  have h := List.zipWith_rotate_distrib Prod.mk q (q.rotate 1) i (by simp)
  have h2 : (q.rotate i).zip ((q.rotate 1).rotate i) = (q.zip (q.rotate 1)).rotate i := h.symm
  rw [h2]
  exact (List.rotate_perm _ _).countP_eq _

lemma kept_app (n x : ℕ) (l r : List ℕ) :
    kept n (l ++ x :: r) = (ch x (r ++ l) x).countP (fun ab => oldPair n ab.1 ab.2) := by
  rw [← kept_rotate n (l ++ x :: r) l.length, List.rotate_append_length_eq, List.cons_append,
    kept_cons]

lemma old_swap (n : ℕ) : (fun ab : ℕ × ℕ => oldPair n ab.1 ab.2) ∘ Prod.swap =
    fun ab => oldPair n ab.1 ab.2 := by
  funext ab
  simp [oldPair, Bool.or_comm]

lemma kept_reverse (n : ℕ) (q : List ℕ) : kept n q.reverse = kept n q := by
  cases q with
  | nil => rfl
  | cons x s =>
    have h1 : (x :: s).reverse = s.reverse ++ x :: [] := by simp
    rw [h1, kept_app, kept_cons, List.nil_append]
    have h2 : ch x s.reverse x = ((ch x s x).map Prod.swap).reverse := by
      unfold ch
      rw [List.zip_swap]
      have h3 := List.reverse_zipWith (f := Prod.mk) (l := s ++ [x]) (l' := x :: s) (by simp)
      have h4 : ((s ++ [x]).zip (x :: s)).reverse = (s ++ [x]).reverse.zip (x :: s).reverse := h3
      rw [h4]; simp
    rw [h2, List.countP_reverse, List.countP_map, old_swap]

lemma aux_split (t : ℕ) : ∀ (p : List ℕ) (f : List ℕ → ℚ),
    ((List.permutations'Aux t p).map f).sum =
      ∑ i ∈ Finset.range (p.length + 1), f (p.take i ++ t :: p.drop i)
  | [], f => by simp [List.permutations'Aux]
  | y :: ys, f => by
      have ih := aux_split t ys (fun q => f (y :: q))
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.permutations'Aux, List.map_cons, List.map_map, List.sum_cons, List.take_zero,
        List.drop_zero, List.nil_append, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      rw [add_comm]
      congr 1

lemma list_finset_swap {α : Type*} (s : Finset ℕ) (g : ℕ → α → ℚ) : ∀ L : List α,
    (L.map (fun p => ∑ i ∈ s, g i p)).sum = ∑ i ∈ s, (L.map (g i)).sum
  | [] => by simp
  | a :: L => by
      simp only [List.map_cons, List.sum_cons, list_finset_swap s g L, Finset.sum_add_distrib]

lemma rot_sum (l : List ℕ) (hl : l.Nodup) (g : List ℕ → ℚ) (i : ℕ) :
    ((l.permutations').map (fun p => g (p.rotate i))).sum = ((l.permutations').map g).sum := by
  have hnd := perms_nodup l hl
  have h1 : ((l.permutations').map (fun p => p.rotate i)).Perm (l.permutations') := by
    apply (List.subperm_of_subset (hnd.map (List.rotate_injective i)) ?_).perm_of_length_le
      (by simp)
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact List.mem_permutations'.2 ((List.rotate_perm p i).trans (List.mem_permutations'.1 hp))
  have h2 : (l.permutations').map (fun p => g (p.rotate i)) =
      ((l.permutations').map (fun p => p.rotate i)).map g := by
    rw [List.map_map]; rfl
  rw [h2]
  exact (h1.map g).sum_eq

/-- seatings with k kept pairs, all orders -/
def cA (n k : ℕ) : ℚ :=
  (((List.range n).permutations').map (fun q => if kept n q = k then (1 : ℚ) else 0)).sum
/-- arrangements 0, p with k kept pairs -/
def cC (n k : ℕ) : ℚ :=
  (((R n 1).permutations').map (fun p => if sh n p = k then (1 : ℚ) else 0)).sum

lemma cA_eq (n k : ℕ) (hn : 1 ≤ n) : cA n k = n * cC n k := by
  have hr : List.range n = 0 :: R n 1 := by
    rw [List.range_eq_range', ← R_succ n 0 hn]; simp [R]
  unfold cA
  rw [hr, List.permutations', sum_flatMap']
  have h1 : ((R n 1).permutations').map (fun p => ((List.permutations'Aux 0 p).map
      (fun q => if kept n q = k then (1 : ℚ) else 0)).sum) =
      ((R n 1).permutations').map (fun p => ∑ i ∈ Finset.range n,
        (fun p' => if sh n p' = k then (1 : ℚ) else 0) (p.rotate i)) := by
    apply List.map_congr_left
    intro p hp
    have hL := lev_of_mem n 1 p hp
    rw [aux_split, hL.len, Nat.sub_add_cancel hn]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ p.length := by rw [hL.len]; have := Finset.mem_range.1 hi; omega
    rw [kept_app, List.rotate_eq_drop_append_take hi']; rfl
  rw [h1, list_finset_swap]
  have h2 : ∀ i ∈ Finset.range n, (((R n 1).permutations').map
      (fun p => (fun p' => if sh n p' = k then (1 : ℚ) else 0) (p.rotate i))).sum = cC n k := by
    intro i _
    exact rot_sum (R n 1) (List.nodup_range' ..) (fun p' => if sh n p' = k then (1 : ℚ) else 0) i
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Seat

namespace Seat
open OMA.S_oeis_a326397_c2

lemma cnt_split (a b f : List ℕ → ℕ) (k : ℕ) : ∀ L : List (List ℕ),
    (∀ q ∈ L, a q ≠ b q) →
    L.countP (fun q => decide (f q = k)) =
      L.countP (fun q => decide (a q < b q) && decide (f q = k)) +
      L.countP (fun q => decide (b q < a q) && decide (f q = k))
  | [], _ => by simp
  | q :: L, hne => by
      have ih := cnt_split a b f k L (fun q' h => hne q' (List.mem_cons_of_mem _ h))
      have hq := hne q List.mem_cons_self
      simp only [List.countP_cons, ih]
      by_cases hfk : f q = k <;> rcases lt_or_gt_of_ne hq with h | h <;>
        simp [hfk, h, not_lt.2 h.le] <;> omega

lemma half (L : List (List ℕ)) (hnd : L.Nodup) (hrev : ∀ q ∈ L, q.reverse ∈ L)
    (f : List ℕ → ℕ) (hf : ∀ q, f q.reverse = f q)
    (hne : ∀ q ∈ L, q.headD 0 ≠ q.getLastD 0) (k : ℕ) :
    2 * (L.filter fun q => decide (q.headD 0 < q.getLastD 0) && decide (f q = k)).length =
      (L.filter fun q => decide (f q = k)).length := by
  have h1 := cnt_split (fun q => q.headD 0) (fun q => q.getLastD 0) f k L hne
  simp only [List.countP_eq_length_filter] at h1
  have hA : (L.filter fun q => decide (q.headD 0 < q.getLastD 0) && decide (f q = k)).Nodup :=
    hnd.filter _
  have hB : (L.filter fun q => decide (q.getLastD 0 < q.headD 0) && decide (f q = k)).Nodup :=
    hnd.filter _
  have h2 : ((L.filter fun q => decide (q.headD 0 < q.getLastD 0) && decide (f q = k)).map
      List.reverse).Perm
      (L.filter fun q => decide (q.getLastD 0 < q.headD 0) && decide (f q = k)) := by
    apply (List.perm_ext_iff_of_nodup (hA.map List.reverse_injective) hB).2
    intro q
    simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨hp, h3, h4⟩, rfl⟩
      refine ⟨hrev p hp, ?_, by rw [hf]; exact h4⟩
      simpa using h3
    · rintro ⟨hq, h3, h4⟩
      refine ⟨q.reverse, ⟨hrev q hq, ?_, by rw [hf]; exact h4⟩, List.reverse_reverse q⟩
      simpa using h3
  have h3 := h2.length_eq
  rw [List.length_map] at h3
  omega

lemma head_ne (n : ℕ) (hn : 2 ≤ n) (q : List ℕ) (hq : q ∈ (List.range n).permutations') :
    q.headD 0 ≠ q.getLastD 0 := by
  have hp := List.mem_permutations'.1 hq
  have hnd : q.Nodup := (hp.nodup_iff).2 List.nodup_range
  have hlen : q.length = n := by rw [hp.length_eq, List.length_range]
  match q, hnd, hlen with
  | [], _, hlen => simp at hlen; omega
  | [x], _, hlen => simp at hlen; omega
  | x :: y :: s, hnd, _ =>
    intro h
    have h1 : (x :: y :: s).getLastD 0 ∈ y :: s := by
      simp only [List.getLastD_eq_getLast?, List.getLast?_cons_cons]
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y s)]
      exact List.getLast_mem _
    have h2 : x ∉ y :: s := (List.nodup_cons.1 hnd).1
    apply h2
    have h3 : (x :: y :: s).headD 0 = x := rfl
    rw [← h3, h]; exact h1

lemma sum_indQ {α : Type*} (P : α → Prop) [DecidablePred P] : ∀ l : List α,
    (l.map (fun q => if P q then (1 : ℚ) else 0)).sum = (l.filter (fun q => decide (P q))).length
  | [] => by simp
  | a :: l => by
      by_cases h : P a
      · simp [h, sum_indQ P l]; ring
      · simp [h, sum_indQ P l]

lemma entry_eq (n k : ℕ) (hn : 2 ≤ n) : (entry n k : ℚ) = n * cC n k / 2 := by
  have h1 := half ((List.range n).permutations') (perms_nodup _ List.nodup_range)
    (fun q hq => List.mem_permutations'.2
      ((List.reverse_perm q).trans (List.mem_permutations'.1 hq)))
    (kept n) (kept_reverse n) (head_ne n hn) k
  have h2 : cA n k = (((List.range n).permutations').filter
      (fun q => decide (kept n q = k))).length := sum_indQ _ _
  have h3 : (2 : ℚ) * entry n k = cA n k := by
    rw [h2, ← h1]; unfold entry; push_cast; ring
  rw [← cA_eq n k (by omega), ← h3]; ring

/-- the count of arrangements by kept pairs, through the state counts -/
lemma cC_eq (n k : ℕ) (hn : 4 ≤ n) : cC n k =
    N n 1 k 0 0 0 + N n 1 k 0 0 1 + N n 1 (k - 1) 0 1 0 + N n 1 (k - 1) 0 1 1 +
    N n 1 k 1 0 0 + N n 1 k 1 0 1 + N n 1 (k - 1) 1 1 0 + N n 1 (k - 1) 1 1 1 := by
  obtain ⟨hB, -⟩ := NF (n - 1) (by omega) n 1 le_rfl (by omega)
  unfold cC N
  simp only [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨hu, hv, hw⟩ := hB p hp
  have hsh := sh_eq (lev_of_mem n 1 p hp) hn
  rw [st_eq]
  unfold ind
  simp only [Prod.mk.injEq]
  by_cases hk : sh n p = k <;> rcases hu with hu | hu <;> rcases hv with hv | hv <;>
    rcases hw with hw | hw <;>
  · rw [hu, hv, hw]
    simp (disch := omega) only [if_pos, if_neg, true_and, and_true, false_and, and_false,
      if_true, if_false, and_self]
    try norm_num

end Seat

namespace Seat
open OMA.S_oeis_a326397_c2 Filter Topology

set_option maxHeartbeats 1000000 in
lemma diag3 (e : ℕ) (he : 4 ≤ e) :
    cC (e + 1) (e + 1 - 3) = 2 * ((e : ℚ) + 1) * ((e : ℚ) - 3) * (2 * (e : ℚ) - 5) / 3 := by
  obtain ⟨-, hN⟩ := NF e (by omega) (e + 1) 1 le_rfl (by omega)
  have hG : ∀ κ u v w : ℤ, (e : ℤ) - 3 ≤ κ → (u = 0 ∨ u = 1) → (v = 0 ∨ v = 1) →
      (w = 0 ∨ w = 1) → N (e + 1) 1 κ u v w = Gt e κ u v w :=
    fun κ u v w h1 h2 h3 h4 => (hN κ u v w).trans (CF e (by omega) κ u v w h1 h2 h3 h4)
  have hk : ((e + 1 - 3 : ℕ) : ℤ) = (e : ℤ) - 2 := by omega
  have z : (0 : ℤ) = 0 ∨ (0 : ℤ) = 1 := Or.inl rfl
  have o : (1 : ℤ) = 0 ∨ (1 : ℤ) = 1 := Or.inr rfl
  rw [cC_eq (e + 1) _ (by omega), hk, hG _ 0 0 0 (by omega) z z z, hG _ 0 0 1 (by omega) z z o,
    hG _ 0 1 0 (by omega) z o z, hG _ 0 1 1 (by omega) z o o, hG _ 1 0 0 (by omega) o z z,
    hG _ 1 0 1 (by omega) o z o, hG _ 1 1 0 (by omega) o o z, hG _ 1 1 1 (by omega) o o o]
  simp (maxSteps := 4000000) (disch := omega) only [Gt, G0, P0, S0, G1, P1, S1, G2, P2, S2, G3,
    P3, S3, if_pos, if_neg, true_and, and_true, false_and, and_false, if_true, if_false, and_self]
  push_cast; ring

lemma entry3 (n : ℕ) (hn : 4 < n) : (entry n (n - 3) : ℚ) =
    2 / 3 * ((n : ℚ) - 3) ^ 4 + 3 * ((n : ℚ) - 3) ^ 3 + 1 / 3 * ((n : ℚ) - 3) ^ 2 -
      7 * ((n : ℚ) - 3) + 3 := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 1 := ⟨n - 1, by omega⟩
  rw [entry_eq _ _ (by omega), diag3 e (by omega)]
  push_cast; ring

lemma sh_le {n : ℕ} {p : List ℕ} (hL : Lev n 1 p) (hn : 4 ≤ n) : sh n p ≤ n := by
  have h1 : sh n p ≤ (ch 0 p 0).length := List.countP_le_length
  rw [ch_len, hL.len] at h1
  omega

lemma sum_k (n : ℕ) (hn : 4 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (k : ℚ) * cC n k = TK n 1 + TV n 1 ∧
    ∑ k ∈ Finset.range (n + 1), cC n k = ((n - 1).factorial : ℚ) := by
  constructor
  · unfold cC TK TV
    simp only [← List.sum_map_mul_left]
    rw [← list_finset_swap, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro p hp
    have hL := lev_of_mem n 1 p hp
    have h1 : (sh n p : ℚ) = (sK n p : ℚ) + (sV 1 p : ℚ) := by exact_mod_cast sh_eq hL hn
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by have := sh_le hL hn; omega)), h1]
  · unfold cC
    rw [← list_finset_swap]
    have h2 : ((R n 1).permutations').map (fun p => ∑ k ∈ Finset.range (n + 1),
        (if sh n p = k then (1 : ℚ) else 0)) = ((R n 1).permutations').map (fun _ => (0 : ℚ) * 0 + 1) := by
      apply List.map_congr_left
      intro p hp
      have hL := lev_of_mem n 1 p hp
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by have := sh_le hL hn; omega))]
      ring
    rw [h2, sum_affine, perms_len]
    simp [R]

lemma mean4 (n : ℕ) (hn : 4 ≤ n) : mean n = 2 + 2 / ((n : ℝ) - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  obtain ⟨h1, h2⟩ := sum_k (d + 2) hn
  obtain ⟨h3, h4⟩ := tot (d + 1) (by omega) (d + 2) 1 le_rfl (by omega)
  have h5 : d + 2 - 1 = d + 1 := by omega
  have h6 : d + 1 - 1 = d := by omega
  rw [h3, h4, h6] at h1
  rw [h5] at h2
  have hq1 : ∑ k ∈ Finset.range (d + 2 + 1), (k : ℚ) * (entry (d + 2) k : ℚ) =
      ((d + 2 : ℕ) : ℚ) / 2 * (2 * ((d + 1).factorial : ℚ) + 2 * (d.factorial : ℚ)) := by
    rw [← h1, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [entry_eq _ _ (by omega)]; ring
  have hq0 : ∑ k ∈ Finset.range (d + 2 + 1), (entry (d + 2) k : ℚ) =
      ((d + 2 : ℕ) : ℚ) / 2 * ((d + 1).factorial : ℚ) := by
    rw [← h2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [entry_eq _ _ (by omega)]; ring
  have hm : mean (d + 2) = (((∑ k ∈ Finset.range (d + 2 + 1), (k : ℚ) * (entry (d + 2) k : ℚ)) /
      (∑ k ∈ Finset.range (d + 2 + 1), (entry (d + 2) k : ℚ)) : ℚ) : ℝ) := by
    unfold mean; push_cast; rfl
  rw [hm, hq1, hq0, Nat.factorial_succ]
  have hf : (d.factorial : ℝ) ≠ 0 := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hd1 : (d : ℝ) + 1 ≠ 0 := by linarith
  have hd2 : (d : ℝ) + 2 ≠ 0 := by linarith
  have hd3 : (d : ℝ) + 2 - 1 ≠ 0 := by linarith
  push_cast
  field_simp
  ring

lemma mean3 : mean 3 = 2 + 2 / (((3 : ℕ) : ℝ) - 1) := by
  have h : entry 3 0 = 0 ∧ entry 3 1 = 0 ∧ entry 3 2 = 0 ∧ entry 3 3 = 3 := by decide
  obtain ⟨h0, h1, h2, h3⟩ := h
  unfold mean
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3]
  norm_num

lemma mean_all (n : ℕ) (hn : 3 ≤ n) : mean n = 2 + 2 / ((n : ℝ) - 1) := by
  rcases Nat.lt_or_ge n 4 with h | h
  · have h3 : n = 3 := by omega
    subst h3; exact mean3
  · exact mean4 n h

lemma mean_lim : Tendsto mean atTop (𝓝 2) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 : Tendsto (fun n : ℕ => (2 : ℝ) + 2 / ((n : ℝ) - 1)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add h2
  exact h3.congr' (eventually_atTop.2 ⟨3, fun n hn => (mean_all n hn).symm⟩)

end Seat

theorem OMA.solution : type_of% @OMA.S_oeis_a326397_c2.main :=
  ⟨⟨Seat.mean_all, Seat.mean_lim⟩, Seat.entry3⟩
