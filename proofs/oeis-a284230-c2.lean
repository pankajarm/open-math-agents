import OMAStatements.S_oeis_a284230_c2
import Mathlib

/-!
Proof. A walk is handled reversed (`RW`: the list starts at the end point and ends at the origin).
Every step keeps the layer (coordinate sum) or raises it by 1 or 2, so a reversed walk from a
point e of layer k >= 1 begins with a run of points of layer k ending at some point (a, k - a),
and the run is monotone in x because the walk is self-avoiding (`structure_lemma`); right after
it comes a point of layer k - 1 or k - 2 from which an allowed step leads to (a, k - a). The
finite sets `G m z` of reversed walks from (z, m - z) are built this way (`step`), shown to be
exactly those walks (`mem_step`), and counted: each arrival point a contributes one predecessor
in layer m by a step (0,1) or (1,0) unless 2a = m + 1, and one in layer m - 1 by (1,1) if
1 <= a <= m, which gives b(m+1) = (m + 1 + (m + 1) mod 2) b(m) + m b(m - 1). The recurrence for
b is the former edition's proof on upstream main (proofs/oeis-a284230.lean, former edition by
@darylmartis), copied with its lemmas `b_step` and `b_order_four`.
-/

namespace OMA.P_oeis_a284230_c2

open OMA.S_oeis_a284230_c2 Finset

/-- `segN n z d = [z, z + d, ..., z + n d]`. -/
def segN : ℕ → ℤ → ℤ → List ℤ
  | 0, z, _ => [z]
  | n + 1, z, d => z :: segN n (z + d) d

/-- The integers from `z` to `a`, in order, by steps of 1 or -1. -/
def seg (z a : ℤ) : List ℤ := if z ≤ a then segN (a - z).toNat z 1 else segN (z - a).toNat z (-1)

lemma mem_segN_pos (n : ℕ) (z y : ℤ) : y ∈ segN n z 1 ↔ z ≤ y ∧ y ≤ z + n := by
  induction n generalizing z with
  | zero => simp [segN]; omega
  | succ n ih => simp only [segN, List.mem_cons, ih]; push_cast; omega

lemma mem_segN_neg (n : ℕ) (z y : ℤ) : y ∈ segN n z (-1) ↔ z - n ≤ y ∧ y ≤ z := by
  induction n generalizing z with
  | zero => simp [segN]; omega
  | succ n ih => simp only [segN, List.mem_cons, ih]; push_cast; omega

lemma mem_seg (z a y : ℤ) : y ∈ seg z a ↔ min z a ≤ y ∧ y ≤ max z a := by
  unfold seg
  split_ifs with h
  · rw [mem_segN_pos]; rw [min_eq_left h, max_eq_right h]; omega
  · rw [mem_segN_neg]; rw [min_eq_right (by omega), max_eq_left (by omega)]; omega

lemma nodup_segN (n : ℕ) (z d : ℤ) (hd : d = 1 ∨ d = -1) : (segN n z d).Nodup := by
  induction n generalizing z with
  | zero => simp [segN]
  | succ n ih =>
    rw [segN, List.nodup_cons]
    refine ⟨fun h => ?_, ih _⟩
    rcases hd with rfl | rfl
    · rw [mem_segN_pos] at h; omega
    · rw [mem_segN_neg] at h; omega

lemma nodup_seg (z a : ℤ) : (seg z a).Nodup := by
  unfold seg; split_ifs
  · exact nodup_segN _ _ _ (Or.inl rfl)
  · exact nodup_segN _ _ _ (Or.inr rfl)

lemma chain_segN (n : ℕ) (z d : ℤ) : (segN n z d).IsChain (fun x y => y = x + d) := by
  induction n generalizing z with
  | zero => simp [segN]
  | succ n ih =>
    rw [segN]
    refine List.IsChain.cons (ih _) ?_
    intro y hy
    cases n <;> simp [segN] at hy <;> rw [hy]

lemma chain_seg (z a : ℤ) : (seg z a).IsChain (fun x y => y = x + 1 ∨ y = x - 1) := by
  unfold seg; split_ifs
  · exact (chain_segN _ _ _).imp (fun x y h => Or.inl h)
  · exact (chain_segN _ _ _).imp (fun x y h => Or.inr (by rw [h]; ring))

lemma head_segN (n : ℕ) (z d : ℤ) : (segN n z d).head? = some z := by cases n <;> rfl

lemma getLast_segN (n : ℕ) (z d : ℤ) : (segN n z d).getLast? = some (z + n * d) := by
  induction n generalizing z with
  | zero => simp [segN]
  | succ n ih =>
    rw [segN, List.getLast?_cons, ih]
    simp; push_cast; ring

lemma head_seg (z a : ℤ) : (seg z a).head? = some z := by
  unfold seg; split_ifs <;> exact head_segN _ _ _

lemma getLast_seg (z a : ℤ) : (seg z a).getLast? = some a := by
  unfold seg; split_ifs with h
  · rw [getLast_segN]; congr 1; rw [Int.toNat_of_nonneg (by omega)]; ring
  · rw [getLast_segN]; congr 1; rw [Int.toNat_of_nonneg (by omega)]; ring

lemma seg_cons (z a x : ℤ) (hx : x = z + 1 ∨ x = z - 1) (hz : z ∉ seg x a) :
    z :: seg x a = seg z a := by
  rw [mem_seg] at hz
  unfold seg
  rcases hx with rfl | rfl
  · have h1 : z + 1 ≤ a := by omega
    rw [if_pos h1, if_pos (by omega)]
    obtain ⟨n, hn⟩ : ∃ n, (a - z).toNat = n + 1 := ⟨(a - z).toNat - 1, by omega⟩
    rw [hn, segN, show (a - (z + 1)).toNat = n by omega]
  · have ha : a < z := by
      by_contra hc; apply hz; rw [min_le_iff, le_max_iff]; omega
    by_cases h1 : z - 1 ≤ a
    · obtain rfl : a = z - 1 := by omega
      rw [if_pos h1, if_neg (by omega), show (z - 1 - (z - 1)).toNat = 0 by omega,
        show (z - (z - 1)).toNat = 1 by omega]
      rfl
    rw [if_neg h1, if_neg (by omega)]
    obtain ⟨n, hn⟩ : ∃ n, (z - a).toNat = n + 1 := ⟨(z - a).toNat - 1, by omega⟩
    rw [hn, segN, show (z - 1 - a).toNat = n by omega]
    rfl

lemma seg_self_list (a : ℤ) : seg a a = [a] := by simp [seg, segN]

/-- The coordinate sum (layer) of a point. -/
def lay (p : ℤ × ℤ) : ℤ := p.1 + p.2

/-- The points (x, k - x) of layer k for x from z to a. -/
def run (k z a : ℤ) : List (ℤ × ℤ) := (seg z a).map (fun x => (x, k - x))

/-- A reversed walk: it ends (last entry) at the origin, consecutive entries are steps backwards,
no point twice, every point in the first quadrant. -/
def RW (rl : List (ℤ × ℤ)) : Prop :=
  rl.getLast? = some (0, 0) ∧ rl.IsChain (fun q p => Move p q) ∧ rl.Nodup ∧
    ∀ p ∈ rl, 0 ≤ p.1 ∧ 0 ≤ p.2

lemma move_lay (p q : ℤ × ℤ) (h : Move p q) : lay p ≤ lay q ∧
    (lay q = lay p → q = (p.1 - 1, p.2 + 1) ∨ q = (p.1 + 1, p.2 - 1)) := by
  unfold Move at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | rfl | rfl | rfl <;> simp [lay] <;> omega

lemma lay_le_head (e : ℤ × ℤ) (t : List (ℤ × ℤ)) (h : (e :: t).IsChain (fun q p => Move p q)) :
    ∀ x ∈ e :: t, lay x ≤ lay e := by
  induction t generalizing e with
  | nil => simp
  | cons y t ih =>
    rw [List.isChain_cons_cons] at h
    have h1 := (move_lay _ _ h.1).1
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_rfl
    · exact (ih y h.2 x hx).trans h1

lemma mem_run (k z a : ℤ) (p : ℤ × ℤ) : p ∈ run k z a ↔
    (min z a ≤ p.1 ∧ p.1 ≤ max z a) ∧ p.2 = k - p.1 := by
  unfold run
  simp only [List.mem_map, mem_seg]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨hx, rfl⟩
  · rintro ⟨hx, h2⟩; exact ⟨p.1, hx, by rw [Prod.ext_iff]; exact ⟨rfl, h2.symm⟩⟩

lemma run_chain (k z a : ℤ) : (run k z a).IsChain (fun q p => Move p q) := by
  unfold run
  rw [List.isChain_map]
  refine (chain_seg z a).imp ?_
  intro x y h
  unfold Move
  rcases h with rfl | rfl
  · right; right; right; left; ext <;> simp; ring
  · right; right; right; right; ext <;> simp; ring

lemma run_nodup (k z a : ℤ) : (run k z a).Nodup := by
  unfold run
  exact (nodup_seg z a).map (fun x y h => by simpa using congrArg Prod.fst h)

lemma run_head (k z a : ℤ) : (run k z a).head? = some (z, k - z) := by
  unfold run; rw [List.head?_map, head_seg]; rfl

lemma run_getLast (k z a : ℤ) : (run k z a).getLast? = some (a, k - a) := by
  unfold run; rw [List.getLast?_map, getLast_seg]; rfl

/-- The structure of a reversed walk: a run in the layer of its first point, then a point of a
lower layer from which a step leads to the end of the run. -/
lemma structure_lemma (t : List (ℤ × ℤ)) : ∀ e : ℤ × ℤ,
    (e :: t).IsChain (fun q p => Move p q) → (e :: t).Nodup → (∃ x ∈ t, lay x < lay e) →
    ∃ a : ℤ, ∃ w : List (ℤ × ℤ), e :: t = run (lay e) e.1 a ++ w ∧
      ∃ p ∈ w.head?, lay p < lay e ∧ Move p (a, lay e - a) := by
  induction t with
  | nil => intro e _ _ h; simp at h
  | cons x t ih =>
    intro e hc hn hx
    rw [List.isChain_cons_cons] at hc
    obtain ⟨hlay, hdir⟩ := move_lay _ _ hc.1
    have he : (e.1, lay e - e.1) = e := by ext <;> simp [lay]
    rcases lt_or_eq_of_le hlay with hlt | heq
    · refine ⟨e.1, x :: t, ?_, x, rfl, hlt, by rw [he]; exact hc.1⟩
      simp [run, seg_self_list, he]
    · have hx' : ∃ y ∈ t, lay y < lay x := by
        obtain ⟨y, hy, hly⟩ := hx
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd heq (ne_of_lt hly)
        · exact ⟨y, hy, by rw [heq]; exact hly⟩
      have hn' := List.nodup_cons.1 hn
      obtain ⟨a, w, hxw, p, hp, hpl, hpm⟩ := ih x hc.2 hn'.2 hx'
      have hnot : e.1 ∉ seg x.1 a := by
        intro hm
        apply hn'.1
        rw [hxw]
        apply List.mem_append_left
        rw [← he, heq]
        unfold run
        exact List.mem_map.2 ⟨e.1, hm, rfl⟩
      have hdir' : x.1 = e.1 + 1 ∨ x.1 = e.1 - 1 := by
        rcases hdir heq.symm with h | h <;> rw [h] <;> simp
      have hsc := seg_cons e.1 a x.1 hdir' hnot
      refine ⟨a, w, ?_, p, hp, by rw [← heq]; exact hpl, by rw [← heq]; exact hpm⟩
      rw [hxw]
      unfold run
      rw [← hsc, List.map_cons, he, ← heq]
      rfl

/-- The point (z, m - z) of layer m. -/
def pt (m z : ℕ) : ℤ × ℤ := ((z : ℤ), (m : ℤ) - z)

lemma RW_suffix (u w : List (ℤ × ℤ)) (h : RW (u ++ w)) (hw : w ≠ []) : RW w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, (List.isChain_append.1 h2).2.1, (List.nodup_append.1 h3).2.1,
    fun p hp => h4 p (List.mem_append_right _ hp)⟩
  rw [List.getLast?_append] at h1
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 hw)
  rw [hy] at h1 ⊢; simpa using h1

lemma RW_app (k z a : ℤ) (w : List (ℤ × ℤ)) (p : ℤ × ℤ) (hw : RW w) (hp : w.head? = some p)
    (hm : Move p (a, k - a)) (hl : lay p < k) (hz : 0 ≤ z ∧ z ≤ k) (ha : 0 ≤ a ∧ a ≤ k) :
    RW (run k z a ++ w) := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  obtain ⟨t, rfl⟩ : ∃ t, w = p :: t := by
    cases w with
    | nil => simp at hp
    | cons y t => simp at hp; exact ⟨t, by rw [hp]⟩
  have hle := lay_le_head p t h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.getLast?_append, h1]; rfl
  · refine List.isChain_append.2 ⟨run_chain k z a, h2, ?_⟩
    intro x hx y hy
    rw [run_getLast] at hx
    simp at hx hy
    rw [← hx, ← hy]; exact hm
  · refine List.nodup_append.2 ⟨run_nodup k z a, h3, ?_⟩
    intro x hx y hy hxy
    rw [mem_run] at hx
    have := hle y hy
    rw [← hxy] at this
    unfold lay at this hl; omega
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · rw [mem_run] at hq
      rw [min_le_iff, le_max_iff] at hq
      omega
    · exact h4 q hq

lemma app_inj (k z a a' : ℤ) (w w' : List (ℤ × ℤ)) (hw : ∀ y ∈ w, lay y ≠ k)
    (hw' : ∀ y ∈ w', lay y ≠ k) (h : run k z a ++ w = run k z a' ++ w') : a = a' ∧ w = w' := by
  have key : run k z a = run k z a' ∧ w = w' := by
    rcases List.append_eq_append_iff.1 h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · cases c with
      | nil => simp at h1 h2; exact ⟨h1.symm, h2⟩
      | cons y c =>
        exfalso
        have hy1 : y ∈ w := by rw [h2]; simp
        have hy2 : y ∈ run k z a' := by rw [h1]; simp
        rw [mem_run] at hy2
        exact hw y hy1 (by unfold lay; omega)
    · cases c with
      | nil => simp at h1 h2; exact ⟨h1, h2.symm⟩
      | cons y c =>
        exfalso
        have hy1 : y ∈ w' := by rw [h2]; simp
        have hy2 : y ∈ run k z a := by rw [h1]; simp
        rw [mem_run] at hy2
        exact hw' y hy1 (by unfold lay; omega)
  refine ⟨?_, key.2⟩
  have := congrArg List.getLast? key.1
  rw [run_getLast, run_getLast] at this
  simpa using this

/-- One layer more: walks ending at (z, m+1-z), split by the point a of arrival in layer m + 1
and the kind of the arriving step (from layer m by (0,1) or (1,0), from layer m - 1 by (1,1)). -/
def step (m : ℕ) (P Q : ℕ → Finset (List (ℤ × ℤ))) (z : ℕ) : Finset (List (ℤ × ℤ)) :=
  (range (m + 2)).biUnion fun a =>
    (((if 2 * a ≤ m then P a else ∅) ∪ (if m + 2 ≤ 2 * a then P (a - 1) else ∅)) ∪
      (if 1 ≤ a ∧ a ≤ m then Q (a - 1) else ∅)).image
        (fun w => run ((m : ℤ) + 1) (z : ℤ) (a : ℤ) ++ w)

/-- `P x` is the set of reversed walks from the point (x, m - x), for every x ≤ m. -/
def Spec (m : ℕ) (P : ℕ → Finset (List (ℤ × ℤ))) : Prop :=
  ∀ x, x ≤ m → ∀ w, w ∈ P x ↔ RW w ∧ w.head? = some (pt m x)

lemma mem_step (m : ℕ) (P Q : ℕ → Finset (List (ℤ × ℤ))) (hP : Spec m P)
    (hQ : ∀ x, x + 1 ≤ m → ∀ w, w ∈ Q x ↔ RW w ∧ w.head? = some (pt (m - 1) x)) :
    Spec (m + 1) (step m P Q) := by
  intro z hz rl
  constructor
  · intro h
    simp only [step, mem_biUnion, mem_range, mem_image, mem_union] at h
    obtain ⟨a, ha, w, hw, rfl⟩ := h
    refine ⟨?_, ?_⟩
    · rcases hw with (hw | hw) | hw
      · split_ifs at hw with hc
        · obtain ⟨hw1, hw2⟩ := (hP a (by omega) w).1 hw
          refine RW_app _ _ _ w (pt m a) hw1 hw2 ?_ ?_ (by omega) (by omega)
          · unfold Move pt; left
            exact ⟨Prod.ext rfl (by simp; ring), by simp; omega⟩
          · simp [lay, pt]
        · simp at hw
      · split_ifs at hw with hc
        · obtain ⟨hw1, hw2⟩ := (hP (a - 1) (by omega) w).1 hw
          refine RW_app _ _ _ w (pt m (a - 1)) hw1 hw2 ?_ ?_ (by omega) (by omega)
          · unfold Move pt; right; left
            exact ⟨Prod.ext (by simp; omega) (by simp; omega), by simp; omega⟩
          · simp [lay, pt]
        · simp at hw
      · split_ifs at hw with hc
        · obtain ⟨hw1, hw2⟩ := (hQ (a - 1) (by omega) w).1 hw
          refine RW_app _ _ _ w (pt (m - 1) (a - 1)) hw1 hw2 ?_ ?_ (by omega) (by omega)
          · unfold Move pt; right; right; left
            exact Prod.ext (by simp; omega) (by simp; omega)
          · simp [lay, pt]
        · simp at hw
    · rw [List.head?_append, run_head]; simp [pt]
  · rintro ⟨hrw, hhead⟩
    cases rl with
    | nil => simp at hhead
    | cons e t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hlay : lay (pt (m + 1) z) = (m : ℤ) + 1 := by simp [lay, pt]
      have ht : t ≠ [] := by
        rintro rfl
        have := hrw.1
        simp [pt] at this
        omega
      have h00 : (0, 0) ∈ t := by
        obtain ⟨y, t', rfl⟩ := List.exists_cons_of_ne_nil ht
        have := hrw.1
        rw [List.getLast?_cons_cons] at this
        exact List.mem_of_getLast? this
      obtain ⟨a', w, hrl, p, hp, hpl, hpm⟩ :=
        structure_lemma t _ hrw.2.1 hrw.2.2.1 ⟨(0, 0), h00, by rw [hlay]; simp [lay]⟩
      rw [hlay] at hrl hpl hpm
      have hwne : w ≠ [] := by rintro rfl; simp at hp
      have hpw : w.head? = some p := hp
      have hw : RW w := RW_suffix _ w (by rw [← hrl]; exact hrw) hwne
      have hq : ((a', (m : ℤ) + 1 - a') : ℤ × ℤ) ∈ pt (m + 1) z :: t := by
        rw [hrl]; apply List.mem_append_left
        exact List.mem_of_getLast? (run_getLast _ _ _)
      have hq' := (hrw.2.2).2 _ hq
      simp only at hq'
      have hz1 : (pt (m + 1) z).1 = (z : ℤ) := rfl
      rw [hz1] at hrl
      obtain ⟨a, rfl⟩ : ∃ a : ℕ, a' = (a : ℤ) := ⟨a'.toNat, by omega⟩
      have hpq := (hw.2.2).2 p (List.mem_of_mem_head? hp)
      simp only [step, mem_biUnion, mem_range, mem_image, mem_union]
      refine ⟨a, by omega, w, ?_, hrl.symm⟩
      unfold Move at hpm
      rcases hpm with ⟨h, hc⟩ | ⟨h, hc⟩ | h | h | h
      · rw [Prod.ext_iff] at h; simp only at h
        left; left
        rw [if_pos (by omega)]
        refine (hP a (by omega) w).2 ⟨hw, ?_⟩
        rw [hpw]; congr 1; exact Prod.ext (by simp [pt]; omega) (by simp [pt]; omega)
      · rw [Prod.ext_iff] at h; simp only at h
        left; right
        rw [if_pos (by omega)]
        refine (hP (a - 1) (by omega) w).2 ⟨hw, ?_⟩
        rw [hpw]; congr 1; exact Prod.ext (by simp [pt]; omega) (by simp [pt]; omega)
      · rw [Prod.ext_iff] at h; simp only at h
        right
        rw [if_pos (by omega)]
        refine (hQ (a - 1) (by omega) w).2 ⟨hw, ?_⟩
        rw [hpw]; congr 1; exact Prod.ext (by simp [pt]; omega) (by simp [pt]; omega)
      · rw [Prod.ext_iff] at h; simp only at h
        exfalso; unfold lay at hpl; omega
      · rw [Prod.ext_iff] at h; simp only at h
        exfalso; unfold lay at hpl; omega

lemma lay_pt (m x : ℕ) : lay (pt m x) = m := by simp [lay, pt]

lemma lay_le_of_head (w : List (ℤ × ℤ)) (p : ℤ × ℤ) (hw : RW w) (hp : w.head? = some p) :
    ∀ y ∈ w, lay y ≤ lay p := by
  cases w with
  | nil => simp at hp
  | cons e t =>
    simp only [List.head?_cons, Option.some.injEq] at hp
    subst hp
    exact lay_le_head _ t hw.2.1

lemma card_step (m : ℕ) (P Q : ℕ → Finset (List (ℤ × ℤ))) (hP : Spec m P)
    (hQ : ∀ x, x + 1 ≤ m → ∀ w, w ∈ Q x ↔ RW w ∧ w.head? = some (pt (m - 1) x))
    (c1 c0 : ℕ) (cP : ∀ x, x ≤ m → (P x).card = c1) (cQ : ∀ x, x + 1 ≤ m → (Q x).card = c0)
    (z : ℕ) :
    (step m P Q z).card = (m + 1 + (m + 1) % 2) * c1 + m * c0 := by
  -- every word of the three parts is a reversed walk whose points lie in layers at most m
  have props : ∀ a, a < m + 2 → ∀ w ∈ ((if 2 * a ≤ m then P a else ∅) ∪
      (if m + 2 ≤ 2 * a then P (a - 1) else ∅)) ∪ (if 1 ≤ a ∧ a ≤ m then Q (a - 1) else ∅),
      ∀ y ∈ w, lay y ≠ (m : ℤ) + 1 := by
    intro a ha w hw y hy
    rcases mem_union.1 hw with hw | hw
    · rcases mem_union.1 hw with hw | hw
      · split_ifs at hw with hc
        · obtain ⟨h1, h2⟩ := (hP a (by omega) w).1 hw
          have := lay_le_of_head w _ h1 h2 y hy
          rw [lay_pt] at this; omega
        · simp at hw
      · split_ifs at hw with hc
        · obtain ⟨h1, h2⟩ := (hP (a - 1) (by omega) w).1 hw
          have := lay_le_of_head w _ h1 h2 y hy
          rw [lay_pt] at this; omega
        · simp at hw
    · split_ifs at hw with hc
      · obtain ⟨h1, h2⟩ := (hQ (a - 1) (by omega) w).1 hw
        have := lay_le_of_head w _ h1 h2 y hy
        rw [lay_pt] at this; omega
      · simp at hw
  unfold step
  rw [card_biUnion]
  · have per : ∀ a ∈ range (m + 2), ((((if 2 * a ≤ m then P a else ∅) ∪
        (if m + 2 ≤ 2 * a then P (a - 1) else ∅)) ∪
        (if 1 ≤ a ∧ a ≤ m then Q (a - 1) else ∅)).image
          (fun w => run ((m : ℤ) + 1) (z : ℤ) (a : ℤ) ++ w)).card =
        (if 2 * a ≤ m then c1 else 0) + (if m + 2 ≤ 2 * a then c1 else 0) +
          (if 1 ≤ a ∧ a ≤ m then c0 else 0) := by
      intro a ha
      rw [mem_range] at ha
      rw [card_image_of_injective _ (fun w w' h => List.append_cancel_left h)]
      rw [card_union_of_disjoint, card_union_of_disjoint]
      · congr 1
        · congr 1
          · split_ifs with hc
            · exact cP a (by omega)
            · rfl
          · split_ifs with hc
            · exact cP (a - 1) (by omega)
            · rfl
        · split_ifs with hc
          · exact cQ (a - 1) (by omega)
          · rfl
      · rw [disjoint_left]
        intro w h1 h2
        split_ifs at h1 h2 with c1' c2' <;> first | omega | simp at h1 | simp at h2
      · rw [disjoint_left]
        intro w h1 h2
        split_ifs at h2 with hc
        · obtain ⟨-, h2⟩ := (hQ (a - 1) (by omega) w).1 h2
          rcases mem_union.1 h1 with h1 | h1
          · split_ifs at h1 with hc'
            · obtain ⟨-, h1⟩ := (hP a (by omega) w).1 h1
              rw [h1] at h2; simp [pt] at h2; omega
            · simp at h1
          · split_ifs at h1 with hc'
            · obtain ⟨-, h1⟩ := (hP (a - 1) (by omega) w).1 h1
              rw [h1] at h2; simp [pt] at h2; omega
            · simp at h1
        · simp at h2
    rw [sum_congr rfl per, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
      ← sum_filter, sum_const, sum_const, sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have f1 : (range (m + 2)).filter (fun a => 2 * a ≤ m) = range (m / 2 + 1) := by
      ext a; simp only [mem_filter, mem_range]; omega
    have f2 : (range (m + 2)).filter (fun a => m + 2 ≤ 2 * a) = Ico ((m + 3) / 2) (m + 2) := by
      ext a; simp only [mem_filter, mem_range, mem_Ico]; omega
    have f3 : (range (m + 2)).filter (fun a => 1 ≤ a ∧ a ≤ m) = Icc 1 m := by
      ext a; simp only [mem_filter, mem_range, mem_Icc]; omega
    rw [f1, f2, f3, card_range, Nat.card_Ico, Nat.card_Icc, show m + 1 - 1 = m by omega]
    have : m / 2 + 1 + (m + 2 - (m + 3) / 2) = m + 1 + (m + 1) % 2 := by omega
    rw [← this]; ring
  · intro a ha a' ha' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro rl h1 h2
    rw [mem_image] at h1 h2
    obtain ⟨w, hw, rfl⟩ := h1
    obtain ⟨w', hw', he⟩ := h2
    have := app_inj _ _ _ _ w' w (props a' (by simpa using ha') w' hw')
      (props a (by simpa using ha) w hw) he
    exact hne (by exact_mod_cast this.1.symm)

/-- The reversed walks from (z, m - z), layer by layer. -/
def G : ℕ → ℕ → Finset (List (ℤ × ℤ))
  | 0 => fun z => if z = 0 then {[(0, 0)]} else ∅
  | 1 => step 0 (G 0) (fun _ => ∅)
  | m + 2 => step (m + 1) (G (m + 1)) (G m)

/-- The count shared by all endpoints of a layer (as in the former edition). -/
def b : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k+2 => (k+2 + (k+2)%2) * b (k+1) + (k+1) * b k

lemma spec0 : Spec 0 (G 0) := by
  intro x hx w
  obtain rfl : x = 0 := by omega
  rw [show G 0 0 = {[(0, 0)]} by simp [G], mem_singleton]
  constructor
  · rintro rfl
    refine ⟨⟨rfl, List.isChain_singleton _, List.nodup_singleton _, ?_⟩, by simp [pt]⟩
    simp
  · rintro ⟨⟨h1, -, h3, -⟩, h2⟩
    cases w with
    | nil => simp at h2
    | cons e t =>
      simp [pt] at h2
      subst h2
      cases t with
      | nil => rfl
      | cons y t =>
        exfalso
        rw [List.getLast?_cons_cons] at h1
        exact (List.nodup_cons.1 h3).1 (List.mem_of_getLast? h1)

lemma G_spec (m : ℕ) : (Spec m (G m) ∧ ∀ x, x ≤ m → (G m x).card = b m) ∧
    (Spec (m + 1) (G (m + 1)) ∧ ∀ x, x ≤ m + 1 → (G (m + 1) x).card = b (m + 1)) := by
  induction m with
  | zero =>
    have c0 : ∀ x, x ≤ 0 → (G 0 x).card = b 0 := by
      intro x hx; obtain rfl : x = 0 := by omega
      simp [G, b]
    refine ⟨⟨spec0, c0⟩, mem_step 0 (G 0) _ spec0 (fun x hx => by omega), fun x _ => ?_⟩
    rw [show G (0 + 1) x = step 0 (G 0) (fun _ => ∅) x from rfl,
      card_step 0 (G 0) _ spec0 (fun x hx => by omega) 1 0 c0 (fun x hx => by omega) x]
    rfl
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hQ : ∀ x, x + 1 ≤ m + 1 → ∀ w, w ∈ G m x ↔ RW w ∧ w.head? = some (pt (m + 1 - 1) x) := by
      intro x hx w
      rw [show m + 1 - 1 = m by omega]
      exact ih.1.1 x (by omega) w
    refine ⟨mem_step (m + 1) (G (m + 1)) (G m) ih.2.1 hQ, fun x _ => ?_⟩
    rw [show G (m + 1 + 1) x = step (m + 1) (G (m + 1)) (G m) x from rfl,
      card_step (m + 1) (G (m + 1)) (G m) ih.2.1 hQ (b (m + 1)) (b m) ih.2.2
        (fun x hx => ih.1.2 x (by omega)) x]
    rfl

lemma isWalk_iff (n : ℕ) (l : List (ℤ × ℤ)) :
    IsWalk n l ↔ RW l.reverse ∧ l.reverse.head? = some (pt n n) := by
  unfold IsWalk RW
  rw [List.getLast?_reverse, List.head?_reverse, List.isChain_reverse, List.nodup_reverse]
  simp only [List.mem_reverse]
  have : pt n n = ((n : ℤ), 0) := by simp [pt]
  rw [this]
  tauto

lemma a_eq (n : ℕ) : a n = (b n : ℤ) := by
  unfold a
  have hs := (G_spec n).1
  let e : {l : List (ℤ × ℤ) // IsWalk n l} ≃ {r // r ∈ G n n} :=
    { toFun := fun l => ⟨l.1.reverse, (hs.1 n le_rfl _).2 ((isWalk_iff n l.1).1 l.2)⟩
      invFun := fun r => ⟨r.1.reverse, (isWalk_iff n _).2
        (by rw [List.reverse_reverse]; exact (hs.1 n le_rfl _).1 r.2)⟩
      left_inv := fun l => by simp
      right_inv := fun r => by simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hs.2 n le_rfl]

theorem b_step (j : ℕ) : (b (j+2) : ℤ) =
    ((j : ℤ) + 2 + ((j+2)%2 : ℕ)) * b (j+1) + ((j : ℤ)+1) * b j := by
  exact_mod_cast (show b (j+2) = (j+2+(j+2)%2)*b (j+1)+(j+1)*b j from by rw [b])

theorem b_order_four (n : ℕ) (hn : 4 ≤ n) :
    (b n : ℤ) - b (n-1) + (-(n : ℤ)^2 - n + 3) * b (n-2) +
      (-(n : ℤ) + 2) * b (n-3) + ((n : ℤ)-2) * ((n : ℤ)-3) * b (n-4) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  change (b (k+4) : ℤ) - b (k+3) + (-((k : ℤ)+4)^2 - ((k : ℤ)+4) + 3) * b (k+2) +
    (-((k : ℤ)+4) + 2) * b (k+1) + (((k : ℤ)+4)-2) * (((k : ℤ)+4)-3) * b k = 0
  have h₂ : (k+2)%2 = k%2 := by omega
  have h₃ : ((k+1)+2)%2 = 1-k%2 := by omega
  have h₄ : ((k+2)+2)%2 = k%2 := by omega
  rw [b_step (k+2), b_step (k+1), b_step k]
  change _ = (0 : ℤ)
  rcases Nat.mod_two_eq_zero_or_one k with hp | hp <;>
    simp only [h₂, h₃, h₄, hp, Nat.reduceSub, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero] <;> ring

end OMA.P_oeis_a284230_c2

open OMA.P_oeis_a284230_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a284230_c2.main := by
  intro n hn
  simpa only [a_eq] using b_order_four n hn
