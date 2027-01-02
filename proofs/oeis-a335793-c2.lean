import OMAStatements.S_oeis_a335793_c2
import Mathlib

-- Earlier work on conjunct 1 (the sortable count): Christian Bean, Paul C. Bell and Abigail Ollson,
-- "The insertion encoding of Cayley permutations", arXiv:2505.08480 (2025; v2 2026-04-29),
-- https://arxiv.org/abs/2505.08480 , Section 4.2. From Giulio Cerbai's basis Av(231, 312, 2121) of
-- the hare pop-stack sortable Cayley permutations (arXiv:2003.02536, 2020) they derive a grammar by
-- computer and the generating function (2x^2 - 2x^3 - x)/(4x^3 - 6x^2 + 5x - 1) of the nonempty
-- ones, which they identify as A335793; Abigail Ollson recorded in the entry (Feb 12 2026) that
-- Barker's conjectures are correct. This is a computer-assisted proof with no Lean. The Lean proof of
-- conjunct 1 below is written from the definitions and does not use it.

namespace Lane2A335793

open OMA.S_oeis_a335793_c2 Finset

/-! ### The hare pop-stack -/

theorem mem_hps : ∀ (st w : List ℕ) (x : ℕ), x ∈ hps st w ↔ x ∈ st ∨ x ∈ w
  | st, [], x => by simp [hps]
  | [], y :: w, x => by
    rw [hps, mem_hps [y] w x]; simp
  | t :: st, y :: w, x => by
    rw [hps]
    split_ifs
    · rw [List.mem_append, mem_hps [y] w x]; simp
    · rw [mem_hps (y :: t :: st) w x]; simp; tauto

/-- A weakly decreasing run is pushed onto the stack. -/
theorem hps_push : ∀ (B st : List ℕ) (t : ℕ) (v : List ℕ), List.Pairwise (· ≥ ·) (t :: B) →
    hps (t :: st) (B ++ v) = hps (B.reverse ++ t :: st) v
  | [], st, t, v, _ => by simp
  | y :: B, st, t, v, h => by
    rw [List.pairwise_cons] at h
    have hy : ¬ t < y := by have := h.1 y (by simp); omega
    rw [List.cons_append, hps, if_neg hy, hps_push B (t :: st) y v h.2]
    simp

/-- Appending a weakly decreasing run that starts above the current top adds its reverse. -/
theorem hps_append : ∀ (u st : List ℕ) (b : ℕ) (B : List ℕ), List.Pairwise (· ≥ ·) (b :: B) →
    (∀ t ∈ (st.reverse ++ u).getLast?, t < b) →
    hps st (u ++ b :: B) = hps st u ++ (b :: B).reverse
  | [], [], b, B, hB, _ => by
    rw [List.nil_append, hps.eq_2]
    conv_lhs => rw [← List.append_nil B]
    rw [hps_push B [] b [] hB]
    simp [hps]
  | [], t :: st, b, B, hB, h => by
    have ht : t < b := h t (by simp)
    rw [List.nil_append, hps.eq_3, if_pos ht]
    conv_lhs => rw [← List.append_nil B]
    rw [hps_push B [] b [] hB]
    simp [hps]
  | x :: u, [], b, B, hB, h => by
    rw [List.cons_append, hps, hps, hps_append u [x] b B hB (by simpa using h)]
  | x :: u, t :: st, b, B, hB, h => by
    rw [List.cons_append, hps, hps]
    split_ifs
    · rw [hps_append u [x] b B hB, List.append_assoc]
      intro s hs
      apply h s
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hs ⊢
      rw [List.getLast?_append] at hs ⊢
      simpa [List.getLast?_cons] using hs
    · rw [hps_append u (x :: t :: st) b B hB]
      intro s hs
      apply h s
      simpa using hs

/-! ### Blocks: weakly decreasing runs with steps 0 or 1, ending at `b` -/

def StepDown (b : ℕ) : List ℕ → Prop
  | [] => False
  | [x] => x = b
  | x :: y :: r => (x = y ∨ x = y + 1) ∧ StepDown b (y :: r)

def BlkFrom (b : ℕ) : ℕ → Finset (List ℕ)
  | 0 => ∅
  | 1 => {[b]}
  | ℓ + 2 => ((BlkFrom b (ℓ + 1)) ×ˢ range 2).image (fun p => (p.1.headD 0 + p.2) :: p.1)

theorem mem_blk (b : ℕ) : ∀ (ℓ : ℕ) (B : List ℕ), B ∈ BlkFrom b ℓ ↔ B.length = ℓ ∧ StepDown b B
  | 0, B => by simp [BlkFrom]; intro h; subst h; simp [StepDown]
  | 1, B => by
    simp only [BlkFrom, mem_singleton]
    constructor
    · rintro rfl; simp [StepDown]
    · rintro ⟨h1, h2⟩
      match B, h1 with
      | [x], _ => simp [StepDown] at h2; rw [h2]
  | ℓ + 2, B => by
    simp only [BlkFrom, mem_image, mem_product, mem_range, Prod.exists]
    constructor
    · rintro ⟨C, s, ⟨hC, hs⟩, rfl⟩
      rw [mem_blk b (ℓ + 1) C] at hC
      obtain ⟨h1, h2⟩ := hC
      match C, h1, h2 with
      | y :: r, h1, h2 =>
        refine ⟨by simp at h1 ⊢; omega, ?_, h2⟩
        simp only [List.headD_cons]
        omega
    · rintro ⟨h1, h2⟩
      match B, h1, h2 with
      | x :: y :: r, h1, h2 =>
        obtain ⟨h3, h4⟩ := h2
        refine ⟨y :: r, x - y, ⟨(mem_blk b (ℓ + 1) _).2 ⟨by simp at h1 ⊢; omega, h4⟩,
          by omega⟩, ?_⟩
        simp only [List.headD_cons]
        congr 1
        omega

theorem card_blk (b : ℕ) : ∀ ℓ : ℕ, (BlkFrom b (ℓ + 1)).card = 2 ^ ℓ
  | 0 => by simp [BlkFrom]
  | ℓ + 1 => by
    rw [BlkFrom, card_image_of_injective, card_product, card_blk b ℓ, card_range, pow_succ]
    rintro ⟨C, s⟩ ⟨D, t⟩ h
    simp only [List.cons.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    simp only [Prod.mk.injEq, true_and]
    omega

theorem stepDown_props (b : ℕ) : ∀ B : List ℕ, StepDown b B →
    List.Pairwise (· ≥ ·) B ∧ (∀ x ∈ B, b ≤ x ∧ x ≤ B.headD 0) ∧
      (∀ y, b ≤ y → y ≤ B.headD 0 → y ∈ B) ∧ B.getLast? = some b
  | [], h => by simp [StepDown] at h
  | [x], h => by
    simp only [StepDown] at h
    subst h
    refine ⟨by simp, by simp, fun y h1 h2 => ?_, by simp⟩
    simp only [List.headD_cons] at h2
    simp; omega
  | x :: y :: r, h => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨p1, p2, p3, p4⟩ := stepDown_props b (y :: r) h2
    simp only [List.headD_cons] at p2 p3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, p1⟩
      have := (p2 z hz).2
      omega
    · intro z hz
      simp only [List.headD_cons]
      rcases List.mem_cons.1 hz with rfl | hz
      · have := (p2 y (by simp)).1
        omega
      · have := p2 z hz
        omega
    · intro z hz1 hz2
      simp only [List.headD_cons] at hz2
      by_cases hzx : z = x
      · subst hzx; simp
      · have : z ≤ y := by omega
        exact List.mem_cons_of_mem _ (p3 z hz1 this)
    · rw [List.getLast?_cons_cons]; exact p4

theorem replicate_stepDown (b : ℕ) : ∀ ℓ : ℕ, StepDown b (List.replicate (ℓ + 1) b)
  | 0 => by simp [StepDown]
  | ℓ + 1 => by
    rw [List.replicate_succ, List.replicate_succ]
    refine ⟨Or.inl rfl, ?_⟩
    have := replicate_stepDown b ℓ
    rwa [List.replicate_succ] at this

theorem blk_const (b ℓ : ℕ) :
    (BlkFrom b (ℓ + 1)).filter (fun B => B.headD 0 = b) = {List.replicate (ℓ + 1) b} := by
  ext B
  rw [mem_filter, mem_blk, mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨-, p2, -, -⟩ := stepDown_props b B h2
    rw [List.eq_replicate_iff]
    refine ⟨h1, fun x hx => ?_⟩
    have := p2 x hx
    omega
  · rintro rfl
    refine ⟨⟨by simp, replicate_stepDown b ℓ⟩, by simp [List.replicate_succ]⟩

theorem card_blk_gt (b ℓ t : ℕ) (ht : t ≤ b) :
    ((BlkFrom b (ℓ + 1)).filter (fun B => t < B.headD 0)).card =
      2 ^ ℓ - if t = b then 1 else 0 := by
  split_ifs with h
  · subst h
    have e : (BlkFrom t (ℓ + 1)).filter (fun B => t < B.headD 0) =
        (BlkFrom t (ℓ + 1)) \ (BlkFrom t (ℓ + 1)).filter (fun B => B.headD 0 = t) := by
      ext B
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => by omega⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have h1' := (mem_blk t _ B).1 h1
        obtain ⟨-, p2, -, -⟩ := stepDown_props t B h1'.2
        have hB : B ≠ [] := by rintro rfl; simp [StepDown] at h1'
        obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil hB
        have := (p2 x (by simp)).1
        simp only [List.headD_cons] at h2 ⊢
        by_contra hc
        exact h2 ⟨h1, by omega⟩
    rw [e, card_sdiff_of_subset (filter_subset _ _), blk_const, card_singleton, card_blk]
  · rw [filter_true_of_mem, card_blk, Nat.sub_zero]
    intro B hB
    rw [mem_blk] at hB
    obtain ⟨-, p2, -, -⟩ := stepDown_props b B hB.2
    have hB' : B ≠ [] := by rintro rfl; simp [StepDown] at hB
    obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil hB'
    have := (p2 x (by simp)).1
    simp only [List.headD_cons]
    omega

/-! ### Splitting off the last run -/

def mx (l : List ℕ) : ℕ := l.foldr max 0

theorem le_mx : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ mx l
  | [], x, h => by simp at h
  | y :: l, x, h => by
    simp only [mx, List.foldr_cons] at *
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_mx l x h; simp only [mx] at this; omega

theorem mx_mem : ∀ (l : List ℕ), l ≠ [] → mx l ∈ l
  | [], h => absurd rfl h
  | [y], _ => by simp [mx]
  | y :: z :: l, _ => by
    have := mx_mem (z :: l) (by simp)
    simp only [mx, List.foldr_cons] at this ⊢
    rcases le_total y (max z (List.foldr max 0 l)) with h | h
    · rw [max_eq_right h]; exact List.mem_cons_of_mem _ this
    · rw [max_eq_left h]; simp

theorem decomp : ∀ w : List ℕ, w ≠ [] → ∃ u b B, w = u ++ b :: B ∧
    List.Pairwise (· ≥ ·) (b :: B) ∧ ∀ t ∈ u.getLast?, t < b
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, [], by simp⟩
  | x :: y :: w, _ => by
    obtain ⟨u, b, B, h1, h2, h3⟩ := decomp (y :: w) (by simp)
    rcases u with _ | ⟨z, u⟩
    · simp only [List.nil_append] at h1
      by_cases hb : b ≤ x
      · refine ⟨[], x, b :: B, by rw [h1]; rfl, ?_, by simp⟩
        rw [List.pairwise_cons]
        refine ⟨fun c hc => ?_, h2⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hb
        · exact le_trans ((List.pairwise_cons.1 h2).1 c hc) hb
      · refine ⟨[x], b, B, by rw [h1]; rfl, h2, ?_⟩
        simp; omega
    · refine ⟨x :: z :: u, b, B, by rw [h1]; rfl, h2, ?_⟩
      intro t ht
      apply h3 t
      rw [List.getLast?_cons_cons] at ht
      exact ht

theorem uniq_aux (u1 a b2 : List ℕ) (b1 : ℕ) (B1 B2 : List ℕ) (ha : a ≠ [])
    (hB1 : List.Pairwise (· ≥ ·) (b1 :: B1)) (he : b1 :: B1 = a ++ B2)
    (hc : ∀ t ∈ (u1 ++ a).getLast?, ∀ c ∈ B2.head?, t < c) (hB2 : B2 ≠ []) : False := by
  obtain ⟨c, C, rfl⟩ := List.exists_cons_of_ne_nil hB2
  rw [he, List.pairwise_append] at hB1
  obtain ⟨z, hz⟩ : ∃ z, a.getLast? = some z := Option.ne_none_iff_exists'.1
    (by rwa [Ne, List.getLast?_eq_none_iff])
  have hzmem : z ∈ a := List.mem_of_getLast? hz
  have h1 := hB1.2.2 z hzmem c (by simp)
  have h2 := hc z (by rw [List.getLast?_append, hz]; simp) c (by simp)
  omega

theorem uniq (u1 u2 : List ℕ) (b1 b2 : ℕ) (B1 B2 : List ℕ)
    (hB1 : List.Pairwise (· ≥ ·) (b1 :: B1)) (hB2 : List.Pairwise (· ≥ ·) (b2 :: B2))
    (h1 : ∀ t ∈ u1.getLast?, t < b1) (h2 : ∀ t ∈ u2.getLast?, t < b2)
    (he : u1 ++ b1 :: B1 = u2 ++ b2 :: B2) : u1 = u2 ∧ b1 :: B1 = b2 :: B2 := by
  rcases List.append_eq_append_iff.1 he with ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩
  · rcases a with _ | ⟨y, a⟩
    · simpa using ha
    · exact (uniq_aux u1 (y :: a) [] b1 B1 (b2 :: B2) (by simp) hB1 ha
        (fun t ht c hc => by simp at hc; subst hc; exact h2 t ht) (by simp)).elim
  · rcases a with _ | ⟨y, a⟩
    · simp at ha ⊢; exact ⟨ha.1.symm, ha.2.symm⟩
    · exact (uniq_aux u2 (y :: a) [] b2 B2 (b1 :: B1) (by simp) hB2 ha
        (fun t ht c hc => by simp at hc; subst hc; exact h1 t ht) (by simp)).elim

/-- Sortability splits along the last run. -/
theorem sortable_split (u : List ℕ) (b : ℕ) (B : List ℕ) (hB : List.Pairwise (· ≥ ·) (b :: B))
    (hc : ∀ t ∈ u.getLast?, t < b) :
    Sortable (u ++ b :: B) ↔ Sortable u ∧ ∀ x ∈ u, ∀ y ∈ b :: B, x ≤ y := by
  unfold Sortable
  rw [hps_append u [] b B hB (by simpa using hc), List.pairwise_append, List.pairwise_reverse]
  simp only [mem_hps, List.not_mem_nil, false_or, List.mem_reverse]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, hB, h3⟩

/-! ### Cayley words and the last run -/

theorem stepDown_of (L : ℕ) : ∀ B : List ℕ, List.Pairwise (· ≥ ·) B → B.getLast? = some L →
    (∀ y, L ≤ y → y ≤ B.headD 0 → y ∈ B) → StepDown L B
  | [], _, h, _ => by simp at h
  | [x], _, h, _ => by simp at h; simp [StepDown, h]
  | x :: y :: r, hp, hl, hc => by
    rw [List.pairwise_cons] at hp
    have hyx : y ≤ x := hp.1 y (by simp)
    have hlr : (y :: r).getLast? = some L := by rwa [List.getLast?_cons_cons] at hl
    have hLy : L ≤ y := by
      have := List.mem_of_getLast? hlr
      rcases List.mem_cons.1 this with h | h
      · omega
      · exact (List.pairwise_cons.1 hp.2).1 L h
    refine ⟨?_, stepDown_of L (y :: r) hp.2 hlr fun z hz1 hz2 => ?_⟩
    · by_contra hne
      have hm := hc (y + 1) (by omega) (by simp; omega)
      rcases List.mem_cons.1 hm with h | h
      · omega
      · rcases List.mem_cons.1 h with h | h
        · omega
        · have := (List.pairwise_cons.1 hp.2).1 _ h; omega
    · have hm := hc z hz1 (by simp at hz2 ⊢; omega)
      rcases List.mem_cons.1 hm with h | h
      · subst h; simp at hz2; have : z = y := by omega
        subst this; simp
      · exact h

theorem last_le (b L : ℕ) (B : List ℕ) (hB : List.Pairwise (· ≥ ·) (b :: B))
    (hl : (b :: B).getLast? = some L) : ∀ y ∈ b :: B, L ≤ y := by
  obtain ⟨C, c, hC⟩ := List.eq_nil_or_concat (b :: B) |>.resolve_left (by simp)
  rw [List.concat_eq_append] at hC
  rw [hC] at hB hl
  simp at hl
  subst hl
  rw [List.pairwise_append] at hB
  intro y hy
  rw [hC] at hy
  rcases List.mem_append.1 hy with h | h
  · exact hB.2.2 y h _ (by simp)
  · simp at h; omega

/-- The backward direction: a sortable Cayley word split along its last run. -/
theorem back (u : List ℕ) (b : ℕ) (B : List ℕ) (L : ℕ) (hB : List.Pairwise (· ≥ ·) (b :: B))
    (hl : (b :: B).getLast? = some L) (hw : IsCayley (u ++ b :: B))
    (hx : ∀ x ∈ u, ∀ y ∈ b :: B, x ≤ y) :
    StepDown L (b :: B) ∧ IsCayley u ∧ (u = [] → L = 1) ∧ (u ≠ [] → L = mx u ∨ L = mx u + 1) := by
  have hLm : L ∈ b :: B := List.mem_of_getLast? hl
  have hmin := last_le b L B hB hl
  have hL1 : 1 ≤ L := (hw L (by simp [hLm])).1
  refine ⟨stepDown_of L _ hB hl fun y hy1 hy2 => ?_, fun x hxu => ?_, fun hu => ?_, fun hu => ?_⟩
  · have hyw := (hw b (by simp)).2 y (by omega) hy2
    rcases List.mem_append.1 hyw with h | h
    · have := hx y h L hLm
      have : y = L := by omega
      rw [this]; exact hLm
    · exact h
  · refine ⟨(hw x (by simp [hxu])).1, fun y hy1 hy2 => ?_⟩
    have hyw := (hw x (by simp [hxu])).2 y hy1 hy2
    rcases List.mem_append.1 hyw with h | h
    · exact h
    · have h1 := hx x hxu y h
      have : y = x := by omega
      rw [this]; exact hxu
  · subst hu
    have h1 := (hw L (by simp [hLm])).2 1 le_rfl hL1
    have := hmin 1 (by simpa using h1)
    omega
  · have hM := mx_mem u hu
    have hML := hx _ hM L hLm
    by_contra hne
    have h1 := (hw L (by simp [hLm])).2 (mx u + 1) (by omega) (by omega)
    rcases List.mem_append.1 h1 with h | h
    · have := le_mx u _ h; omega
    · have := hmin _ h; omega

/-- The forward direction: appending an admissible run keeps the word Cayley. -/
theorem fwd (u : List ℕ) (B : List ℕ) (L : ℕ) (hs : StepDown L B) (hu : IsCayley u)
    (h0 : u = [] → L = 1) (h1 : u ≠ [] → L = mx u ∨ L = mx u + 1) : IsCayley (u ++ B) := by
  obtain ⟨-, p2, p3, -⟩ := stepDown_props L B hs
  intro x hx
  rcases List.mem_append.1 hx with hxu | hxB
  · refine ⟨(hu x hxu).1, fun y hy1 hy2 => ?_⟩
    exact List.mem_append_left _ ((hu x hxu).2 y hy1 hy2)
  · have hxL := p2 x hxB
    by_cases he : u = []
    · have := h0 he
      subst he
      refine ⟨by omega, fun y hy1 hy2 => ?_⟩
      simp only [List.nil_append]
      exact p3 y (by omega) (by omega)
    · have hM := mx_mem u he
      have hM1 := (hu _ hM).1
      have hh := h1 he
      refine ⟨by omega, fun y hy1 hy2 => ?_⟩
      by_cases hyM : y ≤ mx u
      · exact List.mem_append_left _ ((hu _ hM).2 y hy1 hyM)
      · exact List.mem_append_right _ (p3 y (by omega) (by omega))

/-! ### The finite sets -/

theorem cayley_le (w : List ℕ) (hw : IsCayley w) : ∀ x ∈ w, x ≤ w.length := by
  intro x hx
  have hsub : Finset.Icc 1 x ⊆ w.toFinset := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    rw [List.mem_toFinset]
    exact (hw x hx).2 y hy.1 hy.2
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc] at this
  have := List.toFinset_card_le w
  omega

def U (n : ℕ) : Finset (List ℕ) :=
  (Finset.univ : Finset (Fin n → Fin (n + 1))).image (fun f => List.ofFn (fun i => (f i : ℕ)))

theorem mem_U (w : List ℕ) (hb : ∀ x ∈ w, x ≤ w.length) : w ∈ U w.length := by
  rw [U, mem_image]
  refine ⟨fun i => ⟨w.get i, Nat.lt_succ_of_le (hb _ (List.get_mem w i))⟩, mem_univ _, ?_⟩
  exact List.ofFn_get w

open Classical in
noncomputable def F (n : ℕ) : Finset (List ℕ) := (U n).filter (fun w => w ∈ sortableCayley n)

open Classical in
theorem mem_F (n : ℕ) (w : List ℕ) : w ∈ F n ↔ w ∈ sortableCayley n := by
  rw [F, mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨h1, h2, -⟩ := h
    rw [← h1]
    exact mem_U w (cayley_le w h2)

theorem sortable_nil : Sortable [] := by simp [Sortable, hps]

open Classical in
theorem F_succ (n : ℕ) : F (n + 1) = BlkFrom 1 (n + 1) ∪ (range n).biUnion (fun m =>
    (F (m + 1)).biUnion (fun u => (range 2).biUnion (fun e =>
      ((BlkFrom (mx u + e) (n - m)).filter (fun B => ∀ t ∈ u.getLast?, t < B.headD 0)).image
        (fun B => u ++ B)))) := by
  ext w
  simp only [mem_F, sortableCayley, Set.mem_ofPred_eq, mem_union, mem_biUnion, mem_range,
    mem_image, mem_filter]
  constructor
  · rintro ⟨hlen, hc, hs⟩
    have hne : w ≠ [] := by rintro rfl; simp at hlen
    obtain ⟨u, b, B, rfl, hB, hcond⟩ := decomp w hne
    obtain ⟨L, hL⟩ : ∃ L, (b :: B).getLast? = some L := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    rw [sortable_split u b B hB hcond] at hs
    obtain ⟨hsd, hcu, h0, h1⟩ := back u b B L hB hL hc hs.2
    by_cases hu : u = []
    · left
      subst hu
      have hL1 := h0 rfl
      subst hL1
      rw [mem_blk]
      exact ⟨by simpa using hlen, hsd⟩
    · right
      have hul : 1 ≤ u.length := List.length_pos_iff.2 hu
      simp only [List.length_append, List.length_cons] at hlen
      refine ⟨u.length - 1, by omega, u, ⟨by omega, hcu, hs.1⟩, L - mx u, by rcases h1 hu with h | h <;> omega,
        b :: B, ⟨?_, fun t ht => hcond t ht⟩, rfl⟩
      rw [mem_blk, show mx u + (L - mx u) = L by rcases h1 hu with h | h <;> omega]
      refine ⟨by simp; omega, hsd⟩
  · rintro (h | ⟨m, hm, u, ⟨hul, hcu, hsu⟩, e, he, B, ⟨hB, hcond⟩, rfl⟩)
    · rw [mem_blk] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨p1, -, -, -⟩ := stepDown_props 1 w h2
      refine ⟨h1, ?_, ?_⟩
      · simpa using fwd [] w 1 h2 (fun x hx => by simp at hx) (fun _ => rfl) (fun h => absurd rfl h)
      · have hne : w ≠ [] := by rintro rfl; simp [StepDown] at h2
        obtain ⟨b, B, rfl⟩ := List.exists_cons_of_ne_nil hne
        simpa using (sortable_split [] b B p1 (by simp)).2 ⟨sortable_nil, by simp⟩
    · rw [mem_blk] at hB
      obtain ⟨h1, h2⟩ := hB
      obtain ⟨p1, p2, -, -⟩ := stepDown_props _ B h2
      have hune : u ≠ [] := by rintro rfl; simp at hul
      refine ⟨by simp; omega, fwd u B _ h2 hcu (fun h => absurd h hune) (fun _ => by omega), ?_⟩
      have hne : B ≠ [] := by rintro rfl; simp [StepDown] at h2
      obtain ⟨b, B, rfl⟩ := List.exists_cons_of_ne_nil hne
      refine (sortable_split u b B p1 (by simpa using hcond)).2 ⟨hsu, fun x hx y hy => ?_⟩
      have := le_mx u x hx
      have := (p2 y hy).1
      omega

/-! ### Counting -/

section counting
open Classical

theorem blk_data {L ℓ : ℕ} {B : List ℕ} (h : B ∈ BlkFrom L ℓ) :
    ∃ b B', B = b :: B' ∧ List.Pairwise (· ≥ ·) (b :: B') ∧ (b :: B').getLast? = some L := by
  rw [mem_blk] at h
  obtain ⟨p1, -, -, p4⟩ := stepDown_props L B h.2
  have hne : B ≠ [] := by rintro rfl; simp [StepDown] at h
  obtain ⟨b, B', rfl⟩ := List.exists_cons_of_ne_nil hne
  exact ⟨b, B', rfl, p1, p4⟩

theorem part_eq {u1 u2 B1 B2 : List ℕ} {L1 L2 ℓ1 ℓ2 : ℕ} (h1 : B1 ∈ BlkFrom L1 ℓ1)
    (h2 : B2 ∈ BlkFrom L2 ℓ2) (c1 : ∀ t ∈ u1.getLast?, t < B1.headD 0)
    (c2 : ∀ t ∈ u2.getLast?, t < B2.headD 0) (he : u1 ++ B1 = u2 ++ B2) :
    u1 = u2 ∧ B1 = B2 ∧ L1 = L2 := by
  obtain ⟨b1, C1, rfl, p1, l1⟩ := blk_data h1
  obtain ⟨b2, C2, rfl, p2, l2⟩ := blk_data h2
  obtain ⟨hu, hB⟩ := uniq u1 u2 b1 b2 C1 C2 p1 p2 (by simpa using c1) (by simpa using c2) he
  refine ⟨hu, hB, ?_⟩
  rw [hB, l2] at l1
  exact (Option.some_inj.1 l1).symm

/-- The pairs part of the decomposition, with an extra condition `Q`. -/
noncomputable def pairs (n : ℕ) (Q : List ℕ → ℕ → List ℕ → Prop) : Finset (List ℕ) :=
  (range n).biUnion (fun m => (F (m + 1)).biUnion (fun u => (range 2).biUnion (fun e =>
    ((BlkFrom (mx u + e) (n - m)).filter (fun B => (∀ t ∈ u.getLast?, t < B.headD 0) ∧ Q u e B)).image
      (fun B => u ++ B))))

theorem mem_pairs {n : ℕ} {Q : List ℕ → ℕ → List ℕ → Prop} {w : List ℕ} (h : w ∈ pairs n Q) :
    ∃ m u e B, m < n ∧ u ∈ F (m + 1) ∧ e < 2 ∧ B ∈ BlkFrom (mx u + e) (n - m) ∧
      (∀ t ∈ u.getLast?, t < B.headD 0) ∧ Q u e B ∧ w = u ++ B := by
  simp only [pairs, mem_biUnion, mem_range, mem_image, mem_filter] at h
  obtain ⟨m, hm, u, hu, e, he, B, ⟨hB, hc, hq⟩, rfl⟩ := h
  exact ⟨m, u, e, B, hm, hu, he, hB, hc, hq, rfl⟩

theorem len_of_F {m : ℕ} {u : List ℕ} (h : u ∈ F m) : u.length = m := by
  rw [mem_F] at h; exact h.1

theorem card_pairs (n : ℕ) (Q : List ℕ → ℕ → List ℕ → Prop) :
    (pairs n Q).card = ∑ m ∈ range n, ∑ u ∈ F (m + 1), ∑ e ∈ range 2,
      ((BlkFrom (mx u + e) (n - m)).filter
        (fun B => (∀ t ∈ u.getLast?, t < B.headD 0) ∧ Q u e B)).card := by
  rw [pairs, card_biUnion]
  · refine sum_congr rfl fun m _ => ?_
    rw [card_biUnion]
    · refine sum_congr rfl fun u _ => ?_
      rw [card_biUnion]
      · refine sum_congr rfl fun e _ => ?_
        exact card_image_of_injective _ (fun _ _ h => List.append_cancel_left h)
      · intro e1 _ e2 _ hne
        rw [Function.onFun, disjoint_left]
        intro w hw1 hw2
        simp only [mem_image, mem_filter] at hw1 hw2
        obtain ⟨B1, ⟨h1, c1, -⟩, rfl⟩ := hw1
        obtain ⟨B2, ⟨h2, c2, -⟩, he⟩ := hw2
        have := (part_eq h1 h2 c1 c2 he.symm).2.2
        omega
    · intro u1 hu1 u2 hu2 hne
      rw [Function.onFun, disjoint_left]
      intro w hw1 hw2
      simp only [mem_biUnion, mem_image, mem_filter] at hw1 hw2
      obtain ⟨e1, -, B1, ⟨h1, c1, -⟩, rfl⟩ := hw1
      obtain ⟨e2, -, B2, ⟨h2, c2, -⟩, he⟩ := hw2
      exact hne (part_eq h1 h2 c1 c2 he.symm).1
  · intro m1 _ m2 _ hne
    rw [Function.onFun, disjoint_left]
    intro w hw1 hw2
    simp only [mem_biUnion, mem_image, mem_filter] at hw1 hw2
    obtain ⟨u1, hu1, e1, -, B1, ⟨h1, c1, -⟩, rfl⟩ := hw1
    obtain ⟨u2, hu2, e2, -, B2, ⟨h2, c2, -⟩, he⟩ := hw2
    have := congrArg List.length (part_eq h1 h2 c1 c2 he.symm).1
    rw [len_of_F hu1, len_of_F hu2] at this
    omega

theorem disj_single (n : ℕ) (Q : List ℕ → ℕ → List ℕ → Prop) (P : List ℕ → Prop) [DecidablePred P] :
    Disjoint ((BlkFrom 1 (n + 1)).filter P) (pairs n Q) := by
  rw [disjoint_left]
  intro w hw1 hw2
  obtain ⟨m, u, e, B, -, hu, -, hB, hc, -, rfl⟩ := mem_pairs hw2
  rw [mem_filter] at hw1
  have := (part_eq (u1 := []) hw1.1 hB (by simp) hc (by simp)).1
  have h := len_of_F hu
  rw [← this] at h
  simp at h

theorem mx_le : ∀ (l : List ℕ) (c : ℕ), (∀ x ∈ l, x ≤ c) → mx l ≤ c
  | [], c, _ => by simp [mx]
  | y :: l, c, h => by
    have := mx_le l c (fun x hx => h x (by simp [hx]))
    have := h y (by simp)
    simp only [mx, List.foldr_cons] at *
    omega

theorem P_iff {u B : List ℕ} {L ℓ : ℕ} (hB : B ∈ BlkFrom L ℓ) (hL : mx u ≤ L) :
    (u ++ B).getLast? = some (mx (u ++ B)) ↔ B.headD 0 = L := by
  obtain ⟨b, C, rfl, -, hl⟩ := blk_data hB
  rw [mem_blk] at hB
  obtain ⟨-, p2, -, -⟩ := stepDown_props L _ hB.2
  simp only [List.headD_cons] at p2 ⊢
  have hbL := (p2 L (List.mem_of_getLast? hl)).1
  have hmx : mx (u ++ b :: C) = b := by
    apply le_antisymm
    · apply mx_le
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · have := le_mx u x h; have := (p2 b (by simp)).1; omega
      · exact (p2 x h).2
    · exact le_mx _ b (by simp)
  rw [List.getLast?_append, hl, hmx]
  simp only [Option.some_or, Option.some_inj]
  have := (p2 b (by simp)).1
  constructor <;> intro h <;> omega

theorem F_succ' (n : ℕ) : F (n + 1) = (BlkFrom 1 (n + 1)).filter (fun _ => True) ∪
    pairs n (fun _ _ _ => True) := by
  rw [F_succ, filter_true, pairs]
  simp only [and_true]

theorem F1_succ (n : ℕ) : (F (n + 1)).filter (fun w => w.getLast? = some (mx w)) =
    (BlkFrom 1 (n + 1)).filter (fun B => B.headD 0 = 1) ∪
      pairs n (fun u e B => B.headD 0 = mx u + e) := by
  rw [F_succ', filter_union]
  congr 1
  · ext B
    simp only [mem_filter, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (P_iff (u := []) h1 (by simp [mx])).1 (by simpa using h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by simpa using (P_iff (u := []) h1 (by simp [mx])).2 h2⟩
  · ext w
    simp only [pairs, mem_filter, mem_biUnion, mem_range, mem_image, and_true]
    constructor
    · rintro ⟨⟨m, hm, u, hu, e, he, B, ⟨hB, hc⟩, rfl⟩, hP⟩
      exact ⟨m, hm, u, hu, e, he, B, ⟨hB, hc, (P_iff hB (by omega)).1 hP⟩, rfl⟩
    · rintro ⟨m, hm, u, hu, e, he, B, ⟨hB, hc, hh⟩, rfl⟩
      exact ⟨⟨m, hm, u, hu, e, he, B, ⟨hB, hc⟩, rfl⟩, (P_iff hB (by omega)).2 hh⟩

theorem last_of_F {m : ℕ} {u : List ℕ} (hu : u ∈ F (m + 1)) :
    ∃ t, u.getLast? = some t ∧ t ≤ mx u := by
  have h := len_of_F hu
  have hne : u ≠ [] := by rintro rfl; simp at h
  refine ⟨_, List.getLast?_eq_some_getLast hne, le_mx _ _ (List.getLast_mem hne)⟩

theorem inner0 {m : ℕ} {u : List ℕ} (hu : u ∈ F (m + 1)) (ℓ : ℕ) :
    ∑ e ∈ range 2, ((BlkFrom (mx u + e) (ℓ + 1)).filter
      (fun B => (∀ t ∈ u.getLast?, t < B.headD 0) ∧ True)).card +
      (if u.getLast? = some (mx u) then 1 else 0) = 2 * 2 ^ ℓ := by
  obtain ⟨t, ht, htm⟩ := last_of_F hu
  simp only [ht, Option.mem_def, Option.some_inj, forall_eq', and_true]
  rw [sum_range_succ, sum_range_one, card_blk_gt _ _ _ (by omega),
    card_blk_gt _ _ _ (by omega)]
  have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  split_ifs <;> omega

theorem inner1 {m : ℕ} {u : List ℕ} (hu : u ∈ F (m + 1)) (ℓ : ℕ) :
    ∑ e ∈ range 2, ((BlkFrom (mx u + e) (ℓ + 1)).filter
      (fun B => (∀ t ∈ u.getLast?, t < B.headD 0) ∧ B.headD 0 = mx u + e)).card +
      (if u.getLast? = some (mx u) then 1 else 0) = 2 := by
  obtain ⟨t, ht, htm⟩ := last_of_F hu
  simp only [ht, Option.mem_def, Option.some_inj, forall_eq']
  have key : ∀ L, ((BlkFrom L (ℓ + 1)).filter (fun B => t < B.headD 0 ∧ B.headD 0 = L)).card =
      if t < L then 1 else 0 := by
    intro L
    have : (BlkFrom L (ℓ + 1)).filter (fun B => t < B.headD 0 ∧ B.headD 0 = L) =
        ((BlkFrom L (ℓ + 1)).filter (fun B => B.headD 0 = L)).filter (fun B => t < B.headD 0) := by
      rw [filter_filter]; congr 1; ext B; tauto
    have hr : (List.replicate (ℓ + 1) L).headD 0 = L := by simp [List.replicate_succ]
    rw [this, blk_const, filter_singleton]
    split_ifs with h1 h2 h2 <;> simp_all
  rw [sum_range_succ, sum_range_one, key, key]
  split_ifs <;> omega

theorem F_zero : F 0 = {[]} := by
  ext w
  rw [mem_F, mem_singleton]
  simp only [sortableCayley, Set.mem_ofPred_eq, List.length_eq_zero_iff]
  constructor
  · exact fun h => h.1
  · rintro rfl; exact ⟨rfl, by simp [IsCayley], sortable_nil⟩

noncomputable def A (n : ℕ) : ℕ := (F n).card
noncomputable def A1 (n : ℕ) : ℕ := ((F n).filter (fun w => w.getLast? = some (mx w))).card

theorem rec_A (n : ℕ) : A (n + 1) + ∑ m ∈ range n, A1 (m + 1) =
    2 ^ n + ∑ m ∈ range n, 2 * 2 ^ (n - m - 1) * A (m + 1) := by
  rw [A, F_succ', card_union_of_disjoint (disj_single _ _ _), filter_true, card_blk, card_pairs,
    add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  rw [A1, card_filter, ← sum_add_distrib, A, card_eq_sum_ones, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [show n - m = (n - m - 1) + 1 by omega, show n - m - 1 + 1 - 1 = n - m - 1 by omega, mul_one]
  convert inner0 hu (n - m - 1) using 3
  congr 1
  exact Finset.filter_congr_decidable _ _ _

theorem rec_A1 (n : ℕ) : A1 (n + 1) + ∑ m ∈ range n, A1 (m + 1) =
    1 + ∑ m ∈ range n, 2 * A (m + 1) := by
  rw [A1, F1_succ, card_union_of_disjoint (disj_single _ _ _), blk_const, card_singleton,
    card_pairs, add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  rw [A1, card_filter, ← sum_add_distrib, A, card_eq_sum_ones, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [show n - m = (n - m - 1) + 1 by omega, mul_one]
  convert inner1 hu (n - m - 1) using 3
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-! ### The recurrence of the count -/

theorem A1_two (n : ℕ) : A1 (n + 2) = 2 * A (n + 1) := by
  have h1 := rec_A1 (n + 1)
  have h2 := rec_A1 n
  rw [sum_range_succ (fun m => A1 (m + 1)), sum_range_succ (fun m => 2 * A (m + 1))] at h1
  rw [show n + 1 + 1 = n + 2 from rfl] at h1
  omega

theorem W_succ (n : ℕ) : ∑ m ∈ range (n + 1), 2 * 2 ^ (n + 1 - m - 1) * A (m + 1) =
    2 * ∑ m ∈ range n, 2 * 2 ^ (n - m - 1) * A (m + 1) + 2 * A (n + 1) := by
  rw [sum_range_succ, mul_sum]
  congr 1
  · refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [show n + 1 - m - 1 = (n - m - 1) + 1 by omega, pow_succ]
    ring
  · simp

theorem A_step (n : ℕ) : (A (n + 2) : ℤ) =
    4 * A (n + 1) + ∑ m ∈ range n, (A1 (m + 1) : ℤ) - A1 (n + 1) := by
  have h1 := rec_A (n + 1)
  have h2 := rec_A n
  rw [W_succ, sum_range_succ] at h1
  have e1 : ((A (n + 2) + (∑ m ∈ range n, A1 (m + 1) + A1 (n + 1)) : ℕ) : ℤ) =
      ((2 ^ (n + 1) + (2 * ∑ m ∈ range n, 2 * 2 ^ (n - m - 1) * A (m + 1) + 2 * A (n + 1)) : ℕ) : ℤ) := by
    rw [h1]
  have e2 : ((A (n + 1) + ∑ m ∈ range n, A1 (m + 1) : ℕ) : ℤ) =
      ((2 ^ n + ∑ m ∈ range n, 2 * 2 ^ (n - m - 1) * A (m + 1) : ℕ) : ℤ) := by rw [h2]
  push_cast at e1 e2
  rw [pow_succ] at e1
  linarith

theorem A_rec (k : ℕ) : (A (k + 4) : ℤ) = 5 * A (k + 3) - 6 * A (k + 2) + 4 * A (k + 1) := by
  have h1 := A_step (k + 2)
  have h2 := A_step (k + 1)
  have h3 := A1_two (k + 1)
  have h4 := A1_two k
  rw [sum_range_succ] at h1
  have e3 : (A1 (k + 3) : ℤ) = 2 * A (k + 2) := by exact_mod_cast h3
  have e4 : (A1 (k + 2) : ℤ) = 2 * A (k + 1) := by exact_mod_cast h4
  linarith

theorem A_small : A 0 = 1 ∧ A 1 = 1 ∧ A 2 = 3 ∧ A 3 = 11 := by
  have h0 : A 0 = 1 := by rw [A, F_zero, card_singleton]
  have r0 := rec_A 0
  have r1 := rec_A 1
  have r2 := rec_A 2
  have q0 := rec_A1 0
  have q1 := A1_two 0
  simp only [sum_range_succ, sum_range_zero] at r0 r1 r2 q0
  norm_num at r0 r1 r2 q0 q1
  refine ⟨h0, by omega, by omega, by omega⟩

end counting

-- The proof of the parent conjunct below is the parent proof of oeis-a335793 now on the upstream
-- default branch, filed by @astrosumit-051 in PR 223947 (editing @max-otc's PR 49997), unchanged.
theorem parent_rec : ∀ n : ℕ,
    count (n + 4) = 5 * count (n + 3) - 6 * count (n + 2) + 4 * count (n + 1) := by
  grind [step, seed, run, observe, count]

theorem count_small : count 0 = 1 ∧ count 1 = 1 ∧ count 2 = 3 ∧ count 3 = 11 := by decide

theorem A_eq : ∀ n, (A n : ℤ) = count n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨a0, a1, a2, a3⟩ := A_small
    obtain ⟨c0, c1, c2, c3⟩ := count_small
    match n, ih with
    | 0, _ => rw [a0, c0]; rfl
    | 1, _ => rw [a1, c1]; rfl
    | 2, _ => rw [a2, c2]; rfl
    | 3, _ => rw [a3, c3]; rfl
    | k + 4, ih =>
      rw [A_rec, parent_rec, ih (k + 3) (by omega), ih (k + 2) (by omega), ih (k + 1) (by omega)]

theorem count_thm (n : ℕ) :
    (sortableCayley n).Finite ∧ ((sortableCayley n).ncard : ℤ) = count n := by
  have e : sortableCayley n = ↑(F n) := by
    ext w; rw [Finset.mem_coe, mem_F]
  rw [e]
  exact ⟨Finset.finite_toSet _, by rw [Set.ncard_coe_finset]; exact A_eq n⟩

end Lane2A335793

theorem OMA.solution : type_of% @OMA.S_oeis_a335793_c2.main :=
  ⟨Lane2A335793.count_thm, Lane2A335793.parent_rec⟩
