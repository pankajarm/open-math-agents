import OMAStatements.S_arxiv_2106_01224_c2
import Mathlib

namespace Mlsx
open OMA.S_arxiv_2106_01224_c2

variable {n : ℕ}

/-! ### A model gives a good set of places -/

open Classical in
private noncomputable def typ (M : Fin n → ZFSet.{0}) (e : ZFSet.{0}) : Place n := fun v => decide (e ∈ M v)

private lemma typ_iff (M : Fin n → ZFSet.{0}) (e : ZFSet.{0}) (v : Fin n) : typ M e v = true ↔ e ∈ M v := by
  simp [typ]

private lemma rk_pair (a b : ZFSet.{0}) : a.rank < (a.pair b).rank ∧ b.rank < (a.pair b).rank := by
  have h1 : ({a, b} : ZFSet.{0}) ∈ a.pair b := by simp [ZFSet.pair]
  exact ⟨(ZFSet.rank_lt_of_mem (by simp)).trans (ZFSet.rank_lt_of_mem h1),
    (ZFSet.rank_lt_of_mem (by simp)).trans (ZFSet.rank_lt_of_mem h1)⟩

private lemma lands_typ {φ : List (Lit n)} {M : Fin n → ZFSet.{0}} (hM : ∀ l ∈ φ, l.Holds M) (a b : ZFSet.{0}) :
    Lands φ (typ M a) (typ M b) (typ M (a.pair b)) := by
  intro x y z h
  have h1 : M x = (M y).prod (M z) := hM _ h
  rw [Bool.eq_iff_iff, Bool.and_eq_true, typ_iff, typ_iff, typ_iff, h1, ZFSet.pair_mem_prod]

open Classical in
private lemma necessary {φ : List (Lit n)} (h : Satisfiable φ) : ∃ P : Finset (Place n), ∃ r, Good φ P r := by
  obtain ⟨M, hM⟩ := h
  let P : Finset (Place n) := Finset.univ.filter fun q => ∃ e, (∃ v, e ∈ M v) ∧ typ M e = q
  have hP : ∀ q, q ∈ P ↔ ∃ e, (∃ v, e ∈ M v) ∧ typ M e = q := fun q => by simp [P]
  let ρ : Place n → Ordinal := fun q => sInf {o | ∃ e : ZFSet.{0}, typ M e = q ∧ e.rank = o}
  have hρle : ∀ e, ρ (typ M e) ≤ e.rank := fun e => csInf_le' ⟨e, rfl, rfl⟩
  have hcard : ∀ q, (Finset.univ.filter fun q' => ρ q' < ρ q).card < 2 ^ n := by
    intro q
    have h1 : (Finset.univ.filter fun q' => ρ q' < ρ q) ⊂ (Finset.univ : Finset (Place n)) := by
      refine (Finset.filter_ssubset).2 ⟨q, Finset.mem_univ _, lt_irrefl _⟩
    have := Finset.card_lt_card h1
    simpa using this
  refine ⟨P, fun q => ⟨_, hcard q⟩, ?_, ?_, ?_⟩
  · intro l hl
    have h1 := hM l hl
    cases l with
    | union x y z =>
      intro q hq
      obtain ⟨e, -, rfl⟩ := (hP q).1 hq
      have h1 : M x = M y ∪ M z := h1
      rw [Bool.eq_iff_iff, Bool.or_eq_true, typ_iff, typ_iff, typ_iff, h1, ZFSet.mem_union]
    | diff x y z =>
      intro q hq
      obtain ⟨e, -, rfl⟩ := (hP q).1 hq
      have h1 : M x = M y \ M z := h1
      rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, typ_iff, typ_iff, typ_iff, h1,
        ZFSet.mem_sdiff]
    | prod x y z => trivial
    | ne x y =>
      have h1 : M x ≠ M y := h1
      have h2 : ∃ e, ¬ (e ∈ M x ↔ e ∈ M y) := by
        by_contra hc; push Not at hc; exact h1 (ZFSet.ext hc)
      obtain ⟨e, he⟩ := h2
      refine ⟨typ M e, (hP _).2 ⟨e, ?_, rfl⟩, ?_⟩
      · by_contra hc; push Not at hc; exact he (by simp [hc])
      · intro h3; apply he; rw [← typ_iff, ← typ_iff, h3]
  · rintro a ha b hb ⟨x, y, z, hl, hy, hz⟩
    obtain ⟨e, -, rfl⟩ := (hP a).1 ha
    obtain ⟨f, -, rfl⟩ := (hP b).1 hb
    refine ⟨typ M (e.pair f), (hP _).2 ⟨_, ⟨x, ?_⟩, rfl⟩, lands_typ hM e f⟩
    have h1 : M x = (M y).prod (M z) := hM _ hl
    rw [h1, ZFSet.pair_mem_prod]
    exact ⟨(typ_iff _ _ _).1 hy, (typ_iff _ _ _).1 hz⟩
  · rintro q hq ⟨x, y, z, hl, hx⟩
    obtain ⟨e0, -, he0⟩ := (hP q).1 hq
    obtain ⟨e, he, hr⟩ : ρ q ∈ {o | ∃ e : ZFSet.{0}, typ M e = q ∧ e.rank = o} := csInf_mem ⟨_, e0, he0, rfl⟩
    have h1 : M x = (M y).prod (M z) := hM _ hl
    have h2 : e ∈ M x := by rw [← typ_iff, he]; exact hx
    rw [h1, ZFSet.mem_prod] at h2
    obtain ⟨a, ha, b, hb, rfl⟩ := h2
    have key : ∀ c : ZFSet.{0}, c.rank < (a.pair b).rank →
        (Finset.univ.filter fun q' => ρ q' < ρ (typ M c)).card < (Finset.univ.filter fun q' => ρ q' < ρ q).card := by
      intro c hc
      have hlt : ρ (typ M c) < ρ q := (hρle c).trans_lt (hr ▸ hc)
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨typ M c, by simpa using hlt, by simp⟩
      intro q' hq'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq' ⊢
      exact hq'.trans hlt
    refine ⟨typ M a, (hP _).2 ⟨a, ⟨y, ha⟩, rfl⟩, typ M b, (hP _).2 ⟨b, ⟨z, hb⟩, rfl⟩, ?_, ?_, ?_⟩
    · rw [← he]; exact lands_typ hM a b
    · exact key a (rk_pair a b).1
    · exact key b (rk_pair a b).2

/-! ### A good set of places gives a model -/

/-- Codes of the elements of the model: atoms and iterated pairs. -/
private inductive Tm (n : ℕ)
  | atom (q d : Place n)
  | pair (a b : Tm n)

private noncomputable def at' : ℕ → ZFSet.{0}
  | 0 => {∅}
  | k + 1 => {∅, at' k}

private lemma at_ne (k : ℕ) : ∅ ∈ at' k := by cases k <;> simp [at']

private lemma at_ne' (k : ℕ) : at' k ≠ ∅ := fun h => by
  have := at_ne k; rw [h] at this; exact ZFSet.notMem_empty _ this

private lemma at_inj : ∀ i j, at' i = at' j → i = j := by
  intro i
  induction i with
  | zero =>
    intro j h
    cases j with
    | zero => rfl
    | succ j =>
      have : at' j ∈ at' 0 := by rw [h]; simp [at']
      exact absurd (by simpa [at'] using this) (at_ne' j)
  | succ i ih =>
    intro j h
    have h1 : at' i ∈ at' j := by rw [← h]; simp [at']
    cases j with
    | zero => exact absurd (by simpa [at'] using h1) (at_ne' i)
    | succ j =>
      have : at' i = ∅ ∨ at' i = at' j := by simpa [at'] using h1
      rw [ih j (this.resolve_left (at_ne' i))]

private lemma at_ne_pair (k : ℕ) (a b : ZFSet.{0}) : at' k ≠ a.pair b := by
  intro h
  have h1 := at_ne k
  rw [h, ZFSet.pair, ZFSet.mem_pair] at h1
  rcases h1 with h1 | h1
  · have : a ∈ (∅ : ZFSet.{0}) := by rw [h1]; simp
    exact ZFSet.notMem_empty _ this
  · have : a ∈ (∅ : ZFSet.{0}) := by rw [h1]; simp
    exact ZFSet.notMem_empty _ this

private noncomputable def val : Tm n → ZFSet.{0}
  | .atom q d => at' (Encodable.encode (q, d))
  | .pair a b => (val a).pair (val b)

private lemma val_inj : ∀ s t : Tm n, val s = val t → s = t := by
  intro s
  induction s with
  | atom q d =>
    intro t h
    cases t with
    | atom q' d' =>
      have := Encodable.encode_injective (at_inj _ _ h)
      rw [Prod.mk.injEq] at this
      rw [this.1, this.2]
    | pair a b => exact absurd h (at_ne_pair _ _ _)
  | pair a b iha ihb =>
    intro t h
    cases t with
    | atom q' d' => exact absurd h.symm (at_ne_pair _ _ _)
    | pair a' b' =>
      obtain ⟨h1, h2⟩ := ZFSet.pair_injective h
      rw [iha _ h1, ihb _ h2]

private def Free (φ : List (Lit n)) (q : Place n) : Prop := ¬ InProduct φ q

/-- `Lab φ P t q d`: the element coded by `t` is put into the place `q`, and carries the hint `d`. -/
private inductive Lab (φ : List (Lit n)) (P : Finset (Place n)) (ch : Place n → Place n → Place n) :
    Tm n → Place n → Place n → Prop
  | atom {q d} : q ∈ P → Free φ q → Lab φ P ch (.atom q d) q d
  | hint {s t a b c d} : Lab φ P ch s a c → Lab φ P ch t b d → c ∈ P → Lands φ a b c → Lab φ P ch (.pair s t) c d
  | dflt {s t a b c d} : Lab φ P ch s a c → Lab φ P ch t b d → ¬ (c ∈ P ∧ Lands φ a b c) →
      ch a b ∈ P → Lands φ a b (ch a b) → Lab φ P ch (.pair s t) (ch a b) d

private lemma lab_fun {φ : List (Lit n)} {P : Finset (Place n)} {ch : Place n → Place n → Place n} {t : Tm n}
    {q d : Place n} (h : Lab φ P ch t q d) : ∀ {q' d'}, Lab φ P ch t q' d' → q = q' ∧ d = d' := by
  induction h with
  | atom _ _ => intro q' d' h'; cases h'; exact ⟨rfl, rfl⟩
  | hint _ _ h3 h4 ih1 ih2 =>
    intro q' d' h'
    cases h' with
    | hint k1 k2 k3 k4 => exact ⟨(ih1 k1).2, (ih2 k2).2⟩
    | dflt k1 k2 k3 k4 k5 =>
      obtain ⟨rfl, rfl⟩ := ih1 k1; obtain ⟨rfl, rfl⟩ := ih2 k2
      exact absurd ⟨h3, h4⟩ k3
  | dflt _ _ h3 h4 h5 ih1 ih2 =>
    intro q' d' h'
    cases h' with
    | hint k1 k2 k3 k4 =>
      obtain ⟨rfl, rfl⟩ := ih1 k1; obtain ⟨rfl, rfl⟩ := ih2 k2
      exact absurd ⟨k3, k4⟩ h3
    | dflt k1 k2 k3 k4 k5 =>
      obtain ⟨rfl, rfl⟩ := ih1 k1; obtain ⟨rfl, rfl⟩ := ih2 k2
      exact ⟨rfl, rfl⟩

private lemma lab_mem {φ : List (Lit n)} {P : Finset (Place n)} {ch : Place n → Place n → Place n} {t : Tm n}
    {q d : Place n} (h : Lab φ P ch t q d) : q ∈ P := by
  cases h <;> assumption

private lemma sufficient {φ : List (Lit n)} {P : Finset (Place n)} {r : Place n → Fin (2 ^ n)}
    (h : Good φ P r) : Satisfiable φ := by
  classical
  obtain ⟨hok, hcl, hrk⟩ := h
  let ch : Place n → Place n → Place n := fun a b =>
    if h : ∃ q ∈ P, Lands φ a b q then h.choose else a
  have hch : ∀ a b, (∃ q ∈ P, Lands φ a b q) → ch a b ∈ P ∧ Lands φ a b (ch a b) := by
    intro a b h
    have : ch a b = h.choose := dif_pos h
    rw [this]; exact h.choose_spec
  -- every place gets an element with every hint
  have hne : ∀ k : ℕ, ∀ q ∈ P, (r q : ℕ) < k → ∀ d, ∃ t, Lab φ P ch t q d := by
    intro k
    induction k with
    | zero => intro q _ h; omega
    | succ k ih =>
      intro q hq hk d
      by_cases hf : Free φ q
      · exact ⟨_, .atom hq hf⟩
      · obtain ⟨a, ha, b, hb, hl, h1, h2⟩ := hrk q hq (not_not.1 hf)
        obtain ⟨s, hs⟩ := ih a ha (by have := Fin.lt_def.1 h1; omega) q
        obtain ⟨t, ht⟩ := ih b hb (by have := Fin.lt_def.1 h2; omega) d
        exact ⟨_, .hint hs ht hq hl⟩
  let M : Fin n → ZFSet.{0} := fun v =>
    ZFSet.range (fun s : {t : Tm n // ∃ q d, Lab φ P ch t q d ∧ q v = true} => val s.1)
  have hM : ∀ v e, e ∈ M v ↔ ∃ t q d, Lab φ P ch t q d ∧ q v = true ∧ val t = e := by
    intro v e
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨⟨t, q, d, h1, h2⟩, h3⟩; exact ⟨t, q, d, h1, h2, h3⟩
    · rintro ⟨t, q, d, h1, h2, h3⟩; exact ⟨⟨t, q, d, h1, h2⟩, h3⟩
  have hM' : ∀ v t q d, Lab φ P ch t q d → (val t ∈ M v ↔ q v = true) := by
    intro v t q d h
    rw [hM]
    constructor
    · rintro ⟨t', q', d', h1, h2, h3⟩
      obtain rfl := val_inj _ _ h3
      rw [(lab_fun h h1).1]; exact h2
    · intro h1; exact ⟨t, q, d, h, h1, rfl⟩
  refine ⟨M, fun l hl => ?_⟩
  have h1 := hok l hl
  cases l with
  | union x y z =>
    show M x = M y ∪ M z
    have h1 : ∀ q ∈ P, q x = (q y || q z) := h1
    ext e
    rw [ZFSet.mem_union]
    constructor
    · intro he
      obtain ⟨t, q, d, h2, h3, rfl⟩ := (hM _ _).1 he
      rw [hM' _ _ _ _ h2, hM' _ _ _ _ h2, ← Bool.or_eq_true, ← h1 q (lab_mem h2)]; exact h3
    · rintro (he | he) <;>
      · obtain ⟨t, q, d, h2, h3, rfl⟩ := (hM _ _).1 he
        rw [hM' _ _ _ _ h2, h1 q (lab_mem h2), h3]; simp
  | diff x y z =>
    show M x = M y \ M z
    have h1 : ∀ q ∈ P, q x = (q y && !q z) := h1
    ext e
    rw [ZFSet.mem_sdiff]
    constructor
    · intro he
      obtain ⟨t, q, d, h2, h3, rfl⟩ := (hM _ _).1 he
      rw [hM' _ _ _ _ h2, hM' _ _ _ _ h2]
      rw [h1 q (lab_mem h2)] at h3; simpa using h3
    · rintro ⟨he, hz⟩
      obtain ⟨t, q, d, h2, h3, rfl⟩ := (hM _ _).1 he
      rw [hM' _ _ _ _ h2] at hz ⊢
      rw [h1 q (lab_mem h2), h3]; simpa using hz
  | prod x y z =>
    show M x = (M y).prod (M z)
    ext e
    rw [ZFSet.mem_prod]
    constructor
    · intro he
      obtain ⟨t, q, d, h2, h3, rfl⟩ := (hM _ _).1 he
      cases h2 with
      | atom _ hf => exact absurd ⟨x, y, z, hl, h3⟩ hf
      | hint k1 k2 k3 k4 =>
        have := k4 x y z hl
        rw [h3, eq_comm, Bool.and_eq_true] at this
        exact ⟨_, (hM' _ _ _ _ k1).2 this.1, _, (hM' _ _ _ _ k2).2 this.2, rfl⟩
      | dflt k1 k2 k3 k4 k5 =>
        have := k5 x y z hl
        rw [h3, eq_comm, Bool.and_eq_true] at this
        exact ⟨_, (hM' _ _ _ _ k1).2 this.1, _, (hM' _ _ _ _ k2).2 this.2, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨s, q1, c, s1, s2, rfl⟩ := (hM _ _).1 ha
      obtain ⟨t, q2, d, t1, t2, rfl⟩ := (hM _ _).1 hb
      have hex := hcl q1 (lab_mem s1) q2 (lab_mem t1) ⟨x, y, z, hl, s2, t2⟩
      obtain ⟨m1, m2⟩ := hch q1 q2 hex
      show val (.pair s t) ∈ M x
      by_cases hc : c ∈ P ∧ Lands φ q1 q2 c
      · rw [hM' _ _ _ _ (.hint s1 t1 hc.1 hc.2), hc.2 x y z hl, s2, t2]; rfl
      · rw [hM' _ _ _ _ (.dflt s1 t1 hc m1 m2), m2 x y z hl, s2, t2]; rfl
  | ne x y =>
    show M x ≠ M y
    obtain ⟨q, hq, hxy⟩ : ∃ q ∈ P, q x ≠ q y := h1
    obtain ⟨t, ht⟩ := hne _ q hq (Nat.lt_succ_self _) q
    intro h2
    apply hxy
    rw [Bool.eq_iff_iff, ← hM' x _ _ _ ht, ← hM' y _ _ _ ht, h2]

end Mlsx

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_01224_c2.main := by
  intro n φ
  rw [OMA.S_arxiv_2106_01224_c2.check, decide_eq_true_iff]
  exact ⟨fun ⟨_, _, h⟩ => Mlsx.sufficient h, Mlsx.necessary⟩
