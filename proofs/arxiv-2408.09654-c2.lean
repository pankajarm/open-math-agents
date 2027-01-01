import OMAStatements.S_arxiv_2408_09654_c2
import Mathlib

open Polynomial


namespace WangRankThree

/-! ### finite linear spaces -/

section Linear
variable {P B : Type} [Fintype P] [Fintype B] [DecidableEq P] [DecidableEq B]
  [Nonempty B] (I : P → B → Prop) [∀ a l, Decidable (I a l)]

def pts (l : B) : Finset P := Finset.univ.filter fun a => I a l

def g (l : B) : ℤ := ((pts I l).card : ℤ) - 1

variable (hex : ∀ a b : P, a ≠ b → ∃ l, I a l ∧ I b l)
  (huniq : ∀ a b : P, a ≠ b → ∀ l l', I a l → I b l → I a l' → I b l' → l = l')

include hex huniq in
lemma through (r : P) : ∑ l ∈ Finset.univ.filter (fun l => I r l), g I l = (Fintype.card P : ℤ) - 1 := by
  choose! j hj using hex
  have h1 : (Finset.univ.erase r).card = ∑ l ∈ Finset.univ.filter (fun l => I r l),
      ((pts I l).erase r).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun b => j r b) (t := Finset.univ.filter (fun l => I r l))]
    · refine Finset.sum_congr rfl fun l hl => ?_
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, pts, and_true] at hl ⊢
      constructor
      · rintro ⟨hb, rfl⟩; exact ⟨hb, (hj r b (Ne.symm hb)).2⟩
      · rintro ⟨hb, hbl⟩
        exact ⟨hb, huniq r b (Ne.symm hb) _ _ (hj r b (Ne.symm hb)).1 (hj r b (Ne.symm hb)).2 hl hbl⟩
    · intro b hb
      simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hb
      simpa using (hj r b (Ne.symm hb)).1
  have h2 : ∑ l ∈ Finset.univ.filter (fun l => I r l), g I l =
      ∑ l ∈ Finset.univ.filter (fun l => I r l), (((pts I l).erase r).card : ℤ) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hr : r ∈ pts I l := by simpa [pts] using hl
    have := Finset.card_erase_add_one hr
    unfold g; omega
  rw [h2, ← Nat.cast_sum, ← h1]
  have := Finset.card_erase_add_one (Finset.mem_univ r)
  rw [Finset.card_univ] at this
  omega

variable (h2 : ∀ l, 2 ≤ (pts I l).card)

include hex huniq h2 in
lemma key_bound {p r1 r2 : P} {l0 l1 l2 : B} (hp : ¬ I p l0) (hr : r1 ≠ r2) (h10 : I r1 l0) (h20 : I r2 l0)
    (hp1 : I p l1) (h11 : I r1 l1) (hp2 : I p l2) (h22 : I r2 l2) :
    2 * (Fintype.card P : ℤ) - 3 + (Fintype.card P - (pts I l0 ∪ pts I l1 ∪ pts I l2).card) ≤ ∑ l, g I l := by
  have hpr1 : p ≠ r1 := by rintro rfl; exact hp h10
  have hpr2 : p ≠ r2 := by rintro rfl; exact hp h20
  have l01 : l0 ≠ l1 := by rintro rfl; exact hp hp1
  have l02 : l0 ≠ l2 := by rintro rfl; exact hp hp2
  have l12 : l1 ≠ l2 := by
    rintro rfl; exact l01 (huniq r1 r2 hr _ _ h10 h20 h11 h22)
  let S : P → Finset B := fun r => Finset.univ.filter fun l => I r l ∧ l ≠ l0 ∧ ¬ I p l
  have hS : ∀ r l', r ≠ p → I r l0 → I r l' → I p l' → ∑ l ∈ S r, g I l = (Fintype.card P : ℤ) - 1 - g I l0 - g I l' := by
    intro r l' hrp hr0 hr' hp'
    have hne : l0 ≠ l' := by rintro rfl; exact hp hp'
    have e : Finset.univ.filter (fun l => I r l) = insert l0 (insert l' (S r)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S]
      constructor
      · intro hl
        by_cases hl0 : l = l0
        · exact Or.inl hl0
        · by_cases hpl : I p l
          · exact Or.inr (Or.inl (huniq r p hrp _ _ hl hpl hr' hp'))
          · exact Or.inr (Or.inr ⟨hl, hl0, hpl⟩)
      · rintro (rfl | rfl | h)
        · exact hr0
        · exact hr'
        · exact h.1
    have := through I hex huniq r
    rw [e, Finset.sum_insert, Finset.sum_insert] at this
    · linarith
    · simp [S, hp']
    · simp [S, hne]
  have s1 := hS r1 l1 hpr1.symm h10 h11 hp1
  have s2 := hS r2 l2 hpr2.symm h20 h22 hp2
  have s0 := through I hex huniq p
  have hdisj : Disjoint (S r1) (S r2) := by
    rw [Finset.disjoint_left]
    intro l hl hl'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl hl'
    exact hl.2.1 (huniq r1 r2 hr _ _ hl.1 hl'.1 h10 h20)
  have hl0 : l0 ∉ S r1 ∪ S r2 := by simp [S]
  have hsub : insert l0 (S r1 ∪ S r2) ⊆ Finset.univ.filter (fun l => ¬ I p l) := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_union, S, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    rcases hl with rfl | h | h
    · exact hp
    · exact h.2.2
    · exact h.2.2
  have hg : ∀ l, 0 ≤ g I l := by intro l; have := h2 l; unfold g; omega
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => hg l)
  rw [Finset.sum_insert hl0, Finset.sum_union hdisj, s1, s2] at hsum
  have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset B) (fun l => I p l) (g I)
  rw [s0] at htot
  -- counting points
  have hU : ((pts I l0 ∪ pts I l1 ∪ pts I l2).card : ℤ) = (pts I l0).card + ((pts I l1).card - 1) + ((pts I l2).card - 1) - 1 := by
    have i01 : pts I l0 ∩ pts I l1 = {r1} := by
      ext x
      simp only [pts, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨a, b⟩; by_contra hx; exact l01 (huniq x r1 hx _ _ a h10 b h11)
      · rintro rfl; exact ⟨h10, h11⟩
    have i2 : (pts I l0 ∪ pts I l1) ∩ pts I l2 = {r2, p} := by
      ext x
      simp only [pts, Finset.mem_inter, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro ⟨a | a, b⟩
        · left; by_contra hx; exact l02 (huniq x r2 hx _ _ a h20 b h22)
        · right; by_contra hx; exact l12 (huniq x p hx _ _ a hp1 b hp2)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl h20, h22⟩
        · exact ⟨Or.inr hp1, hp2⟩
    have c1 := Finset.card_union_add_card_inter (pts I l0) (pts I l1)
    have c2 := Finset.card_union_add_card_inter (pts I l0 ∪ pts I l1) (pts I l2)
    rw [i01, Finset.card_singleton] at c1
    rw [i2, Finset.card_pair hpr2.symm] at c2
    omega
  rw [hU]
  unfold g at hsum htot ⊢
  linarith

variable (h3 : ∀ l, ∃ a, ¬ I a l)

include hex huniq h2 h3 in
lemma linear_space : 2 * (Fintype.card P : ℤ) - 3 ≤ ∑ l, g I l ∧
    (∑ l, g I l = 2 * (Fintype.card P : ℤ) - 3 ↔ ∃ a l, ∀ b, b ≠ a → I b l) := by
  have two : ∀ l, ∃ a b, a ≠ b ∧ I a l ∧ I b l := by
    intro l
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (h2 l)
    exact ⟨a, b, hab, by simpa [pts] using ha, by simpa [pts] using hb⟩
  have hle : ∀ s : Finset P, (s.card : ℤ) ≤ Fintype.card P := fun s => by exact_mod_cast Finset.card_le_univ s
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨l0⟩ := ‹Nonempty B›
    obtain ⟨p, hp⟩ := h3 l0
    obtain ⟨r1, r2, hr, h10, h20⟩ := two l0
    obtain ⟨l1, hp1, h11⟩ := hex p r1 (by rintro rfl; exact hp h10)
    obtain ⟨l2, hp2, h22⟩ := hex p r2 (by rintro rfl; exact hp h20)
    have := key_bound I hex huniq h2 hp hr h10 h20 hp1 h11 hp2 h22
    have := hle (pts I l0 ∪ pts I l1 ∪ pts I l2)
    linarith
  · intro heq
    by_contra hcon
    push Not at hcon
    have cover : ∀ {p r1 r2 : P} {l0 l1 l2 : B}, ¬ I p l0 → r1 ≠ r2 → I r1 l0 → I r2 l0 → I p l1 → I r1 l1 →
        I p l2 → I r2 l2 → ∀ x, I x l0 ∨ I x l1 ∨ I x l2 := by
      intro p r1 r2 l0 l1 l2 hp hr h10 h20 hp1 h11 hp2 h22 x
      have h := key_bound I hex huniq h2 hp hr h10 h20 hp1 h11 hp2 h22
      have h' := hle (pts I l0 ∪ pts I l1 ∪ pts I l2)
      have hc : (pts I l0 ∪ pts I l1 ∪ pts I l2).card = Fintype.card P := by
        have : ((pts I l0 ∪ pts I l1 ∪ pts I l2).card : ℤ) = Fintype.card P := by linarith
        exact_mod_cast this
      have hx := (Finset.card_eq_iff_eq_univ _).mp hc ▸ Finset.mem_univ x
      simpa [pts, or_assoc] using hx
    -- a line with three points and a point off it with another point off it
    have step : ∀ (l : B) (a b c r q : P), a ≠ b → a ≠ c → b ≠ c → I a l → I b l → I c l → ¬ I r l → ¬ I q l →
        q ≠ r → False := by
      intro l a b c r q hab hac hbc ha hb hc hr hq hqr
      obtain ⟨la, ra, aa⟩ := hex r a (by rintro rfl; exact hr ha)
      obtain ⟨lb, rb, bb⟩ := hex r b (by rintro rfl; exact hr hb)
      obtain ⟨lc, rc, cc⟩ := hex r c (by rintro rfl; exact hr hc)
      have c1 := (cover hr hab ha hb ra aa rb bb q).resolve_left hq
      have c2 := (cover hr hac ha hc ra aa rc cc q).resolve_left hq
      have c3 := (cover hr hbc hb hc rb bb rc cc q).resolve_left hq
      have nab : ¬ (I q la ∧ I q lb) := fun ⟨u, v⟩ => by
        have := huniq q r hqr _ _ u ra v rb; subst this
        have := huniq a b hab _ _ aa bb ha hb; subst this
        exact hr ra
      have nac : ¬ (I q la ∧ I q lc) := fun ⟨u, v⟩ => by
        have := huniq q r hqr _ _ u ra v rc; subst this
        have := huniq a c hac _ _ aa cc ha hc; subst this
        exact hr ra
      have nbc : ¬ (I q lb ∧ I q lc) := fun ⟨u, v⟩ => by
        have := huniq q r hqr _ _ u rb v rc; subst this
        have := huniq b c hbc _ _ bb cc hb hc; subst this
        exact hr rb
      tauto
    have step2 : ∀ (l : B) (a b c r : P), a ≠ b → a ≠ c → b ≠ c → I a l → I b l → I c l → ¬ I r l → False := by
      intro l a b c r hab hac hbc ha hb hc hr
      obtain ⟨q, hqr, hq⟩ := hcon r l
      exact step l a b c r q hab hac hbc ha hb hc hr hq hqr
    obtain ⟨l0⟩ := ‹Nonempty B›
    obtain ⟨p, hp⟩ := h3 l0
    obtain ⟨r1, r2, hr, h10, h20⟩ := two l0
    have hpr1 : p ≠ r1 := by rintro rfl; exact hp h10
    have hpr2 : p ≠ r2 := by rintro rfl; exact hp h20
    obtain ⟨l1, hp1, h11⟩ := hex p r1 hpr1
    obtain ⟨l2, hp2, h22⟩ := hex p r2 hpr2
    obtain ⟨q, hqp, hq⟩ := hcon p l0
    have hqr1 : q ≠ r1 := by rintro rfl; exact hq h10
    have hqr2 : q ≠ r2 := by rintro rfl; exact hq h20
    rcases (cover hp hr h10 h20 hp1 h11 hp2 h22 q).resolve_left hq with h | h
    · obtain ⟨z, hz⟩ := h3 l1
      exact step2 l1 p q r1 z (Ne.symm hqp) hpr1 hqr1 hp1 h h11 hz
    · obtain ⟨z, hz⟩ := h3 l2
      exact step2 l2 p q r2 z (Ne.symm hqp) hpr2 hqr2 hp2 h h22 hz
  · rintro ⟨a, l, hal⟩
    have hna : ¬ I a l := by
      obtain ⟨b, hb⟩ := h3 l
      by_cases hba : b = a
      · subst hba; exact hb
      · exact absurd (hal b hba) hb
    have hp : pts I l = Finset.univ.erase a := by
      ext b
      simp only [pts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨by rintro hb rfl; exact hna hb, hal b⟩
    have hothers : Finset.univ.filter (fun l' => ¬ I a l') = {l} := by
      ext l'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        obtain ⟨x, y, hxy, hx, hy⟩ := two l'
        exact huniq x y hxy _ _ hx hy (hal x (by rintro rfl; exact h hx)) (hal y (by rintro rfl; exact h hy))
      · rintro rfl; exact hna
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset B) (fun l => I a l) (g I)
    rw [through I hex huniq a, hothers, Finset.sum_singleton] at htot
    have hc := Finset.card_erase_add_one (Finset.mem_univ a)
    rw [Finset.card_univ] at hc
    have : g I l = (Fintype.card P : ℤ) - 2 := by unfold g; rw [hp]; omega
    linarith

end Linear

/-! ### rank three geometric lattices -/

open OMA.S_arxiv_2408_09654_c2

section Lat
open scoped Classical
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] [DecidableEq L] [LocallyFiniteOrder L]
  [GradeMinOrder ℕ L]

abbrev rk (x : L) : ℕ := grade ℕ x

lemma rk_lt {x y : L} (h : x < y) : rk x < rk y := grade_strictMono h
lemma rk_le {x y : L} (h : x ≤ y) : rk x ≤ rk y := grade_mono h
lemma rk_bot : rk (⊥ : L) = 0 := grade_bot
lemma eq_of_rk {x y : L} (h : x ≤ y) (h' : rk x = rk y) : x = y := by
  by_contra hne
  exact (rk_lt (lt_of_le_of_ne h hne)).ne h'
lemma rk_zero {x : L} : rk x = 0 ↔ x = ⊥ :=
  ⟨fun h => (eq_of_rk bot_le (by rw [h, rk_bot])).symm, by rintro rfl; exact rk_bot⟩
lemma rk_cov {x y : L} (h : x ⋖ y) : rk y = rk x + 1 := by
  have := h.grade ℕ
  rw [Nat.covBy_iff_add_one_eq] at this
  exact this.symm
lemma cov_of_rk {x y : L} (h : x ≤ y) (h' : rk y = rk x + 1) : x ⋖ y := by
  refine covBy_iff_lt_covBy_grade (𝕆 := ℕ) |>.mpr ⟨lt_of_le_of_ne h (by rintro rfl; omega), ?_⟩
  rw [Nat.covBy_iff_add_one_eq]; exact h'.symm
lemma atom_iff {x : L} : IsAtom x ↔ rk x = 1 := by
  rw [← bot_covBy_iff]
  exact ⟨fun h => by rw [rk_cov h, rk_bot], fun h => cov_of_rk bot_le (by rw [h, rk_bot])⟩

variable (h3 : rk (⊤ : L) = 3)

include h3 in
lemma rk_le3 (x : L) : rk x ≤ 3 := h3 ▸ rk_le le_top
include h3 in
lemma rk_three {x : L} : rk x = 3 ↔ x = ⊤ := ⟨fun h => eq_of_rk le_top (by rw [h, h3]), by rintro rfl; exact h3⟩

abbrev At (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] [DecidableEq L] [LocallyFiniteOrder L]
  [GradeMinOrder ℕ L] : Type := {x : L // rk x = 1}
abbrev Ln (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] [DecidableEq L] [LocallyFiniteOrder L]
  [GradeMinOrder ℕ L] : Type := {x : L // rk x = 2}

include h3 in
lemma sum_split {R : Type} [AddCommMonoid R] (f : L → R) :
    ∑ x, f x = f ⊥ + (∑ a : At L, f a + (∑ l : Ln L, f l + f ⊤)) := by
  have e : (Finset.univ : Finset L) = insert ⊥ (Finset.univ.filter (fun x => rk x = 1) ∪
      (Finset.univ.filter (fun x => rk x = 2) ∪ {⊤})) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and,
      Finset.mem_singleton, true_iff]
    rw [← rk_zero, ← rk_three h3]
    have := rk_le3 h3 x
    omega
  rw [e, Finset.sum_insert, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
  · congr 2
    · exact (Finset.sum_subtype _ (by simp) _)
    · congr 1
      exact (Finset.sum_subtype _ (by simp) _)
  · rw [Finset.disjoint_singleton_right]; simp [h3]
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton,
      ← rk_three h3] at hx hx'
    omega
  · simp [← rk_three h3, rk_bot]

/-! mu values -/

lemma mu_atom (a : At L) : IncidenceAlgebra.mu ℤ (⊥ : L) a = -1 := by
  have h := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) (⊥ : L) (a : L)
  have hne : (⊥ : L) ≠ a := by intro h0; have := a.2; rw [← h0, rk_bot] at this; omega
  have e : Finset.Icc (⊥ : L) a = {⊥, (a : L)} := by
    ext x
    simp only [Finset.mem_Icc, bot_le, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have h1 := rk_le hx
      have h2 := a.2
      rcases Nat.eq_zero_or_pos (rk x) with h0 | h0
      · exact Or.inl (rk_zero.mp h0)
      · exact Or.inr (eq_of_rk hx (by omega))
    · rintro (rfl | rfl)
      · exact bot_le
      · exact le_rfl
  rw [e, Finset.sum_pair hne, if_neg hne, IncidenceAlgebra.mu_self] at h
  linarith

include h3 in
lemma sum_Icc_line {R : Type} [AddCommMonoid R] (f : L → R) (l : Ln L) :
    ∑ x ∈ Finset.Icc ⊥ (l : L), f x = f ⊥ + (∑ a : At L, (if (a : L) ≤ l then f a else 0) + f l) := by
  have h := sum_split h3 (fun x => if x ≤ (l : L) then f x else 0)
  have e1 : ∑ x ∈ Finset.Icc ⊥ (l : L), f x = ∑ x, if x ≤ (l : L) then f x else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext x; simp
  rw [e1, h, if_pos bot_le]
  congr 2
  have h4 : ∑ l' : Ln L, (if (l' : L) ≤ l then f l' else 0) = f l := by
    rw [Finset.sum_eq_single l]
    · rw [if_pos le_rfl]
    · intro b _ hb
      rw [if_neg]
      intro hle
      exact hb (Subtype.ext (eq_of_rk hle (by rw [b.2, l.2])))
    · simp
  have h5 : ¬ (⊤ : L) ≤ l := fun h => by have := rk_le h; rw [h3, l.2] at this; omega
  rw [h4, if_neg h5, add_zero]

/-- number of atoms on a line minus one -/
noncomputable abbrev gg (l : Ln L) : ℤ :=
  g (fun (a : At L) (l : Ln L) => (a : L) ≤ l) l

include h3 in
lemma mu_line (l : Ln L) : IncidenceAlgebra.mu ℤ (⊥ : L) l = gg l := by
  classical
  have h := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) (⊥ : L) (l : L)
  have hne : (⊥ : L) ≠ l := by intro h0; have := l.2; rw [← h0, rk_bot] at this; omega
  rw [sum_Icc_line h3, if_neg hne, IncidenceAlgebra.mu_self] at h
  simp only [mu_atom] at h
  rw [← Finset.sum_filter, Finset.sum_const, smul_neg, nsmul_eq_mul, mul_one] at h
  have : gg l = ((Finset.univ.filter fun a : At L => (a : L) ≤ l).card : ℤ) - 1 := rfl
  rw [this]; linarith

include h3 in
lemma mu_top : IncidenceAlgebra.mu ℤ (⊥ : L) ⊤ = Fintype.card (At L) - 1 - ∑ l : Ln L, gg l := by
  have h := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) (⊥ : L) (⊤ : L)
  have hne : (⊥ : L) ≠ ⊤ := by intro h0; rw [← h0, rk_bot] at h3; omega
  rw [Finset.Icc_bot_top, sum_split h3, if_neg hne, IncidenceAlgebra.mu_self] at h
  simp only [mu_atom, mu_line h3] at h
  simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  linarith

/-! Kazhdan-Lusztig polynomials -/

lemma chi_coeff_top {F G : L} (h : F ≤ G) : (χ F G).coeff (rk G - rk F) = 1 := by
  unfold χ
  rw [finsetSum_coeff, Finset.sum_eq_single F]
  · simp
  · intro H hH hne
    rw [Finset.mem_Icc] at hH
    have h1 := rk_lt (lt_of_le_of_ne hH.1 (Ne.symm hne))
    have h2 := rk_le hH.2
    rw [coeff_C_mul, coeff_X_pow, if_neg (by unfold rk at *; omega), mul_zero]
  · intro hF; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, h⟩) hF

lemma chi_natDegree (F G : L) : (χ F G).natDegree ≤ rk G - rk F := by
  unfold χ
  refine natDegree_sum_le_of_forall_le _ _ fun H hH => ?_
  rw [Finset.mem_Icc] at hH
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := rk_le hH.1
  unfold rk at this ⊢; omega

lemma P_zero {P : L → ℤ[X]} (hP : IsKLFamily P) (F : L) : (P F).coeff 0 = 1 := by
  obtain ⟨h1, h2, h3⟩ := hP
  have h := congrArg (fun p => p.coeff (rk (⊤ : L) - rk F)) (h3 F)
  simp only [finsetSum_coeff] at h
  rw [Finset.sum_eq_single ⊤] at h
  · rw [h1, mul_one, chi_coeff_top le_top, coeff_reflect, revAt_le le_rfl, Nat.sub_self] at h
    exact h
  · intro G hG hne
    rw [Finset.mem_Icc] at hG
    apply coeff_eq_zero_of_natDegree_lt
    have a1 := chi_natDegree F G
    have a2 := h2 G hne
    have a3 := rk_le hG.1
    have a4 := rk_lt (lt_of_le_of_ne hG.2 hne)
    refine natDegree_mul_le.trans_lt ?_
    unfold rk at *; omega
  · intro hF; exact absurd (Finset.mem_Icc.mpr ⟨le_top, le_rfl⟩) hF

include h3 in
lemma P_one {P : L → ℤ[X]} (hP : IsKLFamily P) {F : L} (hF : F ≠ ⊥) : P F = 1 := by
  by_cases ht : F = ⊤
  · rw [ht]; exact hP.1
  · have h2 := hP.2.1 F ht
    have h1 : rk F ≠ 0 := fun h => hF (rk_zero.mp h)
    have h0 : (P F).natDegree = 0 := by unfold rk at *; omega
    rw [eq_C_of_natDegree_eq_zero h0, P_zero hP]; rfl

include h3 in
lemma chi_bot_line_coeff (l : Ln L) : (χ (⊥ : L) l).coeff 2 = 1 := by
  have := chi_coeff_top (bot_le : ⊥ ≤ (l : L))
  rwa [l.2, rk_bot] at this

include h3 in
lemma chi_top_coeff : (χ (⊥ : L) ⊤).coeff 2 = -(Fintype.card (At L) : ℤ) := by
  have a1 : ∀ a : At L, grade ℕ (a : L) = 1 := fun a => a.2
  have a2 : ∀ a : Ln L, grade ℕ (a : L) = 2 := fun a => a.2
  have a3 : grade ℕ (⊤ : L) = 3 := h3
  have a0 : grade ℕ (⊥ : L) = 0 := rk_bot
  unfold χ
  rw [finsetSum_coeff, Finset.Icc_bot_top, sum_split h3]
  simp only [coeff_C_mul, coeff_X_pow, a0, a1, a2, a3, mu_atom]
  simp

include h3 in
lemma P_bot {P : L → ℤ[X]} (hP : IsKLFamily P) :
    aeval (1 : ℚ) (P ⊥) = 1 + (Fintype.card (Ln L) : ℚ) - Fintype.card (At L) := by
  have hne : (⊥ : L) ≠ ⊤ := by intro h0; rw [← h0, rk_bot] at h3; omega
  have hd : (P ⊥).natDegree ≤ 1 := by
    have := hP.2.1 ⊥ hne
    have a3 : grade ℕ (⊤ : L) = 3 := h3
    have a0 : grade ℕ (⊥ : L) = 0 := rk_bot
    omega
  have h := congrArg (fun p => p.coeff 2) (hP.2.2 ⊥)
  have a3 : grade ℕ (⊤ : L) - grade ℕ (⊥ : L) = 3 := by
    have a3 : grade ℕ (⊤ : L) = 3 := h3
    have a0 : grade ℕ (⊥ : L) = 0 := rk_bot
    omega
  simp only [finsetSum_coeff] at h
  rw [a3, Finset.Icc_bot_top, sum_split h3, coeff_reflect, revAt_le (by norm_num)] at h
  have n1 : ∀ a : At L, (a : L) ≠ ⊥ := fun a h0 => by have := a.2; rw [h0, rk_bot] at this; omega
  have n2 : ∀ a : Ln L, (a : L) ≠ ⊥ := fun a h0 => by have := a.2; rw [h0, rk_bot] at this; omega
  have e1 : ∀ a : At L, (χ (⊥ : L) a * P a).coeff 2 = 0 := by
    intro a
    rw [P_one h3 hP (n1 a), mul_one]
    apply coeff_eq_zero_of_natDegree_lt
    have := chi_natDegree (⊥ : L) a
    have := a.2
    omega
  have e2 : ∀ l : Ln L, (χ (⊥ : L) l * P l).coeff 2 = 1 := by
    intro l
    rw [P_one h3 hP (n2 l), mul_one, chi_bot_line_coeff h3]
  have e3 : (χ (⊥ : L) ⊤ * P ⊤).coeff 2 = -(Fintype.card (At L) : ℤ) := by
    rw [hP.1, mul_one, chi_top_coeff h3]
  have e0 : (χ (⊥ : L) ⊥ * P ⊥).coeff 2 = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    have h5 := chi_natDegree (⊥ : L) ⊥
    rw [Nat.sub_self] at h5
    exact natDegree_mul_le.trans_lt (by omega)
  simp only [e0, e1, e2, e3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_zero, zero_add] at h
  have h6 : (P ⊥).coeff 1 = (Fintype.card (Ln L) : ℤ) - Fintype.card (At L) := by
    norm_num at h; linarith
  rw [eq_X_add_C_of_natDegree_le_one hd, P_zero hP, h6]
  simp
  ring

include h3 in
lemma mult_eq {P : L → ℤ[X]} (hP : IsKLFamily P) :
    microMult P = 2 * (((∑ l : Ln L, gg l) - (2 * (Fintype.card (At L) : ℤ) - 3) : ℤ) : ℚ) := by
  have a1 : ∀ a : At L, grade ℕ (a : L) = 1 := fun a => a.2
  have a2 : ∀ a : Ln L, grade ℕ (a : L) = 2 := fun a => a.2
  have a3 : grade ℕ (⊤ : L) = 3 := h3
  have a0 : grade ℕ (⊥ : L) = 0 := rk_bot
  have n1 : ∀ a : At L, (a : L) ≠ ⊥ := fun a h0 => by have := a.2; rw [h0, rk_bot] at this; omega
  have n2 : ∀ a : Ln L, (a : L) ≠ ⊥ := fun a h0 => by have := a.2; rw [h0, rk_bot] at this; omega
  have hmu := mu_top h3
  have c0 : aeval (1 / 2 : ℚ) (χ (⊥ : L) ⊥) = 1 := by simp [χ]
  have hbt : ∀ a : At L, Finset.Icc (⊥ : L) a = {⊥, (a : L)} := by
    intro a
    ext x
    simp only [Finset.mem_Icc, bot_le, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have h1 := rk_le hx
      have h2 := a.2
      rcases Nat.eq_zero_or_pos (rk x) with h0 | h0
      · exact Or.inl (rk_zero.mp h0)
      · exact Or.inr (eq_of_rk hx (by omega))
    · rintro (rfl | rfl)
      · exact bot_le
      · exact le_rfl
  have c1 : ∀ a : At L, aeval (1 / 2 : ℚ) (χ (⊥ : L) a) = -1 / 2 := by
    intro a
    unfold χ
    rw [hbt, Finset.sum_pair (n1 a).symm, a0, a1, mu_atom, IncidenceAlgebra.mu_self]
    simp; norm_num
  have c2 : ∀ l : Ln L, aeval (1 / 2 : ℚ) (χ (⊥ : L) l) = 1 / 4 - (gg l + 1) / 2 + gg l := by
    intro l
    classical
    unfold χ
    rw [sum_Icc_line h3, a0, a2, mu_line h3, IncidenceAlgebra.mu_self]
    simp only [a1, mu_atom]
    rw [← Finset.sum_filter, Finset.sum_const]
    have : (gg l : ℚ) + 1 = ((Finset.univ.filter fun a : At L => (a : L) ≤ l).card : ℚ) := by
      have : gg l = ((Finset.univ.filter fun a : At L => (a : L) ≤ l).card : ℤ) - 1 := rfl
      rw [this]; push_cast; ring
    rw [this]
    simp
    ring
  have c3 : aeval (1 / 2 : ℚ) (χ (⊥ : L) ⊤) = 1 / 8 - (Fintype.card (At L) : ℚ) / 4 + (∑ l : Ln L, (gg l : ℚ)) / 2
      + (Fintype.card (At L) - 1 - ∑ l : Ln L, (gg l : ℚ)) := by
    unfold χ
    rw [Finset.Icc_bot_top, sum_split h3, a0, a3, hmu, IncidenceAlgebra.mu_self]
    simp only [a1, a2, mu_atom, mu_line h3, map_add, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_const]
    simp
    ring
  unfold microMult
  rw [sum_split h3, c0, c3, a0, a3, P_bot h3 hP, hP.1]
  have p1 : ∀ a : At L, P a = 1 := fun a => P_one h3 hP (n1 a)
  have p2 : ∀ a : Ln L, P a = 1 := fun a => P_one h3 hP (n2 a)
  simp only [a1, a2, c1, c2, p1, p2, map_one, mul_one]
  have e : ∑ l : Ln L, (2 : ℚ) ^ 2 * (1 / 4 - ((gg l : ℚ) + 1) / 2 + gg l) =
      2 * ∑ l : Ln L, (gg l : ℚ) - Fintype.card (Ln L) := by
    have hc : (Fintype.card (Ln L) : ℚ) = ∑ l : Ln L, (1 : ℚ) := by simp
    rw [Finset.mul_sum, hc, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e, Finset.sum_const]
  push_cast
  simp
  ring

end Lat

end WangRankThree

open WangRankThree OMA.S_arxiv_2408_09654_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09654_c2.main := by
  intro L _ _ _ _ _ _ _ _ h3 P hP
  classical
  let I : At L → Ln L → Prop := fun a l => (a : L) ≤ l
  have hpair : ∀ a b : At L, a ≠ b → rk ((a : L) ⊔ b) = 2 := by
    intro a b hab
    have hne : (a : L) ≠ b := fun h => hab (Subtype.ext h)
    have ha : IsAtom (a : L) := atom_iff.mpr a.2
    have hb : IsAtom (b : L) := atom_iff.mpr b.2
    have hinf : (a : L) ⊓ b = ⊥ := (ha.disjoint_of_ne hb hne).eq_bot
    have hc : (a : L) ⊓ b ⋖ a := by rw [hinf]; exact bot_covBy_iff.mpr ha
    have := rk_cov (covBy_sup_of_inf_covBy_left hc)
    rw [this, b.2]
  have hex : ∀ a b : At L, a ≠ b → ∃ l, I a l ∧ I b l := fun a b hab =>
    ⟨⟨(a : L) ⊔ b, hpair a b hab⟩, le_sup_left, le_sup_right⟩
  have huniq : ∀ a b : At L, a ≠ b → ∀ l l', I a l → I b l → I a l' → I b l' → l = l' := by
    intro a b hab l l' h1 h2 h1' h2'
    have e : ∀ l : Ln L, I a l → I b l → (a : L) ⊔ b = l := fun l h1 h2 =>
      eq_of_rk (sup_le h1 h2) (by rw [hpair a b hab, l.2])
    exact Subtype.ext ((e l h1 h2).symm.trans (e l' h1' h2'))
  -- every element is the join of the atoms below it
  have hat : ∀ x y : L, (∀ a : At L, (a : L) ≤ x → (a : L) ≤ y) → x ≤ y := by
    intro x y h
    obtain ⟨s, hs, hs2⟩ := IsAtomistic.isLUB_atoms x
    exact hs.2 fun a ha => h ⟨a, atom_iff.mp (hs2 a ha)⟩ (hs.1 ha)
  have h3' : ∀ l : Ln L, ∃ a, ¬ I a l := by
    intro l
    by_contra hcon
    push Not at hcon
    have := rk_le (hat ⊤ l fun a _ => hcon a)
    rw [l.2] at this
    have : rk (⊤ : L) = 3 := h3
    omega
  have h2 : ∀ l : Ln L, 2 ≤ (pts I l).card := by
    intro l
    by_contra hcon
    have h1 : (pts I l).card ≤ 1 := by omega
    rw [Finset.card_le_one] at h1
    by_cases he : ∃ a, I a l
    · obtain ⟨a, ha⟩ := he
      have := rk_le (hat l a fun b hb => by
        rw [h1 b (by simpa [pts] using hb) a (by simpa [pts] using ha)])
      rw [l.2, a.2] at this; omega
    · have := rk_le (hat l ⊥ fun b hb => absurd ⟨b, hb⟩ he)
      rw [l.2, rk_bot] at this; omega
  have hB : Nonempty (Ln L) := by
    by_contra hcon
    have hsub : ∀ a b : At L, a = b := fun a b => by
      by_contra hab
      obtain ⟨l, _⟩ := hex a b hab
      exact hcon ⟨l⟩
    have hT : rk (⊤ : L) = 3 := h3
    by_cases he : Nonempty (At L)
    · obtain ⟨a⟩ := he
      have := rk_le (hat ⊤ a fun b _ => by rw [hsub b a])
      rw [a.2] at this; omega
    · have := rk_le (hat ⊤ ⊥ fun b _ => absurd ⟨b⟩ he)
      rw [rk_bot] at this; omega
  have key := linear_space I hex huniq h2 h3'
  have hgg : ∑ l, g I l = ∑ l : Ln L, gg l := by
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold gg g pts; congr!
  rw [hgg] at key
  rw [mult_eq h3 hP]
  refine ⟨?_, ?_⟩
  · have : (0 : ℚ) ≤ (((∑ l : Ln L, gg l) - (2 * (Fintype.card (At L) : ℤ) - 3) : ℤ) : ℚ) := by
      exact_mod_cast (by linarith [key.1] : (0 : ℤ) ≤ (∑ l : Ln L, gg l) - (2 * (Fintype.card (At L) : ℤ) - 3))
    linarith
  · rw [mul_eq_zero, or_iff_right (by norm_num : (2 : ℚ) ≠ 0), Int.cast_eq_zero, sub_eq_zero, key.2]
    constructor
    · rintro ⟨a, l, h⟩
      refine ⟨a, l, atom_iff.mpr a.2, ?_, fun b hb hba => h ⟨b, atom_iff.mp hb⟩ fun h0 => hba (congrArg Subtype.val h0)⟩
      intro h0
      have h1 := l.2
      have hT : rk (⊤ : L) = 3 := h3
      rw [h0, hT] at h1; omega
    · rintro ⟨a, H, ha, hH, h⟩
      -- H lies below an element of rank 2
      have hH3 : rk H ≤ 2 := by
        have h1 := rk_le3 h3 H
        have h2 : rk H ≠ 3 := fun h0 => hH ((rk_three h3).mp h0)
        omega
      obtain ⟨l, hl⟩ : ∃ l : Ln L, H ≤ l := by
        by_cases h0 : rk H = 2
        · exact ⟨⟨H, h0⟩, le_rfl⟩
        · by_cases h1 : rk H = 1
          · by_cases he : ∃ b : At L, b ≠ ⟨H, h1⟩
            · obtain ⟨b, hb⟩ := he
              obtain ⟨l, _, hl⟩ := hex b ⟨H, h1⟩ hb
              exact ⟨l, hl⟩
            · obtain ⟨l⟩ := hB
              push Not at he
              obtain ⟨b, hb⟩ := h3' l
              obtain ⟨c, hc⟩ := Finset.card_pos.mp (lt_of_lt_of_le two_pos (h2 l))
              rw [he b, ← he c] at hb
              exact absurd (by simpa [pts] using hc) hb
          · obtain ⟨l⟩ := hB
            refine ⟨l, ?_⟩
            rw [rk_zero.mp (by omega : rk H = 0)]; exact bot_le
      exact ⟨⟨a, atom_iff.mp ha⟩, l, fun b hb => (h b (atom_iff.mpr b.2) fun h0 => hb (Subtype.ext h0)).trans hl⟩
