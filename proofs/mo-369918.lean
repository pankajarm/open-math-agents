import OMAStatements.S_mo_369918
import Mathlib

namespace OMA_H_O
universe u
open OMA.S_mo_369918
variable {α : Type u} {G : Arena α} {R : Pos α → Pos α → Prop}

abbrev NOrd := Lex (Ordinal.{u}ᵒᵈ →₀ ℕ)

noncomputable def rk (G : Arena α) (x : Pos α) : NOrd.{u} := toLex (Finsupp.single (OrderDual.toDual (x.2.sup G.rank)) 1)

lemma rk_lt {b : Bool} {x y : Pos α} (h : Move G b x y) : rk G y < rk G x := by
  obtain ⟨_, ⟨a0, ha0⟩, _, h3⟩ := h
  have key : ∀ a ∈ y.2, G.rank a < x.2.sup G.rank := by
    intro a ha
    obtain ⟨c, hc, hca⟩ := h3 a ha
    exact lt_of_lt_of_le (G.drops hca) (Finset.le_sup (f := G.rank) hc)
  refine Finsupp.Lex.single_strictAnti (OrderDual.toDual_lt_toDual.2 ?_)
  exact (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (key a0 ha0))).2 key

noncomputable def mu (G : Arena α) (p : Pos α × Pos α) : NOrd.{u} := rk G p.1 + rk G p.2

lemma mu_l {b : Bool} {x y l : Pos α} (h : Move G b x l) : mu G (y, l) < mu G (x, y) := by
  unfold mu; rw [add_comm (rk G x)]; exact add_lt_add_right (rk_lt h) _

lemma mu_r {b : Bool} {x y r : Pos α} (h : Move G b y r) : mu G (r, x) < mu G (x, y) := by
  unfold mu; rw [add_comm (rk G x)]; exact add_lt_add_left (rk_lt h) _

lemma muwf (G : Arena α) : WellFounded (fun p q => mu G p < mu G q) := InvImage.wf (mu G) wellFounded_lt
lemma rkwf (G : Arena α) : WellFounded (fun p q => rk G p < rk G q) := InvImage.wf (rk G) wellFounded_lt

noncomputable def LE (G : Arena α) : Pos α × Pos α → Prop :=
  (muwf G).fix (fun p ih => (∀ l, ∀ h : Move G true p.1 l, ¬ ih (p.2, l) (mu_l (x := p.1) (y := p.2) h)) ∧
    (∀ r, ∀ h : Move G false p.2 r, ¬ ih (r, p.1) (mu_r (x := p.1) (y := p.2) h)))

lemma exU (G : Arena α) : ∃! R, Conway G R := by
  refine ⟨fun x y => LE G (x, y), ?_, ?_⟩
  · intro x y
    show LE G (x, y) ↔ _
    conv_lhs => unfold LE; rw [WellFounded.fix_eq]
    rfl
  · intro R' h'
    have h : Conway G (fun x y => LE G (x, y)) := by
      intro x y
      show LE G (x, y) ↔ _
      conv_lhs => unfold LE; rw [WellFounded.fix_eq]
      rfl
    have : ∀ p : Pos α × Pos α, R' p.1 p.2 ↔ LE G (p.1, p.2) := by
      intro p
      induction p using (muwf G).induction with
      | _ p ih =>
        rw [h' p.1 p.2]
        refine Iff.trans ?_ (h p.1 p.2).symm
        refine and_congr ?_ ?_
        · exact forall_congr' fun l => forall_congr' fun hl => not_congr (ih (p.2, l) (mu_l hl))
        · exact forall_congr' fun l => forall_congr' fun hl => not_congr (ih (l, p.1) (mu_r hl))
    funext x y
    exact propext (this (x, y))

lemma rfl' (C : Conway G R) (x : Pos α) : R x x := by
  induction x using (rkwf G).induction with
  | _ x ih =>
    refine (C x x).2 ⟨fun l hl h => ?_, fun r hr h => ?_⟩
    · exact ((C _ _).1 h).1 l hl (ih l (rk_lt hl))
    · exact ((C _ _).1 h).2 r hr (ih r (rk_lt hr))

lemma tr (C : Conway G R) : ∀ o : NOrd.{u}, ∀ x y z, rk G x + rk G y + rk G z = o →
    R x y → R y z → R x z := by
  intro o
  induction o using WellFoundedLT.induction with
  | _ o ih =>
    intro x y z ho hxy hyz
    refine (C x z).2 ⟨fun l hl h => ?_, fun r hr h => ?_⟩
    · refine ((C _ _).1 hxy).1 l hl (ih _ ?_ y z l rfl hyz h)
      rw [← ho]
      calc rk G y + rk G z + rk G l = rk G l + (rk G y + rk G z) := add_comm _ _
        _ < rk G x + (rk G y + rk G z) := by gcongr; exact rk_lt hl
        _ = _ := (add_assoc _ _ _).symm
    · refine ((C _ _).1 hyz).2 r hr (ih _ ?_ r x y rfl h hxy)
      rw [← ho]
      calc rk G r + rk G x + rk G y = rk G r + (rk G x + rk G y) := add_assoc _ _ _
        _ < rk G z + (rk G x + rk G y) := by gcongr; exact rk_lt hr
        _ = _ := add_comm _ _

lemma trans' (C : Conway G R) {x y z} (h : R x y) (h' : R y z) : R x z := tr C _ x y z rfl h h'

lemma nl (C : Conway G R) {x l} (h : Move G true x l) : ¬ R x l := ((C x x).1 (rfl' C x)).1 l h
lemma nr (C : Conway G R) {x r} (h : Move G false x r) : ¬ R r x := ((C x x).1 (rfl' C x)).2 r h

lemma mv_m {b : Bool} {s : Finset α} {c d : α} (hc : c ∈ s) (h : G.edge b c d) :
    Move G b (merged s) (basic d) :=
  ⟨rfl, ⟨d, by simp [basic]⟩, fun _ => by simp [basic], fun a ha => by
    simp only [basic, Finset.mem_singleton] at ha; subst ha; exact ⟨c, hc, h⟩⟩

lemma mv_s {b : Bool} {s t : Finset α} (ht : t.Nonempty) (h : ∀ a ∈ t, ∃ c ∈ s, G.edge b c a) :
    Move G b (superp s) (superp t) :=
  ⟨rfl, ht, fun h => by simp [superp] at h, h⟩

lemma mv_m_inv {b : Bool} {s : Finset α} {y : Pos α} (h : Move G b (merged s) y) :
    ∃ d, y = basic d ∧ ∃ c ∈ s, G.edge b c d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨d, hd⟩ := Finset.card_eq_one.1 (h3 rfl)
  exact ⟨d, Prod.ext h1 hd, h4 d (by simp [hd])⟩

lemma mv_s_inv {b : Bool} {s : Finset α} {y : Pos α} (h : Move G b (superp s) y) :
    ∃ t, y = superp t ∧ t.Nonempty ∧ ∀ a ∈ t, ∃ c ∈ s, G.edge b c a :=
  ⟨y.2, Prod.ext h.1 rfl, h.2.1, h.2.2.2⟩

lemma mv_b {b : Bool} {c d : α} (h : G.edge b c d) : Move G b (basic c) (basic d) :=
  mv_m (s := {c}) (by simp) h

lemma mv_b_inv {b : Bool} {c : α} {y : Pos α} (h : Move G b (basic c) y) :
    ∃ d, y = basic d ∧ G.edge b c d := by
  obtain ⟨d, hd, c', hc', h'⟩ := mv_m_inv (s := {c}) h
  rw [Finset.mem_singleton] at hc'; subst hc'
  exact ⟨d, hd, h'⟩

lemma num_opt {a d : α} {b : Bool} (h : Number G R a) (e : G.edge b a d) : Number G R d :=
  fun c hc => h c (Relation.ReflTransGen.head ⟨b, e⟩ hc)

lemma lt_l (C : Conway G R) : ∀ x : Pos α, ∀ a, x = basic a → Number G R a →
    (∀ d, G.edge true a d → R (basic d) (basic a)) ∧ (∀ d, G.edge false a d → R (basic a) (basic d)) := by
  intro x
  induction x using (rkwf G).induction with
  | _ x ih =>
    rintro a rfl ha
    refine ⟨fun d hd => (C _ _).2 ⟨fun l hl h => ?_, fun r hr h => ?_⟩,
      fun d hd => (C _ _).2 ⟨fun l hl h => ?_, fun r hr h => ?_⟩⟩
    · obtain ⟨e, rfl, he⟩ := mv_b_inv hl
      exact nl C (mv_b hd) (trans' C h ((ih _ (rk_lt (mv_b hd)) d rfl (num_opt ha hd)).1 e he))
    · obtain ⟨e, rfl, he⟩ := mv_b_inv hr
      exact (ha a .refl d e hd he).2 h
    · obtain ⟨e, rfl, he⟩ := mv_b_inv hl
      exact (ha a .refl e d he hd).2 h
    · obtain ⟨e, rfl, he⟩ := mv_b_inv hr
      exact nr C (mv_b hd) (trans' C ((ih _ (rk_lt (mv_b hd)) d rfl (num_opt ha hd)).2 e he) h)

lemma tot (C : Conway G R) {a c : α} (ha : Number G R a) (hc : Number G R c) :
    R (basic a) (basic c) ∨ R (basic c) (basic a) := by
  by_contra hh
  push Not at hh
  apply hh.1
  refine (C _ _).2 ⟨fun l hl h => ?_, fun r hr h => ?_⟩
  · obtain ⟨e, rfl, he⟩ := mv_b_inv hl
    exact hh.2 (trans' C h ((lt_l C _ a rfl ha).1 e he))
  · obtain ⟨e, rfl, he⟩ := mv_b_inv hr
    exact hh.2 (trans' C ((lt_l C _ c rfl hc).2 e he) h)

lemma exmax (C : Conway G R) (s : Finset α) (hs : s.Nonempty) : (∀ a ∈ s, Number G R a) →
    ∃ m ∈ s, ∃ M ∈ s, ∀ a ∈ s, R (basic m) (basic a) ∧ R (basic a) (basic M) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => intro _; exact ⟨a, by simp, a, by simp, by simp [rfl' C]⟩
  | cons a s h hs ih =>
    intro hN
    obtain ⟨m, hm, M, hM, H⟩ := ih fun b hb => hN b (Finset.mem_cons_of_mem hb)
    have hNa := hN a (Finset.mem_cons_self _ _)
    have h1 : ∃ m' ∈ Finset.cons a s h, R (basic m') (basic a) ∧ R (basic m') (basic m) := by
      rcases tot C hNa (hN m (Finset.mem_cons_of_mem hm)) with q | q
      · exact ⟨a, Finset.mem_cons_self _ _, rfl' C _, q⟩
      · exact ⟨m, Finset.mem_cons_of_mem hm, q, rfl' C _⟩
    have h2 : ∃ m' ∈ Finset.cons a s h, R (basic a) (basic m') ∧ R (basic M) (basic m') := by
      rcases tot C hNa (hN M (Finset.mem_cons_of_mem hM)) with q | q
      · exact ⟨M, Finset.mem_cons_of_mem hM, q, rfl' C _⟩
      · exact ⟨a, Finset.mem_cons_self _ _, rfl' C _, q⟩
    obtain ⟨m', hm', p1, p2⟩ := h1
    obtain ⟨M', hM', q1, q2⟩ := h2
    refine ⟨m', hm', M', hM', fun b hb => ?_⟩
    rcases Finset.mem_cons.1 hb with rfl | hb
    · exact ⟨p1, q1⟩
    · exact ⟨trans' C p2 (H b hb).1, trans' C (H b hb).2 q2⟩

lemma bnd (C : Conway G R) (s : Finset α) (hs : s.Nonempty) (hN : ∀ a ∈ s, Number G R a) :
    ∃ m ∈ s, ∃ M ∈ s, R (basic m) (merged s) ∧ R (merged s) (basic M) ∧
      ∀ a ∈ s, R (basic m) (basic a) ∧ R (basic a) (basic M) := by
  obtain ⟨m, hm, M, hM, H⟩ := exmax C s hs hN
  refine ⟨m, hm, M, hM, (C _ _).2 ⟨fun l hl h => ?_, fun r hr h => ?_⟩,
    (C _ _).2 ⟨fun l hl h => ?_, fun r hr h => ?_⟩, H⟩
  · obtain ⟨e, rfl, he⟩ := mv_b_inv hl
    exact nl C (mv_m hm he) h
  · obtain ⟨e, rfl, c, hc, he⟩ := mv_m_inv hr
    exact nr C (mv_b he) (trans' C h (H c hc).1)
  · obtain ⟨e, rfl, c, hc, he⟩ := mv_m_inv hl
    exact nl C (mv_b he) (trans' C (H c hc).2 h)
  · obtain ⟨e, rfl, he⟩ := mv_b_inv hr
    exact nr C (mv_m hM he) h

lemma eqv (C : Conway G R) : ∀ x : Pos α, ∀ s : Finset α, x = superp s → s.Nonempty →
    (∀ a ∈ s, Number G R a) → R (superp s) (merged s) ∧ R (merged s) (superp s) := by
  intro x
  induction x using (rkwf G).induction with
  | _ x ih =>
    rintro s rfl hs hN
    have sub : ∀ b t, t.Nonempty → (∀ a ∈ t, ∃ c ∈ s, G.edge b c a) →
        (∀ a ∈ t, Number G R a) ∧ R (superp t) (merged t) ∧ R (merged t) (superp t) := by
      intro b t ht h
      have hNt : ∀ a ∈ t, Number G R a := fun a ha => by
        obtain ⟨c, hc, he⟩ := h a ha
        exact num_opt (hN c hc) he
      exact ⟨hNt, ih _ (rk_lt (mv_s ht h)) t rfl ht hNt⟩
    have sing : ∀ b c d, c ∈ s → G.edge b c d → ∀ a ∈ ({d} : Finset α), ∃ c ∈ s, G.edge b c a := by
      intro b c d hc he a ha
      rw [Finset.mem_singleton] at ha; subst ha; exact ⟨c, hc, he⟩
    refine ⟨(C _ _).2 ⟨fun l hl h => ?_, fun r hr h => ?_⟩, (C _ _).2 ⟨fun l hl h => ?_, fun r hr h => ?_⟩⟩
    · obtain ⟨t, rfl, ht, h'⟩ := mv_s_inv hl
      obtain ⟨hNt, e1, e2⟩ := sub _ t ht h'
      obtain ⟨m, hm, M, hM, b1, b2, -⟩ := bnd C t ht hNt
      obtain ⟨c, hc, he⟩ := h' M hM
      exact nl C (mv_m hc he) (trans' C h (trans' C e1 b2))
    · obtain ⟨d, rfl, c, hc, he⟩ := mv_m_inv hr
      have hh := sing _ c d hc he
      exact nr C (mv_s (Finset.singleton_nonempty d) hh)
        (trans' C (sub _ _ (Finset.singleton_nonempty d) hh).2.1 h)
    · obtain ⟨d, rfl, c, hc, he⟩ := mv_m_inv hl
      have hh := sing _ c d hc he
      exact nl C (mv_s (Finset.singleton_nonempty d) hh)
        (trans' C h (sub _ _ (Finset.singleton_nonempty d) hh).2.2)
    · obtain ⟨t, rfl, ht, h'⟩ := mv_s_inv hr
      obtain ⟨hNt, e1, e2⟩ := sub _ t ht h'
      obtain ⟨m, hm, M, hM, b1, b2, -⟩ := bnd C t ht hNt
      obtain ⟨c, hc, he⟩ := h' m hm
      exact nr C (mv_m hc he) (trans' C (trans' C b1 e2) h)

lemma vac (C : Conway G R) {x y : Pos α} (h1 : ∀ c ∈ x.2, ∀ d, ¬ G.edge true c d)
    (h2 : ∀ c ∈ y.2, ∀ d, ¬ G.edge false c d) : R x y := by
  refine (C _ _).2 ⟨fun l hl _ => ?_, fun r hr _ => ?_⟩
  · obtain ⟨_, ⟨a, ha⟩, _, h⟩ := hl
    obtain ⟨c, hc, he⟩ := h a ha
    exact h1 c hc a he
  · obtain ⟨_, ⟨a, ha⟩, _, h⟩ := hr
    obtain ⟨c, hc, he⟩ := h a ha
    exact h2 c hc a he

def H3 : Arena (Fin 3) where
  edge b x y := (b = true ∧ x = 1 ∧ y = 0) ∨ (b = false ∧ x = 2 ∧ y = 0)
  rank x := ((![0, 1, 1] x : ℕ) : Ordinal)
  drops := by
    rintro b x y (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) <;> simp

def H4 : Arena (Fin 4) where
  edge b x y := (b = true ∧ x = 1 ∧ y = 0) ∨ (b = false ∧ x = 2 ∧ y = 0) ∨
    (b = true ∧ x = 3 ∧ y = 2) ∨ (b = false ∧ x = 3 ∧ y = 1)
  rank x := ((![0, 1, 1, 2] x : ℕ) : Ordinal)
  drops := by
    rintro b x y (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) <;> simp

lemma ex3 (R : Pos (Fin 3) → Pos (Fin 3) → Prop) (C : Conway H3 R) : Richer H3 R := by
  have N : ∀ x, Number H3 R x := by
    intro x c hz l r h1 h2
    clear hz
    simp only [H3] at h1 h2
    exfalso; clear C; revert h1 h2; revert c l r; decide
  refine ⟨0, {1, 2}, N 0, by simp, fun a _ => N a, fun h => ?_, fun h => ?_⟩
  · exact ((C _ _).1 h).1 (superp {0}) (mv_s (by simp) (by simp [H3]))
      (vac C (by simp [basic, H3]) (by simp [superp, H3]))
  · exact ((C _ _).1 h).2 (superp {0}) (mv_s (by simp) (by simp [H3]))
      (vac C (by simp [superp, H3]) (by simp [basic, H3]))

lemma ex4 (R : Pos (Fin 4) → Pos (Fin 4) → Prop) (C : Conway H4 R) :
    (∀ x, Number H4 R x) ∧ R (basic 0) (basic 3) ∧ R (basic 3) (basic 0) ∧
        ¬ R (superp {0, 1}) (superp {3, 1}) := by
  have e10 : H4.edge true 1 0 := by simp [H4]
  have e20 : H4.edge false 2 0 := by simp [H4]
  refine ⟨?_, (C _ _).2 ⟨fun l hl h => ?_, fun r hr h => ?_⟩, (C _ _).2 ⟨fun l hl h => ?_, fun r hr h => ?_⟩,
    fun h => ?_⟩
  · intro x c hz l r h1 h2
    clear hz
    have : l = 2 ∧ r = 1 := by
      clear C
      simp only [H4] at h1 h2
      revert h1 h2; revert c l r; decide
    obtain ⟨rfl, rfl⟩ := this
    refine ⟨vac C (by simp [basic, H4]) (by simp [basic, H4]), fun h => ?_⟩
    exact ((C _ _).1 h).1 _ (mv_b e10) (vac C (by simp [basic, H4]) (by simp [basic, H4]))
  · obtain ⟨e, rfl, he⟩ := mv_b_inv hl
    simp [H4] at he
  · obtain ⟨e, rfl, he⟩ := mv_b_inv hr
    simp [H4] at he
    subst he
    exact nl C (mv_b e10) h
  · obtain ⟨e, rfl, he⟩ := mv_b_inv hl
    simp [H4] at he
    subst he
    exact nr C (mv_b e20) h
  · obtain ⟨e, rfl, he⟩ := mv_b_inv hr
    simp [H4] at he
  · refine ((C _ _).1 h).2 (superp {1}) (mv_s (by simp) (by simp [H4])) ?_
    refine (C _ _).2 ⟨fun l hl h => ?_, fun r hr h => ?_⟩
    · obtain ⟨t, rfl, ht, h'⟩ := mv_s_inv hl
      refine nl C (mv_s ht fun a ha => ?_) h
      obtain ⟨c, hc, he⟩ := h' a ha
      rw [Finset.mem_singleton] at hc; subst hc
      exact ⟨1, by simp, he⟩
    · obtain ⟨t, rfl, ⟨a, ha⟩, h'⟩ := mv_s_inv hr
      simpa [H4] using h' a ha
end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_369918.main := by
  intro A G
  refine ⟨OMA_H_O.exU G, fun R C => ⟨OMA_H_O.rfl' C, fun x y z => OMA_H_O.trans' C, ?_, ?_⟩,
    ⟨OMA_H_O.H3, OMA_H_O.ex3⟩, ⟨OMA_H_O.H4, OMA_H_O.ex4⟩⟩
  · intro a c ha hc
    refine ⟨OMA_H_O.tot C ha hc, ?_⟩
    have h1 := OMA_H_O.eqv C _ {a} rfl (by simp) (by simpa using ha)
    have h2 := OMA_H_O.eqv C _ {c} rfl (by simp) (by simpa using hc)
    exact ⟨fun h => OMA_H_O.trans' C h1.2 (OMA_H_O.trans' C h h2.1),
      fun h => OMA_H_O.trans' C h1.1 (OMA_H_O.trans' C h h2.2)⟩
  · intro s hs hN
    have h1 := OMA_H_O.eqv C _ s rfl hs hN
    obtain ⟨m, hm, M, hM, b1, b2, H⟩ := OMA_H_O.bnd C s hs hN
    exact ⟨h1.1, h1.2, m, hm, M, hM, OMA_H_O.trans' C b1 h1.2, OMA_H_O.trans' C h1.1 b2, H⟩
