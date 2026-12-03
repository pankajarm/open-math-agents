import OMAStatements.S_mo_323164
import Mathlib

namespace OMA.W255

open OMA.S_mo_323164
open scoped symmDiff

def V : Finset Cell :=
  {(-2, -1), (-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (0, 2), (0, 3),
   (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4)}

theorem disjV : ∀ c ∈ V, ∀ b ∈ V, c.2 = b.2 → c.1 ≠ b.1 → ¬ ((4 : ℤ) ∣ c.1 - b.1) := by
  decide +kernel

def bs (t : ℕ) : State (Fin 1 × Bool) := run t (initial 1)

def Good (s : State (Fin 1 × Bool)) : Prop :=
  (∀ a : Bool, (s.ants (0, a)).cell ∈ V) ∧ s.black ⊆ V

instance (s : State (Fin 1 × Bool)) : Decidable (Good s) := by
  unfold Good; infer_instance

theorem good_lt : ∀ t < 44, Good (bs t) := by
  decide +kernel

theorem period_black : (bs 44).black = ∅ := by decide +kernel

theorem period_ants : ∀ p, (bs 44).ants p = (initial 1).ants p := by decide +kernel

theorem least_aux : ∀ t < 44, 0 < t →
    (bs t).black ≠ ∅ ∨ ((bs t).ants (0, false)).heading ≠ 3 := by
  decide +kernel

theorem bs44 : bs 44 = initial 1 := by
  have h1 := period_black
  have h2 := period_ants
  revert h1 h2
  generalize bs 44 = s
  rcases s with ⟨ants, black⟩
  intro h1 h2
  have : ants = (initial 1).ants := funext h2
  subst this
  simp at h1
  subst h1
  rfl

theorem bs_mod (t : ℕ) : bs t = bs (t % 44) := by
  unfold bs run
  conv_lhs => rw [← Nat.mod_add_div t 44]
  rw [Function.iterate_add_apply, Function.iterate_mul]
  congr 1
  exact Function.iterate_fixed bs44 _

theorem good_all (t : ℕ) : Good (bs t) := by
  rw [bs_mod]; exact good_lt _ (Nat.mod_lt _ (by norm_num))

def rep (n : ℕ) (s : State (Fin 1 × Bool)) : State (Fin n × Bool) :=
  ⟨fun p => translateAnt p.1.val (s.ants (0, p.2)),
    Finset.univ.biUnion (fun i : Fin n => s.black.image (S_mo_323164.translate i.val))⟩

theorem tr_inj {n : ℕ} {i j : Fin n} {c b : Cell} (hc : c ∈ V) (hb : b ∈ V)
    (h : S_mo_323164.translate i.val c = S_mo_323164.translate j.val b) : i = j ∧ c = b := by
  unfold S_mo_323164.translate at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  by_cases hcb : c.1 = b.1
  · have hij : (i.val : ℤ) = j.val := by omega
    have : i = j := Fin.ext (by exact_mod_cast hij)
    exact ⟨this, Prod.ext hcb h2⟩
  · exfalso
    apply disjV c hc b hb h2 hcb
    exact ⟨(j.val : ℤ) - i.val, by linarith⟩

theorem mem_U {n : ℕ} (X : Finset Cell) (hX : X ⊆ V) (i : Fin n) (c : Cell) (hc : c ∈ V) :
    S_mo_323164.translate i.val c ∈ Finset.univ.biUnion (fun j : Fin n => X.image (S_mo_323164.translate j.val)) ↔
      c ∈ X := by
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨j, b, hb, hbc⟩
    obtain ⟨_, rfl⟩ := tr_inj hc (hX hb) hbc.symm
    exact hb
  · intro h
    exact ⟨i, c, h, rfl⟩

theorem translateAnt_zero (a : Ant) : translateAnt 0 a = a := by
  cases a; simp [translateAnt, S_mo_323164.translate]

theorem advance_translate (i : ℕ) (β : Bool) (a : Ant) :
    advance β (translateAnt i a) = translateAnt i (advance β a) := by
  cases a
  simp only [advance, translateAnt, S_mo_323164.translate, Ant.mk.injEq, and_true]
  ext <;> simp <;> ring

theorem step_rep (n : ℕ) (s : State (Fin 1 × Bool)) (hs : Good s) :
    step (rep n s) = rep n (step s) := by
  obtain ⟨hA, hB⟩ := hs
  have hocc : occupied (rep n s) =
      Finset.univ.biUnion (fun i : Fin n => (occupied s).image (S_mo_323164.translate i.val)) := by
    ext x
    simp only [occupied, rep, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p.1, _, ⟨(0, p.2), rfl⟩, hp⟩
    · rintro ⟨i, y, ⟨q, hq⟩, hx⟩
      refine ⟨(i, q.2), ?_⟩
      rw [← hx, ← hq]
      have : q = (0, q.2) := Prod.ext (Subsingleton.elim _ _) rfl
      rw [this]
      rfl
  have hoccV : occupied s ⊆ V := by
    intro x hx
    simp only [occupied, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨q, rfl⟩ := hx
    have : q = (0, q.2) := Prod.ext (Subsingleton.elim _ _) rfl
    rw [this]
    exact hA _
  have hsd : s.black ∆ occupied s ⊆ V := by
    intro y hy
    rw [Finset.mem_symmDiff] at hy
    rcases hy with ⟨hy, _⟩ | ⟨hy, _⟩
    · exact hB hy
    · exact hoccV hy
  have e : step (rep n s) = ⟨fun i => advance (decide (((rep n s).ants i).cell ∈ (rep n s).black))
      ((rep n s).ants i), (rep n s).black ∆ occupied (rep n s)⟩ := rfl
  rw [e, hocc]
  show _ = State.mk (fun p : Fin n × Bool => translateAnt p.1.val ((step s).ants (0, p.2)))
    (Finset.univ.biUnion fun i : Fin n => (s.black ∆ occupied s).image (S_mo_323164.translate i.val))
  congr 1
  · funext p
    change advance (decide ((S_mo_323164.translate p.1.val (s.ants (0, p.2)).cell) ∈ (rep n s).black))
      (translateAnt p.1.val (s.ants (0, p.2))) =
      translateAnt p.1.val (advance (decide ((s.ants (0, p.2)).cell ∈ s.black)) (s.ants (0, p.2)))
    rw [advance_translate]
    congr 2
    rw [decide_eq_decide]
    exact mem_U s.black hB p.1 _ (hA p.2)
  · change Finset.univ.biUnion (fun j : Fin n => s.black.image (S_mo_323164.translate j.val)) ∆ _ = _
    ext x
    by_cases hx : ∃ i : Fin n, ∃ c ∈ V, S_mo_323164.translate i.val c = x
    · obtain ⟨i, c, hc, rfl⟩ := hx
      rw [Finset.mem_symmDiff, mem_U _ hB i c hc, mem_U _ hoccV i c hc, mem_U _ hsd i c hc,
        Finset.mem_symmDiff]
    · have hnot : ∀ X : Finset Cell, X ⊆ V →
          x ∉ Finset.univ.biUnion (fun j : Fin n => X.image (S_mo_323164.translate j.val)) := by
        intro X hX hm
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hm
        obtain ⟨j, b, hb, rfl⟩ := hm
        exact hx ⟨j, b, hX hb, rfl⟩
      rw [Finset.mem_symmDiff]
      simp only [hnot _ hB, hnot _ hoccV, hnot _ hsd, false_and, or_self]

theorem run_rep (n t : ℕ) : run t (initial n) = rep n (bs t) := by
  induction t with
  | zero =>
    simp only [run, bs, Function.iterate_zero, id, initial, rep, State.mk.injEq]
    constructor
    · funext p
      simp [translateAnt_zero]
    · ext x; simp
  | succ t ih =>
    have e1 : run (t + 1) (initial n) = step (run t (initial n)) :=
      Function.iterate_succ_apply' _ _ _
    have e2 : bs (t + 1) = step (bs t) := Function.iterate_succ_apply' _ _ _
    rw [e1, e2, ih, step_rep n _ (good_all t)]

theorem final : ∀ n : ℕ, 0 < n →
    IsLeast {t : ℕ | 0 < t ∧ sameConfiguration (run t (initial n)) (initial n)} 44 ∧
    ∀ (i j : Fin n), i ≠ j → ∀ (a b : Bool) (t u : ℕ),
      ((run t (initial n)).ants (i, a)).cell ≠
        ((run u (initial n)).ants (j, b)).cell := by
  intro n hn
  refine ⟨⟨⟨by norm_num, ?_⟩, ?_⟩, ?_⟩
  · have h0 : rep n (initial 1) = initial n := (run_rep n 0).symm
    rw [run_rep, bs44, h0]
    exact ⟨rfl, rfl⟩
  · intro t ⟨ht0, hsame⟩
    by_contra hlt'
    have hlt : t < 44 := lt_of_not_ge hlt'
    rw [run_rep] at hsame
    obtain ⟨hb, ha⟩ := hsame
    rcases least_aux t hlt ht0 with h | h
    · apply h
      apply Finset.eq_empty_of_forall_notMem
      intro c hc
      have : S_mo_323164.translate 0 c ∈ (rep n (bs t)).black := by
        simp only [rep, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨⟨0, hn⟩, c, hc, rfl⟩
      rw [hb] at this
      simp [initial] at this
    · apply h
      have hm : (rep n (bs t)).ants (⟨0, hn⟩, false) ∈
          Finset.univ.image (rep n (bs t)).ants := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [ha] at hm
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm
      obtain ⟨p, hp⟩ := hm
      have hh := congrArg Ant.heading hp
      simp only [initial, rep, translateAnt] at hh
      rw [← hh]
      cases p.2 <;> rfl
  · intro i j hij a b t u h
    rw [run_rep, run_rep] at h
    simp only [rep, translateAnt] at h
    exact hij (tr_inj ((good_all t).1 a) ((good_all u).1 b) h).1

end OMA.W255

theorem OMA.solution : type_of% @OMA.S_mo_323164.main := OMA.W255.final
