import OMAStatements.S_arxiv_2307_02560_c2
import Mathlib.Init

open OMA.S_arxiv_2307_02560_c2

variable {V : Type}

private def pureWord (w : List V) (x : V) := ∀ i ∈ w, i = x

private theorem preserve {u v : List V} (eq : Related u v) (x : V) :
    pureWord u x ↔ pureWord v x := by
  induction eq with
  | perm p =>
    exact ⟨fun h i hi => h i (p.mem_iff.mpr hi), fun h i hi => h i (p.mem_iff.mp hi)⟩
  | quad w h g =>
    constructor
    · intro p
      exact (h ((p _ (List.mem_cons_self ..)).trans
        (p _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).symm)).elim
    · intro p
      exact (g ((p _ (List.mem_cons_self ..)).trans
        (p _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).symm)).elim
  | mult a _ ih =>
    simp only [pureWord, List.forall_mem_cons] at *
    exact and_congr_right fun _ => ih
  | sym _ ih => exact ih.symm
  | join _ _ h g => exact h.trans g

private theorem pureBasis {a b : V} (ab : a ≠ b) (k : Nat) (i : Option V) (x : V) :
    pureWord (basis a b k i) x ↔ i = some x := by
  cases i with
  | some i =>
    constructor
    · intro h
      exact congrArg some (h i (List.mem_replicate.mpr ⟨by omega, rfl⟩))
    · intro e
      cases e
      exact fun _ h => List.eq_of_mem_replicate h
  | none =>
    constructor
    · intro h
      have ha := h a (List.mem_append.mpr (.inl (List.mem_replicate.mpr ⟨by omega, rfl⟩)))
      have hb := h b (List.mem_append.mpr (.inr (List.mem_cons_self ..)))
      exact (ab (ha.trans hb.symm)).elim
    · intro e; cases e

private theorem mixed {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (w : List V) (x y : V) (xy : x ≠ y) :
    Related (x :: y :: w) (basis a b w.length none) := by
  induction w generalizing x y with
  | nil => exact Related.quad [] xy ab
  | cons z w ih =>
    have choice : ∃ u, a ≠ u ∧ u ≠ z := by
      by_cases h : b = z
      · exact ⟨c, ac, fun e => bc (h.trans e.symm)⟩
      · exact ⟨b, ab, h⟩
    obtain ⟨u, au, uz⟩ := choice
    exact (Related.quad (z :: w) xy au).join ((ih u z uz).mult a)

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_02560_c2.main := by
  classical
  intro V a b c ab ac bc k w hw
  have existsNF : ∃ i, Related w (basis a b k i) := by
    cases w with
    | nil => simp at hw
    | cons x w =>
      by_cases all : ∀ y ∈ w, y = x
      · refine ⟨some x, Related.perm ?_⟩
        have h := List.eq_replicate_iff.mpr (show (x :: w).length = k+2 ∧
          ∀ y ∈ x :: w, y = x from ⟨hw, by simpa using all⟩)
        rw [h]
        exact List.Perm.refl _
      obtain ⟨y, hy⟩ := Classical.not_forall.mp all
      have yw : y ∈ w := Classical.byContradiction fun hn => hy fun h => (hn h).elim
      have xy : x ≠ y := fun e => hy fun _ => e.symm
      have p := (List.perm_cons_erase yw).cons x
      have len : (w.erase y).length = k := by
        have h := p.length_eq
        simp only [List.length_cons] at h hw
        omega
      refine ⟨none, (Related.perm p).join ?_⟩
      rw [← len]
      exact mixed ab ac bc _ _ _ xy
  obtain ⟨i, hi⟩ := existsNF
  refine ⟨i, hi, ?_⟩
  intro j hj
  have eq (x : V) : j = some x ↔ i = some x :=
    (pureBasis ab k j x).symm.trans
      ((preserve (hj.sym.join hi) x).trans (pureBasis ab k i x))
  cases j with
  | some x => exact ((eq x).mp rfl).symm
  | none =>
    cases i with
    | some x => exact (eq x).mpr rfl
    | none => rfl
