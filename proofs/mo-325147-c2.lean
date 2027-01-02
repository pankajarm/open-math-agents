import OMAStatements.S_mo_325147_c2
import Mathlib

namespace PebW3

open OMA.S_mo_325147_c2

lemma step_sum {n : ℕ} (c : Fin n → ℕ) (u v : Fin n) (huv : u ≠ v) (hu : 2 ≤ c u) :
    ∑ i, step c u v i + 1 = ∑ i, c i := by
  have hpt : ∀ w, step c u v w + (if w = u then 2 else 0) = c w + (if w = v then 1 else 0) := by
    intro w
    unfold step
    by_cases h1 : w = u
    · subst h1; simp [huv]; omega
    · by_cases h2 : w = v
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hs := congrArg (fun f => ∑ w, f w) (funext hpt)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
  omega

lemma search_of_target {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (c : Fin n → ℕ) (r : Fin n) (h : 1 ≤ c r) : search G k c r = true := by
  cases k with
  | zero => simp [search, h]
  | succ k => simp [search, h]

lemma search_sound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (c : Fin n → ℕ) (r : Fin n), search G k c r = true → Solvable G c r := by
  intro k
  induction k with
  | zero =>
    intro c r h
    simp [search] at h
    exact ⟨c, Relation.ReflTransGen.refl, h⟩
  | succ k ih =>
    intro c r h
    simp only [search, decide_eq_true_eq] at h
    rcases h with h | ⟨u, v, huv, hu, hs⟩
    · exact ⟨c, Relation.ReflTransGen.refl, h⟩
    · obtain ⟨c', hc', hr⟩ := ih _ r hs
      exact ⟨c', Relation.ReflTransGen.head ⟨u, v, huv, hu, rfl⟩ hc', hr⟩

lemma search_complete {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c c' : Fin n → ℕ) (r : Fin n) (hc : Relation.ReflTransGen (Move G) c c') (hr : 1 ≤ c' r) :
    search G (∑ i, c i) c r = true := by
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl => exact search_of_target G _ _ r hr
  | @head a b hm _ ih =>
    obtain ⟨u, v, huv, hu, rfl⟩ := hm
    have hsum := step_sum a u v huv.ne hu
    rw [← hsum]
    simp only [search, decide_eq_true_eq]
    exact Or.inr ⟨u, v, huv, hu, ih⟩

lemma solve_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → ℕ) (r : Fin n) : solve G c r = true ↔ Solvable G c r := by
  constructor
  · exact search_sound G _ c r
  · rintro ⟨c', hc, hr⟩
    exact search_complete G c c' r hc hr

lemma step_add {n : ℕ} (c e : Fin n → ℕ) (u v : Fin n) (hu : 2 ≤ c u) :
    step (c + e) u v = step c u v + e := by
  funext w
  unfold step
  by_cases h1 : w = u
  · subst h1; simp; omega
  · by_cases h2 : w = v
    · subst h2; simp [h1]; omega
    · simp [h1, h2]

lemma solvable_add {n : ℕ} (G : SimpleGraph (Fin n)) (c e : Fin n → ℕ) (r : Fin n)
    (h : Solvable G c r) : Solvable G (c + e) r := by
  obtain ⟨c', hc, hr⟩ := h
  refine ⟨c' + e, ?_, ?_⟩
  · refine hc.lift (fun x => x + e) ?_
    rintro a b ⟨u, v, huv, hu, rfl⟩
    refine ⟨u, v, huv, ?_, (step_add a e u v hu).symm⟩
    simp only [Pi.add_apply]; omega
  · simp only [Pi.add_apply]; omega

lemma bound_succ {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) (h : IsPebblingBound G t) :
    IsPebblingBound G (t + 1) := by
  intro c hc r
  obtain ⟨u, hu⟩ : ∃ u, 1 ≤ c u := by
    by_contra hne
    push Not at hne
    have : ∑ i, c i = 0 := Finset.sum_eq_zero (fun i _ => by have := hne i; omega)
    omega
  let d : Fin n → ℕ := fun w => if w = u then c w - 1 else c w
  let e : Fin n → ℕ := fun w => if w = u then 1 else 0
  have hde : d + e = c := by
    funext w
    simp only [Pi.add_apply, d, e]
    by_cases hw : w = u
    · subst hw; simp; omega
    · simp [hw]
  have hsum : ∑ i, d i = t := by
    have h2 : ∑ i, (d + e) i = ∑ i, d i + 1 := by
      simp only [Pi.add_apply, Finset.sum_add_distrib, e, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
    rw [hde] at h2
    omega
  rw [← hde]
  exact solvable_add G d e r (h d hsum r)

lemma bound_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) :
    IsPebblingBound G t ↔
      ∀ c : Fin n → Fin (t + 1), ∑ i, (c i : ℕ) = t →
        ∀ r, solve G (fun i => (c i : ℕ)) r = true := by
  constructor
  · intro h c hc r
    rw [solve_iff]
    exact h _ hc r
  · intro h c hc r
    have hle : ∀ i, c i < t + 1 := by
      intro i
      have := Finset.single_le_sum (f := c) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have := h (fun i => ⟨c i, hle i⟩) hc r
    rw [solve_iff] at this
    exact this

end PebW3

theorem OMA.solution : type_of% @OMA.S_mo_325147_c2.main := by
  intro n G _
  exact ⟨PebW3.solve_iff G, PebW3.bound_succ G, PebW3.bound_iff G⟩
