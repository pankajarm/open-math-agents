import OMAStatements.S_mo_441249
import Mathlib

namespace OMA_H_S
open OMA.S_mo_441249

lemma prune_len {b : ℕ} (data : List (Bits × Label b)) : (prune data).length ≤ b := by
  unfold prune
  calc _ ≤ (List.finRange b).length := List.length_filterMap_le _ _
   _ = b := by simp

lemma run_cost {b : ℕ} (R : Reduce b) : ∀ d (X : List Bits), X.length ≤ b →
    (run R d X).2 ≤ 2*b*d ∧ (run R d X).1.length ≤ b := by
  intro d
  induction d with
  | zero => intro X hX; simp [run]; exact hX
  | succ d ih =>
    intro X hX
    have h := ih (prune ((extend X).map fun p => (p, R d p))) (prune_len _)
    have hl : ((extend X).map fun p => (p, R d p)).length ≤ 2*b := by
      simp [extend]; omega
    simp only [run]
    refine ⟨?_, h.2⟩
    have : 2*b*(d+1) = 2*b*d + 2*b := by ring
    linarith [h.1]

lemma mem_prune {b : ℕ} (data : List (Bits × Label b)) (q : Bits) (h : q ∈ prune data) :
    ∃ a ∈ data, a.1 = q := by
  unfold prune at h
  rw [List.mem_filterMap] at h
  obtain ⟨j, _, hj⟩ := h
  rw [Option.map_eq_some_iff] at hj
  obtain ⟨a, ha, rfl⟩ := hj
  exact ⟨a, (List.mem_filter.mp (List.argmax_mem ha)).1, rfl⟩

lemma dle_mono {n k k' : ℕ} (h : k ≤ k') (hd : DiameterLE n k) : DiameterLE n k' := by
  intro p hp
  obtain ⟨m, h1, h2, h3⟩ := hd p hp
  exact ⟨m, h1.trans h, h2, h3⟩

lemma run_corr {b D : ℕ} (V : Bits → Bool) (R : Reduce b)
    (H : ∀ d (p : Bits), p.length + d = D →
        (possible V d p ↔ DiameterLE (R d p).1.val (R d p).2)) :
    ∀ d (X : List Bits), (∀ p ∈ X, p.length + d = D) →
      ((run R d X).1.any V = true ↔ ∃ p ∈ X, possible V d p) := by
  intro d
  induction d with
  | zero =>
    intro X hX
    simp only [run, List.any_eq_true, possible]
    constructor
    · rintro ⟨p, hp, hv⟩
      exact ⟨p, hp, [], rfl, by simpa using hv⟩
    · rintro ⟨p, hp, w, hw, hv⟩
      have : w = [] := List.length_eq_zero_iff.mp hw
      subst this
      exact ⟨p, hp, by simpa using hv⟩
  | succ d ih =>
    intro X hX
    have hext : ∀ c ∈ extend X, c.length + d = D := by
      intro c hc
      simp only [extend, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · have := hX p hp; simp; omega
      · have := hX p hp; simp; omega
    set data := (extend X).map fun p => (p, R d p) with hdata
    have hpr : ∀ q ∈ prune data, q.length + d = D := by
      intro q hq
      obtain ⟨a, ha, rfl⟩ := mem_prune data q hq
      rw [hdata, List.mem_map] at ha
      obtain ⟨p, hp, rfl⟩ := ha
      exact hext p hp
    have e : (run R (d+1) X).1 = (run R d (prune data)).1 := rfl
    rw [e, ih _ hpr]
    have hposs : ∀ p ∈ X, possible V (d+1) p ↔
        (possible V d (p ++ [false]) ∨ possible V d (p ++ [true])) := by
      intro p _
      constructor
      · rintro ⟨w, hw, hv⟩
        cases w with
        | nil => simp at hw
        | cons x w =>
          cases x
          · left; exact ⟨w, by simpa using hw, by simpa using hv⟩
          · right; exact ⟨w, by simpa using hw, by simpa using hv⟩
      · rintro (⟨w, hw, hv⟩ | ⟨w, hw, hv⟩)
        · exact ⟨false :: w, by simp [hw], by simpa using hv⟩
        · exact ⟨true :: w, by simp [hw], by simpa using hv⟩
    have step : (∃ q ∈ prune data, possible V d q) ↔ ∃ c ∈ extend X, possible V d c := by
      constructor
      · rintro ⟨q, hq, hp⟩
        obtain ⟨a, ha, rfl⟩ := mem_prune data q hq
        rw [hdata, List.mem_map] at ha
        obtain ⟨p, hp', rfl⟩ := ha
        exact ⟨p, hp', hp⟩
      · rintro ⟨c, hc, hp⟩
        have hcd : (c, R d c) ∈ data := by
          rw [hdata, List.mem_map]; exact ⟨c, hc, rfl⟩
        have hne : (data.filter fun a => a.2.1 == (R d c).1) ≠ [] := by
          intro h
          have : (c, R d c) ∈ data.filter fun a => a.2.1 == (R d c).1 :=
            List.mem_filter.mpr ⟨hcd, by simp⟩
          rw [h] at this; simp at this
        obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp
          (mt (List.argmax_eq_none (f := fun a : Bits × Label b => a.2.2)).mp hne)
        have hmem := List.mem_filter.mp (List.argmax_mem (f := fun a : Bits × Label b => a.2.2) hm)
        have hle := List.le_of_mem_argmax (f := fun a : Bits × Label b => a.2.2)
          (List.mem_filter.mpr ⟨hcd, by simp⟩) (Option.mem_def.mpr hm)
        have hm1 : m.2.1 = (R d c).1 := by simpa using hmem.2
        have hm2 := hmem.1
        rw [hdata, List.mem_map] at hm2
        obtain ⟨p, hp', rfl⟩ := hm2
        refine ⟨p, ?_, ?_⟩
        · unfold prune
          rw [List.mem_filterMap]
          refine ⟨(R d c).1, List.mem_finRange _, ?_⟩
          rw [hm]; simp
        · rw [H d p (hext p hp')]
          rw [H d c (hext c hc)] at hp
          simp only at hm1 hle
          have : (R d p).1.val = (R d c).1.val := by rw [hm1]
          rw [this]
          exact dle_mono hle hp
    rw [step]
    simp only [extend, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨c, (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩), hc⟩
      · exact ⟨p, hp, (hposs p hp).mpr (Or.inl hc)⟩
      · exact ⟨p, hp, (hposs p hp).mpr (Or.inr hc)⟩
    · rintro ⟨p, hp, hc⟩
      rcases (hposs p hp).mp hc with h | h
      · exact ⟨_, Or.inl ⟨p, hp, rfl⟩, h⟩
      · exact ⟨_, Or.inr ⟨p, hp, rfl⟩, h⟩

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_441249.main := by
  refine ⟨?_, ?_⟩
  · intro a
    cases a
    · have e : OMA.S_mo_441249.fixedInstance false = (2, 0) := rfl
      rw [e]
      simp only [Bool.false_eq_true, false_iff]
      intro h
      obtain ⟨m, hm, _, h3⟩ := h [1, 0] (by decide)
      have : m = [] := List.length_eq_zero_iff.mp (by omega)
      subst this
      exact absurd h3 (by decide)
    · have e : OMA.S_mo_441249.fixedInstance true = (1, 0) := rfl
      rw [e]
      simp only [true_iff]
      intro p hp
      refine ⟨[], by simp, by simp, ?_⟩
      have : p.length = 1 := by simpa using hp.length_eq
      match p, this with
      | [x], _ =>
        have := hp.subset (List.mem_singleton_self x)
        simp at this
        simp [this]
  · intro b D V R H
    have hb : 1 ≤ b := (R 0 []).1.pos
    have hc := OMA_H_S.run_cost R D [[]] (by simpa using hb)
    refine ⟨hc.1, hc.2, ?_⟩
    rw [OMA_H_S.run_corr V R H D [[]] (by simp)]
    simp only [List.mem_singleton, exists_eq_left]
    simp [OMA.S_mo_441249.possible]
