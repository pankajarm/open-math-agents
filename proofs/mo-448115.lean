import OMAStatements.S_mo_448115
import Mathlib

namespace OMA.W200

open OMA.S_mo_448115

variable {V : Type} (G : SimpleGraph V)

theorem adj_inl_inl (u v : V) : ¬ (doubleSubdivision G).Adj (Sum.inl u) (Sum.inl v) := fun h => h

theorem adj_inl_inr (u : V) (d : G.Dart) :
    (doubleSubdivision G).Adj (Sum.inl u) (Sum.inr d) ↔ d.fst = u := Iff.rfl

theorem adj_inr_inl (u : V) (d : G.Dart) :
    (doubleSubdivision G).Adj (Sum.inr d) (Sum.inl u) ↔ d.fst = u := Iff.rfl

theorem adj_inr_inr (d e : G.Dart) :
    (doubleSubdivision G).Adj (Sum.inr d) (Sum.inr e) ↔ e = d.symm := Iff.rfl

def fwdFun (m : V ⊕ G.Dart → V ⊕ G.Dart) (u : V) : V :=
  match m (Sum.inl u) with
  | Sum.inr d => d.snd
  | Sum.inl v => v

theorem keyL (m : V ⊕ G.Dart → V ⊕ G.Dart)
    (hm : ∀ w, (doubleSubdivision G).Adj w (m w) ∧ m (m w) = w) (u : V) :
    ∃ d : G.Dart, m (Sum.inl u) = Sum.inr d ∧ d.fst = u ∧
      m (Sum.inr d.symm) = Sum.inl d.snd ∧ fwdFun G m u = d.snd := by
  obtain ⟨ha, hi⟩ := hm (Sum.inl u)
  cases h : m (Sum.inl u) with
  | inl v => rw [h] at ha; exact absurd ha (adj_inl_inl G u v)
  | inr d =>
    rw [h] at ha hi
    have hd : d.fst = u := (adj_inl_inr G u d).1 ha
    refine ⟨d, rfl, hd, ?_, by simp [fwdFun, h]⟩
    obtain ⟨ha2, hi2⟩ := hm (Sum.inr d.symm)
    cases h2 : m (Sum.inr d.symm) with
    | inl w =>
      rw [h2] at ha2
      have := (adj_inr_inl G w d.symm).1 ha2
      rw [← this]; rfl
    | inr e =>
      rw [h2] at ha2 hi2
      have he : e = d := by
        have := (adj_inr_inr G d.symm e).1 ha2
        rw [this, SimpleGraph.Dart.symm_symm]
      rw [he] at hi2
      rw [hi2] at hi
      exact absurd hi (by simp)

def fwd (m : PerfectMatchings (doubleSubdivision G)) : PerfectMatchings G :=
  ⟨fwdFun G m.1, fun u => by
    obtain ⟨d, h1, h2, h3, h4⟩ := keyL G m.1 m.2 u
    obtain ⟨d', h1', h2', h3', h4'⟩ := keyL G m.1 m.2 d.snd
    have hi := (m.2 (Sum.inr d.symm)).2
    rw [h3] at hi
    rw [h1'] at hi
    have hdd : d' = d.symm := Sum.inr_injective hi
    refine ⟨?_, ?_⟩
    · rw [h4, ← h2]; exact d.adj
    · rw [h4, h4', hdd]; exact h2⟩

open Classical in
noncomputable def bwdFun (m : PerfectMatchings G) : V ⊕ G.Dart → V ⊕ G.Dart
  | Sum.inl u => Sum.inr ⟨(u, m.1 u), (m.2 u).1⟩
  | Sum.inr d => if m.1 d.fst = d.snd then Sum.inl d.fst else Sum.inr d.symm

theorem bwd_spec (m : PerfectMatchings G) (w : V ⊕ G.Dart) :
    (doubleSubdivision G).Adj w (bwdFun G m w) ∧ bwdFun G m (bwdFun G m w) = w := by
  rcases w with u | d
  · refine ⟨rfl, ?_⟩
    simp [bwdFun]
  · by_cases h : m.1 d.fst = d.snd
    · have e1 : bwdFun G m (Sum.inr d) = Sum.inl d.fst := by simp [bwdFun, h]
      rw [e1]
      refine ⟨rfl, ?_⟩
      simp only [bwdFun]
      congr 1
      ext
      · rfl
      · exact h
    · have e1 : bwdFun G m (Sum.inr d) = Sum.inr d.symm := by simp [bwdFun, h]
      rw [e1]
      refine ⟨rfl, ?_⟩
      have h' : ¬ m.1 d.toProd.2 = d.toProd.1 := by
        intro h2
        apply h
        rw [← h2, (m.2 _).2]
      simp [bwdFun, h']

noncomputable def bwd (m : PerfectMatchings G) : PerfectMatchings (doubleSubdivision G) :=
  ⟨bwdFun G m, bwd_spec G m⟩

noncomputable def eqv : PerfectMatchings (doubleSubdivision G) ≃ PerfectMatchings G where
  toFun := fwd G
  invFun := bwd G
  left_inv := by
    intro m
    apply Subtype.ext
    funext w
    rcases w with u | d
    · obtain ⟨d, h1, h2, h3, h4⟩ := keyL G m.1 m.2 u
      show bwdFun G (fwd G m) (Sum.inl u) = m.1 (Sum.inl u)
      rw [h1]
      simp only [bwdFun]
      congr 1
      ext
      · exact h2.symm
      · exact h4
    · obtain ⟨e, h1, h2, h3, h4⟩ := keyL G m.1 m.2 d.fst
      show bwdFun G (fwd G m) (Sum.inr d) = m.1 (Sum.inr d)
      by_cases hed : e = d
      · subst hed
        have hc : (fwd G m).1 e.fst = e.snd := h4
        simp only [bwdFun, hc, if_true]
        have := (m.2 (Sum.inl e.fst)).2
        rw [h1] at this
        exact this.symm
      · have hc : ¬ (fwd G m).1 d.fst = d.snd := by
          intro hc
          apply hed
          have h4' : (fwd G m).1 d.fst = e.snd := h4
          ext
          · exact h2
          · rw [← h4', hc]
        simp only [bwdFun, hc, if_false]
        obtain ⟨ha, hi⟩ := m.2 (Sum.inr d)
        cases h5 : m.1 (Sum.inr d) with
        | inl v =>
          rw [h5] at ha hi
          have hv : d.fst = v := (adj_inr_inl G v d).1 ha
          rw [← hv, h1] at hi
          exact absurd (Sum.inr_injective hi) hed
        | inr f =>
          rw [h5] at ha
          rw [(adj_inr_inr G d f).1 ha]
  right_inv := by
    intro m
    apply Subtype.ext
    funext u
    rfl

end OMA.W200

theorem OMA.solution : type_of% @OMA.S_mo_448115.main := by
  intro V _ G
  exact Nat.card_congr (OMA.W200.eqv G)
