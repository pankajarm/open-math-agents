import OMAStatements.S_mo_394972_c2
import Mathlib.Data.Nat.Pairing

open OMA.S_mo_394972_c2

private def code (x : SeqN) : ℕ → ℕ
  | 0 => 0
  | m+1 => Nat.pair (code x m) (x m)

private def readSeq : ℕ → ℕ → SeqN
  | 0, _ => fun _ => 0
  | m+1, c => fun i => if i = m then (Nat.unpair c).2 else readSeq m (Nat.unpair c).1 i

private lemma read_code (x : SeqN) (m : ℕ) : Agree (readSeq m (code x m)) x m := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    simp only [code, readSeq, Nat.unpair_pair]
    by_cases e : i = m
    · subst i; simp
    · rw [if_neg e]; exact ih i (by omega)

private lemma diagonal (F : SeqN → SeqN) (hf : ContinuousMapOnSeq F) :
    ∃ g : SeqN, ∀ x : SeqN, ∀ m N : ℕ, ∃ y : SeqN, ∃ l ≥ m,
      Agree y x m ∧ ∀ z, Agree z y l → ∃ n ≥ N, F z n < g n := by
  let d : ℕ → SeqN := fun k => readSeq (Nat.unpair k).1 (Nat.unpair k).2
  refine ⟨fun n => F (d (Nat.unpair n).1) n + 1, ?_⟩
  intro x m N
  let k := Nat.pair m (code x m)
  let n := Nat.pair k N
  obtain ⟨l, hl⟩ := hf (d k) n
  refine ⟨d k, max l m, Nat.le_max_right _ _, ?_, ?_⟩
  · simpa only [d, k, Nat.unpair_pair] using read_code x m
  · intro z hz
    refine ⟨n, Nat.right_le_pair k N, ?_⟩
    have e : F z n = F (d k) n :=
      hl z (fun i hi => hz i (Nat.lt_of_lt_of_le hi (Nat.le_max_left l m)))
    rw [e]
    simp only [n, Nat.unpair_pair, Nat.lt_succ_self]

private lemma fuse (P : ℕ → SeqN → Prop)
    (h : ∀ i : ℕ, ∀ x : SeqN, ∀ m : ℕ, ∃ y : SeqN, ∃ l > m,
      Agree y x m ∧ ∀ z, Agree z y l → P i z) :
    ∃ x : SeqN, ∀ i, P i x := by
  have hs : ∀ i : ℕ, ∀ a : SeqN × ℕ, ∃ b : SeqN × ℕ,
      a.2 < b.2 ∧ Agree b.1 a.1 a.2 ∧ ∀ z, Agree z b.1 b.2 → P i z := by
    intro i a
    obtain ⟨y,l,hl,he,hp⟩ := h i a.1 a.2
    exact ⟨(y,l),hl,he,hp⟩
  let s : ℕ → SeqN × ℕ := Nat.rec ((fun _ => 0), 0)
    (fun i a => Classical.choose (hs i a))
  have step (i : ℕ) : (s i).2 < (s (i+1)).2 ∧ Agree (s (i+1)).1 (s i).1 (s i).2 ∧
      ∀ z, Agree z (s (i+1)).1 (s (i+1)).2 → P i z :=
    Classical.choose_spec (hs i (s i))
  have size (i : ℕ) : i ≤ (s i).2 := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (step i).1
  have stable (i j : ℕ) (hij : i ≤ j) :
      (s i).2 ≤ (s j).2 ∧ Agree (s j).1 (s i).1 (s i).2 := by
    induction j, hij using Nat.le_induction with
    | base => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
    | succ j _ ih =>
      refine ⟨Nat.le_trans ih.1 (step j).1.le, fun k hk => ?_⟩
      exact ((step j).2.1 k (Nat.lt_of_lt_of_le hk ih.1)).trans (ih.2 k hk)
  let x : SeqN := fun k => (s (k+1)).1 k
  refine ⟨x, fun i => (step i).2.2 x ?_⟩
  intro k hk
  rcases Nat.le_total (i+1) (k+1) with hik|hki
  · exact (stable _ _ hik).2 k hk
  · exact ((stable _ _ hki).2 k (size (k+1))).symm

theorem OMA.solution : type_of% @OMA.S_mo_394972_c2.main := by
  constructor
  · intro A h y
    obtain ⟨x,hx,m,hm⟩ := h (fun n => y n + 1)
    refine ⟨x,hx,?_⟩
    rintro ⟨l,hl⟩
    exact Nat.not_succ_le_self _ (Nat.le_trans (hm (max m l) (Nat.le_max_left _ _))
      (hl (max m l) (Nat.le_max_right _ _)))
  intro F hf
  obtain ⟨g,hg⟩ := diagonal F hf
  refine ⟨{x | ¬ Below g (F x)}, ?_, ?_⟩
  · intro y
    let P (i : ℕ) (x : SeqN) := (∃ k ≥ i, y k < x k) ∧ (∃ n ≥ i, F x n < g n)
    have hp : ∀ i : ℕ, ∀ x : SeqN, ∀ m : ℕ, ∃ t : SeqN, ∃ l > m,
        Agree t x m ∧ ∀ z, Agree z t l → P i z := by
      intro i x m
      let k := max i m
      let u : SeqN := fun j => if j = k then y j + 1 else x j
      obtain ⟨t,l,hl,ht,hz⟩ := hg u (k+1) i
      have mk : m ≤ k := Nat.le_max_right _ _
      refine ⟨t,l,by omega,?_,?_⟩
      · intro j hj
        rw [ht j (by omega)]
        exact if_neg (by omega)
      · intro z he
        refine ⟨⟨k, Nat.le_max_left _ _, ?_⟩, hz z he⟩
        rw [he k hl, ht k (Nat.lt_succ_self _)]
        simp [u]
    obtain ⟨x,hx⟩ := fuse P hp
    refine ⟨x,?_,?_⟩
    · rintro ⟨m,hm⟩
      obtain ⟨n,hn,hlt⟩ := (hx m).2
      exact Nat.not_lt_of_ge (hm n hn) hlt
    · rintro ⟨m,hm⟩
      obtain ⟨k,hk,hlt⟩ := (hx m).1
      exact Nat.not_lt_of_ge (hm k hk) hlt
  · intro h
    obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := h g
    exact hx he
