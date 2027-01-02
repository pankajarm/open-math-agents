import OMAStatements.S_mo_89053_c2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

open Finset OMA.S_mo_89053_c2
namespace BeamEstimate

private lemma distinct_sum (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ)
    (h : Set.InjOn f s) (hp : ∀ x ∈ s, 0 < f x) :
    s.card * (s.card + 1) ≤ 2 * ∑ x ∈ s, f x := by
  have bound (u : Finset ℕ) (hpos : ∀ i ∈ u, 0 < i) :
      u.card * (u.card + 1) ≤ 2 * ∑ i ∈ u, i := by
    induction u using Finset.induction_on_max with
    | empty => simp
    | insert a t ha ih =>
      have hn : a ∉ t := fun e => lt_irrefl a (ha a e)
      have c : (insert a t).card ≤ (Icc 1 a).card := by
        apply card_le_card
        intro x hx
        refine mem_Icc.mpr ⟨hpos x hx, ?_⟩
        rcases mem_insert.mp hx with rfl|ht
        · exact le_rfl
        · exact (ha x ht).le
      rw [Nat.card_Icc, card_insert_of_notMem hn] at c
      specialize ih (fun i hi => hpos i (mem_insert_of_mem hi))
      rw [card_insert_of_notMem hn, sum_insert hn]
      nlinarith [show t.card + 1 ≤ a by omega]
  have b := bound (s.image f) (by
    intro i hi
    rcases mem_image.mp hi with ⟨x,hx,rfl⟩
    exact hp x hx)
  rw [card_image_iff.mpr h, sum_image h] at b
  exact b

private lemma algebra (m k l h n : ℕ) (a : m + k = n) (b : l + h = m)
    (c : 4*l*(l+1) + k*(k+1) + 2*n*k ≤ n*(n+1)+2*n*m) : m ≤ 16*h := by
  by_contra! hn
  have large : 16*h*m < m*m := Nat.mul_lt_mul_of_pos_right hn (by omega)
  have small : 8*h ≤ 6*m := by omega
  subst n
  subst m
  zify at large small c
  nlinarith [sq_nonneg (2*(k:ℤ)-l-h), sq_nonneg (h:ℤ)]

end BeamEstimate
open BeamEstimate

theorem OMA.solution : type_of% @OMA.S_mo_89053_c2.main := by
  intro P rule N s hs hd cover
  have safe (x y) (hx : x ∈ s) (hy : y ∈ s) : ¬ Move x y :=
    fun e => (rule x).mp (hs x hx).1 y e (hs y hy).1
  have h0 : P (0,0) := by
    apply (rule _).mpr
    intro y h
    simp [Move] at h
    omega
  have neq (x) (hx : x ∈ s) : x.2 ≠ 2*x.1 := by
    intro e
    exact (rule x).mp (hs x hx).1 (0,0)
      (.inr (.inr ⟨x.1, (hs x hx).2.1, .inr (.inl ⟨by simp, by simpa using e⟩)⟩)) h0
  have inj1 : Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) s := by
    intro x hx y hy e
    rcases lt_trichotomy x.2 y.2 with a|a|a
    · exact (safe y x hy hx (.inr (.inl ⟨e,a⟩))).elim
    · exact Prod.ext e a
    · exact (safe x y hx hy (.inr (.inl ⟨e.symm,a⟩))).elim
  have inj2 : Set.InjOn (Prod.snd : ℕ × ℕ → ℕ) s := by
    intro x hx y hy e
    rcases lt_trichotomy x.1 y.1 with a|a|a
    · exact (safe y x hy hx (.inl ⟨a,e⟩)).elim
    · exact Prod.ext a e
    · exact (safe x y hx hy (.inl ⟨a,e.symm⟩)).elim
  have strip (x y) (hx : x ∈ s) (hy : y ∈ s)
      (e : x.2 + 2*y.1 = y.2 + 2*x.1) : x = y := by
    rcases lt_trichotomy x.1 y.1 with a|a|a
    · exact (safe y x hy hx (.inr (.inr ⟨y.1-x.1, by omega, .inr (.inl ⟨by omega, by omega⟩)⟩))).elim
    · exact inj1 hx hy a
    · exact (safe x y hx hy (.inr (.inr ⟨x.1-y.1, by omega, .inr (.inl ⟨by omega, by omega⟩)⟩))).elim
  have dsum (t : Finset (ℕ × ℕ)) (ht : t ⊆ s) :
      t.card * (t.card+1) ≤ 2 * ∑ x ∈ t, (x.2 - x.1) := by
    refine distinct_sum t _ ?_ (fun x hx => Nat.sub_pos_of_lt (hs x (ht hx)).2.2.2)
    intro x hx y hy e
    change x.2 - x.1 = y.2 - y.1 at e
    have bx := (hs x (ht hx)).2.2.2
    have by' := (hs y (ht hy)).2.2.2
    rcases lt_trichotomy x.1 y.1 with a|a|a
    · exact (safe y x (ht hy) (ht hx) (.inr (.inr ⟨y.1-x.1, by omega, .inl ⟨by omega, by omega⟩⟩))).elim
    · exact inj1 (ht hx) (ht hy) a
    · exact (safe x y (ht hx) (ht hy) (.inr (.inr ⟨x.1-y.1, by omega, .inl ⟨by omega, by omega⟩⟩))).elim
  let j := Inside s N
  have js : j ⊆ s := filter_subset _ _
  have i2 : Set.InjOn (Prod.snd : ℕ × ℕ → ℕ) j := inj2.mono js
  have cnt := card_union_of_disjoint hd
  rw [cover, Nat.card_Icc, card_image_iff.mpr inj1, card_image_iff.mpr i2] at cnt
  have mc : s.card + j.card = N := by simpa using cnt.symm
  have nc : N ≤ 2 * s.card := by have := card_le_card js; omega
  refine ⟨nc, ?_⟩
  have su := sum_union hd (f := fun i : ℕ => i)
  rw [cover, sum_image inj1, sum_image i2] at su
  have rg : range (N+1) = insert 0 (Icc 1 N) := by ext; simp; omega
  have total := sum_range_id_mul_two (N+1)
  rw [rg, sum_insert (by simp), zero_add, su, Nat.add_sub_cancel] at total
  have sj : (∑ x ∈ j, (x.2-x.1)) + (∑ x ∈ j, x.1) = ∑ x ∈ j, x.2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (hs x (js hx)).2.2.2.le
  have tail : (∑ x ∈ s \ j, x.1) ≤ (s \ j).card * N := by
    simpa using (sum_le_sum (s := s \ j) (f := Prod.fst) (g := fun _ => N)
      fun x hx => (hs x (mem_sdiff.mp hx).1).2.2.1)
  have addc : (s \ j).card + j.card = s.card := by
    rw [card_sdiff_of_subset js, Nat.sub_add_cancel (card_le_card js)]
  have adds := sum_sdiff js (f := Prod.fst)
  let L := s.filter (fun x => x.2 < 2*x.1)
  let H := s.filter (fun x => ¬ x.2 < 2*x.1)
  have ls : L ⊆ s := filter_subset _ _
  have es : L.card * (L.card+1) ≤ 2 * ∑ x ∈ L, (2*x.1 - x.2) := by
    refine distinct_sum L _ ?_ (fun x hx => Nat.sub_pos_of_lt (mem_filter.mp hx).2)
    intro x hx y hy e
    change 2*x.1 - x.2 = 2*y.1 - y.2 at e
    have bx : x.2 < 2*x.1 := (mem_filter.mp hx).2
    have by' : y.2 < 2*y.1 := (mem_filter.mp hy).2
    exact strip x y (ls hx) (ls hy) (by omega)
  have lo : L.card * (L.card+1) ≤ ∑ x ∈ s, x.1 := by
    apply le_trans (b := ∑ x ∈ L, x.1) _ (sum_le_sum_of_subset ls)
    have eq : (∑ x ∈ L, (x.2-x.1)) + (∑ x ∈ L, (2*x.1-x.2)) = ∑ x ∈ L, x.1 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      have bx : x.2 < 2*x.1 := (mem_filter.mp hx).2
      have := (hs x (ls hx)).2.2.2
      omega
    linarith only [eq, es, dsum L ls]
  have many : s.card ≤ 16 * H.card := by
    apply algebra _ _ L.card _ _ mc (card_filter_add_card_filter_not _)
    linarith only [total, sj, tail, congrArg (fun i => i*N) addc, adds, dsum j js, lo]
  let near := H.filter (fun x => 129*x.1 ≥ 64*x.2)
  have prop (x) (hx : x ∈ near) : x ∈ s ∧ 2*x.1 < x.2 ∧ 64*(x.2-2*x.1) ≤ N := by
    have ⟨h1,h2⟩ := mem_filter.mp hx
    have ⟨h3,h4⟩ := mem_filter.mp h1
    have := neq x h3
    have b := (hs x h3).2.2.1
    exact ⟨h3, by omega, by omega⟩
  let f := fun x : ℕ × ℕ => x.2 - 2*x.1
  have inj : Set.InjOn f near := by
    intro x hx y hy e
    obtain ⟨a,b,_⟩ := prop x hx
    obtain ⟨c,d,_⟩ := prop y hy
    unfold f at e
    exact strip x y a c (by omega)
  have bound : near.card ≤ N / 64 := by
    rw [← card_image_iff.mpr inj]
    have sub : near.image f ⊆ Icc 1 (N/64) := by
      intro i hi
      rcases mem_image.mp hi with ⟨x,hx,rfl⟩
      obtain ⟨_,a,b⟩ := prop x hx
      unfold f
      rw [mem_Icc]
      omega
    simpa using card_le_card sub
  have count : near.card + (H.filter fun x => ¬ 129*x.1 ≥ 64*x.2).card = H.card :=
    card_filter_add_card_filter_not _
  have sub : (H.filter fun x => ¬ 129*x.1 ≥ 64*x.2) ⊆ s.filter (fun x => 129*x.1 < 64*x.2) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp a).1, by omega⟩
  have := card_le_card sub
  omega
