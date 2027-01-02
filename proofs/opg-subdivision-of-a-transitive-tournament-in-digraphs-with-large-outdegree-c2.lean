import OMAStatements.S_opg_subdivision_of_a_transitive_tournament_in_digraphs_with_large_outdegree_c2
import Mathlib

namespace OMA_P_maderTT3

open OMA.S_opg_subdivision_of_a_transitive_tournament_in_digraphs_with_large_outdegree_c2

theorem innerEq {V : Type} (p : List V) : inner p = p.tail.dropLast := rfl

theorem zip_rel {V : Type} {R : V → V → Prop} :
    ∀ {l : List V}, l.IsChain R → ∀ a ∈ l.zip l.tail, R a.1 a.2
  | [], _, a, ha => by simp at ha
  | [_], _, a, ha => by simp at ha
  | x :: y :: rest, h, a, ha => by
      rw [List.isChain_cons_cons] at h
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact h.1
      · exact zip_rel h.2 a ha

/-- A backward path `v, s, a, m, b, t` (each vertex an out-neighbour of the next one) in which `v`
has arcs to `a` and `b` gives a subdivision of `TT_3` with branch vertices `v, b, a`. -/
theorem tt3_of_split {V : Type} (D : V → V → Prop) (v a b : V) (s m t : List V)
    (hnd : (v :: (s ++ a :: (m ++ b :: t))).Nodup)
    (hch : (v :: (s ++ a :: (m ++ b :: t))).IsChain (fun x y => D y x))
    (hva : D v a) (hvb : D v b) : ContainsTTSubdivision D 3 := by
  have hsub : (v :: a :: (m ++ [b])).Sublist (v :: (s ++ a :: (m ++ b :: t))) := by
    apply List.Sublist.cons_cons
    apply List.Sublist.trans _ (List.sublist_append_right s _)
    apply List.Sublist.cons_cons
    apply List.Sublist.append_left
    simp
  have hnd' := hnd.sublist hsub
  have hva' : v ≠ a := by
    intro h; subst h; simp at hnd'
  have hvb' : v ≠ b := by
    intro h; subst h; simp at hnd'
  have hab' : a ≠ b := by
    intro h; subst h; simp at hnd'
  have hvm : v ∉ m := by
    intro h; simp [h] at hnd'
  have ham : a ∉ m := by
    intro h; simp [h] at hnd'
  have hbm : b ∉ m := by
    intro h
    rw [List.nodup_cons, List.nodup_cons, List.nodup_append] at hnd'
    exact hnd'.2.2.2.2 b h b (by simp) rfl
  set L : List V := (a :: (m ++ [b])).reverse with hLdef
  have hL : L = b :: (m.reverse ++ [a]) := by simp [L]
  have hLnd : L.Nodup := List.nodup_reverse.2 hnd'.of_cons
  have hLch : L.IsChain D := by
    rw [hLdef, List.isChain_reverse]
    have e : v :: (s ++ a :: (m ++ b :: t)) = (v :: s) ++ ((a :: (m ++ [b])) ++ t) := by simp
    rw [e] at hch
    exact (List.isChain_append.1 (List.isChain_append.1 hch).2.1).1
  have hLin : inner L = m.reverse := by simp [innerEq, hL]
  let bv : Fin 3 → V := ![v, b, a]
  let P : Fin 3 → Fin 3 → List V := fun i j =>
    if i = 0 then (if j = 1 then [v, b] else [v, a]) else L
  have h0 : ∀ j, inner (P 0 j) = [] := by
    intro j
    simp only [P, if_true]
    split_ifs <;> rfl
  have key : ∀ i j : Fin 3, i < j → i ≠ 0 → i = 1 ∧ j = 2 := by decide
  refine ⟨bv, P, ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [bv] at h ⊢ <;> simp_all
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · refine ⟨by simp [P, hvb'], by simp [P, bv], by simp [P, bv], ?_⟩
      intro x hx
      simp [P] at hx
      subst hx
      exact hvb
    · refine ⟨by simp [P, hva'], by simp [P, bv], by simp [P, bv], ?_⟩
      intro x hx
      simp [P] at hx
      subst hx
      exact hva
    · have hP : P ⟨1, by decide⟩ ⟨2, by decide⟩ = L := by simp [P]
      dsimp only
      rw [hP]
      refine ⟨hLnd, by simp [hL, bv], ?_, zip_rel hLch⟩
      rw [hLdef, List.getLast?_reverse]
      simp [bv]
  · intro i j hij x hx l
    by_cases hi : i = 0
    · subst hi
      rw [h0] at hx
      simp at hx
    · obtain ⟨rfl, rfl⟩ := key i j hij hi
      have hP : P 1 2 = L := by simp [P]
      rw [hP, hLin, List.mem_reverse] at hx
      fin_cases l
      · intro h; subst h; exact hvm hx
      · intro h; subst h; exact hbm hx
      · intro h; subst h; exact ham hx
  · intro i j i' j' hij hij' hne x hx hx'
    by_cases hi : i = 0
    · subst hi
      rw [h0] at hx
      simp at hx
    · by_cases hi' : i' = 0
      · subst hi'
        rw [h0] at hx'
        simp at hx'
      · obtain ⟨rfl, rfl⟩ := key i j hij hi
        obtain ⟨rfl, rfl⟩ := key i' j' hij' hi'
        exact hne rfl

theorem two_point {V : Type} (l : List V) (x y : V) (hx : l.head? = some x)
    (hy : l.getLast? = some y) (hxy : x ≠ y) (hin : ∀ z ∈ inner l, False) : l = [x, y] := by
  match l with
  | [] => simp at hx
  | [c] =>
      simp at hx hy
      exact absurd (hx.symm.trans hy) hxy
  | [c, d] =>
      simp at hx hy
      rw [hx, hy]
  | c :: d :: e :: rest =>
      exfalso
      apply hin d
      simp [innerEq]

theorem part_one : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : V → V → Prop)
      [DecidableRel D],
      (∀ v, ¬ D v v) → (∀ v, 2 ≤ (Finset.univ.filter fun w => D v w).card) →
        ContainsTTSubdivision D 3 := by
  intro V _ _ _ D _ hloop hdeg
  classical
  let Good : List V → Prop := fun l => l.Nodup ∧ l ≠ [] ∧ l.IsChain (fun x y => D y x)
  have hbound : ∀ l, Good l → l.length ≤ Fintype.card V := fun l h => h.1.length_le_card
  obtain ⟨x0⟩ := (inferInstance : Nonempty V)
  have hgood0 : Good [x0] := ⟨List.nodup_singleton x0, by simp, List.isChain_singleton x0⟩
  have hex : ∃ l, Good l ∧ l.length = 1 := ⟨[x0], hgood0, rfl⟩
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  have hn := Nat.findGreatest_spec (P := fun n => ∃ l, Good l ∧ l.length = n) hcard hex
  obtain ⟨p, ⟨hnd, hne, hch⟩, hlen⟩ := hn
  have hmax : ∀ l, Good l → l.length ≤ p.length := by
    intro l hl
    rw [hlen]
    exact Nat.le_findGreatest (P := fun n => ∃ l, Good l ∧ l.length = n) (hbound l hl) ⟨l, hl, rfl⟩
  match p, hnd, hne, hch, hmax with
  | [], _, hne, _, _ => exact absurd rfl hne
  | v :: q, hnd, _, hch, hmax =>
    have hin : ∀ w, D v w → w ∈ q := by
      intro w hw
      by_contra hwq
      have hwn : w ∉ v :: q := by
        intro h
        rcases List.mem_cons.1 h with h | h
        · subst h; exact hloop _ hw
        · exact hwq h
      have hg : Good (w :: v :: q) :=
        ⟨List.nodup_cons.2 ⟨hwn, hnd⟩, by simp, List.isChain_cons_cons.2 ⟨hw, hch⟩⟩
      have := hmax _ hg
      simp at this
    obtain ⟨w1, hw1, w2, hw2, h12⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le (by norm_num) (hdeg v))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (hin w1 hw1)
    have hw2q := hin w2 hw2
    simp only [List.mem_append, List.mem_cons] at hw2q
    rcases hw2q with h | h | h
    · obtain ⟨s1, m, rfl⟩ := List.append_of_mem h
      have e : (s1 ++ w2 :: m) ++ w1 :: t = s1 ++ w2 :: (m ++ w1 :: t) := by simp
      rw [e] at hnd hch
      exact tt3_of_split D v w2 w1 s1 m t hnd hch hw2 hw1
    · exact absurd h.symm h12
    · obtain ⟨m, t', rfl⟩ := List.append_of_mem h
      exact tt3_of_split D v w1 w2 s m t' hnd hch hw1 hw2

theorem part_two : ¬ ContainsTTSubdivision (fun u w : Fin 3 => w = u + 1) 3 := by
  rintro ⟨b, P, hinj, hpath, hinner, -⟩
  have hsurj : Function.Surjective b := Finite.injective_iff_surjective.1 hinj
  have arc : ∀ i j : Fin 3, i < j → b j = b i + 1 := by
    intro i j hij
    obtain ⟨hnd, hh, hl, hz⟩ := hpath i j hij
    have hne : b i ≠ b j := fun h => (ne_of_lt hij) (hinj h)
    have hP : P i j = [b i, b j] := by
      apply two_point _ _ _ hh hl hne
      intro z hz'
      obtain ⟨l, hl'⟩ := hsurj z
      exact hinner i j hij z hz' l hl'.symm
    have := hz (b i, b j) (by rw [hP]; simp)
    exact this
  have h1 := arc 0 1 (by decide)
  have h2 := arc 0 2 (by decide)
  have := hinj (h1.trans h2.symm)
  exact absurd this (by decide)

end OMA_P_maderTT3

theorem OMA.solution : type_of%
    @OMA.S_opg_subdivision_of_a_transitive_tournament_in_digraphs_with_large_outdegree_c2.main := by
  refine ⟨OMA_P_maderTT3.part_one, ?_⟩
  refine ⟨Fin 3, inferInstance, inferInstance, inferInstance, fun u w => w = u + 1, inferInstance,
    by decide, by decide, OMA_P_maderTT3.part_two⟩
