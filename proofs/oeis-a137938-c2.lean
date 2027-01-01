import OMAStatements.S_oeis_a137938_c2
import Mathlib.Init

open OMA.S_oeis_a137938_c2

private def ends (L : List Chord) : List Nat := L.flatMap (fun p => [p.1,p.2])

private theorem lengthEnds (L : List Chord) : (ends L).length = 2*L.length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change (p.1 :: p.2 :: ends L).length = _
    simp only [List.length_cons,ih]
    omega

private theorem distinctEnds (n : Nat) (L : List Chord) (h : family n L) :
    (ends L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons p L ih =>
    have hp := h.1 p (List.mem_cons_self ..)
    have ht := List.pairwise_cons.mp h.2
    have hd := ih ⟨fun q hq => h.1 q (List.mem_cons_of_mem _ hq),ht.2⟩
    have hx (i : Nat) (hi : i = p.1 ∨ i = p.2) : i ∉ ends L := by
      intro hm
      obtain ⟨q,hq,hmem⟩ := List.mem_flatMap.mp hm
      have hc := ht.1 q hq
      simp at hmem
      unfold cross at hc
      omega
    change (p.1 :: p.2 :: ends L).Nodup
    simp only [List.nodup_cons,List.mem_cons]
    exact ⟨fun e => e.elim (by omega) (hx p.1 (Or.inl rfl)),hx p.2 (Or.inr rfl),hd⟩

private theorem bound (n : Nat) (L : List Chord) (h : family n L) :
    2*L.length ≤ n := by
  have hs : ends L ⊆ List.range n := by
    intro i hi
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hi
    have := h.1 p hp
    simp at hm
    exact List.mem_range.mpr (by omega)
  have he := (distinctEnds n L h).length_le_of_subset hs
  rwa [lengthEnds,List.length_range] at he

theorem OMA.solution : type_of% @OMA.S_oeis_a137938_c2.main := by
  refine ⟨bound,?_,?_⟩
  · intro k hk
    refine ⟨⟨?_,?_⟩,by simp [diameters]⟩
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      have := List.mem_range.mp hi
      simp only
      omega
    · apply List.pairwise_map.mpr
      refine List.pairwise_lt_range.imp_of_mem ?_
      intro i j hi hj hlt
      have := List.mem_range.mp hj
      exact Or.inl ⟨hlt,by omega,by omega⟩
  · intro L h
    have := bound 6 L h
    omega
