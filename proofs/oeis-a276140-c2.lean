import OMAStatements.S_oeis_a276140_c2

open OMA.S_oeis_a276140_c2

private def seen (f : Nat → Nat) (X n : Nat) :=
  ((List.range n).map f).filter fun y => y ≤ X

private def hit (X v : Nat) := if v ≤ X then 1 else 0

private theorem extend (f : Nat → Nat) (X n : Nat) :
    (seen f X (n+1)).length = (seen f X n).length + hit X (f n) := by
  by_cases h : f n ≤ X <;> simp [seen, hit, List.range_succ, h]

private theorem single (x y z p X : Nat) (hp : p = x ∨ p = y)
    (e : z = x-y+(y-x)) :
    hit X x + hit X y + hit X z ≤ 1 + 2*hit (2*X) p := by
  unfold hit
  split <;> split <;> split <;> split <;> omega

private theorem count {a p : Nat → Nat} (mix : mixed a p) (X n : Nat) :
    (seen a X (2*n)).length + (seen a X n).length ≤
      n + 2*(seen p (2*X) n).length := by
  induction n with
  | zero => simp [seen]
  | succ n ih =>
    obtain ⟨_,choice,e⟩ := mix n
    have hp := choice.imp And.left And.left
    have h := single _ _ _ _ X hp e
    rw [show 2*(n+1) = 2*n+1+1 by omega, extend a X (2*n+1), extend a X (2*n),
      extend a X n, extend p]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a276140_c2.main := by
  intro sparse a p inj mix grow B
  obtain ⟨K,grow⟩ := grow
  obtain ⟨t,ht,L,len,cover⟩ := sparse (K+4*(B+1))
  have pi : ∀ i j, p i = p j → i = j := by
    intro i j e
    rcases (mix i).2.1 with ⟨hi,_⟩|⟨hi,_⟩ <;>
      rcases (mix j).2.1 with ⟨hj,_⟩|⟨hj,_⟩ <;>
      have eq := inj _ _ (hi.symm.trans (e.trans hj)) <;> omega
  have nodup : (seen p (4*t) (2*t)).Nodup := by
    apply List.Pairwise.filter
    apply List.pairwise_map.mpr
    exact List.nodup_range.imp fun h e => h (pi _ _ e)
  have upper := nodup.length_le_of_subset (l₂ := L) (by
    intro x hx
    obtain ⟨mem,le⟩ := List.mem_filter.mp hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact cover _ (of_decide_eq_true le) (mix i).1)
  apply Classical.byContradiction
  intro no
  have lower (m : Nat) (lo : t ≤ m) (hi : m ≤ 2*t) :
      m ≤ B+1 + L.length + (seen a (2*t) (2*m)).length := by
    have sub : List.range m ⊆ List.range (B+1) ++ L ++ seen a (2*t) (2*m) := by
      intro x hx
      have lt := List.mem_range.mp hx
      by_cases xb : B < x
      · by_cases pr : prime x
        · exact List.mem_append.mpr (.inl (List.mem_append.mpr
            (.inr (cover x (by omega) pr))))
        have occurs : ∃ i, a i = x := Classical.byContradiction fun ne =>
          no ⟨x, xb, pr, fun i h => ne ⟨i,h⟩⟩
        obtain ⟨i,e⟩ := occurs
        have index : i < 2*m := by
          by_cases ik : K ≤ i
          · have := grow i ik
            omega
          omega
        exact List.mem_append.mpr (.inr (List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨i,List.mem_range.mpr index,e⟩, decide_eq_true (by omega)⟩))
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr
          (.inl (List.mem_range.mpr (by omega)))))
    simpa only [List.length_range,List.length_append] using
      List.nodup_range.length_le_of_subset sub
  have h := count mix (2*t) (2*t)
  rw [show 2*(2*t) = 4*t by omega] at h
  have small := lower t (by omega) (by omega)
  have big := lower (2*t) (by omega) (by omega)
  rw [show 2*(2*t) = 4*t by omega] at big
  omega
