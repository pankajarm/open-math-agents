import OMAStatements.S_oeis_a225913_c2

open OMA.S_oeis_a225913_c2

private theorem bounded {d c : Nat} (hd : 1 < d) (h : cycle d c) :
    c ≤ (eligible d).length := by
  obtain ⟨f,a,first,next,step,_,last,least⟩ := h
  have good (i : Nat) : a i % 2 = 1 ∧ a i < d ∧ Nat.Coprime (a i) d := by
    induction i with
    | zero => rw [first]; exact ⟨rfl,hd,Nat.coprime_one_left _⟩
    | succ i ih =>
      obtain ⟨odd,k,e⟩ := step _ ih.1
      have hdiv : f (a i) ∣ a i + d := e.symm ▸ Nat.dvd_mul_left _ _
      have unit : Nat.Coprime (a i + d) d := (Nat.gcd_add_self_left d _).trans ih.2.2
      rw [next]
      refine ⟨odd, ?_, unit.coprime_dvd_left hdiv⟩
      have ge : 2 ≤ 2^(k+1) := by
        rw [Nat.pow_succ]
        have : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
        omega
      have := Nat.mul_le_mul_right (f (a i)) ge
      omega
  let idx := fun i => a i / 2
  have unique : ((List.range c).map idx).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj lt e
    have ij : a i = a j := by
      change a i / 2 = a j / 2 at e
      have oi := (good i).1
      have oj := (good j).1
      omega
    have lift (k : Nat) : a (i+k) = a (j+k) := by
      induction k with
      | zero => exact ij
      | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, next, next, ih]
    have jc : j < c := List.mem_range.mp hj
    have ee := lift (c-j)
    rw [Nat.add_sub_of_le (Nat.le_of_lt jc), last] at ee
    exact least _ (by omega) (by omega) ee
  have hsub : (List.range c).map idx ⊆ eligible d := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
    obtain ⟨odd,lt,unit⟩ := good i
    refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, beq_iff_eq.mpr ?_⟩
    · unfold idx; omega
    · rw [show 2 * idx i + 1 = a i by unfold idx; omega]
      exact unit
  simpa using unique.length_le_of_subset hsub

private theorem maximal {d c : Nat} (hd : 1 < d) (ho : d % 2 = 1)
    (bound : c ≤ (eligible d).length) (eq : d-1 = 2*c) (p : Nat) (hp : p ∣ d) :
    p = 1 ∨ p = d := by
  have le := Nat.le_of_dvd (by omega : 0 < d) hp
  have odd : p % 2 = 1 := by
    apply Classical.byContradiction
    intro bad
    have hp2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hp2 hp)
    omega
  by_cases h : p = d
  · exact .inr h
  left
  have mem : p/2 ∈ eligible d := by
    apply Classical.byContradiction
    intro hn
    have nd : (p/2 :: eligible d).Nodup :=
      List.nodup_cons.mpr ⟨hn,List.Pairwise.filter _ List.nodup_range⟩
    have len := nd.length_le_of_subset (l₂ := List.range (d/2)) (by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact List.mem_range.mpr (by omega)
      · exact (List.mem_filter.mp hi).1)
    rw [List.length_cons, List.length_range] at len
    omega
  have unit := beq_iff_eq.mp (List.mem_filter.mp mem).2
  rw [show 2*(p/2)+1 = p by omega] at unit
  exact Nat.Coprime.eq_one_of_dvd unit hp

theorem OMA.solution : type_of% @OMA.S_oeis_a225913_c2.main := by
  constructor
  · intro d c hd ho cyc
    have b := bounded hd cyc
    exact ⟨b, maximal hd ho b⟩
  · intro n c hn odd cyc
    have hd : 1 < 2*n-1 := by omega
    have b := bounded hd cyc
    refine ⟨b, ?_⟩
    intro h
    obtain ⟨oc,k,e⟩ := odd
    cases k with
    | zero => simp at e; omega
    | succ k =>
      cases k with
      | zero => simp at e; omega
      | succ k =>
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_comm (2^k) 2,
          Nat.mul_assoc, Nat.mul_assoc] at e
        omega
