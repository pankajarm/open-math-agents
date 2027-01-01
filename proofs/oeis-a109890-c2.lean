import OMAStatements.S_oeis_a109890_c2
import Mathlib.Data.Nat.Find

open OMA.S_oeis_a109890_c2

private lemma pickSpec {b : Bool} {l : List Nat} {x : Nat} (h : valid b l x) :
    valid b l (pick b l) ∧ ∀ z, valid b l z → pick b l ≤ z := by
  classical
  have e : ∃ z, valid b l z := ⟨x,h⟩
  unfold pick
  rw [dif_pos e]
  exact ⟨Nat.find_spec e, fun _ hz => Nat.find_min' e hz⟩

private lemma leSum (l : List Nat) (x : Nat) (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons y t ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h
      omega

private lemma same (t : List Nat) :
    pick true (t++[2,1]) = pick false (t++[1,2]) ∧
    valid false (t++[2,1]) (pick true (t++[2,1])) ∧
    pick true (t++[2,1]) ≤ (t++[2,1]).sum := by
  have flip (x : Nat) : valid false (t++[1,2]) x ↔ valid false (t++[2,1]) x := by
    simp [valid, or_comm]
  have ok : valid false (t++[2,1]) (t++[2,1]).sum := by
    refine ⟨?_, by simp, Or.inl (Nat.dvd_refl _)⟩
    intro e
    rcases List.mem_append.mp e with h|h
    · have he := leSum _ _ h
      simp at he
      omega
    · simp at h
  have relax (x : Nat) (h : valid false (t++[2,1]) x) : valid true (t++[2,1]) x :=
    ⟨h.1,h.2.1,Or.inl (h.2.2.resolve_right (by simp))⟩
  obtain ⟨ha,hmin⟩ := pickSpec (relax _ ok)
  obtain ⟨hb,kmin⟩ := pickSpec ((flip _).mpr ok)
  have le := hmin _ (relax _ ok)
  have better : valid false (t++[2,1]) (pick true (t++[2,1])) := by
    refine ⟨ha.1,ha.2.1, Or.inl ?_⟩
    rcases ha.2.2 with dv|⟨_,dv⟩
    · exact dv
    · have e := Nat.le_antisymm le (Nat.le_of_dvd ha.2.1 dv)
      rw [e]
      exact Nat.dvd_refl _
  exact ⟨Nat.le_antisymm (hmin _ (relax _ ((flip _).mp hb))) (kmin _ ((flip _).mpr better)),
    better,le⟩

private lemma common (n : Nat) : ∃ t : List Nat,
    hist true (n+1) = t ++ [2,1] ∧ hist false (n+1) = t ++ [1,2] := by
  induction n with
  | zero =>
    have ha : pick true [1] = 2 := by
      obtain ⟨hv,hmin⟩ := pickSpec (show valid true [1] 2 by simp [valid])
      have le := hmin 2 (by simp [valid])
      have ne : pick true [1] ≠ 1 := fun e => hv.1 (by rw [e];simp)
      have pos := hv.2.1
      omega
    have hb : pick false [2] = 1 := by
      obtain ⟨hv,hmin⟩ := pickSpec (show valid false [2] 1 by simp [valid])
      have le := hmin 1 (by simp [valid])
      have pos := hv.2.1
      omega
    refine ⟨[],?_,?_⟩
    · change pick true [1] :: [1] = [2,1]
      rw [ha]
    · change pick false [2] :: [2] = [1,2]
      rw [hb]
  | succ n ih =>
    obtain ⟨t,ha,hb⟩ := ih
    refine ⟨pick true (t++[2,1])::t,?_,?_⟩
    · rw [hist,ha,List.cons_append]
    · rw [hist,hb,List.cons_append,(same t).1]

theorem OMA.solution : type_of% @OMA.S_oeis_a109890_c2.main := by
  intro n
  obtain ⟨t,ha,hb⟩ := common n
  refine ⟨t,ha,hb,?_⟩
  rw [ha,hb]
  exact same t
