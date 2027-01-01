import OMAStatements.S_oeis_a089337_c2
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

open OMA.S_oeis_a089337_c2

private lemma maximumBound (l : List Nat) :
    ∃ b, ∀ x : Nat, x ∈ l → x ≤ b := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons y l ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+y, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := hb x h
      omega

private lemma append (l r : List Nat) :
    value (l++r) = value l + 10^l.length * value r := by
  induction l with
  | nil => simp [value]
  | cons x l ih =>
    rw [List.cons_append, value, value, ih, List.length_cons, Nat.pow_succ]
    ring

private lemma zeros (k : Nat) : value (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, value, ih]

private lemma large {x : Nat} (h : pal x) (b : Nat) :
    ∃ y, b < y ∧ pal y ∧ x ∣ y := by
  obtain ⟨l,rev,bounds,⟨d,t,eq,hd⟩,v⟩ := h
  have pos : 0 < x := by rw [← v,eq,value]; omega
  let ds := l ++ (List.replicate b 0 ++ l)
  have f : value ds = x + 10^l.length * (10^b * x) := by
    unfold ds
    rw [append,append,zeros, List.length_replicate,v, Nat.zero_add]
  refine ⟨value ds, ?_, ⟨ds,?_,?_,?_,rfl⟩,?_⟩
  · have h1 : b < 10^b := Nat.lt_pow_self (by decide)
    have h2 := Nat.le_mul_of_pos_right (10^b) pos
    have h3 := Nat.le_mul_of_pos_left (10^b*x) (show 0 < 10^l.length from
      Nat.pow_pos_iff.mpr (Or.inl (by decide)))
    omega
  · simp [ds, List.reverse_append, rev, List.append_assoc]
  · intro i hi
    simp only [ds, List.mem_append] at hi
    rcases hi with a | a | a
    · exact bounds i a
    · have : i = 0 := (List.mem_replicate.mp a).2
      omega
    · exact bounds i a
  · exact ⟨d, t ++ (List.replicate b 0 ++ l), by unfold ds; rw [eq]; rfl, hd⟩
  · rw [f]
    exact ⟨1 + 10^l.length * 10^b, by ring⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a089337_c2.main := by
  classical
  intro x h
  refine ⟨large h, ?_⟩
  intro l
  have ex : ∃ y, eligible x l y := by
    by_cases hd : ∃ d, unused l d ∧ d ∣ x
    · obtain ⟨d,hd,dx⟩ := hd
      exact ⟨d,hd,Or.inl dx⟩
    · obtain ⟨b,hb⟩ := maximumBound l
      obtain ⟨y,gt,hy,xy⟩ := large h b
      exact ⟨y,⟨hy,fun mem => (Nat.not_le.mpr gt) (hb y mem)⟩,Or.inr ⟨xy,hd⟩⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ hz => Nat.find_min' ex hz⟩
