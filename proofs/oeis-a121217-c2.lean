import OMAStatements.S_oeis_a121217_c2
import Mathlib.Data.Nat.Find
import Mathlib.Logic.ExistsUnique

open OMA.S_oeis_a121217_c2

private lemma bound (n : Nat) : ∃ t, ∀ i, i ≤ n → a i ≤ t := by
  induction n with
  | zero =>
    refine ⟨a 0, ?_⟩
    intro i hi
    have e : i = 0 := by omega
    rw [e]
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+a (n+1), ?_⟩
    intro i hi
    by_cases he : i = n+1
    · rw [he]
      omega
    · have := hb i (by omega)
      omega

private lemma pickOK {i : Nat} (pos : 0 < i) (hi : 1 < a i) :
    eligible i (prev i a) (a (i+2)) ∧ ∀ x, eligible i (prev i a) x → a (i+2) ≤ x := by
  classical
  obtain ⟨b,hb⟩ := bound (i+2)
  have e : ∃ x, eligible i (prev i a) x := by
    have big : b+2 ≤ a i * (b+2) := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨a i * (b+2),by omega,?_,a i,hi,Nat.dvd_refl _,Nat.dvd_mul_right _ _⟩
    intro j
    change a j.val ≠ _
    have := hb j.val (by omega)
    omega
  have eq : a (i+2) = pick i (prev i a) := by
    cases i with
    | zero => omega
    | succ k => rw [a]; rfl
  rw [eq]
  unfold pick
  rw [dif_pos e]
  exact ⟨Nat.find_spec e, fun _ h => Nat.find_min' e h⟩

private lemma large (n : Nat) (hn : 0 < n) : 1 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 => rw [a]; decide
    | 2 => rw [a]; decide
    | k+3 => exact (pickOK (i:=k+1) (by omega) (ih (k+1) (by omega) (by omega))).1.1

private lemma spec (i : Nat) (h : 0 < i) :
    eligible i (prev i a) (a (i+2)) ∧ ∀ x, eligible i (prev i a) x → a (i+2) ≤ x := pickOK h (large i h)

private lemma noRepeat {i j : Nat} (h : i < j) : a i ≠ a j := by
  match j with
  | 0 => omega
  | 1 =>
    have e : i = 0 := by omega
    rw [e,a,a]
    decide
  | 2 =>
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl <;> rw [a,a] <;> decide
  | k+3 => exact (spec (k+1) (by omega)).1.2.1 ⟨i,h⟩

private lemma inj : Function.Injective a := by
  intro i j eq
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact (noRepeat h eq).elim
  · exact h
  · exact (noRepeat h eq.symm).elim

private lemma pos (i : Nat) : 0 < a i := by
  cases i with
  | zero => rw [a]; decide
  | succ j => exact Nat.lt_trans (by decide : 0 < 1) (large _ (by omega))

private lemma high (b : Nat) : ∃ N, ∀ i, N ≤ i → b < a i := by
  induction b with
  | zero => exact ⟨0,fun i _ => pos i⟩
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases ex : ∃ j, a j = b+1
    · obtain ⟨j,hj⟩ := ex
      refine ⟨N+j+1, ?_⟩
      intro i hi
      have := hN i (by omega)
      have neq : a i ≠ b+1 := by
        intro e
        have he := inj (e.trans hj.symm)
        omega
      omega
    · refine ⟨N, ?_⟩
      intro i hi
      have := hN i hi
      have ne : a i ≠ b+1 := fun e => ex ⟨i,e⟩
      omega

private lemma avoids {m d : Nat} (hm : 1 < m) (miss : ∀ i, a i ≠ m)
    (hd : 1 < d) (dv : d ∣ m) : ∃ N, ∀ i, N ≤ i → ¬d ∣ a i := by
  obtain ⟨N,hN⟩ := high m
  refine ⟨N+1, ?_⟩
  intro i hi dd
  have le := (spec i (by omega)).2 m
    ⟨hm,fun j => miss j.val,d,hd,dd,dv⟩
  have := hN (i+2) (by omega)
  omega

private lemma finiteMultiples {m : Nat} (hm : 1 < m) (miss : ∀ i, a i ≠ m)
    (d : Nat) (hd : 1 < d) : ∃ N, ∀ i, N ≤ i → ¬d ∣ a i := by
  obtain ⟨N,hN⟩ := avoids hm miss hm (Nat.dvd_refl _)
  obtain ⟨t,ht⟩ := bound N
  let x := d * (m*(t+2))
  have h1 : t+2 ≤ m*(t+2) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : m*(t+2) ≤ x := Nat.le_mul_of_pos_left _ (by omega)
  have skip : ∀ i, a i ≠ x := by
    intro i eq
    by_cases h : i ≤ N
    · have := ht i h
      omega
    · apply hN i (by omega)
      rw [eq]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right m _) d
  exact avoids (by omega : 1 < x) skip hd (Nat.dvd_mul_right d _)

private lemma cutoff {m : Nat} (hm : 1 < m) (miss : ∀ i, a i ≠ m)
    (b : Nat) : ∃ N, ∀ i, N ≤ i → ∀ d, 1 < d → d ≤ b → ¬d ∣ a i := by
  induction b with
  | zero => exact ⟨0, by intros; omega⟩
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases e : 1 < b+1
    · obtain ⟨K,hK⟩ := finiteMultiples hm miss _ e
      refine ⟨N+K,?_⟩
      intro i hi d hd le
      by_cases de : d = b+1
      · subst d
        exact hK i (by omega)
      · exact hN i (by omega) d hd (by omega)
    · exact ⟨0,by intros; omega⟩

private lemma hits (m : Nat) (posm : 0 < m) : ∃ i, a i = m := by
  classical
  by_contra nope
  have miss : ∀ i, a i ≠ m := fun i e => nope ⟨i,e⟩
  have hm : 1 < m := by
    have h := miss 0
    rw [a] at h
    omega
  obtain ⟨N,hN⟩ := finiteMultiples hm miss 2 (by decide)
  obtain ⟨t,ht⟩ := bound N
  obtain ⟨L,hL⟩ := cutoff hm miss t
  let start := L+N+1
  have ex : ∃ x, ∃ i, start ≤ i ∧ a i = x := ⟨a start,start,by omega,rfl⟩
  obtain ⟨i,hi,eq⟩ := Nat.find_spec ex
  have low : a i ≤ a (i+2) := by
    rw [eq]
    exact Nat.find_min' ex ⟨i+2,by omega,rfl⟩
  unfold start at hi
  obtain ⟨d,hd,di,ds⟩ := (spec i (by omega)).1.2.2
  change d ∣ a i at di
  have big : t < d := Nat.lt_of_not_le (fun h => hL i (by omega) d hd h di)
  have free : ∀ j, a j ≠ d*2 := by
    intro j h
    by_cases cmp : j ≤ N
    · have := ht j cmp
      omega
    · exact hN j (by omega) (by rw [h];exact Nat.dvd_mul_left _ _)
  have le := (spec i (by omega)).2 (d*2)
    ⟨by omega,fun j => free j.val,d,hd,di,Nat.dvd_mul_right _ _⟩
  have lt : d < a (i+2) := by
    have := Nat.le_of_dvd (pos i) di
    have ne := noRepeat (by omega : i < i+2)
    omega
  have below : a (i+2) < d*2 := by
    have := free (i+2)
    omega
  obtain ⟨r,hr⟩ := ds
  have r1 : 1 < r := Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_one, ← hr];exact lt : d*1 < d*r)
  have r2 : r < 2 := Nat.lt_of_mul_lt_mul_left (by rw [← hr];exact below : d*r < d*2)
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a121217_c2.main := by
  refine ⟨spec,pos,?_⟩
  intro m hm
  obtain ⟨i,hi⟩ := hits m hm
  exact ⟨i,hi,fun j hj => inj (hj.trans hi.symm)⟩
