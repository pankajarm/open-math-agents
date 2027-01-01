import OMAStatements.S_mo_137906_c2
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_137906_c2

variable {K : Type} [Field K]

private theorem onBasis (a : Nat → Nat → K) (i j n : Nat) :
    row a (basis j) i n = if j < n then a i j else 0 := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row,ih]
    by_cases he : n = j
    · subst n
      simp [basis]
    · have he' : j < n+1 ↔ j < n := by omega
      simp [basis,he,he']

private theorem basisMem (S : Nat → Prop) (j : Nat) (hj : S j) :
    supported S (basis j : Nat → K) := by
  intro i hi
  unfold basis
  exact if_neg (fun e : i = j => hi (e.symm ▸ hj))

private theorem outside (a : Nat → Nat → K) (j i : Nat) (h : ¬Reaches a j i)
    (x : Nat → K) (hx : supported (Reaches a j) x) (n : Nat) : row a x i n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [row,ih]
    by_cases he : a i n = 0
    · simp [he]
    · have hn : ¬Reaches a j n := fun ht => h (.step ht he)
      simp [hx n hn]

theorem OMA.solution : type_of% @OMA.S_mo_137906_c2.main := by
  intro K _ H a r hb hu ha
  constructor
  · rintro ⟨S,⟨x,_,hx,hn⟩,⟨y,_,hy⟩,hinv⟩
    have hex : ∃ j, S j := by
      apply Classical.byContradiction
      intro hem
      exact hn (funext fun j => hx j (fun h => hem ⟨j,h⟩))
    have hout : ∃ i, ¬S i := by
      apply Classical.byContradiction
      intro hem
      exact hy (fun i h => False.elim (hem ⟨i,h⟩))
    obtain ⟨j,hj⟩ := hex
    obtain ⟨i,hi⟩ := hout
    refine ⟨j,i,fun reach => hi ?_⟩
    clear hi
    induction reach with
    | start => exact hj
    | @step k i _ he ih =>
      have hh := (hinv _ (hu k) (basisMem S k ih)).2
      apply Classical.byContradiction
      intro h
      have hz := hh i h
      unfold act at hz
      rw [onBasis,if_pos (Nat.lt_succ_of_le (hb i k he).2)] at hz
      exact he hz
  · rintro ⟨j,i,h⟩
    refine ⟨Reaches a j,⟨basis j,hu j,basisMem _ _ .start,?_⟩,⟨basis i,hu i,?_⟩,?_⟩
    · intro he
      have := congrFun he j
      simp [basis] at this
    · intro he
      have := he i h
      simp [basis] at this
    · intro x hx hs
      exact ⟨ha x hx,fun k hk => outside a j k hk x hs _⟩
