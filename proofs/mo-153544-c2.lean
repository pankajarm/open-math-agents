import OMAStatements.S_mo_153544_c2
import Mathlib.Init

open OMA.S_mo_153544_c2

private theorem shift (d : Nat) (f : Seq) (n : Nat) :
    delta d (fun k => f (k+1)) n = delta d f (n+1) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => exact ih (diff f)

private theorem coeff (d : Nat) (h : Seq) (n : Nat) :
    delta d (series d h) n = h (n+d) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    have eq : diff (series (d+1) h) = fun k => series d h (k+1) := by
      funext k
      simp [diff, series, accumulate] <;> omega
    rw [delta, eq, shift, ih]
    congr 1
    omega

private theorem uniqueTail (d N : Nat) (P Q : Seq)
    (hp : lowDegree d N P) (hq : lowDegree d N Q)
    (hi : ∀ i, N ≤ i → i < N+d → P i = Q i) :
    ∀ n, N ≤ n → P n = Q n := by
  induction d generalizing P Q with
  | zero =>
    intro n hn
    exact (hp n hn).trans (hq n hn).symm
  | succ d ih =>
    have next : ∀ n, N ≤ n → diff P n = diff Q n := by
      apply ih (diff P) (diff Q) hp hq
      intro i lo hi'
      unfold diff
      rw [hi i lo (by omega), hi (i+1) (by omega) (by omega)]
    intro n hn
    induction n with
    | zero => exact hi 0 hn (by omega)
    | succ n ih' =>
      by_cases h : n < N
      · exact hi (n+1) hn (by omega)
      · have he := next n (by omega)
        have prev := ih' (by omega)
        unfold diff at he
        omega

theorem OMA.solution : type_of% @OMA.S_mo_153544_c2.main := by
  intro d N h
  have criterion : lowDegree d N (series d h) ↔ ∀ j, N+d ≤ j → h j = 0 := by
    constructor
    · intro hyp j hj
      have e := hyp (j-d) (by omega)
      rw [coeff, Nat.sub_add_cancel (by omega)] at e
      exact e
    · intro hyp n hn
      rw [coeff]
      exact hyp _ (by omega)
  exact ⟨criterion, fun hyp P hp => uniqueTail d N P _ hp (criterion.mpr hyp)⟩
