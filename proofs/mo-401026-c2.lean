import OMAStatements.S_mo_401026_c2
import Mathlib.Init

open OMA.S_mo_401026_c2

private theorem cancelSphere (d : Nat) (hd : 0 < d)
    (f g : Nat → Nat) (eq : timesSphere d f = timesSphere d g) : f = g := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h := congrFun eq n
    unfold timesSphere at h
    by_cases hdn : d ≤ n
    · simp only [if_pos hdn, ih (n-d) (by omega)] at h
      omega
    · simpa [hdn] using h

private theorem before (b : Nat → Nat) (xs : List Nat)
    (n m : Nat) (ord : Ordered m xs) (lt : n < m) :
    profile b xs n = b n := by
  induction xs generalizing m with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨hd,hs⟩ := ord
    have h : n < d := by omega
    simp [profile, timesSphere, (show ¬ d ≤ n by omega), ih d hs h]

private theorem increase (b : Nat → Nat) (hb : 0 < b 0)
    (d : Nat) (ds : List Nat) : b d < profile b (d::ds) d := by
  have ge (xs : List Nat) (j : Nat) : b j ≤ profile b xs j := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons k ks ih =>
      exact Nat.le_trans ih (Nat.le_add_right _ _)
  simp only [profile, timesSphere, if_pos (Nat.le_refl d), Nat.sub_self]
  have geD := ge ds d
  have := ge ds 0
  omega

private theorem identify (b : Nat → Nat) (hb : 0 < b 0) (xs ys : List Nat)
    (m : Nat) (hm : 0 < m) (hx : Ordered m xs) (hy : Ordered m ys)
    (eq : profile b xs = profile b ys) : xs = ys := by
  induction xs generalizing ys m with
  | nil =>
    cases ys with
    | nil => rfl
    | cons e es =>
      have he := increase b hb e es
      rw [← eq] at he
      exact (Nat.lt_irrefl _ he).elim
  | cons d ds ih =>
    cases ys with
    | nil =>
      have hd := increase b hb d ds
      rw [eq] at hd
      exact (Nat.lt_irrefl _ hd).elim
    | cons e es =>
      obtain ⟨hd,hds⟩ := hx
      obtain ⟨he,hes⟩ := hy
      have hde : d = e := by
        rcases Nat.lt_trichotomy d e with lt | h | gt
        · have h := increase b hb d ds
          rw [eq, before b (e::es) d e ⟨Nat.le_refl _,hes⟩ lt] at h
          omega
        · exact h
        · have h := increase b hb e es
          rw [← eq, before b (d::ds) e d ⟨Nat.le_refl _,hds⟩ gt] at h
          omega
      subst e
      have hp : 0 < d := by omega
      exact congrArg (List.cons d) (ih es d hp hds hes
        (cancelSphere d hp (profile b ds) (profile b es) eq))

theorem OMA.solution : type_of% @OMA.S_mo_401026_c2.main := by
  intro b hb xs ys hx hy eq
  exact identify b hb xs ys 1 (by decide) hx hy eq
