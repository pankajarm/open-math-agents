import OMAStatements.S_oeis_a392688_c2
import Mathlib.Init

open OMA.S_oeis_a392688_c2

private theorem uniqueDigits (ds es : List Nat) (hl : ds.length = es.length)
    (hd : valid ds) (he : valid es) (h : value ds = value es) : ds = es := by
  induction ds generalizing es with
  | nil => simpa using hl.symm
  | cons d ds ih =>
    cases es with
    | nil => simp at hl
    | cons e es =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [valid] at hd he
      rw [value,value] at h
      have hdigit : d = e := by omega
      have htail := ih es hl hd.2 he.2 (by omega)
      rw [hdigit,htail]

private theorem digit (i : Nat) (ds : List Nat) (hd : valid ds) :
    (value ds / 10^i) % 10 = ds.getD i 0 := by
  induction i generalizing ds with
  | zero =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      rw [valid] at hd
      change ((d + 10*value ds)/1)%10 = d
      omega
  | succ i ih =>
    cases ds with
    | nil => simp [value,List.getD]
    | cons d ds =>
      rw [valid] at hd
      rw [value,Nat.pow_succ,Nat.mul_comm (10^i) 10,← Nat.div_div_eq_div_mul]
      rw [show (d+10*value ds)/10 = value ds by omega]
      simpa [List.getD] using ih ds hd.2

private theorem residues :
    ([2,3,5,7,11,13,17,19] : List Nat).all
      (fun p => (List.range p).all (fun x => (x^2+x+number)%p != 0)) = true := by
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a392688_c2.main := by
  have hval : value decimal.reverse = number := by decide
  have hgood : valid decimal.reverse := by
    simp [decimal,valid]
  refine ⟨?_,?_,?_⟩
  · intro ds hl hd
    constructor
    · intro he
      have hlen : ds.reverse.length = decimal.reverse.length := by
        simp [decimal,hl]
      have hu := uniqueDigits _ _ hlen hd hgood (he.trans hval.symm)
      simpa using congrArg List.reverse hu
    · intro he
      rw [he,hval]
  · intro i
    rw [← hval]
    exact digit i _ hgood
  · intro p hp x hx
    have pp : 0 < p := by simp at hp; omega
    have t := List.all_eq_true.mp residues p hp
    have h := List.all_eq_true.mp t (x%p) (List.mem_range.mpr (Nat.mod_lt x pp))
    have h0 := Nat.mod_eq_zero_of_dvd hx
    simp only [Nat.pow_two,Nat.add_mod,Nat.mul_mod,Nat.mod_mod] at h0 h
    simp at h0 h
    exact h h0
