import OMAStatements.S_mo_280693
import Mathlib
-- Credit: @pankajarm

namespace OMA.X240w2A

open OMA.S_mo_280693

theorem shriek_formula (C : Calculus) (d : Nat) (Y : SmoothPiece C d) (n : Int) :
    Y.shriek n = C.shift (-2 * (d : Int)) (C.twist (n - (d : Int)) Y.motive) := by
  rw [Y.projection, Y.purity, C.commute, C.twist_add]
  congr 2

theorem eff_of_le (C : Calculus) (d : Nat) (Y : SmoothPiece C d) (n : Int)
    (h : (d : Int) ≤ n) : C.eff (Y.shriek n) := by
  rw [shriek_formula]
  exact C.shift_eff _ _ (C.twist_eff _ _ (by omega) Y.effective)

theorem le_of_eff (C : Calculus) (r : Row C) (n : Int)
    (h : C.eff (r.whole.shriek n)) : (r.dim : Int) ≤ n := by
  by_contra hlt
  push Not at hlt
  rw [shriek_formula] at h
  have h1 := C.shift_eff (2 * (r.dim : Int)) _ h
  rw [C.shift_add] at h1
  have e0 : 2 * (r.dim : Int) + -2 * (r.dim : Int) = 0 := by ring
  rw [e0, C.shift_zero] at h1
  have h2 := C.negative ((r.dim : Int) - n) _ (by omega) h1
  rw [C.twist_add] at h2
  have e1 : (r.dim : Int) - n + (n - (r.dim : Int)) = 0 := by ring
  rw [e1, C.twist_zero] at h2
  have h3 : Subsingleton Int := r.degree_zero.symm.subsingleton
  exact absurd (Subsingleton.elim (0 : Int) 1) (by decide)

theorem total_iff (C : Calculus) (rows : List (Row C)) (n : Int) :
    C.eff (total C (fun r => r.whole.shriek n) rows) ↔ ∀ r ∈ rows, (r.dim : Int) ≤ n := by
  induction rows with
  | nil => simp [total, C.zero_eff]
  | cons r rs ih =>
    simp only [total, C.sum_eff, ih, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_eff C r n h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨eff_of_le C _ _ n h1, h2⟩

theorem total_inside (C : Calculus) (rows : List (Row C)) (n : Int)
    (h : ∀ r ∈ rows, (r.dim : Int) ≤ n) :
    C.eff (total C (fun r => r.inside.shriek n) rows) := by
  induction rows with
  | nil => simp [total, C.zero_eff]
  | cons r rs ih =>
    simp only [total, C.sum_eff]
    exact ⟨eff_of_le C _ _ n (h r (by simp)), ih (fun r' hr' => h r' (by simp [hr']))⟩

def modelH (E : Int) : Type := if E = 0 then Int else PUnit

def model : Calculus where
  Obj := Int
  shift := fun _ E => E
  twist := fun a E => E + a
  zero := 0
  direct := fun E F => min E F
  eff := fun E => 0 ≤ E
  H00 := modelH
  shift_zero := fun _ => rfl
  shift_add := fun _ _ _ => rfl
  twist_zero := fun E => by simp
  twist_add := fun a b E => by show E + b + a = E + (a + b); ring
  commute := fun _ _ _ => rfl
  zero_eff := le_refl 0
  sum_eff := fun E F => le_min_iff
  shift_eff := fun _ _ h => h
  twist_eff := fun m E hm hE => by show (0:Int) ≤ E + m; have : (0:Int) ≤ E := hE; omega
  negative := fun m E hm hE => by
    have : E + m ≠ 0 := by omega
    show Subsingleton (modelH (E + m))
    unfold modelH
    rw [if_neg this]
    infer_instance

def modelRow (d : Nat) : Row model where
  dim := d
  whole :=
    { motive := (0 : Int)
      shriek := fun n => ((0 : Int) + -(d : Int)) + n
      effective := le_refl (0 : Int)
      purity := by simp [model]
      projection := fun n => by simp [model] }
  inside :=
    { motive := (0 : Int)
      shriek := fun n => ((0 : Int) + -(d : Int)) + n
      effective := le_refl (0 : Int)
      purity := by simp [model]
      projection := fun n => by simp [model] }
  degree_zero := by
    show modelH 0 ≃ Int
    unfold modelH
    rw [if_pos rfl]

end OMA.X240w2A

open OMA.X240w2A in
theorem OMA.solution : type_of% @OMA.S_mo_280693.main :=
  ⟨shriek_formula, fun C rows n => ⟨total_iff C rows n, fun h =>
    total_inside C rows n ((total_iff C rows n).1 h)⟩,
    ⟨model, fun d => ⟨modelRow d, rfl⟩⟩⟩
