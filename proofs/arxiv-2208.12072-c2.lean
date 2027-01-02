import OMAStatements.S_arxiv_2208_12072_c2
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2208_12072_c2

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12072_c2.main := by
  intro R _ _ π a b nz
  have inject : Function.Injective (restrict π a b) := by
    intro f g eq
    funext i
    exact mul_left_cancel₀ (pow_ne_zero _ nz) (congrFun eq i)
  have comp (f : ℤ → R) : restrict π a 0 (restrict π 0 b f) = restrict π a b f ∧
      restrict π 0 b (restrict π a 0 f) = restrict π a b f := by
    constructor <;> funext i <;> simp [restrict,scale,pow_add,mul_assoc,mul_left_comm]
  have pos (i : ℤ) (hi : 0 ≤ i) (f : ℤ → R) : restrict π a 0 f i = f i := by
    simp [restrict,scale,show (-i).toNat = 0 by omega]
  have neg (i : ℤ) (hi : i < 0) (f : ℤ → R) : restrict π 0 b f i = f i := by
    simp [restrict,scale,show i.toNat = 0 by omega]
  refine ⟨?_,inject,comp,?_,?_⟩
  · intro i j
    have m : (-i).toNat + (-j).toNat = pairs i j + (-(i+j)).toNat := by
      unfold pairs
      omega
    have p : i.toNat + j.toNat = pairs i j + (i+j).toNat := by
      unfold pairs
      omega
    unfold scale
    rw [← pow_add, ← pow_mul, ← pow_add]
    apply congrArg (π ^ ·)
    calc
      _ = a*((-i).toNat + (-j).toNat) + b*(i.toNat + j.toNat) := by ring
      _ = _ := by rw [m,p]; ring
  · rintro u v ⟨m,hm⟩ ⟨n,hn⟩
    constructor
    · intro hz
      have eq : restrict π a 0 u = restrict π 0 b v := by
        funext i
        exact sub_eq_zero.mp (congrFun hz i)
      let f := fun i => if i < 0 then u i else v i
      have left : u = restrict π 0 b f := by
        funext i
        by_cases hi : i < 0
        · rw [neg i hi, show f i = u i by simp [f,hi]]
        · rw [← pos i (by omega) u, eq]
          simp [restrict,f,hi]
      refine ⟨f,⟨⟨m+n,?_⟩,left,?_⟩,?_⟩
      · intro i out
        simp [f,hm i (by omega),hn i (by omega)]
      · funext i
        by_cases hi : i < 0
        · rw [← neg i hi v, ← eq]
          simp [restrict,f,hi]
        · rw [pos i (by omega)]
          simp [f,hi]
      · rintro g ⟨_,ug,_⟩
        apply inject
        rw [← (comp g).1, ← (comp f).1, ← left, ← ug]
    · rintro ⟨f,⟨_,rfl,rfl⟩,_⟩
      funext i
      unfold diff
      rw [(comp f).1,(comp f).2,sub_self]
      rfl
  · rintro w ⟨n,h⟩
    refine ⟨fun i => if i < 0 then 0 else w i,
      fun i => if i < 0 then -w i else 0, ⟨n,?_⟩,⟨n,?_⟩,?_⟩
    · intro i hi
      simp [h i hi]
    · intro i hi
      simp [h i hi]
    · funext i
      unfold diff
      by_cases hi : i < 0
      · rw [neg i hi]
        simp [restrict,hi]
      · rw [pos i (by omega)]
        simp [restrict,hi]
