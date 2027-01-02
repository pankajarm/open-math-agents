import OMAStatements.S_mo_457896_c2
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Tactic.Choose

open OMA.S_mo_457896_c2

theorem OMA.solution : type_of% @OMA.S_mo_457896_c2.main := by
  intro K k A rA sA aA C B rC sC aC rB sB aB i j f step liftF
  choose u hu he using step
  let v : ℕ → B := fun n => Nat.rec 1 (fun m p => p * u m) n
  have hv (n : ℕ) : unit (v n) := by
    induction n with
    | zero => change unit (1 : B); simp [unit]
    | succ n ih =>
      change unit (v n * u n)
      constructor
      · rw [star_mul, mul_assoc, ← mul_assoc (star (v n)), ih.1, one_mul, (hu n).1]
      · rw [star_mul, mul_assoc, ← mul_assoc (u n), (hu n).2, one_mul, ih.2]
  let g : ∀ n, A n →⋆ₐ[K] B := fun n =>
    { toFun := fun x => v n * f n x * star (v n)
      map_zero' := by simp
      map_one' := by simp [(hv n).2]
      map_add' := by intros; simp [mul_add,add_mul]
      map_mul' := by
        intro x y
        simp only [map_mul,mul_assoc]
        rw [← mul_assoc (star (v n)) (v n), (hv n).1, one_mul]
      commutes' := by
        intro c
        rw [AlgHomClass.commutes, ← Algebra.commutes c (v n), mul_assoc,
          (hv n).2, mul_one]
      map_star' := by intro x; simp [map_star,star_mul,mul_assoc] }
  have hc (n : ℕ) (x : A n) : g (n+1) (i n x) = g n x := by
    change v n * u n * f (n+1) (i n x) * star (v n * u n) =
      v n * f n x * star (v n)
    rw [← he n x, star_mul]
    simp only [mul_assoc]
  obtain ⟨F,hF⟩ := liftF g hc
  exact ⟨v,g,F,rfl,hv,fun _ _ => rfl,hc,hF⟩
