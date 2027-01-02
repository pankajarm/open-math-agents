import OMAStatements.S_mo_160141_c2
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_160141_c2

private theorem expand {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {c : K} {X : Module.End K M} {S : ℕ → Module.End K M}
    (h : Strat c X S) (n : ℕ) : S n = S 1 ^ n := by
  induction n with
  | zero => rw [pow_zero, h.1]
  | succ n ih => rw [h.2.1 n 1, ih, pow_succ]

theorem OMA.solution : type_of% @OMA.S_mo_160141_c2.main := by
  intro K M _ _ _ _ c X D
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      refine ⟨fun n => D ^ n, ⟨⟨pow_zero _, fun i j => pow_add D i j, ?_⟩, pow_one _⟩, ?_⟩
      · intro n m
        induction n with
        | zero => simpa using h m
        | succ n ih =>
          dsimp only at ih ⊢
          have hd : D ((D ^ n) m) = (D ^ (n+1)) m := by
            rw [pow_succ', Module.End.mul_apply]
          rw [pow_succ' D (n+1), Module.End.mul_apply, ih, map_add, h,
            map_smul, hd, Module.End.mul_apply,
            Nat.cast_succ, add_mul ((n : K)+1) 1 c, one_mul]
          simp only [add_smul]
          abel
      · rintro S ⟨hS, hD⟩
        funext n
        rw [expand hS, hD]
    · rintro ⟨S, ⟨hS, hD⟩, _⟩ m
      simpa [hS.1, hD] using hS.2.2 0 m
  · constructor
    · intro h
      apply LinearMap.ext
      intro m
      simpa only [Module.End.mul_apply, zero_smul, add_zero] using h m
    · intro h m
      simpa only [Module.End.mul_apply, zero_smul, add_zero] using DFunLike.congr_fun h m
  · intro hc
    constructor
    · intro h m
      simp [h m, map_smul, smul_add, smul_smul, hc]
    · intro h m
      have h' := congrArg (fun x : M => c • x) (h m)
      simpa [map_smul, smul_add, smul_smul, hc] using h'
  · intro N _ _ Y S T u hS hT _
    refine ⟨?_, fun h => h 1⟩
    intro h n m
    induction n with
    | zero => simp [hS.1, hT.1]
    | succ n ih =>
      rw [Nat.add_comm n 1, hS.2.1, hT.2.1, Module.End.mul_apply, Module.End.mul_apply, h, ih]
