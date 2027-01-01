import OMAStatements.S_arxiv_2503_00991_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2503_00991_c2

private lemma noiseLip {a b L : ℝ} {f : Vec → ℝ}
    (hf : lip L f) (x : Vec) : lip L (fun v => f (step a b x v)) := by
  intro v w
  have eq : d2 (step a b x v) (step a b x w) = d2 v w := by
    simp only [d2,step]
    ring
  exact le_trans (hf _ _) (le_of_eq (congrArg (fun u => L * u) eq))

private lemma contract {η : Law} {a b L : ℝ} {f : Vec → ℝ}
    (hη : regularNoise η) (hl : 0 ≤ L) (hf : lip L f) :
    lip (L * (a^2+b^2)) (transition a b η f) := by
  intro x y
  apply hη L _ _ _ hl (noiseLip hf x) (noiseLip hf y)
  intro v
  have eq : d2 (step a b x v) (step a b y v) = (a^2+b^2) * d2 x y := by
    simp only [d2,step]
    ring
  have estimate := hf (step a b x v) (step a b y v)
  rwa [eq, ← mul_assoc] at estimate

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_00991_c2.main := by
  intro a b η hρ hη
  have hnon : 0 ≤ a^2+b^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have decay (μ ν : ℕ → Law) (W : ℝ) (hm : evolves a b η μ) (hn : evolves a b η ν)
      (hW : bound (μ 0) (ν 0) W) (n : ℕ) :
      bound (μ n) (ν n) ((a^2+b^2)^n * W) := by
    induction n with
    | zero => simpa using hW
    | succ n ih =>
      intro L f hl hf
      rw [hm n f L hl hf, hn n f L hl hf]
      apply le_trans (ih _ _ (mul_nonneg hl hnon) (contract hη hl hf))
      exact le_of_eq (by ring)
  refine ⟨decay, ?_⟩
  intro μ ν W hm hn hw hW least
  have he : bound μ ν ((a^2+b^2) * W) := by
    simpa using decay (fun _ => μ) (fun _ => ν) W hm hn hW 1
  have hz : W = 0 := by
    have hl := least _ (mul_nonneg hnon hw) he
    by_contra h
    exact hl.not_gt (mul_lt_of_lt_one_left (lt_of_le_of_ne hw (Ne.symm h)) hρ)
  refine ⟨hz, ?_⟩
  intro L f hl hf
  have ht := hW L f hl hf
  rw [hz,mul_zero] at ht
  nlinarith
