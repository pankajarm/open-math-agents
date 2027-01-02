import OMAStatements.S_arxiv_2204_04976_c2
import Mathlib.Algebra.Ring.Defs
import Mathlib.Logic.ExistsUnique

open OMA.S_arxiv_2204_04976_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_04976_c2.main := by
  intro R _ H q s hq one mul shift reg
  have chart (n : Nat) (x : R) (hx : H (n*q) x) : ∃! a, H 0 a ∧ x = a*s^n := by
    induction n generalizing x with
    | zero =>
      rw [Nat.zero_mul] at hx
      refine ⟨x,⟨hx,by simp⟩,?_⟩
      intro y hy
      simpa using hy.2.symm
    | succ n ih =>
      rw [Nat.succ_mul] at hx
      obtain ⟨y,hy,eq⟩ := (shift _ _).mp hx
      obtain ⟨a,⟨ha,e⟩,uniq⟩ := ih y hy
      refine ⟨a,⟨ha,?_⟩,?_⟩
      · rw [eq,e,pow_succ,mul_assoc]
      · rintro b ⟨hb,f⟩
        rw [eq,pow_succ,←mul_assoc] at f
        exact uniq b ⟨hb,reg _ _ f⟩
  have power (n : Nat) (x) (hx : H n x) (k : Nat) : H (n*k) (x^k) := by
    induction k with
    | zero => simpa using one
    | succ k ih =>
      rw [Nat.mul_succ,pow_succ]
      exact mul _ _ _ _ ih hx
  refine ⟨chart,?_⟩
  intro P prime existsPt
  obtain ⟨n,x,hn,hx,nx⟩ := existsPt
  have posPow (k : Nat) (hk : 0 < k) (y : R) : P (y^k) ↔ P y := by
    cases k with
    | zero => omega
    | succ k =>
      clear hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, prime, ih, or_self]
  have avoid : ¬ P s := by
    intro hs
    obtain ⟨a,⟨_,e⟩,_⟩ := chart n _ (power n x hx q)
    apply nx
    apply (posPow q hq x).mp
    rw [e,prime]
    exact Or.inr ((posPow n hn s).mpr hs)
  have noOne : ¬ P 1 := by
    intro hp
    have : P (x*1) := (prime x 1).mpr (Or.inr hp)
    exact nx (by simpa using this)
  refine ⟨avoid,?_⟩
  intro m y hy
  obtain ⟨a,⟨ha,e⟩,_⟩ := chart m _ (power m y hy q)
  have never : ¬ P (s^m) := by
    by_cases h : m = 0
    · simpa [h] using noOne
    · exact fun h' => avoid ((posPow m (by omega) s).mp h')
  refine ⟨a,ha,e,?_⟩
  rw [← posPow q hq y,e,prime,or_iff_left never]
