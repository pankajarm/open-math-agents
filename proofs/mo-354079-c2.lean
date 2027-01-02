import OMAStatements.S_mo_354079_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

open OMA.S_mo_354079_c2

variable {G K : Type} [Group G] [Fintype G] [Field K]

private theorem period354 (g : G) : ∃ n : ℕ, 0 < n ∧ g ^ n = 1 := by
  apply Classical.byContradiction
  intro no
  have neq (i j : ℕ) (lt : i < j) (eq : g ^ i = g ^ j) : False := by
    apply no
    refine ⟨j - i, by omega, ?_⟩
    have e : g ^ i * g ^ (j - i) = g ^ i * 1 := by
      rw [← pow_add, show i + (j - i) = j by omega, mul_one, eq]
    exact mul_left_cancel e
  let f : Fin (Fintype.card G + 1) → G := fun i => g ^ i.val
  apply Fintype.not_injective_of_card_lt f (by rw [Fintype.card_fin]; omega)
  intro i j h
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with l | e | l
  · exact False.elim (neq _ _ l h)
  · exact e
  · exact False.elim (neq _ _ l h.symm)

private theorem scalar354 (g : G) (a : K) (f : G → K) (x : G) (hx : f x ≠ 0)
    (h : ∀ y, f y = a * f (g * y)) : RootU a := by
  have iter (n : ℕ) : f x = a ^ n * f (g ^ n * x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        f x = a ^ n * f (g ^ n * x) := ih
        _ = a ^ n * (a * f (g * (g ^ n * x))) :=
          congrArg (fun z => a ^ n * z) (h _)
        _ = _ := by rw [pow_succ a, pow_succ' g, mul_assoc (a ^ n), mul_assoc g]
  obtain ⟨n, hn, he⟩ := period354 g
  have h1 := iter n
  rw [he, one_mul] at h1
  exact ⟨n, hn, mul_right_cancel₀ hx (h1.symm.trans (one_mul _).symm)⟩

private theorem rootMul354 {x y : K} (hx : RootU x) (hy : RootU y) : RootU (x * y) := by
  obtain ⟨m, hm, e⟩ := hx
  obtain ⟨n, hn, d⟩ := hy
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_pow, pow_mul, e, one_pow, Nat.mul_comm m n, pow_mul, d, one_pow, one_mul]

private theorem rootPow354 {x : K} (hx : RootU x) (k : ℕ) : RootU (x ^ k) := by
  obtain ⟨m, hm, e⟩ := hx
  refine ⟨m, hm, ?_⟩
  rw [← pow_mul, Nat.mul_comm, pow_mul, e, one_pow]

private theorem fib354 (ζ : K) (hz : ζ ^ 5 = 1) (hne : ζ ≠ 1) :
    let μ := 1 + ζ + ζ ^ 4
    let ν := 1 + ζ ^ 2 + ζ ^ 3
    μ ^ 2 = μ + 1 ∧ ν ^ 2 = ν + 1 ∧ μ ≠ ν := by
  intro μ ν
  have cycl : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    have h : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 0 := by
      calc
        _ = ζ ^ 5 - 1 := by ring
        _ = 0 := by rw [hz, sub_self]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have add : μ + ν = 1 := by
    calc
      _ = 1 + (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) := by unfold μ ν; ring
      _ = 1 := by rw [cycl, add_zero]
  have prod : μ * ν = -1 := by
    calc
      _ = 2 * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) - 1 + (ζ ^ 5 - 1) * (ζ + ζ ^ 2) := by
        unfold μ ν
        ring
      _ = -1 := by rw [cycl, hz]; ring
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = μ * (μ + ν) - μ * ν := by ring
      _ = μ + 1 := by rw [add, prod]; ring
  · calc
      _ = ν * (μ + ν) - μ * ν := by ring
      _ = ν + 1 := by rw [add, prod]; ring
  · have h0 : ζ ≠ 0 := by
      intro e
      rw [e] at hz
      simp at hz
    have h2 : 1 ≠ ζ ^ 2 := by
      intro e
      apply hne
      calc
        ζ = ζ * (ζ ^ 2) ^ 2 := by rw [← e, one_pow, mul_one]
        _ = ζ ^ 5 := by ring
        _ = 1 := hz
    intro e
    apply mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr (Ne.symm hne))) (sub_ne_zero.mpr h2)
    calc
      _ = μ - ν := by unfold μ ν; ring
      _ = 0 := by rw [e, sub_self]

theorem OMA.solution : type_of% @OMA.S_mo_354079_c2.main := by
  intro G K _ _ _ ζ hz hne
  constructor
  · classical
    intro g h ne
    let f : G → Bool → K := fun x _ => if x = 1 then 1 else 0
    refine ⟨f, ?_⟩
    intro e
    have eq := congrFun (congrFun e (g * h)) false
    have hn : g⁻¹ * (h⁻¹ * (g * h)) ≠ 1 := by
      intro he
      rw [inv_mul_eq_iff_eq_mul, mul_one, inv_mul_eq_iff_eq_mul] at he
      exact ne he
    simp only [fusion, Bool.false_eq_true, ↓reduceIte, inv_mul_cancel_left, inv_mul_cancel,
      f, if_pos rfl, if_neg hn] at eq
    exact one_ne_zero eq
  intro g t a ev
  obtain ⟨f, ⟨x, b, hx⟩, hf⟩ := ev
  cases t with
  | false =>
    left
    apply scalar354 g a (fun y => f y b) x hx
    intro y
    simpa [fusion] using hf (g * y) b
  | true =>
    right
    have h0 (y : G) : f y true = a * f (g * y) false := by
      simpa [fusion] using hf (g * y) false
    have h1 (y : G) : f y false + f y true = a * f (g * y) true := by
      simpa [fusion] using hf (g * y) true
    let μ := 1 + ζ + ζ ^ 4
    let ν := 1 + ζ ^ 2 + ζ ^ 3
    have hmn : μ ^ 2 = μ + 1 ∧ ν ^ 2 = ν + 1 ∧ μ ≠ ν := fib354 ζ hz hne
    obtain ⟨hm, hn, hdiff⟩ := hmn
    let D : K → G → K := fun c y => f y false + c * f y true
    have splitD : D μ x ≠ 0 ∨ D ν x ≠ 0 := by
      by_cases he : D μ x = 0
      · right
        intro he'
        have hprod : (μ - ν) * f x true = 0 := by
          calc
            _ = D μ x - D ν x := by unfold D; ring
            _ = 0 := by rw [he, he', sub_self]
        have ht := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hdiff)
        have hh : f x false = 0 := by simpa [D, ht] using he
        apply hx
        cases b
        · exact hh
        · exact ht
      · exact Or.inl he
    have scalarFactor (c : K) (hc : c ^ 2 = c + 1) (hd : D c x ≠ 0) :
        ∃ r, RootU r ∧ a = r * c := by
      let r := a * (c - 1)
      have hi : c * (c - 1) = 1 := by
        calc
          _ = c ^ 2 - c := by ring
          _ = 1 := by rw [hc]; ring
      have hc0 : c ≠ 0 := by
        intro he
        rw [he, zero_mul] at hi
        exact zero_ne_one hi
      have ha : a = r * c := by
        calc
          _ = a * (c * (c - 1)) := by rw [hi, mul_one]
          _ = r * c := by unfold r; ring
      refine ⟨r, ?_, ha⟩
      apply scalar354 g r (D c) x hd
      intro y
      apply mul_left_cancel₀ hc0
      calc
        c * D c y = c ^ 2 * f y true + c * f y false := by unfold D; ring
        _ = f y true + c * (f y false + f y true) := by rw [hc]; ring
        _ = a * D c (g * y) := by unfold D; rw [h1 y, h0 y]; ring
        _ = c * (r * D c (g * y)) := by rw [ha]; ring
    have hz' : RootU ζ := ⟨5, by decide, hz⟩
    rcases splitD with d | d
    · obtain ⟨r, hr, e⟩ := scalarFactor μ hm d
      refine ⟨r, r * ζ, r * ζ ^ 4, hr, rootMul354 hr hz',
        rootMul354 hr (rootPow354 hz' 4), ?_⟩
      rw [e]
      unfold μ
      ring
    · obtain ⟨r, hr, e⟩ := scalarFactor ν hn d
      refine ⟨r, r * ζ ^ 2, r * ζ ^ 3, hr, rootMul354 hr (rootPow354 hz' 2),
        rootMul354 hr (rootPow354 hz' 3), ?_⟩
      rw [e]
      unfold ν
      ring
