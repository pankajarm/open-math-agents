import OMAStatements.S_arxiv_2410_16075_c2
open OMA.S_arxiv_2410_16075_c2

namespace PeriodBarrier

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {k : ℕ}

private theorem rates (a : Fin 3) :
    (rate .sphere a : K) = 2 ∧ (rate .cyl3 a : K) = 2 ∧
      (rate .cyl2 a : K) = (if a = 0 then 2 else 1) := by
  by_cases ha : a = 0 <;> norm_num [rate, ha]

private theorem project (C : Form K k) (b r : Fin k → K)
    (sym : ∀ x y, gram C x y = gram C y x)
    (pos : ∀ x, 0 ≤ gram C x x) (root : gram C b b = 2) :
    gram C b r ^ 2 ≤ 2 * gram C r r := by
  let q := gram C b r / 2
  let v := fun i => r i - q * b i
  have expn (x) : gram C v x = gram C r x - q * gram C b x := by
    unfold gram pair
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp [v]; ring
  have h := pos v
  rw [expn, sym r v, expn, sym b v, expn, sym r b, root] at h
  unfold q at h
  linarith

private theorem move (C : Form K k) (b : Fin k → K) (m : Model)
    (x y r : Periods K k) (h : K) (eq : step m C h x y r) (a : Fin 3) :
    pair b (y a) - pair b (x a) =
    h * (rate m a / 2 * (pair b (x a) + pair b (y a)) + gram C b (r a)) := by
  unfold gram pair
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, eq a i]
  ring

private theorem scalar (x y a g q h : K) (ht : 0 < h)
    (eq : y - x = h * (a / 2 * (x + y) + g)) (bd : g ^ 2 ≤ 2 * q) :
    a * x ^ 2 - a * y ^ 2 ≤ h * q := by
  have h1 := congrArg (fun p : K => a * (x+y) * p) eq
  have h2 := mul_le_mul_of_nonneg_left bd ht.le
  have h3 := mul_nonneg ht.le (sq_nonneg (a * (x+y) + g))
  linarith only [h1, h2, h3]

private theorem total (m : Model) (C : Form K k) (b : Fin k → K)
    (sym : ∀ x y, gram C x y = gram C y x)
    (pos : ∀ x, 0 ≤ gram C x x) (root : gram C b b = 2)
    (z : K → Periods K k) (n : ℕ) (t : ℕ → K) (r : ℕ → Periods K k)
    (part : partition m C z n t r) :
    energy m b (z (t 0)) - energy m b (z (t n)) ≤ action C n t r := by
  induction n with
  | zero => simp [action]
  | succ n ih =>
    have prev := ih fun j hj => part j (Nat.lt_succ_of_lt hj)
    obtain ⟨lt,eq⟩ := part n (Nat.lt_succ_self n)
    have inc : energy m b (z (t n)) - energy m b (z (t (n+1))) ≤
        cost C (t (n+1) - t n) (r n) := by
      unfold energy cost
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun a _ =>
        scalar _ _ _ _ _ _ (sub_pos.mpr lt) (move C b m _ _ _ _ eq a)
          (project C b (r n a) sym pos root)
    unfold action at prev ⊢
    rw [Finset.sum_range_succ]
    linarith only [prev, inc]

private theorem upper (m : Model) (b : Fin k → K) (x : Periods K k) :
    energy m b x ≤ 2 * sizeSq b x := by
  unfold energy sizeSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  obtain ⟨h1,h2,h3⟩ := rates (K := K) a
  cases m with
  | sphere => exact h1.le
  | cyl3 => exact h2.le
  | cyl2 => rw [h3]; split <;> norm_num

private theorem attain (C : Form K k) (b : Fin k → K) (root : gram C b b = 2) :
    ∃ x r : Periods K k, step .sphere C 1 x (fun _ _ => 0) r ∧
        0 < energy .sphere b x ∧ cost C 1 r = energy .sphere b x := by
  let v := fun i => (-2 : K) * b i
  have scale (p : Fin k → K) : pair p v = -2 * pair p b := by
    unfold pair
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp [v]; ring
  have ev (i) : row C v i = -2 * row C b i := scale (C i)
  have g : gram C v v = 8 := by
    calc
      _ = 4 * gram C b b := by
        unfold gram pair
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ev]
        dsimp [v]
        ring
      _ = 8 := by rw [root]; norm_num
  refine ⟨fun _ => row C b, fun _ => v, ?_, ?_, ?_⟩
  · intro a i
    rw [(rates (K := K) a).1, ev]
    ring
  · change 0 < ∑ a : Fin 3, rate .sphere a * gram C b b ^ 2
    simp_rw [fun a => (rates (K := K) a).1, root]
    norm_num
  · unfold cost energy
    refine Finset.sum_congr rfl fun a _ => ?_
    change 1 * gram C v v = rate .sphere a * gram C b b ^ 2
    rw [g, (rates (K := K) a).1, root]
    norm_num

end PeriodBarrier

open PeriodBarrier in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_16075_c2.main := by
  intro F _ _ _
  refine ⟨rates, ?_⟩
  intro d m C b sym pos root
  refine ⟨attain C b root, ?_⟩
  intro z
  have bound := total m C b sym pos root z
  refine ⟨bound, ?_⟩
  intro B budgetBound small
  refine ⟨(energy m b (z 0) - B) / 2, by linarith, ?_⟩
  intro T ht
  have limit : energy m b (z 0) - energy m b (z T) ≤ B := by
    by_contra! bad
    let ε := (energy m b (z 0) - energy m b (z T) - B) / 2
    have ep : 0 < ε := by unfold ε; linarith
    obtain ⟨n,t,r,start,finish,part,_,costBd⟩ := budgetBound T ht ε ep
    have low := (bound n t r part).trans costBd
    rw [start, finish] at low
    unfold ε at low
    linarith
  linarith only [limit, upper m b (z T)]
