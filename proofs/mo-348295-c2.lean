import OMAStatements.S_mo_348295_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open OMA.S_mo_348295_c2 Finset

private theorem mobFiber (s : ℂ) (n : ℕ) :
    (∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) *
      weight s (p.1*p.2)) = if n=1 then 1 else 0 := by
  have h : (∑ i ∈ n.divisors, (ArithmeticFunction.moebius i : ℂ)) =
      if n=1 then 1 else 0 := by
    have a := DFunLike.congr_fun
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ)) n
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at a
    simpa only [ArithmeticFunction.intCoe_apply] using a
  calc
    _ = ∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℂ) * weight s n :=
      sum_congr rfl fun p hp => by rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = _ := by
      rw [← Finset.sum_mul, Nat.sum_divisorsAntidiagonal (fun i _ => (ArithmeticFunction.moebius i : ℂ)), h]
      split_ifs with hn
      · simp [hn,weight]
      · simp

private theorem boxFiber (N n : ℕ) (hn : n ∈ Icc 1 N) :
    (((Icc 1 N).product (Icc 1 N)).filter fun p => p.1*p.2=n) =
      n.divisorsAntidiagonal := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  ext p
  constructor
  · intro hp
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2,by omega⟩
  · intro hp
    have a := Nat.fst_mem_divisors_of_mem_antidiagonal hp
    have b := Nat.snd_mem_divisors_of_mem_antidiagonal hp
    have inside {x} (hx : x ∈ n.divisors) : x ∈ Icc 1 N :=
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hx,
        le_trans (Nat.le_of_dvd h1 (Nat.mem_divisors.mp hx).1) h2⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨inside a, inside b⟩, (Nat.mem_divisorsAntidiagonal.mp hp).1⟩

private theorem hyperbola (s : ℂ) (N : ℕ) (hN : 1 ≤ N) :
    mobPart s N * (∑ j ∈ Icc 1 N, weight s j) = 1 + excess s N := by
  let B := (Icc 1 N).product (Icc 1 N)
  let f := fun p : ℕ × ℕ => (ArithmeticFunction.moebius p.1 : ℂ) * weight s (p.1*p.2)
  have low : (∑ p ∈ B, if p.1*p.2 ≤ N then f p else 0) = 1 := by
    calc
      _ = ∑ p ∈ B, ∑ n ∈ Icc 1 N, if p.1*p.2=n then f p else 0 := by
        apply sum_congr rfl
        intro p hp
        have h := mem_product.mp hp
        have pos : 1 ≤ p.1*p.2 := Nat.mul_pos (mem_Icc.mp h.1).1 (mem_Icc.mp h.2).1
        simp [mem_Icc,pos]
      _ = ∑ n ∈ Icc 1 N, if n=1 then (1:ℂ) else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro n hn
        rw [← sum_filter]
        change (∑ p ∈ ((Icc 1 N).product (Icc 1 N)).filter (fun p => p.1*p.2=n), f p) = _
        rw [boxFiber N n hn]
        exact mobFiber s n
      _ = 1 := by simp [hN]
  calc
    _ = ∑ p ∈ B, f p := by
      unfold mobPart B
      erw [Finset.sum_product, Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      simp [f,weight,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,mul_assoc]
    _ = (∑ p ∈ B, if p.1*p.2 ≤ N then f p else 0) + excess s N := by
      unfold excess B
      rw [sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      by_cases hp : p.1*p.2 ≤ N
      · simp [hp, not_lt.mpr hp]
      · simp [hp,lt_of_not_ge hp,f]
    _ = _ := by rw [low]

theorem OMA.solution : type_of% @OMA.S_mo_348295_c2.main := by
  intro s Z N _ _ _ _ hN e A P H L R
  have id : P*A = 1+H := by
    unfold A H P
    rw [approxZ,mul_add,hyperbola s N hN,add_assoc]
  refine ⟨id,?_⟩
  intro h hA
  have he : 0 ≤ e := (norm_nonneg _).trans h
  have ha : 0 < ‖A‖ := he.trans_lt hA
  have hza : ‖A‖-e ≤ ‖Z‖ := by
    linarith [norm_sub_norm_le A Z, norm_sub_rev Z A]
  have hpos := sub_pos.mpr hA
  have hz := hpos.trans_le hza
  have nZ := norm_pos_iff.mp hz
  have nA := norm_pos_iff.mp ha
  have r : R = (A-Z)/(Z*A) := by
    unfold R L
    rw [show H = P*A - 1 by rw [id]; ring]
    field_simp
    <;> ring
  have est : ‖R‖ ≤ e / ((‖A‖-e)*‖A‖) := by
    rw [r,norm_div,norm_mul,norm_sub_rev A Z]
    exact div_le_div₀ he h (mul_pos hpos ha) (mul_le_mul_of_nonneg_right hza ha.le)
  refine ⟨nZ,r,est,?_⟩
  intro K hK htest
  unfold L
  rw [norm_div,norm_neg]
  calc
    _ ≤ K * (e / ((‖A‖-e)*‖A‖)) := mul_le_mul_of_nonneg_left est (by linarith)
    _ = K*e / ((‖A‖-e)*‖A‖) := (mul_div_assoc _ _ _).symm
    _ ≤ (‖A‖-e)*‖H‖ / ((‖A‖-e)*‖A‖) :=
      div_le_div_of_nonneg_right htest (mul_pos hpos ha).le
    _ = _ := mul_div_mul_left _ _ hpos.ne'
