import OMAStatements.S_mo_506002_c2
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Algebra.Rat

namespace MoritaProducts

variable {K I : Type} [Field K] [CharZero K] [Fintype I]

private lemma extract {x : K} {n : ℕ} (hn : 0 < n)
    (h : x ^ n ∈ algebraicClosure ℚ K) : x ∈ algebraicClosure ℚ K :=
  mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hn (mem_algebraicClosure_iff.mp h))

private lemma invariant (a : I → K) (σ : Equiv.Perm I) (f : ℕ) (hf : 0 < f)
    (h : ∀ i, (∏ j ∈ Finset.range f, a ((σ ^ j) i)) ∈ algebraicClosure ℚ K)
    (v : I → ℤ) (hv : ∀ i, v (σ i) = v i) :
    (∏ i, a i ^ v i) ∈ algebraicClosure ℚ K := by
  have iter (j : ℕ) (i : I) : v ((σ ^ j) i) = v i := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',Equiv.Perm.mul_apply,hv,ih]
  have reindex (j : ℕ) : (∏ i, a ((σ ^ j) i) ^ v i) = ∏ i, a i ^ v i := by
    calc
      _ = ∏ i, a ((σ ^ j) i) ^ v ((σ ^ j) i) :=
        Finset.prod_congr rfl fun i _ => by rw [iter]
      _ = _ := Equiv.prod_comp (σ ^ j) (fun i => a i ^ v i)
  apply extract hf
  have e : (∏ i, a i ^ v i)^f =
      ∏ i, (∏ j ∈ Finset.range f, a ((σ ^ j) i)) ^ v i := by
    simp_rw [← Finset.prod_zpow]
    rw [Finset.prod_comm]
    simp_rw [reindex, Finset.prod_const, Finset.card_range]
  rw [e]
  exact prod_mem fun i _ => zpow_mem (h i) _

private lemma combine (a : I → K) (r : Equiv.Perm I) (hr : ∀ i, r (r i) = i)
    (h : ∀ i, (a i * a (r i)) ^ 2 = 1) (w : I → ℤ)
    (v : (∏ i, a i ^ (w i - w (r i))) ∈ algebraicClosure ℚ K) :
    (∏ i, a i ^ w i) ∈ algebraicClosure ℚ K := by
  have hn (i : I) : a i ≠ 0 := by
    intro hz
    simpa [hz] using h i
  have b (i : I) : a i * a (r i) ∈ algebraicClosure ℚ K :=
    extract (n := 2) (by decide) (by rw [h]; exact one_mem _)
  have symm : (∏ i, (a i * a (r i)) ^ w i) =
      ∏ i, (a i ^ w i * a i ^ w (r i)) := by
    simp_rw [mul_zpow,Finset.prod_mul_distrib]
    congr 1
    simpa only [hr] using Equiv.prod_comp r (fun i => a i ^ w (r i))
  have b' : (∏ i, (a i ^ w i * a i ^ w (r i))) ∈ algebraicClosure ℚ K := by
    rw [← symm]
    exact prod_mem fun i _ => zpow_mem (b i) _
  apply extract (n := 2) (by decide)
  have E : (∏ i, a i ^ w i)^2 = (∏ i, a i ^ (w i - w (r i))) *
      (∏ i, (a i ^ w i * a i ^ w (r i))) := by
    rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← zpow_add₀ (hn i),← zpow_add₀ (hn i),sq,← zpow_add₀ (hn i)]
    congr 1
    omega
  rw [E]
  exact mul_mem v b'

end MoritaProducts
open MoritaProducts

theorem OMA.solution : type_of% @OMA.S_mo_506002_c2.main := by
  intro K X _ _ _ p f m S σ r G χ ψ π d hp hf hm hσ hr hπ hχ hψ hGK hR
  let A := algebraicClosure ℚ K
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have hn : π ≠ 0 := by
    intro hz
    rw [hz,zero_pow (Nat.sub_pos_of_lt hp).ne',eq_neg_iff_add_eq_zero,zero_add] at hπ
    exact Nat.cast_ne_zero.mpr hp0.ne' hπ
  have ha : π ∈ A := by
    apply extract (Nat.sub_pos_of_lt hp)
    rw [hπ]
    exact neg_mem (natCast_mem _ _)
  have char (i : S) (x : X) : χ i x ∈ A := by
    apply extract hm
    rw [hχ]
    exact one_mem _
  have add (x : X) : ψ x ∈ A := by
    apply extract hp0
    rw [hψ]
    exact one_mem _
  have orbit (i : S) :
      (∏ j ∈ Finset.range f, G (Int.fract ((p : ℚ)^j * i.val))) ∈ A := by
    rw [(eq_div_iff (neg_ne_zero.mpr (pow_ne_zero (d i) hn))).mpr
      (by rw [mul_comm,← hGK i] : (∏ j ∈ Finset.range f, G (Int.fract ((p : ℚ)^j * i.val))) *
        -(π ^ d i) = ∑ x, χ i x * ψ x)]
    exact div_mem (sum_mem fun x _ => mul_mem (char i x) (add x)) (neg_mem (pow_mem ha _))
  refine ⟨fun i => mem_algebraicClosure_iff.mp (orbit i),?_⟩
  intro w hw
  apply mem_algebraicClosure_iff.mp
  have invol (i : S) : r (r i) = i := by
    apply Subtype.ext
    rw [hr,hr,sub_sub_cancel]
  refine combine (fun i : S => G i.val) r invol (fun i => ?_) w ?_
  · rw [hr]
    exact hR i
  · refine invariant (fun i : S => G i.val) σ f hf ?_ (fun i => w i - w (r i)) hw
    intro i
    simp_rw [hσ]
    exact orbit i
