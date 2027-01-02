import OMAStatements.S_mo_234646_c2
import Mathlib

namespace TT234646
open OMA.S_mo_234646_c2 Filter Topology Matrix

noncomputable def q (t : ℤ → ℝ) (n : ℕ) (x : Fin n → ℤ) : ℝ :=
  (fun i => (x i : ℝ)) ⬝ᵥ (toep t n *ᵥ fun i => (x i : ℝ))

lemma q_eq (t : ℤ → ℝ) (n : ℕ) (x : Fin n → ℤ) :
    q t n x = ∑ i : Fin n, ∑ j : Fin n, (x i : ℝ) * (t (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) * x j) := by
  simp [q, dotProduct, mulVec, toep, Finset.mul_sum]

/-- cross terms -/
noncomputable def cr (t : ℤ → ℝ) (m n : ℕ) (x : Fin m → ℤ) (y : Fin n → ℤ) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin n, (x i : ℝ) * (t (((i : ℕ) : ℤ) - ((m : ℤ) + ((j : ℕ) : ℤ))) * y j)) +
    ∑ i : Fin n, ∑ j : Fin m, (y i : ℝ) * (t ((m : ℤ) + ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) * x j)

lemma q_append (t : ℤ → ℝ) (m n : ℕ) (x : Fin m → ℤ) (y : Fin n → ℤ) :
    q t (m + n) (Fin.append x y) = q t m x + q t n y + cr t m n x y := by
  rw [q_eq, q_eq, q_eq, cr, Fin.sum_univ_add]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd,
    Finset.sum_add_distrib, Nat.cast_add, add_sub_add_left_eq_sub]
  ring

lemma cr_neg (t : ℤ → ℝ) (m n : ℕ) (x : Fin m → ℤ) (y : Fin n → ℤ) :
    cr t m n x (-y) = -cr t m n x y := by
  simp only [cr, Pi.neg_apply, Int.cast_neg, mul_neg, neg_mul, Finset.sum_neg_distrib]
  ring

lemma summ1 {c : ℝ} (hc : 0 < c) : Summable fun k : ℤ => Real.exp (-(c * (k : ℝ) ^ 2)) := by
  have h1 : Summable fun k : ℕ => Real.exp (-(c * (k : ℝ) ^ 2)) := by
    have h := Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hc)
    refine h.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun k => Real.exp_le_exp.2 ?_
    have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    nlinarith
  exact Summable.of_nat_of_neg (by simpa using h1) (by simpa using h1)

/-- product bound -/
lemma prodsum {f : ℤ → ℝ} (hf : Summable f) (h0 : ∀ k, 0 ≤ f k) (n : ℕ) :
    HasSum (fun x : Fin n → ℤ => ∏ i, f (x i)) ((∑' k, f k) ^ n) := by
  induction n with
  | zero => simpa using hasSum_unique (fun _ : Fin 0 → ℤ => (1 : ℝ))
  | succ n ih =>
    have h1 : Summable fun p : ℤ × (Fin n → ℤ) => f p.1 * ∏ i, f (p.2 i) :=
      Summable.mul_of_nonneg (f := f) (g := fun x : Fin n → ℤ => ∏ i, f (x i)) hf ih.summable
        (Pi.le_def.2 h0) (Pi.le_def.2 fun x => Finset.prod_nonneg fun i _ => h0 (x i))
    have h2 := hf.hasSum.mul ih h1
    rw [pow_succ']
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).hasSum_iff]
    have e : ((fun x : Fin (n + 1) → ℤ => ∏ i, f (x i)) ∘ (Fin.consEquiv fun _ : Fin (n + 1) => ℤ)) =
        fun p : ℤ × (Fin n → ℤ) => f p.1 * ∏ i, f (p.2 i) := by
      funext p
      simp [Fin.consEquiv, Fin.prod_univ_succ]
    rw [e]
    exact h2

section
variable {t : ℤ → ℝ} {c : ℝ} (hc : 0 < c)
  (h : ∀ (n : ℕ) (v : Fin n → ℝ), c * ∑ i, v i ^ 2 ≤ v ⬝ᵥ (toep t n *ᵥ v))

include h in
lemma le_prod (n : ℕ) (x : Fin n → ℤ) :
    Real.exp (-q t n x) ≤ ∏ i, Real.exp (-(c * (x i : ℝ) ^ 2)) := by
  rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_neg_distrib, ← Finset.mul_sum]
  exact neg_le_neg (h n _)

include hc h in
lemma summ (n : ℕ) : Summable fun x : Fin n → ℤ => Real.exp (-q t n x) :=
  (prodsum (summ1 hc) (fun _ => (Real.exp_pos _).le) n).summable.of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le) (le_prod h n)

lemma theta_eq (n : ℕ) : theta t n = ∑' x : Fin n → ℤ, Real.exp (-q t n x) := rfl

include hc h in
lemma upper (n : ℕ) : theta t n ≤ (∑' k : ℤ, Real.exp (-(c * (k : ℝ) ^ 2))) ^ n := by
  have hp := prodsum (summ1 hc) (fun _ => (Real.exp_pos _).le) n
  rw [theta_eq, ← hp.tsum_eq]
  exact (summ hc h n).tsum_le_tsum (le_prod h n) hp.summable

include hc h in
lemma one_le (n : ℕ) : 1 ≤ theta t n := by
  have := (summ hc h n).le_tsum 0 fun _ _ => (Real.exp_pos _).le
  rw [theta_eq]
  refine le_trans (le_of_eq ?_) this
  simp [q_eq]

include hc h in
lemma super (m n : ℕ) : theta t m * theta t n ≤ theta t (m + n) := by
  let E := Fin.appendEquiv (α := ℤ) m n
  let g : (Fin m → ℤ) × (Fin n → ℤ) → ℝ := fun p => Real.exp (-q t (m + n) (Fin.append p.1 p.2))
  have hg : Summable g := (E.summable_iff).2 (summ hc h (m + n))
  have e1 : theta t (m + n) = ∑' p, g p := (E.tsum_eq _).symm
  let I : (Fin m → ℤ) × (Fin n → ℤ) ≃ (Fin m → ℤ) × (Fin n → ℤ) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)
  have hgI : Summable (g ∘ I) := I.summable_iff.2 hg
  have e2 : ∑' p, (g ∘ I) p = ∑' p, g p := I.tsum_eq g
  have sm := summ hc h m
  have sn := summ hc h n
  have hp : Summable fun p : (Fin m → ℤ) × (Fin n → ℤ) =>
      Real.exp (-q t m p.1) * Real.exp (-q t n p.2) :=
    sm.mul_of_nonneg sn (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le
  have e3 : theta t m * theta t n = ∑' p : (Fin m → ℤ) × (Fin n → ℤ),
      Real.exp (-q t m p.1) * Real.exp (-q t n p.2) := sm.tsum_mul_tsum sn hp
  have key : ∀ p : (Fin m → ℤ) × (Fin n → ℤ),
      2 * (Real.exp (-q t m p.1) * Real.exp (-q t n p.2)) ≤ g p + (g ∘ I) p := by
    rintro ⟨x, y⟩
    have g1 : g (x, y) = Real.exp (-q t m x) * Real.exp (-q t n y) * Real.exp (-cr t m n x y) := by
      simp only [g, q_append, ← Real.exp_add]; congr 1; ring
    have qn : q t n (-y) = q t n y := by simp [q_eq]
    have g2 : (g ∘ I) (x, y) = Real.exp (-q t m x) * Real.exp (-q t n y) * Real.exp (cr t m n x y) := by
      change g (x, -y) = _
      simp only [g, q_append, ← Real.exp_add, cr_neg, qn]; congr 1; ring
    rw [g1, g2, ← mul_add, mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have a := Real.add_one_le_exp (cr t m n x y)
    have b := Real.add_one_le_exp (-cr t m n x y)
    linarith
  have := (hp.mul_left 2).tsum_le_tsum key (hg.add hgI)
  rw [tsum_mul_left, hg.tsum_add hgI, e2, ← e1, ← e3] at this
  linarith

include hc h in
theorem all : ∃ K : ℝ, Tendsto (fun n : ℕ => theta t n ^ (1 / (n : ℝ))) atTop (𝓝 K) ∧
      (∀ n : ℕ, 0 < theta t n ∧ theta t n ≤ K ^ n) ∧
      ∑' k : ℤ, Real.exp (-(t 0 * (k : ℝ) ^ 2)) ≤ K ∧
      K ≤ ∑' k : ℤ, Real.exp (-(c * (k : ℝ) ^ 2)) := by
  set S := ∑' k : ℤ, Real.exp (-(c * (k : ℝ) ^ 2)) with hS
  have pos : ∀ n, 0 < theta t n := fun n => lt_of_lt_of_le one_pos (one_le hc h n)
  have hS1 : 1 ≤ S := by
    have := (one_le hc h 1).trans (upper hc h 1)
    simpa using this
  let u : ℕ → ℝ := fun n => -Real.log (theta t n)
  have hsub : Subadditive u := by
    intro m n
    have := Real.log_le_log (mul_pos (pos m) (pos n)) (super hc h m n)
    rw [Real.log_mul (pos m).ne' (pos n).ne'] at this
    simp only [u]; linarith
  have lowb : ∀ n : ℕ, -Real.log S ≤ u n / n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using Real.log_nonneg hS1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn']
    have := Real.log_le_log (pos n) (upper hc h n)
    rw [Real.log_pow] at this
    simp only [u]; linarith
  have hb : BddBelow (Set.range fun n : ℕ => u n / n) := ⟨-Real.log S, by
    rintro _ ⟨n, rfl⟩; exact lowb n⟩
  have hlim := hsub.tendsto_lim hb
  have hT : Tendsto (fun n : ℕ => theta t n ^ (1 / (n : ℝ))) atTop (𝓝 (Real.exp (-hsub.lim))) := by
    refine ((Real.continuous_exp.tendsto _).comp hlim.neg).congr fun n => ?_
    rw [Real.rpow_def_of_pos (pos n)]
    simp only [Function.comp, u]
    congr 1; ring
  have hK : ∀ n : ℕ, theta t n ≤ Real.exp (-hsub.lim) ^ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using upper hc h 0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := hsub.lim_le_div hb hn.ne'
    rw [le_div_iff₀ hn'] at this
    rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp (pos n)]
    simp only [u] at this; linarith
  refine ⟨_, hT, fun n => ⟨pos n, hK n⟩, ?_, ?_⟩
  · have h1 := hK 1
    rw [pow_one, theta_eq, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq] at h1
    refine le_trans (le_of_eq (tsum_congr fun k => ?_)) h1
    congr 2
    simp [q_eq]; ring
  · have := ge_of_tendsto' hlim lowb
    calc Real.exp (-hsub.lim) ≤ Real.exp (Real.log S) := Real.exp_le_exp.2 (by linarith)
      _ = S := Real.exp_log (by linarith)

end
end TT234646

theorem OMA.solution : type_of% @OMA.S_mo_234646_c2.main := fun _ _ hc h => TT234646.all hc h
