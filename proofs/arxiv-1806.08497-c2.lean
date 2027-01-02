import OMAStatements.S_arxiv_1806_08497_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_1806_08497_c2 Finset
open scoped Classical

variable {Ω I K : Type} {μ : Ω → ℝ} {E : Bonds Ω I K}
  {d : K → Site I} {N : ℕ} {ρ L : ℝ}

private theorem earlier (d : K → Site I) (E : Bonds Ω I K) (n : ℕ) (x : Site I) :
    past E n (fun ω => reach d E ω n x) := by
  induction n generalizing x with
  | zero => intro ω η _; simp [reach]
  | succ n ih =>
    intro ω η he
    simp only [reach]
    exact exists_congr (fun k => and_congr (ih _ ω η (fun t ht => he t (by omega)))
      (he n (by omega) _ k))

variable [Fintype Ω] [Fintype K]

private theorem unionBound (hμ : ∀ ω, 0 ≤ μ ω) (hf : fresh μ E N ρ)
    (d : K → Site I) (n : ℕ) (hn : n < N) (x : Site I) :
    tau μ d E (n+1) x ≤ ∑ k, ρ * tau μ d E n (x-d k) := by
  have e (k : K) : ρ * tau μ d E n (x-d k) =
      prob μ (fun ω => reach d E ω n (x-d k) ∧ E ω n (x-d k) k) :=
    (hf n hn (x-d k) k _ (earlier _ _ _ _)).symm
  simp_rw [e]
  simp only [tau,prob]
  rw [sum_comm]
  apply sum_le_sum
  intro ω _
  split
  next hc =>
    rw [reach] at hc
    obtain ⟨k,hk⟩ := hc
    have h := single_le_sum (s := univ)
      (f := fun j => @ite ℝ (reach d E ω n (x-d j) ∧ E ω n (x-d j) j) (Classical.propDecidable _) (μ ω) 0)
      (fun _ _ => by split; exact hμ ω; exact le_rfl) (mem_univ k)
    simpa only [if_pos hk] using h
  next => exact sum_nonneg (fun _ _ => by split; exact hμ ω; exact le_rfl)

private theorem pair (v t b L : ℝ) (hb : 0 ≤ b) (h : t^2 ≤ L^2) :
    ((v+t)^2+b)^3 + ((v-t)^2+b)^3 ≤ 2 * (v^2+5*L^2+b)^3 := by
  let u := v^2+t^2+b
  have hu : 0 ≤ u := by unfold u; positivity
  have e : v^2 ≤ u := by unfold u; nlinarith
  calc
    _ = 2 * (u^3 + 12*v^2*t^2*u) := by unfold u; ring
    _ ≤ 2 * (u^3 + 12*u*t^2*u) := by
      have r := mul_le_mul_of_nonneg_right e (show 0 ≤ 12*t^2*u by positivity)
      linarith
    _ ≤ 2 * (u+4*t^2)^3 := by
      linarith [show 0 ≤ 96*u*t^4 + 128*t^6 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by unfold u; linarith) 3) (by norm_num)

private theorem paired (d : K → Site I) (hρ : 0 ≤ ρ) (hp : (Fintype.card K : ℝ)*ρ ≤ 1)
    (hl : ∀ k i, (d k i : ℝ)^2 ≤ L^2)
    (σ : K ≃ K) (hs : ∀ k, d (σ k) = -d k) (n : ℕ) (i : I) (v : ℝ) :
    ∑ k, ρ * ((v+(d k i : ℝ))^2+5*n*L^2)^3 ≤ (v^2+5*(↑(n+1:ℕ))*L^2)^3 := by
  let f := fun k => ρ*((v+(d k i : ℝ))^2+5*n*L^2)^3
  let C := (v^2+5*(↑(n+1:ℕ))*L^2)^3
  have hc : 0 ≤ C := by unfold C; positivity
  have h (k : K) : f k + f (σ k) ≤ 2*ρ*C := by
    have j := pair v (d k i) (5*n*L^2) L (by positivity) (hl k i)
    have ce : C = (v^2+5*L^2+5*n*L^2)^3 := by unfold C; push_cast; ring
    simp only [f,hs,Pi.neg_apply,Int.cast_neg,←sub_eq_add_neg,ce]
    linarith [mul_le_mul_of_nonneg_left j hρ]
  have j := sum_le_sum (s := univ) (fun k _ => h k)
  rw [sum_add_distrib,Equiv.sum_comp σ f,sum_const,card_univ,nsmul_eq_mul] at j
  change (∑ k, f k) ≤ C
  linarith [mul_le_mul_of_nonneg_right hp hc]

private theorem shifted (hμ : ∀ ω, 0 ≤ μ ω) (h1 : (∑ ω, μ ω) = 1)
    (hf : fresh μ E N ρ) (hρ : 0 ≤ ρ) (hp : (Fintype.card K : ℝ)*ρ ≤ 1)
    (hl : ∀ k i, (d k i : ℝ)^2 ≤ L^2)
    (σ : K ≃ K) (hs : ∀ k, d (σ k) = -d k)
    (n : ℕ) (hn : n ≤ N) (A : Finset (Site I)) (i : I) (v : ℝ) :
    ∑ x ∈ A, tau μ d E n x * ((x i : ℝ)+v)^6 ≤ (v^2+5*n*L^2)^3 := by
  induction n generalizing A v with
  | zero =>
    have t (x : Site I) : tau μ d E 0 x = if x = 0 then 1 else 0 := by
      by_cases hx : x = 0 <;> simp [tau,prob,reach,hx,h1]
    simp only [t,ite_mul,one_mul,zero_mul,sum_ite_eq',Pi.zero_apply,Int.cast_zero,zero_add,
      Nat.cast_zero,mul_zero,add_zero]
    split
    next => exact le_of_eq (by ring)
    next => positivity
  | succ n ih =>
    have step (k : K) :
        ∑ x ∈ A, ρ * tau μ d E n (x-d k) * ((x i : ℝ)+v)^6 ≤
        ρ*((v+(d k i : ℝ))^2+5*n*L^2)^3 := by
      let shift : Site I ↪ Site I := ⟨fun x => x-d k,fun _ _ h => sub_left_inj.mp h⟩
      have j := ih (by omega) (A.map shift) (v + d k i)
      rw [sum_map] at j
      apply le_trans _ (mul_le_mul_of_nonneg_left j hρ)
      rw [mul_sum]
      apply le_of_eq
      apply sum_congr rfl
      intro x _
      have e : ((shift x i : ℤ) : ℝ) + (v + d k i) = (x i : ℝ)+v := by
        change (((x i - d k i : ℤ) : ℝ) + _) = _
        push_cast
        ring
      rw [e,mul_assoc]
      rfl
    calc
      _ ≤ ∑ x ∈ A, (∑ k, ρ * tau μ d E n (x-d k)) * ((x i : ℝ)+v)^6 :=
        sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (unionBound hμ hf d n hn x) (by positivity))
      _ ≤ _ := by
        simp only [sum_mul]
        rw [sum_comm]
        exact (sum_le_sum (fun k _ => step k)).trans (paired d hρ hp hl σ hs n i v)

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_08497_c2.main := by
  intro Ω I K _ _ _ _ μ d E N ρ L hμ h1 hf hρ hp hl symm n hn A
  obtain ⟨σ,hs⟩ := symm
  have h := shifted hμ h1 hf hρ hp hl σ hs n hn A
  refine ⟨h,?_⟩
  let D := (Fintype.card I : ℝ)
  have estimate (x : Site I) :
      (∑ i, (x i : ℝ)^2)^3 ≤ D^3 * ∑ i, (x i : ℝ)^6 := by
    obtain ⟨i,hi,mx⟩ := exists_max_image univ (fun i => (x i : ℝ)^2) univ_nonempty
    have a : (∑ i, (x i : ℝ)^2) ≤ D * (x i : ℝ)^2 := by
      simpa [D,nsmul_eq_mul] using sum_le_sum (s := univ) mx
    apply (pow_le_pow_left₀ (sum_nonneg (fun _ _ => sq_nonneg _)) a 3).trans
    rw [mul_pow,←pow_mul]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j => (x j : ℝ)^6) (fun _ _ => by positivity) hi)
      (by unfold D; positivity)
  have h0 (x : Site I) : 0 ≤ tau μ d E n x :=
    sum_nonneg (fun ω _ => by split; exact hμ ω; exact le_rfl)
  calc
    _ ≤ ∑ x ∈ A, D^3 * ∑ i, tau μ d E n x * (x i : ℝ)^6 := by
      apply sum_le_sum
      intro x _
      rw [← mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (estimate x) (h0 x)
    _ ≤ D^3 * ∑ _i : I, ((0:ℝ)^2+5*n*L^2)^3 := by
      rw [← mul_sum,sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by unfold D; positivity)
      apply sum_le_sum
      intro i _
      simpa using h i 0
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      unfold D
      ring
