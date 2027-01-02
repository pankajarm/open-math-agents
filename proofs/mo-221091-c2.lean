import OMAStatements.S_mo_221091_c2
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

open OMA.S_mo_221091_c2
namespace HigmanGap

variable {G : Type} [Group G]

private lemma square (ρ : Higman →* G) (i : Fin 4) :
    ρ (gen i) * ρ (gen (i+1)) * (ρ (gen i))⁻¹ = ρ (gen (i+1)) ^ 2 := by
  have h : gen i * gen (i+1) * (gen i)⁻¹ = gen (i+1) ^ 2 := by
    apply eq_of_mul_inv_eq_one
    simpa only [rel,gen, map_mul, map_inv, map_pow, PresentedGroup.of] using PresentedGroup.one_of_mem (Set.mem_range_self (f := rel) i)
  simpa using congrArg ρ h

private lemma cyclic (P : Fin 4 → Prop) (step : ∀ i, P i → P (i+1))
    {i : Fin 4} (h : P i) : ∀ j, P j := by
  have a := step i h
  have b := step _ a
  have c := step _ b
  intro j
  fin_cases i <;> fin_cases j <;> first | exact h | exact a | exact b | exact c

private lemma period {u v : G} (h : u * v * u⁻¹ = v^2) {k : ℕ} (hk : u ^ k = 1) :
    v ^ (2^k - 1) = 1 := by
  have iter (n : ℕ) : MulAut.conj (u ^ n) v = v ^ (2^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, MulAut.mul_apply, ih, map_pow]
      change (u * v * u⁻¹) ^ _ = _
      rw [h, ←pow_mul, pow_succ']
  have a := iter k
  rw [hk,map_one] at a
  apply mul_right_cancel (b := v)
  rw [←pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow), one_mul]
  exact a.symm

private lemma smaller (p m : ℕ) (hp : p.Prime) (hm : 0 < m)
    (hd : p ∣ 2^m - 1) : ∃ q, Nat.Prime q ∧ q ∣ m ∧ q < p := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow : (2 : ZMod p) ^ m = 1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.sub_add_cancel (Nat.one_le_two_pow (n := m)))
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_add] at h
    simpa using h.symm
  let a := (IsUnit.of_pow_eq_one hpow hm.ne').unit
  have hne : orderOf a ≠ 1 := by
    intro h
    have hh : (2 : ZMod p) = 1 := congrArg Units.val (orderOf_eq_one_iff.mp h)
    have : (1 : ZMod p) + 1 = 1 + 0 := by simpa [one_add_one_eq_two] using hh
    exact one_ne_zero (add_left_cancel this)
  have hdiv : orderOf a ∣ m := orderOf_dvd_of_pow_eq_one (by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hpow)
  have hl : orderOf a < p := by
    have hlt := Fintype.card_lt_of_injective_not_surjective
      (fun u : (ZMod p)ˣ => u.val) Units.val_injective (fun h => by
        obtain ⟨u, hu⟩ := h 0
        exact u.ne_zero hu)
    rw [ZMod.card] at hlt
    exact lt_of_le_of_lt (by simpa [Nat.card_eq_fintype_card] using
      (orderOf_le_card (x := a))) hlt
  exact ⟨_, Nat.minFac_prime hne, (Nat.minFac_dvd _).trans hdiv,
    lt_of_le_of_lt (Nat.minFac_le (orderOf_pos a)) hl⟩

private lemma noPeriod (ρ : Higman →* G) (H : ∃ g, ρ g ≠ 1)
    (i : Fin 4) (k : ℕ) (hk : 0 < k) (hp : (ρ (gen i)) ^ k = 1) : False := by
  have ht : ∀ j, ρ (gen j) ≠ 1 := by
    intro j hj
    have all := cyclic (fun j => ρ (gen j) = 1) (fun t h => by
      apply mul_left_cancel (a := ρ (gen (t+1)))
      simpa [h,pow_two] using (square ρ t).symm) hj
    have htr : ρ = 1 := PresentedGroup.ext (fun j => all j)
    obtain ⟨g,hg⟩ := H
    exact hg (by rw [htr]; rfl)
  have fin : ∀ j, IsOfFinOrder (ρ (gen j)) := by
    refine cyclic _ ?_ (i := i) (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,hp⟩)
    intro j hj
    obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hj
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨_,?_,period (square ρ j) he⟩
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hn.ne')
  let P (p : ℕ) := p.Prime ∧ ∃ j, p ∣ orderOf (ρ (gen j))
  have ex : ∃ p, P p := ⟨_, Nat.minFac_prime (mt orderOf_eq_one_iff.mp (ht i)),
    i,Nat.minFac_dvd _⟩
  classical
  obtain ⟨h, j, hd⟩ := Nat.find_spec ex
  have pred : ∀ j : Fin 4, ∃ t : Fin 4, t + 1 = j := by decide
  obtain ⟨t,rfl⟩ := pred j
  have ps := period (square ρ t) (pow_orderOf_eq_one _)
  obtain ⟨q,hq,hm,hl⟩ := smaller _ _ h (orderOf_pos_iff.mpr (fin t))
    (hd.trans (orderOf_dvd_of_pow_eq_one ps))
  exact Nat.find_min ex hl ⟨hq,t,hm⟩

private lemma growth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T S : E ≃ₗ[ℝ] E) (iso : ∀ x, ‖S x‖ = ‖x‖) (conj : S * T * S⁻¹ = T ^ 2)
    {c : ℝ} (hc : c < 1) (bd : ∀ x, ‖T x - x‖ ≤ c * ‖x‖) : T = 1 := by
  let D (x : E) := ‖T x - x‖
  have step (y : E) : (2 - c) * D (S y) ≤ D y := by
    let x := S y
    have eq : T (T x) = S (T y) := by
      have h : T^2 * S = S * T := by rw [←conj]; simp [mul_assoc]
      rw [pow_two] at h
      exact congrArg (fun f : E ≃ₗ[ℝ] E => f y) h
    have h : ‖T (T x) - x‖ = D y := by
      rw [eq, show x = S y from rfl, ←map_sub, iso]
    have h₂ : ‖(T x - x) + (T x - x)‖ = 2 * D x := by
      rw [←two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h₃ := norm_sub_le (T (T x) - x) (T (T x - x) - (T x - x))
    rw [show T (T x) - x - (T (T x - x) - (T x - x)) = (T x - x) + (T x - x) by
      rw [map_sub]; abel, h₂, h] at h₃
    change (2-c) * D x ≤ D y
    have b : ‖T (T x - x) - (T x - x)‖ ≤ c * D x := bd _
    linarith
  apply LinearEquiv.ext
  intro x
  change T x = x
  by_contra hn
  have dx : 0 < D x := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have bigger : 1 < 2 - c := by linarith
  have iter (n : ℕ) : ∃ y, ‖y‖ = ‖x‖ ∧ (2-c)^n * D x ≤ D y := by
    induction n with
    | zero => exact ⟨x,rfl,by simp⟩
    | succ n ih =>
      obtain ⟨y,hy,hd⟩ := ih
      obtain ⟨z,rfl⟩ := S.surjective y
      refine ⟨z,(iso z).symm.trans hy,?_⟩
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hd (by linarith)).trans (step z)
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (c * ‖x‖ / D x) bigger
  obtain ⟨y,hy,hd⟩ := iter n
  have b : D y ≤ c * ‖x‖ := by rw [←hy]; exact bd y
  exact (not_lt_of_ge (hd.trans b)) ((div_lt_iff₀ dx).mp hn')

end HigmanGap
open HigmanGap

theorem OMA.solution : type_of% @OMA.S_mo_221091_c2.main := by
  intro E _ _ ρ iso H i m n hmn c hc
  have pred : ∀ i : Fin 4, ∃ t : Fin 4, t + 1 = i := by decide
  obtain ⟨j,rfl⟩ := pred i
  let A := ρ (gen (j+1))
  let S := ρ (gen j)
  let T := A ^ (n-m)
  have conj : S * T * S⁻¹ = T ^ 2 := by
    have h : MulAut.conj S A = A ^ 2 := square ρ j
    change MulAut.conj S (A ^ (n-m)) = (A ^ (n-m)) ^ 2
    rw [map_pow,h,←pow_mul,←pow_mul,mul_comm 2]
  by_contra! bound
  apply noPeriod ρ H (j+1) (n-m) (by omega)
  apply growth T S (iso _) conj hc
  intro y
  obtain ⟨x,rfl⟩ := (A ^ m).surjective y
  have hm : ‖(A ^ m) x‖ = ‖x‖ := by unfold A; rw [←map_pow]; exact iso _ _
  have eq : T ((A ^ m) x) = (A ^ n) x := by
    rw [←LinearEquiv.mul_apply]
    unfold T
    rw [←pow_add,Nat.sub_add_cancel hmn.le]
  rw [hm,eq]
  exact bound x
