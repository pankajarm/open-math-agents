import OMAStatements.S_mo_221091
import Mathlib
-- Credit: @pankajarm (argument: Higman 1951, smallest prime divisor of generator orders)

namespace OMA.S_mo_221091

theorem x7_rel (i : Fin 4) :
    higmanGen i * higmanGen (i + 1) * (higmanGen i)⁻¹ = higmanGen (i + 1) ^ 2 := by
  have h : PresentedGroup.mk (Set.range higmanRel) (higmanRel i) = 1 :=
    PresentedGroup.one_of_mem ⟨i, rfl⟩
  have h2 : higmanGen i * higmanGen (i + 1) * (higmanGen i)⁻¹ * (higmanGen (i + 1) ^ 2)⁻¹ = 1 := by
    simpa [higmanRel, higmanGen, PresentedGroup.of] using h
  exact mul_inv_eq_one.mp h2

theorem x7_iter {K : Type*} [Group K] (a b : K) (h : a * b * a⁻¹ = b ^ 2) :
    ∀ k : ℕ, a ^ k * b * (a ^ k)⁻¹ = b ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    have ih := x7_iter a b h k
    calc a ^ (k + 1) * b * (a ^ (k + 1))⁻¹ = a * (a ^ k * b * (a ^ k)⁻¹) * a⁻¹ := by
          rw [pow_succ']; group
      _ = a * b ^ (2 ^ k) * a⁻¹ := by rw [ih]
      _ = (a * b * a⁻¹) ^ (2 ^ k) := by rw [conj_pow]
      _ = b ^ (2 ^ (k + 1)) := by rw [h, ← pow_mul, pow_succ, mul_comm]

theorem x7_ord_dvd {K : Type*} [Group K] [Finite K] (a b : K) (h : a * b * a⁻¹ = b ^ 2) :
    orderOf b ∣ 2 ^ orderOf a - 1 := by
  have e := x7_iter a b h (orderOf a)
  rw [pow_orderOf_eq_one] at e
  simp only [one_mul, inv_one, mul_one] at e
  apply orderOf_dvd_of_pow_eq_one
  have hp : 1 ≤ 2 ^ orderOf a := Nat.one_le_two_pow
  have : b ^ (2 ^ orderOf a - 1) * b = b := by
    rw [← pow_succ, Nat.sub_add_cancel hp, ← e]
  exact mul_eq_right.mp this

theorem x7_prime_step (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (hd : p ∣ 2 ^ m - 1) :
    ∃ q, q.Prime ∧ q < p ∧ q ∣ m := by
  have := Fact.mk hp
  have h1 : ((2 : ZMod p)) ^ m = 1 := by
    have hc : (((2 ^ m - 1 : ℕ)) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub Nat.one_le_two_pow] at hc
    push_cast at hc
    exact sub_eq_zero.mp hc
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm.ne'] at h1
    exact zero_ne_one h1
  have h21 : (2 : ZMod p) ≠ 1 := by
    intro h
    have : (1 : ZMod p) = 0 := by
      have : (2 : ZMod p) - 1 = 1 := by norm_num
      rw [h, sub_self] at this
      exact this.symm
    exact one_ne_zero this
  set d := orderOf (2 : ZMod p) with hdd
  have hdm : d ∣ m := orderOf_dvd_of_pow_eq_one h1
  have hdp : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h20)
  have hd1 : d ≠ 1 := fun h => h21 (orderOf_eq_one_iff.mp h)
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hdle : d ≤ p - 1 := Nat.le_of_dvd hp1 hdp
  refine ⟨d.minFac, Nat.minFac_prime hd1, ?_, (Nat.minFac_dvd d).trans hdm⟩
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdp hp1
  have := Nat.minFac_le hd0
  omega

theorem x7_finite {K : Type*} [Group K] [Finite K] (x : Fin 4 → K)
    (h : ∀ i, x i * x (i + 1) * (x i)⁻¹ = x (i + 1) ^ 2) : ∀ j, x j = 1 := by
  have hdv : ∀ j : Fin 4, orderOf (x j) ∣ 2 ^ orderOf (x (j - 1)) - 1 := by
    intro j
    have := x7_ord_dvd (x (j - 1)) (x (j - 1 + 1)) (h (j - 1))
    rwa [sub_add_cancel] at this
  have key : ∀ p, p.Prime → ∀ j, ¬ p ∣ orderOf (x j) := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp j hpj
      obtain ⟨q, hq, hqp, hqd⟩ := x7_prime_step p (orderOf (x (j - 1))) hp
        (orderOf_pos _) (hpj.trans (hdv j))
      exact ih q hqp hq (j - 1) hqd
  intro j
  apply orderOf_eq_one_iff.mp
  by_contra hne
  exact key _ (Nat.minFac_prime hne) j (Nat.minFac_dvd _)

theorem x7_collapse {K : Type*} [Group K] (x : Fin 4 → K)
    (h : ∀ i, x i * x (i + 1) * (x i)⁻¹ = x (i + 1) ^ 2) (i : Fin 4) (hi : x i = 1) :
    x (i + 1) = 1 := by
  have := h i
  rw [hi, one_mul, inv_one, mul_one, pow_two] at this
  exact (mul_eq_left.mp this.symm)

theorem x7_all {K : Type*} [Group K] (x : Fin 4 → K)
    (h : ∀ i, x i * x (i + 1) * (x i)⁻¹ = x (i + 1) ^ 2) (i : Fin 4) (hi : x i = 1) :
    ∀ j, x j = 1 := by
  have h1 := x7_collapse x h i hi
  have h2 := x7_collapse x h _ h1
  have h3 := x7_collapse x h _ h2
  intro j
  have : j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1 := by
    fin_cases i <;> fin_cases j <;> decide
  rcases this with rfl | rfl | rfl | rfl <;> assumption

theorem x7_maprel {K : Type*} [Group K] (φ : HigmanGroup →* K) (i : Fin 4) :
    φ (higmanGen i) * φ (higmanGen (i + 1)) * (φ (higmanGen i))⁻¹ =
      φ (higmanGen (i + 1)) ^ 2 := by
  rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, x7_rel]

theorem x7_trivial {K : Type*} [Group K] (φ : HigmanGroup →* K)
    (h : ∀ j, φ (higmanGen j) = 1) (g : HigmanGroup) : φ g = 1 := by
  have : φ = 1 := PresentedGroup.ext (fun x => by simpa [higmanGen] using h x)
  rw [this]; rfl

end OMA.S_mo_221091

open OMA.S_mo_221091 in
theorem OMA.solution : type_of% @OMA.S_mo_221091.main := by
  refine ⟨x7_rel, fun i k => x7_iter _ _ (x7_rel i) k, ?_, ?_, ?_⟩
  · intro K _ φ ⟨i, hi⟩ g
    exact x7_trivial φ (x7_all (fun j => φ (higmanGen j)) (x7_maprel φ) i hi) g
  · intro A _ φ g
    apply x7_trivial φ (x7_all (fun j => φ (higmanGen j)) (x7_maprel φ) 0 _) g
    have := x7_maprel φ 3
    rw [mul_comm (φ (higmanGen 3)), mul_assoc, mul_inv_cancel, mul_one, pow_two] at this
    exact (mul_eq_left.mp this.symm)
  · intro H _ _ φ g
    exact x7_trivial φ (x7_finite (fun j => φ (higmanGen j)) (x7_maprel φ)) g
