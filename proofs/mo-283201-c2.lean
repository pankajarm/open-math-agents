import OMAStatements.S_mo_283201_c2
import Mathlib

namespace OMA.P_mo_283201_c2

open OMA.S_mo_283201_c2 OMA.S_mo_283201_c2.BQF

theorem pe_refl (F : BQF) : ProperlyEquiv F F :=
  ⟨1, 0, 0, 1, by ring, fun x y => by ring_nf⟩

theorem pe_cast {F : BQF} {a b c a' b' c' : ℤ} (h : ProperlyEquiv F ⟨a, b, c⟩)
    (ha : a = a') (hb : b = b') (hc : c = c') : ProperlyEquiv F ⟨a', b', c'⟩ := by
  subst ha hb hc; exact h

theorem pe_trans {F G H : BQF} (h1 : ProperlyEquiv F G) (h2 : ProperlyEquiv G H) :
    ProperlyEquiv F H := by
  obtain ⟨α, β, γ, δ, hd, hG⟩ := h1
  obtain ⟨α', β', γ', δ', hd', hH⟩ := h2
  refine ⟨α * α' + β * γ', α * β' + β * δ', γ * α' + δ * γ', γ * β' + δ * δ', ?_, ?_⟩
  · linear_combination (α' * δ' - β' * γ') * hd + hd'
  · intro x y
    rw [hH, hG]
    congr 1 <;> ring

theorem eval_opp (F : BQF) (x y : ℤ) : F.opp.eval x y = F.eval x (-y) := by
  simp only [BQF.eval, BQF.opp]; ring

theorem pe_opp {F G : BQF} (h : ProperlyEquiv F G) : ProperlyEquiv F.opp G.opp := by
  obtain ⟨α, β, γ, δ, hd, hG⟩ := h
  refine ⟨α, -β, -γ, δ, by linear_combination hd, fun x y => ?_⟩
  rw [eval_opp, eval_opp, hG]
  congr 1 <;> ring

theorem disc_eq {F G : BQF} (h : ProperlyEquiv F G) : G.disc = F.disc := by
  obtain ⟨α, β, γ, δ, hd, hG⟩ := h
  have h1 := hG 1 0
  have h2 := hG 0 1
  have h3 := hG 1 1
  simp only [BQF.eval] at h1 h2 h3
  simp only [BQF.disc]
  have ha : G.a = F.a * α ^ 2 + F.b * α * γ + F.c * γ ^ 2 := by linear_combination h1
  have hc : G.c = F.a * β ^ 2 + F.b * β * δ + F.c * δ ^ 2 := by linear_combination h2
  have hb : G.b = 2 * F.a * α * β + F.b * (α * δ + β * γ) + 2 * F.c * γ * δ := by
    linear_combination h3 - h1 - h2
  rw [ha, hb, hc]
  linear_combination (F.b ^ 2 - 4 * F.a * F.c) * (α * δ - β * γ + 1) * hd

/-- From `t = s₀ ∘ N`, `det N = 1`. -/
theorem pe_of_comp {t s0 : BQF} {a1 a2 b1 b2 : ℤ}
    (h : ∀ x y, t.eval x y = s0.eval (a1 * x + a2 * y) (b1 * x + b2 * y))
    (hd : a1 * b2 - a2 * b1 = 1) : ProperlyEquiv t s0 := by
  refine ⟨b2, -a2, -b1, a1, by linear_combination hd, fun x y => ?_⟩
  rw [h]
  have e1 : a1 * (b2 * x + -a2 * y) + a2 * (-b1 * x + a1 * y) = x := by
    linear_combination x * hd
  have e2 : b1 * (b2 * x + -a2 * y) + b2 * (-b1 * x + a1 * y) = y := by
    linear_combination y * hd
  rw [e1, e2]

/-- From `t = s₀ ∘ N`, `det N = -1`. -/
theorem pe_of_comp' {t s0 : BQF} {a1 a2 b1 b2 : ℤ}
    (h : ∀ x y, t.eval x y = s0.eval (a1 * x + a2 * y) (b1 * x + b2 * y))
    (hd : a1 * b2 - a2 * b1 = -1) : ProperlyEquiv t s0.opp := by
  refine ⟨-b2, -a2, b1, a1, by linear_combination -hd, fun x y => ?_⟩
  rw [h, eval_opp]
  have e1 : a1 * (-b2 * x + -a2 * y) + a2 * (b1 * x + a1 * y) = x := by
    linear_combination -x * hd
  have e2 : b1 * (-b2 * x + -a2 * y) + b2 * (b1 * x + a1 * y) = -y := by
    linear_combination y * hd
  rw [e1, e2]

/-- The core computation for the lattice `{x ≡ x₀ y (mod Q)}`. -/
theorem core (P m n Q x0 C u1 v1 u2 v2 : ℤ) (t : BQF) (hQ : Q ≠ 0)
    (hC : P * x0 ^ 2 + m * x0 + n = Q * C)
    (hL : ∀ x y : ℤ, Q ∣ x - x0 * y ↔ ∃ a b : ℤ, x = a * u1 + b * u2 ∧ y = a * v1 + b * v2)
    (hh : ∀ x y : ℤ, (BQF.mk P m n).eval (u1 * x + u2 * y) (v1 * x + v2 * y) = Q * t.eval x y) :
    ∃ a1 a2 b1 b2 : ℤ, (a1 * b2 - a2 * b1 = 1 ∨ a1 * b2 - a2 * b1 = -1) ∧
      u1 * v2 - u2 * v1 = Q * (a1 * b2 - a2 * b1) ∧
      ∀ x y, t.eval x y =
        (BQF.mk (P * Q) (m + 2 * P * x0) C).eval (a1 * x + a2 * y) (b1 * x + b2 * y) := by
  obtain ⟨a1, ha1⟩ := (hL u1 v1).2 ⟨1, 0, by ring, by ring⟩
  obtain ⟨a2, ha2⟩ := (hL u2 v2).2 ⟨0, 1, by ring, by ring⟩
  obtain ⟨c1, d1, hc1, hd1⟩ := (hL Q 0).1 ⟨1, by ring⟩
  obtain ⟨c2, d2, hc2, hd2⟩ := (hL x0 1).1 ⟨0, by ring⟩
  have key : (c1 * u1 + d1 * u2) * (c2 * v1 + d2 * v2) - (c2 * u1 + d2 * u2) * (c1 * v1 + d1 * v2)
      = (u1 * v2 - u2 * v1) * (c1 * d2 - d1 * c2) := by ring
  have hdet : u1 * v2 - u2 * v1 = Q * (a1 * v2 - a2 * v1) := by
    linear_combination v2 * ha1 - v1 * ha2
  rw [← hc1, ← hd1, ← hc2, ← hd2, hdet] at key
  have hDD : (a1 * v2 - a2 * v1) * (c1 * d2 - d1 * c2) = 1 := by
    have : Q * ((a1 * v2 - a2 * v1) * (c1 * d2 - d1 * c2) - 1) = 0 := by linear_combination -key
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hQ
    · linear_combination h
  refine ⟨a1, a2, v1, v2, Int.eq_one_or_neg_one_of_mul_eq_one hDD, hdet, fun x y => ?_⟩
  have := hh x y
  have hu1 : u1 = Q * a1 + x0 * v1 := by linear_combination ha1
  have hu2 : u2 = Q * a2 + x0 * v2 := by linear_combination ha2
  rw [hu1, hu2] at this
  simp only [BQF.eval] at this ⊢
  have h2 : Q * (t.a * x ^ 2 + t.b * x * y + t.c * y ^ 2) = Q * ((P * Q) * (a1 * x + a2 * y) ^ 2
      + (m + 2 * P * x0) * (a1 * x + a2 * y) * (v1 * x + v2 * y) + C * (v1 * x + v2 * y) ^ 2) := by
    linear_combination -this + (v1 * x + v2 * y) ^ 2 * hC
  exact mul_left_cancel₀ hQ h2

/-- The square, from the united forms. -/
theorem sq_comp {F s : BQF} {P B C : ℤ} (hP : 0 < P) (hB : IsCoprime P B)
    (hF : ProperlyEquiv F ⟨P, B, P * C⟩) (hs : ProperlyEquiv s ⟨P * P, B, C⟩) :
    IsComposite s F F := by
  refine ⟨P, P, B, C, hP, hP, ?_, hF, hF, hs⟩
  rw [← Int.isCoprime_iff_gcd_eq_one]
  exact hB.of_isCoprime_of_dvd_left (Int.gcd_dvd_left _ _)

theorem gcd_aux {P B : ℤ} (hB : IsCoprime P B) (i j : ℕ) :
    Int.gcd (Int.gcd (P ^ (i + 1)) (P ^ (j + 1)) : ℤ) B = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one]
  exact (hB.pow_left (m := i + 1)).of_isCoprime_of_dvd_left (Int.gcd_dvd_left _ _)

/-- The fourth power, from the united forms. -/
theorem fourth_comp {F t : BQF} {P B C : ℤ} (hP : 0 < P) (hB : IsCoprime P B)
    (hF : ProperlyEquiv F ⟨P, B, P ^ 3 * C⟩) (ht : ProperlyEquiv t ⟨P * P ^ 3, B, C⟩) :
    ∃ f₂ f₃ : BQF, IsComposite f₂ F F ∧ IsComposite f₃ f₂ F ∧ IsComposite t f₃ F := by
  refine ⟨⟨P ^ 2, B, P ^ 2 * C⟩, ⟨P ^ 3, B, P * C⟩, ?_, ?_, ?_⟩
  · refine ⟨P ^ 1, P ^ 1, B, P ^ 2 * C, by positivity, by positivity, gcd_aux hB 0 0,
      pe_cast hF (by ring) rfl (by ring), pe_cast hF (by ring) rfl (by ring),
      pe_cast (pe_refl _) (by ring) rfl rfl⟩
  · refine ⟨P ^ 2, P ^ 1, B, P * C, by positivity, by positivity, gcd_aux hB 1 0,
      pe_cast (pe_refl _) rfl rfl (by ring), pe_cast hF (by ring) rfl (by ring),
      pe_cast (pe_refl _) (by ring) rfl rfl⟩
  · refine ⟨P ^ 3, P ^ 1, B, C, by positivity, by positivity, gcd_aux hB 2 0,
      pe_cast (pe_refl _) rfl rfl (by ring), pe_cast hF (by ring) rfl (by ring),
      pe_cast ht (by ring) rfl rfl⟩

/-- `g` is properly equivalent to its translate by `x₀`, and the opposite form likewise. -/
theorem pe_translate (P m n x0 : ℤ) :
    ProperlyEquiv ⟨P, m, n⟩ ⟨P, m + 2 * P * x0, P * x0 ^ 2 + m * x0 + n⟩ :=
  ⟨1, x0, 0, 1, by ring, fun x y => by simp only [BQF.eval]; ring⟩

theorem pe_translate' (P m n x0 : ℤ) :
    ProperlyEquiv (BQF.mk P m n).opp ⟨P, -(m + 2 * P * x0), P * x0 ^ 2 + m * x0 + n⟩ :=
  ⟨1, -x0, 0, 1, by ring, fun x y => by simp only [BQF.eval, BQF.opp]; ring⟩

/-- Everything after the lattice has been put in the form `{x ≡ x₀ y (mod P^k)}`. -/
theorem general (f : BQF) (P m n x0 C : ℤ) (k : ℕ) (hP : 0 < P)
    (hf : ProperlyEquiv f ⟨P, m, n⟩) (hC : P * x0 ^ 2 + m * x0 + n = P ^ k * C)
    (u1 v1 u2 v2 : ℤ) (t : BQF)
    (hL : ∀ x y : ℤ, P ^ k ∣ x - x0 * y ↔ ∃ a b : ℤ, x = a * u1 + b * u2 ∧ y = a * v1 + b * v2)
    (hh : ∀ x y : ℤ, (BQF.mk P m n).eval (u1 * x + u2 * y) (v1 * x + v2 * y) = P ^ k * t.eval x y) :
    ProperlyEquiv f ⟨P, m + 2 * P * x0, P ^ k * C⟩ ∧
    ProperlyEquiv f.opp ⟨P, -(m + 2 * P * x0), P ^ k * C⟩ ∧
    (0 < u1 * v2 - u2 * v1 → ProperlyEquiv t ⟨P * P ^ k, m + 2 * P * x0, C⟩) ∧
    (u1 * v2 - u2 * v1 < 0 → ProperlyEquiv t ⟨P * P ^ k, -(m + 2 * P * x0), C⟩) := by
  have hQ : P ^ k ≠ 0 := pow_ne_zero _ hP.ne'
  have hQp : 0 < P ^ k := pow_pos hP _
  obtain ⟨a1, a2, b1, b2, hD, hdet, hev⟩ := core P m n (P ^ k) x0 C u1 v1 u2 v2 t hQ hC hL hh
  refine ⟨pe_cast (pe_trans hf (pe_translate P m n x0)) rfl rfl hC,
    pe_cast (pe_trans (pe_opp hf) (pe_translate' P m n x0)) rfl rfl hC, fun hpos => ?_,
    fun hneg => ?_⟩
  · rcases hD with hD | hD
    · exact pe_of_comp hev hD
    · rw [hdet, hD] at hpos; nlinarith
  · rcases hD with hD | hD
    · rw [hdet, hD] at hneg; nlinarith
    · exact pe_of_comp' hev hD

theorem not_dvd_m (f : BQF) (p : ℕ) (m n : ℤ) (hΔ : ¬ (p : ℤ) ∣ f.disc)
    (hf : ProperlyEquiv f ⟨p, m, n⟩) : ¬ (p : ℤ) ∣ m := by
  intro h
  apply hΔ
  rw [← disc_eq hf]
  simp only [BQF.disc]
  exact dvd_sub (dvd_pow h two_ne_zero) ((dvd_mul_left _ _).mul_right _)

end OMA.P_mo_283201_c2

open OMA.P_mo_283201_c2 OMA.S_mo_283201_c2 OMA.S_mo_283201_c2.BQF

theorem OMA.solution : type_of% @OMA.S_mo_283201_c2.main := by
  intro f p m n _ _ hp hΔ hf
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hm := not_dvd_m f p m n hΔ hf
  have hcopB : ∀ x0 : ℤ, IsCoprime (p : ℤ) (m + 2 * p * x0) := by
    intro x0
    rw [Prime.coprime_iff_not_dvd hpZ]
    intro h
    exact hm ((dvd_add_left ((dvd_mul_left _ _).mul_right _)).1 h)
  constructor
  · intro u1 v1 u2 v2 s hL hh
    have hmc : IsCoprime m (p : ℤ) := ((Prime.coprime_iff_not_dvd hpZ).2 hm).symm
    obtain ⟨u, v, huv⟩ := hmc
    set x0 := -n * u with hx0
    have hmx : m * x0 + n = (p : ℤ) * (n * v) := by
      rw [hx0]; linear_combination -n * huv
    have hL' : ∀ x y : ℤ, (p : ℤ) ^ 1 ∣ x - x0 * y ↔
        ∃ a b : ℤ, x = a * u1 + b * u2 ∧ y = a * v1 + b * v2 := by
      intro x y
      rw [← hL, pow_one]
      have e : m * x + n * y = m * (x - x0 * y) + (p : ℤ) * (n * v * y) := by
        linear_combination y * hmx
      rw [e, dvd_add_left (Dvd.intro _ rfl)]
      exact ⟨fun h => dvd_mul_of_dvd_right h _,
        fun h => (((Prime.coprime_iff_not_dvd hpZ).2 hm)).dvd_of_dvd_mul_left h⟩
    have hC : (p : ℤ) * x0 ^ 2 + m * x0 + n = (p : ℤ) ^ 1 * (x0 ^ 2 + n * v) := by
      linear_combination hmx
    have hh' : ∀ x y : ℤ, (BQF.mk p m n).eval (u1 * x + u2 * y) (v1 * x + v2 * y) =
        (p : ℤ) ^ 1 * s.eval x y := by
      intro x y; rw [pow_one]; exact hh x y
    obtain ⟨h1, h2, h3, h4⟩ := general f p m n x0 _ 1 hP hf hC u1 v1 u2 v2 s hL' hh'
    refine ⟨fun hpos => sq_comp hP (hcopB x0) (pe_cast h1 rfl rfl (by ring))
      (pe_cast (h3 hpos) (by ring) rfl rfl), fun hneg => ?_⟩
    have hcop' : IsCoprime (p : ℤ) (-(m + 2 * p * x0)) := (hcopB x0).neg_right
    exact sq_comp hP hcop' (pe_cast h2 rfl rfl (by ring)) (pe_cast (h4 hneg) (by ring) rfl rfl)
  · intro c' d' e' f' lam u1 v1 u2 v2 t hlam hc hd hfac hL hh
    have hc' : ¬ (p : ℤ) ∣ c' := by
      intro h
      have : (p : ℤ) ∣ lam * m := (dvd_sub_right h).1 hc
      rcases hpZ.dvd_or_dvd this with h' | h'
      · exact hlam h'
      · exact hm h'
    have hcop : IsCoprime c' ((p : ℤ) ^ 3) :=
      (((Prime.coprime_iff_not_dvd hpZ).2 hc').symm).pow_right
    obtain ⟨u, v, huv⟩ := id hcop
    set x0 := -d' * u with hx0
    have hcx : c' * x0 + d' = (p : ℤ) ^ 3 * (d' * v) := by
      rw [hx0]; linear_combination -d' * huv
    have hL' : ∀ x y : ℤ, (p : ℤ) ^ 3 ∣ x - x0 * y ↔
        ∃ a b : ℤ, x = a * u1 + b * u2 ∧ y = a * v1 + b * v2 := by
      intro x y
      rw [← hL]
      have e : c' * x + d' * y = c' * (x - x0 * y) + (p : ℤ) ^ 3 * (d' * v * y) := by
        linear_combination y * hcx
      rw [e, dvd_add_left (Dvd.intro _ rfl)]
      exact ⟨fun h => dvd_mul_of_dvd_right h _, fun h => hcop.symm.dvd_of_dvd_mul_left h⟩
    have hg : (p : ℤ) ^ 3 ∣ (p : ℤ) * x0 ^ 2 + m * x0 + n := by
      have h1 := hfac x0 1
      have h2 : (p : ℤ) ^ 3 ∣ (c' * x0 + d' * 1) * (e' * x0 + f' * 1) :=
        dvd_mul_of_dvd_left (by rw [mul_one, hcx]; exact Dvd.intro _ rfl) _
      have := dvd_add h1 h2
      rw [sub_add_cancel] at this
      simpa [BQF.eval] using this
    obtain ⟨C, hC⟩ := hg
    obtain ⟨h1, h2, h3, h4⟩ := general f p m n x0 C 3 hP hf hC u1 v1 u2 v2 t hL' hh
    refine ⟨fun hpos => fourth_comp hP (hcopB x0) h1 (h3 hpos), fun hneg => ?_⟩
    exact fourth_comp hP (hcopB x0).neg_right h2 (h4 hneg)
