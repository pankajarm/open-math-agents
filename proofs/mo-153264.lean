import OMAStatements.S_mo_153264
import Mathlib
-- Credit: @pankajarm

namespace OMA.X153264

open Module OMA.S_mo_153264

section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] (o : Twist G)

theorem w1 (a b : G) : o.w 1 a b = 1 := (o.norm a b).1
theorem w2 (a b : G) : o.w a 1 b = 1 := (o.norm a b).2.1
theorem w3 (a b : G) : o.w a b 1 = 1 := (o.norm a b).2.2

theorem w_ne (a b c : G) : o.w a b c ≠ 0 := by
  intro h
  have := o.unit a b c
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem theta_ne (g x y : G) : theta o g x y ≠ 0 := by
  unfold theta
  exact div_ne_zero (mul_ne_zero (w_ne o _ _ _) (w_ne o _ _ _)) (w_ne o _ _ _)

theorem theta_one_mid (g x : G) : theta o g 1 x = 1 := by
  simp [theta, w1, w2, w3]

theorem theta_one_right (g x : G) : theta o g x 1 = 1 := by
  simp [theta, w1, w2, w3]

theorem gamma_one (a b : G) : gamma o 1 a b = 1 := by
  simp [gamma, w1, w2, w3]

theorem conjBy_one (g : G) : conjBy g 1 = g := by simp [conjBy]

theorem conjBy_inj (g h x : G) : conjBy g x = conjBy h x ↔ g = h := by
  simp [conjBy]

theorem conj_iff (g h x : G) : x * h * x⁻¹ = g ↔ h = conjBy g x := by
  unfold conjBy
  constructor
  · rintro rfl
    group
  · rintro rfl
    group

variable {V : Type} [AddCommGroup V] [Module ℂ V] (D : Act G V)

theorem L1 (hD : DPR o D) (g h x : G) : D g 1 * D h x = if h = g then D g x else 0 := by
  rw [hD.2 g 1 h x]
  simp only [conjBy_one, theta_one_mid, one_smul, one_mul]

theorem L2 (hD : DPR o D) (g x : G) : D g 1 * move D x = D g x := by
  unfold move
  rw [Finset.mul_sum]
  simp_rw [L1 o D hD]
  simp

theorem L3 (hD : DPR o D) (g x : G) : move D x * D (conjBy g x) 1 = D g x := by
  unfold move
  rw [Finset.sum_mul]
  have : ∀ h, D h x * D (conjBy g x) 1 = if h = g then D g x else 0 := by
    intro h
    rw [hD.2 h x]
    by_cases hh : h = g
    · subst hh
      simp [theta_one_right]
    · rw [if_neg (by rw [conjBy_inj]; exact fun e => hh e.symm), if_neg hh]
  simp_rw [this]
  simp

theorem L4 (hD : DPR o D) (g x y : G) : D g x * move D y = theta o g x y • D g (x*y) := by
  unfold move
  rw [Finset.mul_sum]
  simp_rw [hD.2 g x]
  simp

theorem TT (hD : DPR o D) (x y : G) :
    move D x * move D y = ∑ g, theta o g x y • D g (x*y) := by
  conv_lhs => rw [← one_mul (move D x), ← hD.1]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [L2 o D hD, L4 o D hD]

theorem rinv (hD : DPR o D) (x : G) :
    move D x * (move D x⁻¹ * ∑ h, (theta o h x x⁻¹)⁻¹ • D h 1) = 1 := by
  rw [← mul_assoc, TT o D hD, mul_inv_cancel, Finset.sum_mul]
  conv_rhs => rw [← hD.1]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [Finset.mul_sum]
  simp_rw [smul_mul_smul_comm, L1 o D hD g _ 1]
  simp [mul_inv_cancel₀ (theta_ne o g x x⁻¹)]

theorem bij [FiniteDimensional ℂ V] (hD : DPR o D) (x : G) : Function.Bijective (move D x) := by
  have hs : Function.Surjective (move D x) := by
    intro v
    refine ⟨(move D x⁻¹ * ∑ h, (theta o h x x⁻¹)⁻¹ • D h 1) v, ?_⟩
    rw [← Module.End.mul_apply, rinv o D hD]
    rfl
  exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩

theorem part1 [FiniteDimensional ℂ V] (hD : DPR o D) :
    Bundle o (sector D) (move D) ∧ assemble (sector D) (move D) = D := by
  refine ⟨⟨hD.1, ?_, hD.1, bij o D hD, ?_, ?_⟩, ?_⟩
  · intro g h
    simp only [sector]
    rw [L1 o D hD]
  · intro g x
    simp only [sector]
    rw [L2 o D hD, L3 o D hD]
  · intro g x y
    simp only [sector]
    rw [L2 o D hD, L4 o D hD, L2 o D hD]
  · funext g x
    exact L2 o D hD g x

theorem part2 (P T : G → End ℂ V) (hB : Bundle o P T) :
    DPR o (assemble P T) ∧ sector (assemble P T) = P ∧ move (assemble P T) = T := by
  obtain ⟨hsum, horth, hT1, -, hcomm, hmul⟩ := hB
  have TP : ∀ x h, T x * P h = P (x*h*x⁻¹) * T x := by
    intro x h
    have := (hcomm (x*h*x⁻¹) x).symm
    rwa [show conjBy (x*h*x⁻¹) x = h by unfold conjBy; group] at this
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [assemble, hT1, mul_one]
    exact hsum
  · intro g x h y
    simp only [assemble]
    have e : P g * T x * (P h * T y) = (P g * P (x*h*x⁻¹)) * T x * T y := by
      rw [mul_assoc (P g) (T x), ← mul_assoc (T x), TP]
      simp only [mul_assoc]
    rw [e, horth]
    by_cases hc : x * h * x⁻¹ = g
    · rw [if_pos hc, if_pos ((conj_iff g h x).mp hc), hmul]
    · rw [if_neg hc, if_neg (fun h' => hc ((conj_iff g h x).mpr h'))]
      simp
  · funext g
    simp [sector, assemble, hT1]
  · funext x
    simp only [move, assemble]
    rw [← Finset.sum_mul, hsum, one_mul]

theorem L1app (hD : DPR o D) (g h x : G) (u : V) :
    D g 1 (D h x u) = if h = g then D g x u else 0 := by
  rw [← Module.End.mul_apply, L1 o D hD]
  split_ifs <;> rfl

theorem L2app (hD : DPR o D) (g x : G) (u : V) : D g 1 (move D x u) = D g x u := by
  rw [← Module.End.mul_apply, L2 o D hD]

theorem move_apply (x : G) (u : V) : move D x u = ∑ g, D g x u := by
  simp [move]

end

theorem part3 {K : Type} [Group K] [Fintype K] [DecidableEq K] (w : Twist K)
    {A B C : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    (D : Act K A) (E : Act K B) (H : Act K C)
    (hD : DPR w D) (hE : DPR w E) (hH : DPR w H) (L : A →ₗ[ℂ] B →ₗ[ℂ] C) :
    Fusion w D E H L ↔ Orbifold w D E H L := by
  constructor
  · intro hF
    constructor
    · intro g u v
      simp only [sector]
      rw [hF g 1 u v]
      simp [gamma_one]
    · intro x u v
      simp only [sector, L2app w D hD, L2app w E hE]
      rw [move_apply]
      exact Finset.sum_congr rfl (fun g _ => hF g x u v)
  · rintro ⟨h1, h2⟩ g x u v
    have h1' : ∀ g u v, H g 1 (L u v) = ∑ b, L (D b 1 u) (E (b⁻¹*g) 1 v) := h1
    have inner : ∀ a g' : K, ∑ b, L (D b 1 (D a x u)) (E (b⁻¹*g) 1 (E (a⁻¹*g') x v)) =
        if g' = g then L (D a x u) (E (a⁻¹*g) x v) else 0 := by
      intro a g'
      rw [Finset.sum_eq_single a]
      · rw [L1app w D hD, if_pos rfl, L1app w E hE]
        by_cases hg : g' = g
        · subst hg
          simp
        · rw [if_neg (by simpa using hg), if_neg hg, map_zero]
      · intro b _ hb
        rw [L1app w D hD, if_neg (Ne.symm hb)]
        simp
      · simp
    calc H g x (L u v) = H g 1 (move H x (L u v)) := (L2app w H hH g x _).symm
      _ = H g 1 (∑ g', ∑ a, gamma w x a (a⁻¹*g') • L (D a x u) (E (a⁻¹*g') x v)) := by
        rw [h2]
        simp only [sector, L2app w D hD, L2app w E hE]
      _ = ∑ g', ∑ a, gamma w x a (a⁻¹*g') •
            ∑ b, L (D b 1 (D a x u)) (E (b⁻¹*g) 1 (E (a⁻¹*g') x v)) := by
        simp only [map_sum, map_smul, h1']
      _ = ∑ g', ∑ a, gamma w x a (a⁻¹*g') •
            (if g' = g then L (D a x u) (E (a⁻¹*g) x v) else 0) := by
        simp only [inner]
      _ = ∑ a, gamma w x a (a⁻¹*g) • L (D a x u) (E (a⁻¹*g) x v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        simp only [smul_ite, smul_zero]
        rw [Finset.sum_ite_eq']
        simp

end OMA.X153264

theorem OMA.solution : type_of% @OMA.S_mo_153264.main := by
  intro K _ _ _ w A B C _ _ _ _ _ _ _
  exact ⟨fun D hD => OMA.X153264.part1 w D hD, fun P T hB => OMA.X153264.part2 w P T hB,
    fun D E H hD hE hH L => OMA.X153264.part3 w D E H hD hE hH L⟩
