import OMAStatements.S_mo_450333_c2
import Mathlib

open OMA.S_mo_450333_c2

namespace W4b450333

variable {n : ℕ}

theorem act_even {b : Multiplicative ℤ} (h : Even b.toAdd) (x : Multiplicative (Fin n → ℤ)) :
    act n b x = x := by
  obtain ⟨k, hk⟩ := h
  have e : act n b = (MulEquiv.inv (Multiplicative (Fin n → ℤ)) : MulAut _) ^ b.toAdd := rfl
  have sq : (MulEquiv.inv (Multiplicative (Fin n → ℤ)) : MulAut _) * MulEquiv.inv _ = 1 := by
    ext1 y
    exact inv_inv y
  rw [e, hk, ← two_mul, zpow_mul, zpow_two, sq, one_zpow]
  rfl

theorem act_odd {b : Multiplicative ℤ} (h : Odd b.toAdd) (x : Multiplicative (Fin n → ℤ)) :
    act n b x = x⁻¹ := by
  obtain ⟨k, hk⟩ := h
  have e : act n b = act n (Multiplicative.ofAdd (2 * k)) * act n (Multiplicative.ofAdd 1) := by
    rw [← map_mul, ← ofAdd_add, ← hk]
    rfl
  rw [e, MulAut.mul_apply, act_even (by simp)]
  change ((MulEquiv.inv (Multiplicative (Fin n → ℤ)) : MulAut _) ^ (1 : ℤ)) x = x⁻¹
  rw [zpow_one]
  rfl

theorem two_torsion {x y : Multiplicative (Fin n → ℤ)} (h : x * x = y * y) : x = y := by
  have h : x.toAdd + x.toAdd = y.toAdd + y.toAdd := congrArg Multiplicative.toAdd h
  apply Multiplicative.toAdd.injective
  funext i
  have := congrFun h i
  simp only [Pi.add_apply] at this
  omega

theorem comm_iff (g h : Flat n) :
    h ∈ Subgroup.centralizer {g} ↔
      g.left * act n g.right h.left = h.left * act n h.right g.left := by
  rw [Subgroup.mem_centralizer_singleton_iff, SemidirectProduct.ext_iff]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, mul_comm g.right h.right,
    and_true]
  exact eq_comm

/-- `v ↦ (tail v, 2 v₀)`. -/
def torusHom (n : ℕ) : Multiplicative (Fin (n + 1) → ℤ) →* Flat n :=
  MonoidHom.mk' (fun v => ⟨Multiplicative.ofAdd (Fin.tail v.toAdd),
      Multiplicative.ofAdd (2 * v.toAdd 0)⟩) (by
    intro v w
    apply SemidirectProduct.ext
    · rw [SemidirectProduct.mul_left, act_even (by simp)]
      rfl
    · rw [SemidirectProduct.mul_right]
      change Multiplicative.ofAdd (2 * (v.toAdd 0 + w.toAdd 0)) = _
      rw [mul_add, ofAdd_add])

/-- `k ↦ (if k is odd then x else 0, k)`. -/
def circleHom (x : Multiplicative (Fin n → ℤ)) : Multiplicative ℤ →* Flat n :=
  MonoidHom.mk' (fun k => ⟨if Even k.toAdd then 1 else x, k⟩) (by
    intro k l
    apply SemidirectProduct.ext
    · rw [SemidirectProduct.mul_left]
      change (if Even (k.toAdd + l.toAdd) then 1 else x) = _
      rcases Int.even_or_odd k.toAdd with hk | hk <;> rcases Int.even_or_odd l.toAdd with hl | hl
      · simp [hk, hl, hk.add hl, act_even hk]
      · simp [hk, Int.not_even_iff_odd.mpr hl, Int.not_even_iff_odd.mpr (hk.add_odd hl), act_even hk]
      · simp [hl, Int.not_even_iff_odd.mpr hk, Int.not_even_iff_odd.mpr (hk.add_even hl)]
      · simp [Int.not_even_iff_odd.mpr hl, Int.not_even_iff_odd.mpr hk, hk.add_odd hl, act_odd hk]
    · rfl)

end W4b450333

open W4b450333

theorem OMA.solution : type_of% @OMA.S_mo_450333_c2.main := by
  intro n hn
  refine ⟨?_, ?_, fun g => ⟨?_, ?_, ?_⟩⟩
  · intro g hg k hk h
    apply hg
    have hr : g.right ^ k = 1 := by
      have := congrArg SemidirectProduct.rightHom h
      rwa [map_pow, map_one] at this
    have hr : g.right = 1 := by
      have h0 : k • g.right.toAdd = 0 := congrArg Multiplicative.toAdd hr
      exact Multiplicative.toAdd.injective ((smul_eq_zero.mp h0).resolve_left hk)
    have e : g = SemidirectProduct.inl g.left := SemidirectProduct.ext rfl hr
    have hl : g.left ^ k = 1 := by
      rw [e, ← map_pow] at h
      exact SemidirectProduct.inl_injective (h.trans (map_one _).symm)
    have h0 : k • g.left.toAdd = 0 := congrArg Multiplicative.toAdd hl
    have hl : g.left = 1 :=
      Multiplicative.toAdd.injective ((smul_eq_zero.mp h0).resolve_left hk)
    exact SemidirectProduct.ext hl hr
  · let x : Multiplicative (Fin n → ℤ) := Multiplicative.ofAdd fun _ => 1
    refine ⟨⟨x, 1⟩, ⟨1, Multiplicative.ofAdd 1⟩, fun h => ?_⟩
    have h := (comm_iff _ _).mp (Subgroup.mem_centralizer_singleton_iff.mpr h.symm)
    simp only [map_one, mul_one, one_mul] at h
    rw [act_odd (by simp)] at h
    have := congrFun (congrArg Multiplicative.toAdd h) ⟨0, hn⟩
    change (1 : ℤ) = -1 at this
    omega
  · intro hb ha
    rw [eq_top_iff]
    intro h _
    rw [comm_iff, ha, act_even hb, map_one, mul_one, one_mul]
  · intro hb ha
    have inj : Function.Injective (torusHom n) := by
      intro v w h
      have h1 : Fin.tail v.toAdd = Fin.tail w.toAdd := congrArg (fun z => z.left.toAdd) h
      have h2 : 2 * v.toAdd 0 = 2 * w.toAdd 0 := congrArg (fun z => z.right.toAdd) h
      apply Multiplicative.toAdd.injective
      funext i
      refine Fin.cases (by omega) (fun j => congrFun h1 j) i
    have rng : (torusHom n).range = Subgroup.centralizer {g} := by
      ext h
      rw [comm_iff, act_even hb, mul_comm, mul_right_inj]
      constructor
      · rintro ⟨v, rfl⟩
        exact (act_even (even_two_mul (v.toAdd 0)) _).symm
      · intro e
        rcases Int.even_or_odd h.right.toAdd with hh | hh
        · obtain ⟨k, hk⟩ := hh
          refine ⟨Multiplicative.ofAdd (Fin.cons k h.left.toAdd), SemidirectProduct.ext rfl ?_⟩
          apply Multiplicative.toAdd.injective
          change 2 * k = _
          omega
        · rw [act_odd hh] at e
          exact absurd (two_torsion (by rw [mul_one]; nth_rw 2 [e]; exact mul_inv_cancel _)) ha
    exact ⟨((MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr rng)).symm⟩
  · intro hb
    have inj : Function.Injective (circleHom g.left) := fun k l h => congrArg (·.right) h
    have rng : (circleHom g.left).range = Subgroup.centralizer {g} := by
      ext h
      rw [comm_iff, act_odd hb]
      constructor
      · rintro ⟨k, rfl⟩
        change g.left * (if Even k.toAdd then 1 else g.left)⁻¹ =
          (if Even k.toAdd then 1 else g.left) * act n k g.left
        rcases Int.even_or_odd k.toAdd with hk | hk
        · simp [hk, act_even hk]
        · simp [Int.not_even_iff_odd.mpr hk, act_odd hk]
      · intro e
        refine ⟨h.right, SemidirectProduct.ext ?_ rfl⟩
        change (if Even h.right.toAdd then 1 else g.left) = h.left
        rcases Int.even_or_odd h.right.toAdd with hh | hh
        · rw [if_pos hh]
          rw [act_even hh, mul_comm, mul_left_inj] at e
          exact two_torsion (by rw [one_mul]; nth_rw 1 [← e]; exact (inv_mul_cancel _).symm)
        · rw [if_neg (Int.not_even_iff_odd.mpr hh)]
          rw [act_odd hh, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul] at e
          exact two_torsion e
    exact ⟨((MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr rng)).symm⟩
