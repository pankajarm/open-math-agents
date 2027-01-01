import OMAStatements.S_mo_392894_c2
import Mathlib

namespace P3g
open OMA.S_mo_392894_c2

noncomputable def e (j : ℕ) : H := lp.single 2 j 1

theorem e_apply (j i : ℕ) : (e j) i = if i = j then 1 else 0 := by
  rw [e, lp.single_apply]; simp [Pi.single_apply]

theorem inner_e (i : ℕ) (x : H) : inner ℂ (e i) x = x i := by
  rw [e, lp.inner_single_left]; simp

theorem row (A : H →L[ℂ] H) (i : ℕ) (x : H) : HasSum (fun j => x j * A (e j) i) (A x i) := by
  have hs := lp.hasSum_single (p := 2) (by norm_num) x
  have := hs.mapL ((innerSL ℂ (e i)).comp A)
  have h1 : ((innerSL ℂ (e i)).comp A) x = A x i := inner_e i (A x)
  rw [h1] at this
  refine this.congr_fun (fun j => ?_)
  have h2 : (lp.single 2 j (x j) : H) = x j • e j := by
    rw [e, ← lp.single_smul]; simp
  rw [h2, map_smul]
  change _ = x j * inner ℂ (e i) (A (e j))
  rw [inner_e]

theorem coord_ext (A B : H →L[ℂ] H) (i : ℕ) (c : ℂ) (h : ∀ j, A (e j) i = c * B (e j) i) (x : H) :
    A x i = c * B x i := by
  refine (row A i x).unique (((row B i x).mul_left c).congr_fun (fun j => ?_))
  rw [h j]; ring

/-- left shift -/
theorem exL : ∃ L : H →L[ℂ] H, ∀ x i, L x i = x (i + 1) := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hs : ∀ x : H, Summable fun i => ‖x i‖ ^ (2 : ENNReal).toReal := fun x => (memℓp_gen_iff h2).1 x.2
  have hm : ∀ x : H, Memℓp (fun i => x (i + 1)) 2 := fun x =>
    (memℓp_gen_iff h2).2 ((hs x).comp_injective (add_left_injective 1))
  let L0 : H →ₗ[ℂ] H :=
    { toFun := fun x => ⟨fun i => x (i + 1), hm x⟩
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }
  refine ⟨L0.mkContinuous 1 (fun x => ?_), fun x i => rfl⟩
  rw [one_mul]
  apply lp.norm_le_of_tsum_le h2 (norm_nonneg _)
  rw [lp.norm_rpow_eq_tsum h2 x]
  exact tsum_comp_le_tsum_of_inj (hs x) (fun i => by positivity) (add_left_injective 1)

/-- operators that are diagonal outside a finite block -/
theorem inj_of_surj (F X : H →L[ℂ] H) (hX : F * X = 1) (N : ℕ) (c : ℕ → ℂ)
    (hF : ∀ i, N ≤ i → ∀ x, F x i = c i * x i) : ∀ x, F x = 0 → x = 0 := by
  have hsurj : ∀ y, F (X y) = y := fun y => by
    have := congrArg (fun T : H →L[ℂ] H => T y) hX; simpa using this
  have hc : ∀ i, N ≤ i → c i ≠ 0 := by
    intro i hi h0
    have h1 := hF i hi (X (e i))
    rw [hsurj, h0, zero_mul, e_apply] at h1
    simp at h1
  let W : Submodule ℂ H :=
    { carrier := {x | ∀ i, N ≤ i → x i = 0}
      zero_mem' := fun i _ => rfl
      add_mem' := fun {x y} hx hy i hi => by
        change x i + y i = 0; rw [hx i hi, hy i hi, add_zero]
      smul_mem' := fun r x hx i hi => by
        change r * x i = 0; rw [hx i hi, mul_zero] }
  have : FiniteDimensional ℂ W := by
    let r : W →ₗ[ℂ] (Fin N → ℂ) :=
      { toFun := fun x i => (x : H) i
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl }
    apply FiniteDimensional.of_injective r
    intro x y h
    apply Subtype.ext
    ext i
    by_cases hi : N ≤ i
    · rw [x.2 i hi, y.2 i hi]
    · exact congrFun h ⟨i, by omega⟩
  have hW : ∀ x ∈ W, F x ∈ W := fun x hx i hi => by rw [hF i hi, hx i hi, mul_zero]
  have hW' : ∀ x, F x ∈ W → x ∈ W := fun x hx i hi => by
    have := hx i hi
    rw [hF i hi] at this
    exact (mul_eq_zero.1 this).resolve_left (hc i hi)
  let G : W →ₗ[ℂ] W := (F : H →ₗ[ℂ] H).restrict hW
  have hG : Function.Surjective G := by
    intro y
    exact ⟨⟨X y, hW' _ (by rw [hsurj]; exact y.2)⟩, Subtype.ext (hsurj y)⟩
  have hG' : Function.Injective G := LinearMap.injective_iff_surjective.2 hG
  intro x hx
  have hxW : x ∈ W := hW' x (by rw [hx]; exact W.zero_mem)
  have : (⟨x, hxW⟩ : W) = 0 := hG' (by apply Subtype.ext; rw [map_zero]; exact hx)
  exact congrArg Subtype.val this

theorem fin_d2 (F : H →L[ℂ] H) (hF : HasFinitePropagation d2 F) : ∃ (N : ℕ) (c : ℕ → ℂ),
    ∀ i, N ≤ i → ∀ x, F x i = c i * x i := by
  obtain ⟨R, hR⟩ := hF
  refine ⟨R + 1, fun i => F (e i) i, fun i hi x => ?_⟩
  refine coord_ext F 1 i _ (fun j => ?_) x
  change F (e j) i = F (e i) i * (e j) i
  rw [e_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, mul_zero]
    apply hR
    have h1 : (i : ℤ) ^ 2 - (j : ℤ) ^ 2 = (i - j) * (i + j) := by ring
    rw [d2, h1, Int.natAbs_mul]
    have h2 : 1 ≤ ((i : ℤ) - j).natAbs := by omega
    have h3 : R < ((i : ℤ) + j).natAbs := by omega
    nlinarith

theorem unit_d2 (F X : H →L[ℂ] H) (hF : HasFinitePropagation d2 F) (hX : F * X = 1) : X * F = 1 := by
  obtain ⟨N, c, h⟩ := fin_d2 F hF
  have hi := inj_of_surj F X hX N c h
  ext1 x
  have : F (X (F x) - x) = 0 := by
    have h1 := congrArg (fun T : H →L[ℂ] H => T (F x)) hX
    have h2 : F (X (F x)) = F x := by simpa using h1
    rw [map_sub, h2, sub_self]
  have := sub_eq_zero.1 (hi _ this)
  simpa using this

/-- in the closure a right inverse is a left inverse -/
theorem finite_d2 (S T : H →L[ℂ] H) (hS : S ∈ uniformRoe d2) (h : S * T = 1) : T * S = 1 := by
  obtain ⟨F, hF, hd⟩ := Metric.mem_closure_iff.1 hS (1 / (‖T‖ + 1)) (by positivity)
  rw [dist_eq_norm] at hd
  have hu : IsUnit (1 - (S - F) * T) := by
    apply isUnit_one_sub_of_norm_lt_one
    calc ‖(S - F) * T‖ ≤ ‖S - F‖ * ‖T‖ := norm_mul_le _ _
      _ ≤ 1 / (‖T‖ + 1) * ‖T‖ := by gcongr
      _ < 1 := by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
  have e1 : 1 - (S - F) * T = F * T := by rw [sub_mul, h]; abel
  rw [e1] at hu
  obtain ⟨u, hu⟩ := hu
  have e2 : F * (T * ↑u⁻¹) = 1 := by rw [← mul_assoc, ← hu, Units.mul_inv]
  have e3 := unit_d2 F _ hF e2
  have hTu : IsUnit T := by
    refine ⟨⟨T, ↑u⁻¹ * F, by rw [← mul_assoc]; exact e3, by rw [mul_assoc, ← hu, Units.inv_mul]⟩, rfl⟩
  obtain ⟨t, rfl⟩ := hTu
  have : S = ↑t⁻¹ := by
    calc S = S * (↑t * ↑t⁻¹) := by rw [Units.mul_inv, mul_one]
      _ = ↑t⁻¹ := by rw [← mul_assoc, h, one_mul]
  rw [this, Units.mul_inv]

end P3g

open OMA.S_mo_392894_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_392894_c2.main := by
  rintro ⟨Φ, hΦ, hm⟩
  obtain ⟨L, hL⟩ := P3g.exL
  let S := ContinuousLinearMap.adjoint L
  have hSe : ∀ x i, S x i = inner ℂ (L (P3g.e i)) x := by
    intro x i
    rw [← P3g.inner_e, ContinuousLinearMap.adjoint_inner_right]
  have hL0 : L (P3g.e 0) = 0 := by
    ext i; rw [hL, P3g.e_apply]; simp
  have hL1 : ∀ j, L (P3g.e (j + 1)) = P3g.e j := by
    intro j; ext i; rw [hL, P3g.e_apply, P3g.e_apply]; simp
  have hS0 : ∀ x, S x 0 = 0 := by intro x; rw [hSe, hL0, inner_zero_left]
  have hS1 : ∀ x i, S x (i + 1) = x i := by intro x i; rw [hSe, hL1, P3g.inner_e]
  have hLS : L * S = 1 := by
    ext x i
    change L (S x) i = x i
    rw [hL, hS1]
  have mL : L ∈ uniformRoe d1 := by
    refine subset_closure ⟨1, fun i j h => ?_⟩
    change L (P3g.e j) i = 0
    rw [hL, P3g.e_apply, if_neg]
    rintro rfl; simp [d1] at h
  have mS : S ∈ uniformRoe d1 := by
    refine subset_closure ⟨1, fun i j h => ?_⟩
    change S (P3g.e j) i = 0
    rcases i with _ | i
    · exact hS0 _
    · rw [hS1, P3g.e_apply, if_neg]
      rintro rfl; simp [d1] at h
  have mSL : S * L ∈ uniformRoe d1 := by
    refine subset_closure ⟨0, fun i j h => ?_⟩
    change S (L (P3g.e j)) i = 0
    rcases i with _ | i
    · exact hS0 _
    · rw [hS1, hL, P3g.e_apply, if_neg]
      rintro rfl; simp [d1] at h
  have m1 : (1 : H →L[ℂ] H) ∈ uniformRoe d1 := by
    refine subset_closure ⟨0, fun i j h => ?_⟩
    change (P3g.e j) i = 0
    rw [P3g.e_apply, if_neg]
    rintro rfl; simp [d1] at h
  have m1' : (1 : H →L[ℂ] H) ∈ uniformRoe d2 := by
    refine subset_closure ⟨0, fun i j h => ?_⟩
    change (P3g.e j) i = 0
    rw [P3g.e_apply, if_neg]
    rintro rfl; simp [d2] at h
  have hΦ1 : Φ 1 = 1 := by
    obtain ⟨y, hy, hy1⟩ := hΦ.surjOn m1'
    have := hm 1 m1 y hy
    rw [one_mul, hy1, mul_one] at this
    exact this.symm
  have h1 : Φ L * Φ S = 1 := by rw [← hm L mL S mS, hLS, hΦ1]
  have h2 := P3g.finite_d2 _ _ (hΦ.mapsTo mL) h1
  rw [← hm S mS L mL, ← hΦ1] at h2
  have h3 := hΦ.injOn mSL m1 h2
  have h4 : S (L (P3g.e 0)) 0 = (P3g.e 0) 0 :=
    congrArg (fun T : H →L[ℂ] H => T (P3g.e 0) 0) h3
  rw [hS0, P3g.e_apply] at h4
  simp at h4
