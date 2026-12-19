import OMAStatements.S_mo_384311
import Mathlib

namespace OMA.W3011.mo384311

open OMA.S_mo_384311 CliffordAlgebra

theorem Q_apply {d : ℕ} (v : Fin d → ℝ) : euclideanForm d v = -∑ i, v i * v i := by
  simp [euclideanForm]

theorem Q_single {d : ℕ} (i : Fin d) : euclideanForm d (Pi.single i 1) = -1 := by
  rw [Q_apply]
  simp [Pi.single_apply]

theorem polar_single {d : ℕ} (i j : Fin d) (h : i ≠ j) :
    QuadraticMap.polar (euclideanForm d) (Pi.single i 1) (Pi.single j 1) = 0 := by
  simp only [QuadraticMap.polar, Q_apply, Pi.add_apply]
  have e : ∀ k, ((Pi.single i 1 : Fin d → ℝ) k + (Pi.single j 1 : Fin d → ℝ) k) *
      ((Pi.single i 1 : Fin d → ℝ) k + (Pi.single j 1 : Fin d → ℝ) k) =
      (Pi.single i 1 : Fin d → ℝ) k * (Pi.single i 1 : Fin d → ℝ) k +
        (Pi.single j 1 : Fin d → ℝ) k * (Pi.single j 1 : Fin d → ℝ) k := by
    intro k
    by_cases hi : k = i
    · subst hi; simp [h]
    · simp [Pi.single_apply, hi]
  simp only [e, Finset.sum_add_distrib]
  ring

theorem axis_sq {d : ℕ} (i : Fin d) : axis i * axis i = -1 := by
  rw [axis, ι_sq_scalar, Q_single, map_neg, map_one]

theorem axis_anti {d : ℕ} (i j : Fin d) (h : i ≠ j) : axis i * axis j = -(axis j * axis i) := by
  have := ι_mul_ι_add_swap (Q := euclideanForm d) (Pi.single i 1) (Pi.single j 1)
  rw [polar_single i j h, map_zero] at this
  exact eq_neg_of_add_eq_zero_left this

instance instNontrivialCl (d : ℕ) : Nontrivial (Cl d) := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  infer_instance

theorem ne_zero_of_spin {d : ℕ} {x : Cl d} (hx : x ∈ spinGroup (euclideanForm d)) : x ≠ 0 := by
  intro h0
  have := spinGroup.star_mul_self_of_mem hx
  rw [h0, mul_zero] at this
  exact zero_ne_one this

theorem self_ne_neg {d : ℕ} {x : Cl d} (hx : x ≠ 0) : x ≠ -x := by
  intro h
  apply hx
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel x
  have : x = (1 / 2 : ℝ) • ((2 : ℝ) • x) := by
    rw [smul_smul]; norm_num
  rw [this, h2, smul_zero]

theorem dual_ext {d : ℕ} {x y : Cl d} (h : ∀ L : Cl d →ₗ[ℝ] ℝ, L x = L y) : x = y := by
  have := (Module.forall_dual_apply_eq_zero_iff ℝ (x - y)).mp (fun L => by
    rw [map_sub, sub_eq_zero]; exact h L)
  exact sub_eq_zero.mp this

theorem pin_of_unit {d : ℕ} (v : Fin d → ℝ) (hv : euclideanForm d v = -1) :
    ι (euclideanForm d) v ∈ pinGroup (euclideanForm d) := by
  have hsq : ι (euclideanForm d) v * ι (euclideanForm d) v = -1 := by
    rw [ι_sq_scalar, hv, map_neg, map_one]
  let u : (Cl d)ˣ := ⟨ι (euclideanForm d) v, -ι (euclideanForm d) v,
    by rw [mul_neg, hsq, neg_neg], by rw [neg_mul, hsq, neg_neg]⟩
  refine ⟨⟨u, Subgroup.subset_closure ⟨v, rfl⟩, rfl⟩, ?_⟩
  show ι (euclideanForm d) v ∈ unitary (Cl d)
  rw [Unitary.mem_iff, star_ι]
  constructor
  · rw [neg_mul, hsq, neg_neg]
  · rw [mul_neg, hsq, neg_neg]

theorem spin_of_two {d : ℕ} (a b : Fin d → ℝ) (ha : euclideanForm d a = -1)
    (hb : euclideanForm d b = -1) :
    ι (euclideanForm d) a * ι (euclideanForm d) b ∈ spinGroup (euclideanForm d) := by
  refine ⟨Submonoid.mul_mem _ (pin_of_unit a ha) (pin_of_unit b hb), ?_⟩
  show _ ∈ even (euclideanForm d)
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule]
  exact ι_mul_ι_mem_evenOdd_zero _ a b

theorem class_neg {d : ℕ} (amb : Bool) (x y : Cl d) :
    ((-x) = (if amb then -(-y) else -y)) ↔ (x = (if amb then -y else y)) := by
  cases amb <;> simp [neg_eq_iff_eq_neg]

/-- Part 1. -/
theorem part1 {d : ℕ} (amb : Bool) (f g : FrameLoop d) (hfg : SameFrames f g) :
    inducedClass amb f = inducedClass amb g := by
  let S : Set unitInterval := {t | g.lift t = f.lift t}
  let T : Set unitInterval := {t | g.lift t = -f.lift t}
  have hS : S = ⋂ L : Cl d →ₗ[ℝ] ℝ, {t | L (g.lift t) = L (f.lift t)} := by
    ext t
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, S]
    exact ⟨fun h L => by rw [h], fun h => dual_ext h⟩
  have hT : T = ⋂ L : Cl d →ₗ[ℝ] ℝ, {t | L (g.lift t) = -L (f.lift t)} := by
    ext t
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, T]
    exact ⟨fun h L => by rw [h, map_neg], fun h => dual_ext (fun L => by rw [h L, map_neg])⟩
  have hSc : IsClosed S := by
    rw [hS]
    exact isClosed_iInter fun L => isClosed_eq (g.continuous L) (f.continuous L)
  have hTc : IsClosed T := by
    rw [hT]
    exact isClosed_iInter fun L => isClosed_eq (g.continuous L) (f.continuous L).neg
  have hcompl : Sᶜ = T := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S, T]
    constructor
    · intro h; exact (hfg t).resolve_left h
    · intro h h'
      have hf0 : f.lift t ≠ 0 := ne_zero_of_spin (f.spin t)
      exact self_ne_neg hf0 (h'.symm.trans h)
  have hSo : IsOpen S := by
    rw [← isClosed_compl_iff, hcompl]; exact hTc
  rcases isClopen_iff.mp ⟨hSc, hSo⟩ with h | h
  · have hall : ∀ t, g.lift t = -f.lift t := by
      intro t
      have : t ∈ Sᶜ := by rw [h]; exact Set.notMem_empty t
      rw [hcompl] at this
      exact this
    unfold inducedClass
    rw [hall 1, hall 0, class_neg]
  · have hall : ∀ t, g.lift t = f.lift t := by
      intro t
      have : t ∈ S := by rw [h]; exact Set.mem_univ t
      exact this
    unfold inducedClass
    rw [hall 1, hall 0]


theorem mul_right_cancel_of {d : ℕ} {x y c c' : Cl d} (hc : c * c' = 1) (h : x * c = y * c) :
    x = y := by
  calc x = x * c * c' := by rw [mul_assoc, hc, mul_one]
    _ = y * c * c' := by rw [h]
    _ = y := by rw [mul_assoc, hc, mul_one]

theorem tr_spin (n : ℕ) : tangentReflection n ∈ spinGroup (euclideanForm (n + 2)) := by
  unfold tangentReflection axis
  exact spin_of_two _ _ (Q_single 0) (Q_single 1)

theorem tr_inv (n : ℕ) : tangentReflection n * (axis 1 * axis 0) = 1 := by
  unfold tangentReflection
  have h1 := axis_sq (d := n + 2) 1
  have h0 := axis_sq (d := n + 2) 0
  calc axis 0 * axis 1 * (axis 1 * axis 0) = axis 0 * (axis 1 * axis 1) * axis 0 := by
        simp only [mul_assoc]
    _ = 1 := by rw [h1, mul_neg_one, neg_mul, h0, neg_neg]

/-- Part 2. -/
theorem part2 (n : ℕ) (amb : Bool) (reverse : Bool) (f : FrameLoop (n + 2))
    (hf : Adapted reverse f) :
    ∃ g : FrameLoop (n + 2),
      (∀ t, g.lift t = f.lift t * tangentReflection n) ∧
      Adapted (!reverse) g ∧ inducedClass amb g = inducedClass amb f := by
  let c := tangentReflection n
  let g : FrameLoop (n + 2) :=
    { lift := fun t => f.lift t * c
      spin := fun t => Submonoid.mul_mem _ (f.spin t) (tr_spin n)
      continuous := fun L => by
        simpa using f.continuous (L.comp (LinearMap.mulRight ℝ c))
      closes := by
        rcases f.closes with h | h
        · left; rw [h]
        · right; rw [h, neg_mul] }
  refine ⟨g, fun t => rfl, ?_, ?_⟩
  · intro t
    have ha : axis (d := n + 2) 0 * axis 0 = -1 := axis_sq 0
    have hba : axis (d := n + 2) 1 * axis 0 = -(axis 0 * axis 1) := axis_anti 1 0 one_ne_zero
    have ha' : ∀ z : Cl (n + 2), axis 0 * (axis 0 * z) = -z := by
      intro z; rw [← mul_assoc, ha, neg_one_mul]
    have hba' : ∀ z : Cl (n + 2), axis 1 * (axis 0 * z) = -(axis 0 * (axis 1 * z)) := by
      intro z; rw [← mul_assoc, hba, neg_mul, mul_assoc]
    have hx := hf t
    show f.lift t * c * axis 0 = (if (!reverse) = true then -axis 0 else axis 0) * (f.lift t * c)
    simp only [c, tangentReflection]
    cases reverse
    · simp only [Bool.not_false, if_true]
      simp only [Bool.false_eq_true, if_false] at hx
      have hx' : ∀ z : Cl (n + 2), axis 0 * (f.lift t * z) = f.lift t * (axis 0 * z) := by
        intro z; rw [← mul_assoc, ← hx, mul_assoc]
      simp only [mul_assoc, neg_mul, mul_neg, hba, ha', hx', neg_neg]
    · simp only [Bool.not_true, Bool.false_eq_true, if_false]
      simp only [if_true] at hx
      have hx' : ∀ z : Cl (n + 2), axis 0 * (f.lift t * z) = -(f.lift t * (axis 0 * z)) := by
        intro z
        have h' : axis 0 * f.lift t = -(f.lift t * axis 0) := by rw [hx, neg_mul, neg_neg]
        rw [← mul_assoc, h', neg_mul, mul_assoc]
      simp only [mul_assoc, mul_neg, hba, ha', hx', neg_neg]
  · unfold inducedClass
    have e1 : g.lift 1 = f.lift 1 * c := rfl
    have e0 : g.lift 0 = f.lift 0 * c := rfl
    rw [e1, e0]
    have key : ∀ x y : Cl (n + 2), x * c = y * c ↔ x = y := fun x y =>
      ⟨mul_right_cancel_of (tr_inv n), fun h => by rw [h]⟩
    have key2 : (f.lift 1 * c = (if amb then -(f.lift 0 * c) else f.lift 0 * c)) ↔
        (f.lift 1 = (if amb then -f.lift 0 else f.lift 0)) := by
      cases amb
      · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; exact key _ _
      · rw [if_pos rfl, if_pos rfl, ← neg_mul]; exact key _ _
    by_cases hA : f.lift 1 = (if amb then -f.lift 0 else f.lift 0)
    · rw [if_pos hA, if_pos (key2.mpr hA)]
    · rw [if_neg hA, if_neg (fun h => hA (key2.mp h))]

/-- Part 3. -/
theorem part3 (n : ℕ) (hn : 0 < n) (amb : Bool) (reverse : Bool) (f : FrameLoop (n + 2))
    (hf : Adapted reverse f) :
    ∃ g : FrameLoop (n + 2), Adapted reverse g ∧ inducedClass amb g ≠ inducedClass amb f := by
  let i2 : Fin (n + 2) := ⟨2, by omega⟩
  have h20 : i2 ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [i2] at this
  have h21 : i2 ≠ 1 := by
    intro h; have := congrArg Fin.val h
    simp only [i2, Fin.val_one] at this
    omega
  let e12 : Cl (n + 2) := axis 1 * axis i2
  let h : unitInterval → Cl (n + 2) := fun t =>
    algebraMap ℝ (Cl (n + 2)) (Real.cos (Real.pi * t)) + Real.sin (Real.pi * t) • e12
  have hspin : ∀ t, h t ∈ spinGroup (euclideanForm (n + 2)) := by
    intro t
    let θ := Real.pi * (t : ℝ)
    let w : Fin (n + 2) → ℝ := (-Real.cos θ) • Pi.single 1 1 + Real.sin θ • Pi.single i2 1
    have hw : euclideanForm (n + 2) w = -1 := by
      simp only [w, QuadraticMap.map_add, QuadraticMap.map_smul, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, polar_single 1 i2 (Ne.symm h21), Q_single, smul_eq_mul]
      linear_combination -(Real.sin_sq_add_cos_sq θ)
    have hprod : ι (euclideanForm (n + 2)) (Pi.single 1 1) * ι (euclideanForm (n + 2)) w =
        h t := by
      have a1 : ι (euclideanForm (n + 2)) (Pi.single 1 1) = axis 1 := rfl
      have a2 : ι (euclideanForm (n + 2)) (Pi.single i2 1) = axis i2 := rfl
      simp only [w, map_add, map_smul, a1, a2, mul_add, mul_smul_comm, axis_sq, h, e12]
      rw [Algebra.algebraMap_eq_smul_one]
      simp
      rfl
    rw [← hprod]
    exact spin_of_two _ _ (Q_single 1) hw
  have hmul : ∀ t, f.lift t * h t =
      Real.cos (Real.pi * t) • f.lift t + Real.sin (Real.pi * t) • (f.lift t * e12) := by
    intro t
    simp only [h]
    rw [mul_add, ← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm]
  have h1 : h 1 = -1 := by
    simp [h]
  have h0 : h 0 = 1 := by
    simp [h]
  have hcomm : ∀ t, h t * axis 0 = axis 0 * h t := by
    intro t
    have e : e12 * axis 0 = axis 0 * e12 := by
      simp only [e12]
      rw [mul_assoc, axis_anti i2 0 h20, mul_neg, ← mul_assoc, axis_anti 1 0 one_ne_zero,
        neg_mul, neg_neg, mul_assoc]
    simp only [h, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, e, Algebra.commutes]
  let g : FrameLoop (n + 2) :=
    { lift := fun t => f.lift t * h t
      spin := fun t => Submonoid.mul_mem _ (f.spin t) (hspin t)
      continuous := fun L => by
        have e : (fun t : unitInterval => L (f.lift t * h t)) = fun t : unitInterval =>
            Real.cos (Real.pi * (t : ℝ)) * L (f.lift t) +
              Real.sin (Real.pi * (t : ℝ)) * (L.comp (LinearMap.mulRight ℝ e12)) (f.lift t) := by
          funext t
          rw [hmul t, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          rfl
        rw [e]
        have hc : Continuous fun t : unitInterval => Real.pi * (t : ℝ) :=
          continuous_const.mul continuous_subtype_val
        exact ((Real.continuous_cos.comp hc).mul (f.continuous L)).add
          ((Real.continuous_sin.comp hc).mul (f.continuous _))
      closes := by
        show f.lift 1 * h 1 = f.lift 0 * h 0 ∨ f.lift 1 * h 1 = -(f.lift 0 * h 0)
        rw [h1, h0, mul_one, mul_neg_one]
        rcases f.closes with hc | hc
        · right; rw [hc]
        · left; rw [hc, neg_neg] }
  refine ⟨g, ?_, ?_⟩
  · intro t
    show f.lift t * h t * axis 0 = _ * (f.lift t * h t)
    rw [mul_assoc, hcomm t, ← mul_assoc, hf t, mul_assoc]
  · have g1 : g.lift 1 = -f.lift 1 := by
      show f.lift 1 * h 1 = _
      rw [h1, mul_neg_one]
    have g0 : g.lift 0 = f.lift 0 := by
      show f.lift 0 * h 0 = _
      rw [h0, mul_one]
    have hx : f.lift 0 ≠ -f.lift 0 := self_ne_neg (ne_zero_of_spin (f.spin 0))
    have hx' : -f.lift 0 ≠ f.lift 0 := fun e => hx e.symm
    unfold inducedClass
    rw [g1, g0]
    rcases f.closes with hc | hc <;> rw [hc] <;> cases amb <;> simp [hx, hx']

theorem ι_two (m : Fin (0 + 2) → ℝ) :
    ι (euclideanForm (0 + 2)) m = m 0 • axis 0 + m 1 • axis 1 := by
  have hm : m = m 0 • (Pi.single 0 1 : Fin (0 + 2) → ℝ) + m 1 • (Pi.single 1 1 : Fin (0 + 2) → ℝ) := by
    funext i
    fin_cases i <;> simp
  conv_lhs => rw [hm]
  rw [map_add, map_smul, map_smul]
  rfl

theorem e01_sq : axis (d := 0 + 2) 0 * axis 1 * (axis 0 * axis 1) = -1 := by
  have h01 := axis_anti (d := 0 + 2) 1 0 one_ne_zero
  calc axis (d := 0 + 2) 0 * axis 1 * (axis 0 * axis 1)
      = axis 0 * (axis 1 * axis 0) * axis 1 := by simp only [mul_assoc]
    _ = -1 := by
      rw [h01, mul_neg, neg_mul, ← mul_assoc, axis_sq, mul_assoc, axis_sq]; simp

theorem even2 (x : Cl (0 + 2)) (hx : x ∈ evenOdd (euclideanForm (0 + 2)) 0) :
    x ∈ Submodule.span ℝ ({1, axis 0 * axis 1} : Set (Cl (0 + 2))) := by
  set S := Submodule.span ℝ ({1, axis 0 * axis 1} : Set (Cl (0 + 2))) with hS
  have h1 : (1 : Cl (0 + 2)) ∈ S := Submodule.subset_span (by simp)
  have h2 : axis (d := 0 + 2) 0 * axis 1 ∈ S := Submodule.subset_span (by simp)
  have ha := axis_sq (d := 0 + 2) 0
  have hb := axis_sq (d := 0 + 2) 1
  have hab := axis_anti (d := 0 + 2) 1 0 one_ne_zero
  have hsq := e01_sq
  -- products of two basis vectors with the two spanning elements
  have basic : ∀ i j : Fin (0 + 2), ∀ y ∈ ({1, axis 0 * axis 1} : Set (Cl (0 + 2))),
      axis i * axis j * y ∈ S := by
    intro i j y hy
    rcases hy with rfl | rfl
    · rw [mul_one]
      fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue]; rw [ha]; exact S.neg_mem h1
      · exact h2
      · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta]; rw [hab]; exact S.neg_mem h2
      · simp only [Fin.mk_one, Fin.isValue]; rw [hb]; exact S.neg_mem h1
    · fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue]; rw [ha, neg_one_mul]; exact S.neg_mem h2
      · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]; rw [hsq]; exact S.neg_mem h1
      · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta]
        rw [hab, neg_mul, hsq, neg_neg]; exact h1
      · simp only [Fin.mk_one, Fin.isValue]; rw [hb, neg_one_mul]; exact S.neg_mem h2
  have step : ∀ m₁ m₂ : Fin (0 + 2) → ℝ, ∀ y ∈ S,
      ι (euclideanForm (0 + 2)) m₁ * ι (euclideanForm (0 + 2)) m₂ * y ∈ S := by
    intro m₁ m₂ y hy
    have hle : S ≤ S.comap (LinearMap.mulLeft ℝ
        (ι (euclideanForm (0 + 2)) m₁ * ι (euclideanForm (0 + 2)) m₂)) := by
      rw [hS, Submodule.span_le]
      intro z hz
      show ι (euclideanForm (0 + 2)) m₁ * ι (euclideanForm (0 + 2)) m₂ * z ∈ S
      rw [ι_two, ι_two]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
      repeat' first
        | apply S.add_mem
        | apply S.smul_mem
        | exact basic _ _ z hz
    exact hle hy
  induction x, hx using even_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]; exact S.smul_mem r h1
  | add x y hx hy ihx ihy => exact S.add_mem ihx ihy
  | ι_mul_ι_mul m₁ m₂ x hx ih => exact step m₁ m₂ x ih

theorem smul_eq_zero_of {d : ℕ} {u : Cl d} (hu : u ≠ 0) {a : ℝ} (h : a • u = 0) : a = 0 := by
  by_contra ha
  apply hu
  have : u = a⁻¹ • (a • u) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [this, h, smul_zero]

theorem eq_zero_of_eq_neg {d : ℕ} {x : Cl d} (h : x = -x) : x = 0 := by
  by_contra hx
  exact self_ne_neg hx h

theorem axis_ne_zero {d : ℕ} (i : Fin d) : axis i ≠ 0 := by
  intro h
  have := axis_sq i
  rw [h, mul_zero] at this
  exact zero_ne_one (neg_eq_zero.mp this.symm).symm

theorem adapted_form (reverse : Bool) (f : FrameLoop (0 + 2)) (hf : Adapted (n := 0) reverse f) :
    ∃ u : Cl (0 + 2), u ≠ 0 ∧ ∀ t, ∃ c : ℝ, f.lift t = c • u := by
  have ha := axis_sq (d := 0 + 2) 0
  have hab := axis_anti (d := 0 + 2) 1 0 one_ne_zero
  have form : ∀ t, ∃ a b : ℝ, f.lift t = a • (1 : Cl (0 + 2)) + b • (axis 0 * axis 1) := by
    intro t
    have hev : f.lift t ∈ evenOdd (euclideanForm (0 + 2)) 0 := by
      have := (f.spin t).2
      rw [← even_toSubmodule]
      exact this
    obtain ⟨a, b, hab'⟩ := Submodule.mem_span_pair.mp (even2 _ hev)
    exact ⟨a, b, hab'.symm⟩
  -- e0 e1 e0 = e1 and e0 e0 e1 = - e1
  have r1 : axis (d := 0 + 2) 0 * axis 1 * axis 0 = axis 1 := by
    rw [mul_assoc, hab, mul_neg, ← mul_assoc, ha]; simp
  have r2 : axis (d := 0 + 2) 0 * (axis 0 * axis 1) = -axis 1 := by
    rw [← mul_assoc, ha]; simp
  cases reverse
  · refine ⟨1, one_ne_zero, fun t => ?_⟩
    obtain ⟨a, b, hft⟩ := form t
    have h := hf t
    simp only [Bool.false_eq_true, if_false] at h
    rw [hft] at h
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, r1, r2,
      smul_neg] at h
    have hb : b • axis (d := 0 + 2) 1 = -(b • axis 1) := add_left_cancel h
    have hb0 : b = 0 := smul_eq_zero_of (axis_ne_zero 1) (eq_zero_of_eq_neg hb)
    exact ⟨a, by rw [hft, hb0, zero_smul]; exact add_zero _⟩
  · refine ⟨axis 0 * axis 1, ?_, fun t => ?_⟩
    · intro h0
      have := e01_sq
      rw [h0, zero_mul] at this
      exact zero_ne_one (neg_eq_zero.mp this.symm).symm
    obtain ⟨a, b, hft⟩ := form t
    have h := hf t
    simp only [if_true] at h
    rw [hft] at h
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, r1, r2,
      smul_neg, neg_mul, neg_neg] at h
    have ha' : a • axis (d := 0 + 2) 0 = -(a • axis 0) := add_right_cancel h
    have ha0 : a = 0 := smul_eq_zero_of (axis_ne_zero 0) (eq_zero_of_eq_neg ha')
    exact ⟨b, by rw [hft, ha0, zero_smul]; exact zero_add _⟩

theorem closes_eq (reverse : Bool) (f : FrameLoop (0 + 2)) (hf : Adapted (n := 0) reverse f) :
    f.lift 1 = f.lift 0 := by
  obtain ⟨u, hu, hform⟩ := adapted_form reverse f hf
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℝ hu
  have hrep : ∀ t, f.lift t = L (f.lift t) • u := by
    intro t
    obtain ⟨c, hc⟩ := hform t
    rw [hc, map_smul, hL, smul_eq_mul, mul_one]
  have hne : ∀ t, L (f.lift t) ≠ 0 := by
    intro t h0
    have := hrep t
    rw [h0, zero_smul] at this
    exact ne_zero_of_spin (f.spin t) this
  rcases f.closes with h | h
  · exact h
  · exfalso
    have hφ : L (f.lift 1) = -L (f.lift 0) := by rw [h, map_neg]
    have hcont := f.continuous L
    rcases lt_or_gt_of_ne (hne 0) with hlt | hgt
    · have hmem : (0 : ℝ) ∈ Set.Icc (L (f.lift 0)) (L (f.lift 1)) := by
        rw [hφ]; constructor <;> linarith
      obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hcont hmem
      exact hne t ht
    · have hmem : (0 : ℝ) ∈ Set.Icc (L (f.lift 1)) (L (f.lift 0)) := by
        rw [hφ]; constructor <;> linarith
      obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hcont hmem
      exact hne t ht

theorem class_of_closed (amb : Bool) (f : FrameLoop (0 + 2)) (h : f.lift 1 = f.lift 0) :
    inducedClass amb f = if amb then 0 else 1 := by
  have hx : f.lift 0 ≠ -f.lift 0 := self_ne_neg (ne_zero_of_spin (f.spin 0))
  unfold inducedClass
  rw [h]
  cases amb <;> simp [hx]

/-- Part 4. -/
theorem part4 (amb reverse : Bool) (f g : FrameLoop (0 + 2))
    (hf : Adapted (n := 0) reverse f) (hg : Adapted (n := 0) reverse g) :
    inducedClass amb f = inducedClass amb g := by
  rw [class_of_closed amb f (closes_eq reverse f hf), class_of_closed amb g (closes_eq reverse g hg)]

end OMA.W3011.mo384311

theorem OMA.solution : type_of% @OMA.S_mo_384311.main := fun n amb =>
  ⟨fun f g h => OMA.W3011.mo384311.part1 amb f g h,
   fun reverse f hf => OMA.W3011.mo384311.part2 n amb reverse f hf,
   fun hn reverse f hf => OMA.W3011.mo384311.part3 n hn amb reverse f hf,
   fun hn reverse f g hf hg => by
     subst hn
     exact OMA.W3011.mo384311.part4 amb reverse f g hf hg⟩

