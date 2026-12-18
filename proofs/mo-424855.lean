import OMAStatements.S_mo_424855
import Mathlib.LinearAlgebra.Dimension.Free

namespace OMA.S_mo_424855_Proof

open OMA.S_mo_424855

private noncomputable def e4ToFun :
    TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v p => u p.1 * v p.2
          map_add' := fun v w => by ext p; simp [mul_add]
          map_smul' := fun c v => by ext p; simp [mul_left_comm] }
      map_add' := fun u w => by ext v p; simp [add_mul]
      map_smul' := fun c u => by ext v p; simp [mul_assoc] }

private noncomputable def e4InvFun :
    (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) where
  toFun x :=
    x (0, 0) • TensorProduct.tmul ℂ ![1, 0] ![1, 0] +
    x (0, 1) • TensorProduct.tmul ℂ ![1, 0] ![0, 1] +
    x (1, 0) • TensorProduct.tmul ℂ ![0, 1] ![1, 0] +
    x (1, 1) • TensorProduct.tmul ℂ ![0, 1] ![0, 1]
  map_add' x y := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

private lemma vec2_decomp (u : Fin 2 → ℂ) :
    u = u 0 • ![1, 0] + u 1 • ![0, 1] := by
  ext i
  fin_cases i <;> simp

private lemma e4ToFun_tmul (u v : Fin 2 → ℂ) (p : Fin 2 × Fin 2) :
    e4ToFun (TensorProduct.tmul ℂ u v) p = u p.1 * v p.2 :=
  rfl

private noncomputable def e4 :
    TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) :=
  LinearEquiv.ofLinear e4ToFun e4InvFun
    (by
      ext x p
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [e4ToFun, e4InvFun, TensorProduct.lift.tmul])
    (by
      apply TensorProduct.ext'
      intro u v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, e4InvFun, LinearMap.coe_mk,
        AddHom.coe_mk, e4ToFun_tmul]
      conv_rhs => rw [vec2_decomp u, vec2_decomp v]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_smul, mul_comm (v _)]
      abel)

private lemma e4_tmul (u v : Fin 2 → ℂ) (p : Fin 2 × Fin 2) :
    e4 (TensorProduct.tmul ℂ u v) p = u p.1 * v p.2 :=
  rfl

private lemma e4_comm (x : TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)) (p : Fin 2 × Fin 2) :
    e4 (TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) x) p = e4 x (p.2, p.1) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
      simp [e4_tmul, mul_comm]
  | add x y hx hy =>
      simp [map_add, hx, hy]

private lemma mem_sym2Space_iff (x : TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)) :
    x ∈ sym2Space ↔ e4 x (0, 1) = e4 x (1, 0) := by
  rw [sym2Space, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h
    have h1 := congrArg (fun z => e4 z (1, 0)) h
    simpa [e4_comm] using h1
  · intro h
    apply e4.injective
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [e4_comm, h]

private lemma e4_map_steinberg_left (x : TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))
    (p : Fin 2 × Fin 2) :
    e4 (TensorProduct.map steinbergMonodromy LinearMap.id x) p =
      if p.1 = 0 then e4 x (1, p.2) else 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
      rcases p with ⟨i, j⟩
      fin_cases i <;> simp [e4_tmul, steinbergMonodromy]
  | add x y hx hy =>
      simp [map_add, hx, hy]
      split_ifs <;> simp

private lemma e4_map_steinberg_right (x : TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))
    (p : Fin 2 × Fin 2) :
    e4 (TensorProduct.map LinearMap.id steinbergMonodromy x) p =
      if p.2 = 0 then e4 x (p.1, 1) else 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
      rcases p with ⟨i, j⟩
      fin_cases j <;> simp [e4_tmul, steinbergMonodromy]
  | add x y hx hy =>
      simp [map_add, hx, hy]
      split_ifs <;> simp

private lemma e4_sym2Monodromy_steinberg (x : TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))
    (p : Fin 2 × Fin 2) :
    e4 (sym2Monodromy steinbergMonodromy x) p =
      (if p.1 = 0 then e4 x (1, p.2) else 0) + (if p.2 = 0 then e4 x (p.1, 1) else 0) := by
  simp [sym2Monodromy, e4_map_steinberg_left, e4_map_steinberg_right]

private lemma e4_map_principalSeries {I : Type} [Group I] (ψ : I →* ℂ) (g : I)
    (x : TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)) (p : Fin 2 × Fin 2) :
    e4 (TensorProduct.map (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) x) p =
      (if p.1 = 0 then 1 else ψ g) * (if p.2 = 0 then 1 else ψ g) * e4 x p := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
      rcases p with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [e4_tmul, principalSeriesInertia] <;> ring
  | add x y hx hy =>
      simp [map_add, hx, hy, mul_add]

private lemma finrank_fin_fun_c (n : ℕ) : Module.finrank ℂ (Fin n → ℂ) = n := by
  rw [Module.finrank_eq_card_basis (Pi.basisFun ℂ (Fin n)), Fintype.card_fin]

private lemma finrank_sym2Space : Module.finrank ℂ sym2Space = 3 := by
  let e : sym2Space ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun x => ![e4 x.1 (0, 0), e4 x.1 (0, 1), e4 x.1 (1, 1)]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp
      invFun := fun y =>
        ⟨e4.symm (fun p => match p with
          | (0, 0) => y 0
          | (0, 1) => y 1
          | (1, 0) => y 1
          | (1, 1) => y 2),
         by rw [mem_sym2Space_iff]; simp⟩
      left_inv := fun x => by
        ext1
        apply e4.injective
        have hx := (mem_sym2Space_iff x.1).mp x.2
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [hx]
      right_inv := fun y => by
        ext i
        fin_cases i <;> simp }
  rw [e.finrank_eq, finrank_fin_fun_c]

private lemma localConductor2_steinberg (I_N : Type) [Group I_N] :
    localConductor2 (trivialInertia I_N) steinbergMonodromy = 1 := by
  unfold localConductor2
  rw [finrank_fin_fun_c]
  have hsub :
      (LinearMap.ker steinbergMonodromy ⊓
        ⨅ g : I_N, LinearMap.ker (trivialInertia I_N g - LinearMap.id)) =
      LinearMap.ker steinbergMonodromy := by
    apply inf_eq_left.mpr
    intro v _
    rw [Submodule.mem_iInf]
    intro g
    simp [trivialInertia]
  rw [hsub]
  let e : LinearMap.ker steinbergMonodromy ≃ₗ[ℂ] (Fin 1 → ℂ) :=
    { toFun := fun v => ![v.1 0]
      map_add' := fun u v => by ext i; fin_cases i; simp
      map_smul' := fun c v => by ext i; fin_cases i; simp
      invFun := fun y => ⟨![y 0, 0], by
        rw [LinearMap.mem_ker]
        ext i; fin_cases i <;> simp [steinbergMonodromy]⟩
      left_inv := fun v => by
        ext1
        have hv : v.1 1 = 0 := by
          have h := congrFun (LinearMap.mem_ker.mp v.2) 0
          simpa [steinbergMonodromy] using h
        ext i; fin_cases i <;> simp [hv]
      right_inv := fun y => by
        ext i; fin_cases i; simp }
  rw [e.finrank_eq, finrank_fin_fun_c]

private lemma sym2Conductor_steinberg (I_N : Type) [Group I_N]
    (χ_N : I_N →* ℂ) (hχ_N : ∀ g, χ_N g = 1) :
    sym2Conductor (trivialInertia I_N) steinbergMonodromy χ_N = 2 := by
  unfold sym2Conductor
  rw [finrank_sym2Space]
  let S := sym2Space ⊓ LinearMap.ker (sym2Monodromy steinbergMonodromy) ⊓
    ⨅ g : I_N, LinearMap.ker (χ_N g • TensorProduct.map (trivialInertia I_N g) (trivialInertia I_N g) - LinearMap.id)
  have hmem : ∀ x, x ∈ S ↔ e4 x (0, 1) = 0 ∧ e4 x (1, 0) = 0 ∧ e4 x (1, 1) = 0 := by
    intro x
    simp only [S, Submodule.mem_inf, mem_sym2Space_iff, LinearMap.mem_ker, Submodule.mem_iInf]
    constructor
    · rintro ⟨⟨hsym, hmono⟩, _⟩
      have h01 := congrArg (fun z => e4 z (0, 1)) hmono
      have h00 := congrArg (fun z => e4 z (0, 0)) hmono
      simp only [e4_sym2Monodromy_steinberg, map_zero, Pi.zero_apply] at h01 h00
      have h11 : e4 x (1, 1) = 0 := by simpa using h01
      have h10 : e4 x (1, 0) = 0 := by
        have h2 : e4 x (1, 0) + e4 x (0, 1) = 0 := by simpa using h00
        rw [hsym] at h2
        have h2' : (2 : ℂ) * e4 x (1, 0) = 0 := by rw [two_mul]; exact h2
        exact (mul_eq_zero.mp h2').resolve_left (by norm_num)
      exact ⟨hsym.trans h10, h10, h11⟩
    · rintro ⟨h01, h10, h11⟩
      refine ⟨⟨h01.trans h10.symm, ?_⟩, ?_⟩
      · apply e4.injective
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [e4_sym2Monodromy_steinberg, h01, h10, h11]
      · intro g
        simp [hχ_N g, trivialInertia]
  let e : S ≃ₗ[ℂ] (Fin 1 → ℂ) :=
    { toFun := fun x => ![e4 x.1 (0, 0)]
      map_add' := fun x y => by ext i; fin_cases i; simp
      map_smul' := fun c x => by ext i; fin_cases i; simp
      invFun := fun y =>
        ⟨e4.symm (fun p => if p = (0, 0) then y 0 else 0),
         (hmem _).mpr (by simp)⟩
      left_inv := fun x => by
        ext1
        apply e4.injective
        rcases (hmem x.1).mp x.2 with ⟨h01, h10, h11⟩
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [h01, h10, h11]
      right_inv := fun y => by
        ext i; fin_cases i; simp }
  rw [e.finrank_eq, finrank_fin_fun_c]

private lemma sym2Conductor_ramified_twist (I_M : Type) [Group I_M]
    (χ_M : I_M →* ℂ) (hχ_M : ∃ g, χ_M g ≠ 1) :
    sym2Conductor (trivialInertia I_M) 0 χ_M = 3 := by
  unfold sym2Conductor
  rw [finrank_sym2Space]
  rcases hχ_M with ⟨g0, hg0⟩
  have hbot :
      (sym2Space ⊓ LinearMap.ker (sym2Monodromy 0) ⊓
        ⨅ g : I_M, LinearMap.ker (χ_M g • TensorProduct.map (trivialInertia I_M g) (trivialInertia I_M g) - LinearMap.id)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    have hg := hx.2 g0
    simp only [trivialInertia, MonoidHom.one_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply] at hg
    change χ_M g0 • TensorProduct.map LinearMap.id LinearMap.id x - x = 0 at hg
    rw [TensorProduct.map_id, LinearMap.id_apply] at hg
    apply e4.injective
    ext p
    have h1 := congrArg (fun z => e4 z p) hg
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_zero, Pi.zero_apply] at h1
    have h2 : (χ_M g0 - 1) * e4 x p = 0 := by rw [sub_mul, one_mul]; exact h1
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hg0)
  rw [hbot]
  let e0 : ↥(⊥ : Submodule ℂ (TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))) ≃ₗ[ℂ] (Fin 0 → ℂ) :=
    { toFun := fun _ i => Fin.elim0 i
      map_add' := fun _ _ => by ext i; exact Fin.elim0 i
      map_smul' := fun _ _ => by ext i; exact Fin.elim0 i
      invFun := fun _ => 0
      left_inv := fun x => Subsingleton.elim _ _
      right_inv := fun y => by ext i; exact Fin.elim0 i }
  rw [e0.finrank_eq, finrank_fin_fun_c]

private lemma localConductor2_principalSeries (I_N : Type) [Group I_N]
    (ψ : I_N →* ℂ) (hψ : ∃ g, ψ g ≠ 1) :
    localConductor2 (principalSeriesInertia ψ) 0 = 1 := by
  unfold localConductor2
  rw [finrank_fin_fun_c]
  rcases hψ with ⟨g0, hg0⟩
  let S := LinearMap.ker (0 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) ⊓
    ⨅ g : I_N, LinearMap.ker (principalSeriesInertia ψ g - LinearMap.id)
  have hmem : ∀ v, v ∈ S ↔ v 1 = 0 := by
    intro v
    simp only [S, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.zero_apply, true_and,
      Submodule.mem_iInf, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    constructor
    · intro hv
      have h1 := congrFun (hv g0) 1
      simp only [principalSeriesInertia, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      have h2 : (ψ g0 - 1) * v 1 = 0 := by rw [sub_mul, one_mul, sub_eq_zero]; exact h1
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hg0)
    · intro hv1 g
      ext i
      fin_cases i <;> simp [principalSeriesInertia, hv1]
  let e : S ≃ₗ[ℂ] (Fin 1 → ℂ) :=
    { toFun := fun v => ![v.1 0]
      map_add' := fun u v => by ext i; fin_cases i; simp
      map_smul' := fun c v => by ext i; fin_cases i; simp
      invFun := fun y => ⟨![y 0, 0], (hmem _).mpr rfl⟩
      left_inv := fun v => by
        ext1
        have hv1 := (hmem v.1).mp v.2
        ext i; fin_cases i <;> simp [hv1]
      right_inv := fun y => by
        ext i; fin_cases i; simp }
  rw [e.finrank_eq, finrank_fin_fun_c]

private lemma sym2Conductor_principalSeries_quad (I_N : Type) [Group I_N]
    (χ_N : I_N →* ℂ) (hχ_N : ∀ g, χ_N g = 1)
    (ψ : I_N →* ℂ) (hψ : ∃ g, ψ g ≠ 1) (hquad : ∀ g, ψ g ^ 2 = 1) :
    sym2Conductor (principalSeriesInertia ψ) 0 χ_N = 1 := by
  unfold sym2Conductor
  rw [finrank_sym2Space]
  rcases hψ with ⟨g0, hg0⟩
  let S := sym2Space ⊓ LinearMap.ker (sym2Monodromy 0) ⊓
    ⨅ g : I_N, LinearMap.ker (χ_N g • TensorProduct.map (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) - LinearMap.id)
  have hmem : ∀ x, x ∈ S ↔ e4 x (0, 1) = 0 ∧ e4 x (1, 0) = 0 := by
    intro x
    simp only [S, Submodule.mem_inf, mem_sym2Space_iff, LinearMap.mem_ker, Submodule.mem_iInf,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    constructor
    · rintro ⟨⟨hsym, _⟩, hfix⟩
      have hg := congrArg (fun z => e4 z (0, 1)) (hfix g0)
      rw [hχ_N g0, one_smul, e4_map_principalSeries] at hg
      simp only [ite_true, one_ne_zero, ite_false, one_mul] at hg
      have h01 : e4 x (0, 1) = 0 := by
        have h2 : (ψ g0 - 1) * e4 x (0, 1) = 0 := by rw [sub_mul, one_mul, sub_eq_zero]; exact hg
        exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hg0)
      exact ⟨h01, hsym.symm.trans h01⟩
    · rintro ⟨h01, h10⟩
      refine ⟨⟨h01.trans h10.symm, ?_⟩, ?_⟩
      · simp [sym2Monodromy]
      · intro g
        rw [hχ_N g, one_smul]
        apply e4.injective
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j
        · simp [e4_map_principalSeries]
        · simp [e4_map_principalSeries, h01]
        · simp [e4_map_principalSeries, h10]
        · have hsq : ψ g * ψ g = 1 := by simpa [sq] using hquad g
          simp [e4_map_principalSeries, hsq]
  let e : S ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun x => ![e4 x.1 (0, 0), e4 x.1 (1, 1)]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp
      invFun := fun y =>
        ⟨e4.symm (fun p => match p with
          | (0, 0) => y 0
          | (1, 1) => y 1
          | _ => 0),
         (hmem _).mpr (by simp)⟩
      left_inv := fun x => by
        ext1
        apply e4.injective
        rcases (hmem x.1).mp x.2 with ⟨h01, h10⟩
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [h01, h10]
      right_inv := fun y => by
        ext i; fin_cases i <;> simp }
  rw [e.finrank_eq, finrank_fin_fun_c]

private lemma sym2Conductor_principalSeries_nonquad (I_N : Type) [Group I_N]
    (χ_N : I_N →* ℂ) (hχ_N : ∀ g, χ_N g = 1)
    (ψ : I_N →* ℂ) (hψ : ∃ g, ψ g ≠ 1) (hnonquad : ∃ g, ψ g ^ 2 ≠ 1) :
    sym2Conductor (principalSeriesInertia ψ) 0 χ_N = 2 := by
  unfold sym2Conductor
  rw [finrank_sym2Space]
  rcases hψ with ⟨g0, hg0⟩
  rcases hnonquad with ⟨g1, hg1⟩
  let S := sym2Space ⊓ LinearMap.ker (sym2Monodromy 0) ⊓
    ⨅ g : I_N, LinearMap.ker (χ_N g • TensorProduct.map (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) - LinearMap.id)
  have hmem : ∀ x, x ∈ S ↔ e4 x (0, 1) = 0 ∧ e4 x (1, 0) = 0 ∧ e4 x (1, 1) = 0 := by
    intro x
    simp only [S, Submodule.mem_inf, mem_sym2Space_iff, LinearMap.mem_ker, Submodule.mem_iInf,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    constructor
    · rintro ⟨⟨hsym, _⟩, hfix⟩
      have hg := congrArg (fun z => e4 z (0, 1)) (hfix g0)
      rw [hχ_N g0, one_smul, e4_map_principalSeries] at hg
      simp only [ite_true, one_ne_zero, ite_false, one_mul] at hg
      have h01 : e4 x (0, 1) = 0 := by
        have h2 : (ψ g0 - 1) * e4 x (0, 1) = 0 := by rw [sub_mul, one_mul, sub_eq_zero]; exact hg
        exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hg0)
      have h11' := congrArg (fun z => e4 z (1, 1)) (hfix g1)
      rw [hχ_N g1, one_smul, e4_map_principalSeries] at h11'
      simp only [one_ne_zero, ite_false] at h11'
      have h11 : e4 x (1, 1) = 0 := by
        have h2 : (ψ g1 ^ 2 - 1) * e4 x (1, 1) = 0 := by
          rw [sub_mul, one_mul, sub_eq_zero, sq]
          exact h11'
        exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hg1)
      exact ⟨h01, hsym.symm.trans h01, h11⟩
    · rintro ⟨h01, h10, h11⟩
      refine ⟨⟨h01.trans h10.symm, ?_⟩, ?_⟩
      · simp [sym2Monodromy]
      · intro g
        rw [hχ_N g, one_smul]
        apply e4.injective
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [e4_map_principalSeries, h01, h10, h11]
  let e : S ≃ₗ[ℂ] (Fin 1 → ℂ) :=
    { toFun := fun x => ![e4 x.1 (0, 0)]
      map_add' := fun x y => by ext i; fin_cases i; simp
      map_smul' := fun c x => by ext i; fin_cases i; simp
      invFun := fun y =>
        ⟨e4.symm (fun p => if p = (0, 0) then y 0 else 0),
         (hmem _).mpr (by simp)⟩
      left_inv := fun x => by
        ext1
        apply e4.injective
        rcases (hmem x.1).mp x.2 with ⟨h01, h10, h11⟩
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [h01, h10, h11]
      right_inv := fun y => by
        ext i; fin_cases i; simp }
  rw [e.finrank_eq, finrank_fin_fun_c]

private lemma prod_primeFactors_eq_of_squarefree {M : ℕ} (hM : Squarefree M) :
    ∏ p ∈ M.primeFactors, p = M := by
  have h1 := Nat.prod_factorization_pow_eq_self hM.ne_zero
  rw [Finsupp.prod, Nat.support_factorization] at h1
  conv_rhs => rw [← h1]
  apply Finset.prod_congr rfl
  intro p hp
  have hpos : 0 < M.factorization p := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hM.ne_zero (Nat.dvd_of_mem_primeFactors hp)
  have hle : M.factorization p ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hdvd : p ^ 2 ∣ M := (Nat.Prime.pow_dvd_iff_le_factorization (Nat.prime_of_mem_primeFactors hp) hM.ne_zero).mpr hgt
    rw [sq] at hdvd
    exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.isUnit_iff.mp (hM p hdvd))
  have heq : M.factorization p = 1 := le_antisymm hle hpos
  simp [heq]

private lemma globalConductor_eq {N M a_N a_M : ℕ}
    (hN : Nat.Prime N) (hM : Squarefree M) (hcop : Nat.Coprime N M) :
    globalConductor N M a_N a_M = N ^ a_N * M ^ a_M := by
  unfold globalConductor
  rw [Nat.primeFactors_mul hN.ne_zero hM.ne_zero, hN.primeFactors, Finset.singleton_union]
  have hnotmem : N ∉ M.primeFactors := by
    intro hmem
    exact (hN.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hmem)
  rw [Finset.prod_insert hnotmem, if_pos rfl]
  congr 1
  calc
    ∏ p ∈ M.primeFactors, p ^ (if p = N then a_N else a_M)
        = ∏ p ∈ M.primeFactors, p ^ a_M := by
          apply Finset.prod_congr rfl
          intro p hp
          have hpN : p ≠ N := fun h => hnotmem (h ▸ hp)
          simp [hpN]
    _ = (∏ p ∈ M.primeFactors, p) ^ a_M := by
          rw [Finset.prod_pow]
    _ = M ^ a_M := by
          rw [prod_primeFactors_eq_of_squarefree hM]

end OMA.S_mo_424855_Proof

open OMA.S_mo_424855 OMA.S_mo_424855_Proof

theorem OMA.solution : type_of% @OMA.S_mo_424855.main := by
  intro N M hN hM hcop I_N I_M _ _ χ_N hχ_N χ_M hχ_M ψ hψ
  have h1 : localConductor2 (trivialInertia I_N) steinbergMonodromy = 1 :=
    localConductor2_steinberg I_N
  have h2 : sym2Conductor (trivialInertia I_N) steinbergMonodromy χ_N = 2 :=
    sym2Conductor_steinberg I_N χ_N hχ_N
  have h2_one : sym2Conductor (trivialInertia I_N) steinbergMonodromy (1 : I_N →* ℂ) = 2 :=
    sym2Conductor_steinberg I_N 1 (fun _ => rfl)
  have h3 : sym2Conductor (trivialInertia I_M) 0 χ_M = 3 :=
    sym2Conductor_ramified_twist I_M χ_M hχ_M
  have h4 : globalConductor N 1
      (sym2Conductor (trivialInertia I_N) steinbergMonodromy (1 : I_N →* ℂ))
      (sym2Conductor (trivialInertia I_M) 0 χ_M) = N ^ 2 := by
    rw [h2_one, h3, globalConductor_eq hN squarefree_one (Nat.coprime_one_right N)]
    simp
  have h5 : globalConductor N M
      (sym2Conductor (trivialInertia I_N) steinbergMonodromy χ_N)
      (sym2Conductor (trivialInertia I_M) 0 χ_M) = N ^ 2 * M ^ 3 := by
    rw [h2, h3, globalConductor_eq hN hM hcop]
  have hne_NM : N ^ 2 * M ^ 3 ≠ N * M ^ 3 := by
    intro heq
    have hM3 : 0 < M ^ 3 := pow_pos (Nat.pos_of_ne_zero hM.ne_zero) 3
    have hN2 : N ^ 2 = N := Nat.eq_of_mul_eq_mul_right hM3 heq
    have hN1 : N = 1 := by
      have hNpos : 0 < N := hN.pos
      have : N * N = N * 1 := by simpa [sq] using hN2
      exact Nat.eq_of_mul_eq_mul_left hNpos this
    exact hN.ne_one hN1
  have h6 : globalConductor N M
      (sym2Conductor (trivialInertia I_N) steinbergMonodromy χ_N)
      (sym2Conductor (trivialInertia I_M) 0 χ_M) ≠ N * M ^ 3 := by
    rw [h5]
    exact hne_NM
  have h7 : localConductor2 (principalSeriesInertia ψ) 0 = 1 :=
    localConductor2_principalSeries I_N ψ hψ
  have h8 : globalConductor N M
      (sym2Conductor (principalSeriesInertia ψ) 0 χ_N)
      (sym2Conductor (trivialInertia I_M) 0 χ_M) = N * M ^ 3 ↔
      ∀ g, ψ g ^ 2 = 1 := by
    constructor
    · intro heq
      by_contra hnot
      push Not at hnot
      have hcond := sym2Conductor_principalSeries_nonquad I_N χ_N hχ_N ψ hψ hnot
      rw [hcond, h3, globalConductor_eq hN hM hcop] at heq
      exact hne_NM heq
    · intro hquad
      have hcond := sym2Conductor_principalSeries_quad I_N χ_N hχ_N ψ hψ hquad
      rw [hcond, h3, globalConductor_eq hN hM hcop, pow_one]
  have h9 : globalConductor N M
      (sym2Conductor (principalSeriesInertia ψ) 0 χ_N)
      (sym2Conductor (trivialInertia I_M) 0 χ_M) = N ^ 2 * M ^ 3 ↔
      ∃ g, ψ g ^ 2 ≠ 1 := by
    constructor
    · intro heq
      by_contra hnot
      push Not at hnot
      have hcond := sym2Conductor_principalSeries_quad I_N χ_N hχ_N ψ hψ hnot
      rw [hcond, h3, globalConductor_eq hN hM hcop, pow_one] at heq
      exact hne_NM heq.symm
    · intro hnonquad
      have hcond := sym2Conductor_principalSeries_nonquad I_N χ_N hχ_N ψ hψ hnonquad
      rw [hcond, h3, globalConductor_eq hN hM hcop]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
