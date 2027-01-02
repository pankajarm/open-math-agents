import OMAStatements.S_mo_378115_c2

namespace OMA.S_mo_378115_c2.Proof

open Classical CliffordAlgebra

/-! ### Section 1: Orthonormal basis from a positive-definite quadratic form -/

private lemma exists_orthonormal_basis_of_finrank :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), Q.PosDef → Module.finrank ℝ V = n →
      ∃ b : Module.Basis (Fin n) ℝ V,
        (∀ i, Q (b i) = 1) ∧ (∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0)
  | 0, V, _, _, _, Q, _, hfin => by
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hfin
    refine ⟨Module.Basis.mk (v := Fin.elim0) (linearIndependent_empty_type) (by
      intro v _; rw [Subsingleton.elim v 0]; exact zero_mem _),
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | n + 1, V, _, _, _, Q, hQ, hfin => by
    have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (M := V) (by omega)
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hQv₀ : 0 < Q v₀ := hQ v₀ hv₀
    set s : ℝ := Real.sqrt (Q v₀)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hQv₀
    have hs_sq : s * s = Q v₀ := Real.mul_self_sqrt (le_of_lt hQv₀)
    set u : V := s⁻¹ • v₀
    have hu : Q u = 1 := by
      simp only [u, QuadraticMap.map_smul, smul_eq_mul]
      have hs0 : s ≠ 0 := ne_of_gt hs_pos
      calc s⁻¹ * s⁻¹ * Q v₀ = (s * s)⁻¹ * (s * s) := by rw [← hs_sq, mul_inv]
        _ = 1 := inv_mul_cancel₀ (mul_ne_zero hs0 hs0)
    have hu0 : u ≠ 0 := by intro h0; rw [h0, map_zero] at hu; norm_num at hu
    let W : Submodule ℝ V := LinearMap.ker (QuadraticMap.polarBilin Q u)
    have hcomp : IsCompl (Submodule.span ℝ {u}) W := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro x hx₁ hx₂
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
        have h0 : QuadraticMap.polar Q u (r • u) = 0 := hx₂
        rw [QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hu, nsmul_eq_mul,
          Nat.cast_ofNat, mul_one, smul_eq_mul] at h0
        have hr0 : r = 0 := by linarith
        rw [hr0, zero_smul]
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        have hv : v = ((1 / 2 : ℝ) * QuadraticMap.polar Q u v) • u +
            (v - ((1 / 2 : ℝ) * QuadraticMap.polar Q u v) • u) := by abel
        rw [hv]
        refine Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩) ?_
        change QuadraticMap.polar Q u (v - ((1 / 2 : ℝ) * QuadraticMap.polar Q u v) • u) = 0
        rw [QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
          hu, nsmul_eq_mul, Nat.cast_ofNat, mul_one, smul_eq_mul]
        ring
    have hfinU : Module.finrank ℝ (Submodule.span ℝ {u}) = 1 := finrank_span_singleton hu0
    have hfinW : Module.finrank ℝ W = n := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hcomp
      omega
    let QW : QuadraticForm ℝ W := Q.comp W.subtype
    have hQW : QW.PosDef := fun w hw => hQ w.1 (fun h => hw (Subtype.ext h))
    obtain ⟨bW, hbW1, hbW0⟩ := exists_orthonormal_basis_of_finrank n QW hQW hfinW
    let bU : Module.Basis (Fin 1) ℝ (Submodule.span ℝ {u}) :=
      Module.Basis.singleton (Fin 1) ℝ |>.map
        (LinearEquiv.ofBijective
          { toFun := fun r => ⟨r • u, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩⟩
            map_add' := fun r₁ r₂ => Subtype.ext (add_smul r₁ r₂ u)
            map_smul' := fun r₁ r₂ => Subtype.ext (mul_smul r₁ r₂ u) }
          ⟨fun r₁ r₂ h => by
            have h1 : (r₁ - r₂) • u = 0 := by
              have := congrArg Subtype.val h
              rw [sub_smul, sub_eq_zero]; exact this
            exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hu0),
           fun ⟨x, hx⟩ => by
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
            exact ⟨r, rfl⟩⟩)
    let eProd : (Submodule.span ℝ {u} × W) ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl _ _ hcomp
    let eIdx : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
      { toFun := Sum.elim (fun _ => 0) Fin.succ
        invFun := Fin.cases (Sum.inl 0) Sum.inr
        left_inv := fun s => by
          cases s with
          | inl a => fin_cases a; rfl
          | inr a => rfl
        right_inv := fun i => Fin.cases rfl (fun _ => rfl) i }
    let b : Module.Basis (Fin (n + 1)) ℝ V := ((bU.prod bW).map eProd).reindex eIdx
    have heProd : ∀ (x : Submodule.span ℝ {u}) (y : W), eProd (x, y) = (x : V) + (y : V) :=
      fun _ _ => rfl
    have hbU : ∀ j : Fin 1, (bU j : V) = u := fun j => by
      simp only [bU, Module.Basis.map_apply, Module.Basis.singleton_apply]
      change (1 : ℝ) • u = u
      exact one_smul ℝ u
    have hb_zero : b 0 = u := by
      have h0 : eIdx.symm 0 = Sum.inl 0 := rfl
      simp only [b, Module.Basis.reindex_apply, h0, Module.Basis.map_apply, Module.Basis.prod_apply,
        heProd, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, hbU, ZeroMemClass.coe_zero,
        add_zero]
    have hb_succ : ∀ j : Fin n, b j.succ = (bW j : V) := by
      intro j
      have hj : eIdx.symm j.succ = Sum.inr j := rfl
      simp only [b, Module.Basis.reindex_apply, hj, Module.Basis.map_apply, Module.Basis.prod_apply,
        heProd, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, ZeroMemClass.coe_zero,
        zero_add]
    refine ⟨b, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · rw [hb_zero]; exact hu
      · intro j; rw [hb_succ j]; exact hbW1 j
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · intro hij; exact absurd rfl hij
        · intro k _
          rw [hb_zero, hb_succ k]
          exact (bW k).2
      · intro i'
        refine Fin.cases ?_ ?_ j
        · intro _
          rw [hb_succ i', hb_zero, QuadraticMap.polar_comm]
          exact (bW i').2
        · intro j' hij
          rw [hb_succ i', hb_succ j']
          have hne : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
          exact hbW0 i' j' hne

private lemma exists_orthonormal_basis_posDef {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (hQ : Q.PosDef) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
      (∀ i, Q (b i) = 1) ∧ (∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0) :=
  exists_orthonormal_basis_of_finrank (Module.finrank ℝ V) Q hQ rfl

/-! ### Section 2: Clifford superderivation, kernel of twisted conjugation, and Pin units -/

private lemma contractLeft_mul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : QuadraticForm ℝ V) (d : Module.Dual ℝ V) (a b : CliffordAlgebra q) :
    CliffordAlgebra.contractLeft d (a * b) =
      CliffordAlgebra.contractLeft d a * b +
        CliffordAlgebra.involute a * CliffordAlgebra.contractLeft d b := by
  revert b
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    intro b
    rw [CliffordAlgebra.contractLeft_algebraMap_mul, CliffordAlgebra.contractLeft_algebraMap,
      zero_mul, zero_add, AlgHom.commutes]
  | ι v =>
    intro b
    rw [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι,
      CliffordAlgebra.involute_ι, neg_mul, sub_eq_add_neg, Algebra.smul_def]
  | mul x y ihx ihy =>
    intro b
    rw [mul_assoc, ihx (y * b), ihy b, ihx y, map_mul, mul_add, add_mul, mul_assoc, mul_assoc,
      mul_assoc, add_assoc]
  | add x y ihx ihy =>
    intro b
    rw [add_mul, map_add, map_add, map_add, ihx b, ihy b, add_mul, add_mul]
    abel

private lemma twisted_comm_eq_contractLeft {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : QuadraticForm ℝ V) (v : V) (x : CliffordAlgebra q) :
    ι q v * x - involute x * ι q v =
      CliffordAlgebra.contractLeft (QuadraticMap.polarBilin q v) x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.commutes, sub_self, CliffordAlgebra.contractLeft_algebraMap]
  | ι w =>
    rw [involute_ι, neg_mul, sub_neg_eq_add, CliffordAlgebra.ι_mul_ι_add_swap,
      CliffordAlgebra.contractLeft_ι]
    rfl
  | mul a b iha ihb =>
    rw [contractLeft_mul, ← iha, ← ihb, map_mul]
    calc ι q v * (a * b) - involute a * involute b * ι q v
        = (ι q v * a - involute a * ι q v) * b + involute a * (ι q v * b - involute b * ι q v) := by
          noncomm_ring
  | add a b iha ihb =>
    rw [mul_add, map_add, add_mul, map_add, ← iha, ← ihb]
    abel

private lemma algebraMap_clifford_injective {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : QuadraticForm ℝ V) : Function.Injective (algebraMap ℝ (CliffordAlgebra q)) := by
  intro r₁ r₂ h
  let extLift : ExteriorAlgebra ℝ V →ₐ[ℝ] ℝ :=
    ExteriorAlgebra.lift ℝ ⟨(0 : V →ₗ[ℝ] ℝ), fun _ => by simp⟩
  have h1 := congrArg (CliffordAlgebra.equivExterior q) h
  have h2 := congrArg extLift h1
  have heq : ∀ r : ℝ, extLift (CliffordAlgebra.equivExterior q (algebraMap ℝ (CliffordAlgebra q) r)) = r := by
    intro r
    change extLift (CliffordAlgebra.changeForm
      (CliffordAlgebra.changeForm.associated_neg_proof (Q := q))
      (algebraMap ℝ (CliffordAlgebra q) r)) = r
    rw [CliffordAlgebra.changeForm_algebraMap, AlgHom.commutes]
    rfl
  rw [heq r₁, heq r₂] at h2
  exact h2

private lemma ι_clifford_injective {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (hQ : Q.PosDef) (q : QuadraticForm ℝ V) :
    Function.Injective (ι q) := by
  obtain ⟨b, hb1, hb0⟩ := exists_orthonormal_basis_posDef Q hQ
  intro v w h
  apply b.repr.injective
  ext i
  let d : Module.Dual ℝ V := (1 / 2 : ℝ) • QuadraticMap.polarBilin Q (b i)
  have hd_b : ∀ j, d (b j) = if i = j then 1 else 0 := by
    intro j
    simp only [d, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij; rw [QuadraticMap.polar_self, hb1]; norm_num
    · rw [hb0 i j hij, mul_zero]
  have hd_eval : ∀ u : V, d u = b.repr u i := by
    intro u
    conv_lhs => rw [← b.sum_repr u]
    simp only [map_sum, map_smul, smul_eq_mul, hd_b, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hc := congrArg (CliffordAlgebra.contractLeft d) h
  rw [CliffordAlgebra.contractLeft_ι, CliffordAlgebra.contractLeft_ι] at hc
  have hdeq := algebraMap_clifford_injective q hc
  rw [hd_eval v, hd_eval w] at hdeq
  exact hdeq

/-- Every element of `CliffordAlgebra (c • Q)` (`c ∈ {1, -1}`, `Q` positive-definite) that
commutes under twisted conjugation with all vectors `ι q v` is a scalar `algebraMap ℝ _ r`. -/
private lemma clifford_twisted_central_eq_scalar {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (hQ : Q.PosDef)
    {c : ℝ} (hc : c = 1 ∨ c = -1) (x : CliffordAlgebra (c • Q))
    (hx : ∀ v : V, ι (c • Q) v * x = involute x * ι (c • Q) v) :
    ∃ r : ℝ, x = algebraMap ℝ (CliffordAlgebra (c • Q)) r := by
  let q : QuadraticForm ℝ V := c • Q
  have hcsq : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hcontr_zero : ∀ v : V, CliffordAlgebra.contractLeft (QuadraticMap.polarBilin q v) x = 0 := by
    intro v
    rw [← twisted_comm_eq_contractLeft, hx v, sub_self]
  set n : ℕ := Module.finrank ℝ V
  obtain ⟨b, hb1, hb0⟩ := exists_orthonormal_basis_posDef Q hQ
  let A : ℕ → Subalgebra ℝ (CliffordAlgebra q) := fun k =>
    Algebra.adjoin ℝ {y | ∃ i : Fin n, i.val < k ∧ y = ι q (b i)}
  have hinv_A : ∀ k, ∀ y ∈ A k, involute y ∈ A k := by
    intro k y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨i, hi, rfl⟩
      rw [involute_ι]
      exact neg_mem (Algebra.subset_adjoin ⟨i, hi, rfl⟩)
    | algebraMap r =>
      rw [AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ r
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rw [map_add]; exact add_mem ih₁ ih₂
    | mul y₁ y₂ _ _ ih₁ ih₂ =>
      rw [map_mul]; exact mul_mem ih₁ ih₂
  have hAn_top : A n = ⊤ := by
    suffices hall : ∀ y : CliffordAlgebra q, y ∈ A n by
      rw [eq_top_iff]; intro y _; exact hall y
    intro y
    induction y using CliffordAlgebra.induction with
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | ι v =>
      rw [← b.sum_repr v, map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_smul]
      exact Subalgebra.smul_mem _
        (Algebra.subset_adjoin (show ι q (b i) ∈ {y | ∃ i : Fin n, i.val < n ∧ y = ι q (b i)} from ⟨i, i.isLt, rfl⟩)) _
    | mul y₁ y₂ ih₁ ih₂ => exact mul_mem ih₁ ih₂
    | add y₁ y₂ ih₁ ih₂ => exact add_mem ih₁ ih₂
  have hstep : ∀ k : ℕ, (hk : k < n) → x ∈ A (k + 1) → x ∈ A k := by
    intro k hk hx1
    let ik : Fin n := ⟨k, hk⟩
    let e : CliffordAlgebra q := ι q (b ik)
    have he_sq : e * e = algebraMap ℝ (CliffordAlgebra q) c := by
      simp only [e, CliffordAlgebra.ι_sq_scalar, q, smul_apply, hb1, smul_eq_mul, mul_one]
    have hcomm_Ak : ∀ y ∈ A k, y * e = e * involute y := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem z hz =>
        rcases hz with ⟨i, hi, rfl⟩
        rw [involute_ι, mul_neg]
        have hne : i ≠ ik := fun heq => by have := congrArg Fin.val heq; simp [ik] at this; omega
        have hp : QuadraticMap.polar q (b i) (b ik) = 0 := by
          simp only [QuadraticMap.polar, q, smul_apply, smul_eq_mul]
          have h0 : Q (b i + b ik) - Q (b i) - Q (b ik) = 0 := hb0 i ik hne
          linear_combination c * h0
        have hsum := CliffordAlgebra.ι_mul_ι_add_swap (b i) (b ik) (Q := q)
        rw [hp, map_zero] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
      | algebraMap r =>
        rw [AlgHom.commutes, Algebra.commutes]
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        rw [add_mul, map_add, mul_add, ih₁, ih₂]
      | mul y₁ y₂ _ _ ih₁ ih₂ =>
        rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc, map_mul]
    -- Every element of `A (k + 1)` has the form `y + e * z` with `y, z ∈ A k`.
    have hdecomp : ∃ y ∈ A k, ∃ z ∈ A k, x = y + e * z := by
      let B : Subalgebra ℝ (CliffordAlgebra q) :=
        { carrier := {w | ∃ y ∈ A k, ∃ z ∈ A k, w = y + e * z}
          one_mem' := ⟨1, one_mem _, 0, zero_mem _, by simp⟩
          zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
          add_mem' := by
            rintro _ _ ⟨y₁, hy₁, z₁, hz₁, rfl⟩ ⟨y₂, hy₂, z₂, hz₂, rfl⟩
            exact ⟨y₁ + y₂, add_mem hy₁ hy₂, z₁ + z₂, add_mem hz₁ hz₂, by rw [mul_add]; abel⟩
          mul_mem' := by
            rintro _ _ ⟨y₁, hy₁, z₁, hz₁, rfl⟩ ⟨y₂, hy₂, z₂, hz₂, rfl⟩
            refine ⟨y₁ * y₂ + algebraMap ℝ _ c * (involute z₁ * z₂),
              add_mem (mul_mem hy₁ hy₂) (mul_mem (Subalgebra.algebraMap_mem _ c) (mul_mem (hinv_A k z₁ hz₁) hz₂)),
              involute y₁ * z₂ + z₁ * y₂,
              add_mem (mul_mem (hinv_A k y₁ hy₁) hz₂) (mul_mem hz₁ hy₂), ?_⟩
            have h1 : y₁ * e = e * involute y₁ := hcomm_Ak y₁ hy₁
            have h2 : z₁ * e = e * involute z₁ := hcomm_Ak z₁ hz₁
            calc (y₁ + e * z₁) * (y₂ + e * z₂)
                = y₁ * y₂ + (y₁ * e) * z₂ + e * (z₁ * y₂) + e * (z₁ * e) * z₂ := by noncomm_ring
              _ = y₁ * y₂ + e * (involute y₁ * z₂) + e * (z₁ * y₂) + (e * e) * (involute z₁ * z₂) := by
                rw [h1, h2]; noncomm_ring
              _ = (y₁ * y₂ + algebraMap ℝ (CliffordAlgebra q) c * (involute z₁ * z₂)) +
                    e * (involute y₁ * z₂ + z₁ * y₂) := by
                rw [he_sq]; noncomm_ring
          algebraMap_mem' := fun r => ⟨algebraMap ℝ _ r, Subalgebra.algebraMap_mem _ r, 0, zero_mem _, by simp⟩ }
      have hle : A (k + 1) ≤ B := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact ⟨ι q (b i), Algebra.subset_adjoin ⟨i, hlt, rfl⟩, 0, zero_mem _, by simp⟩
        · have hik : i = ik := Fin.ext heq
          subst hik
          exact ⟨0, zero_mem _, 1, one_mem _, by simp [e]⟩
      exact hle hx1
    obtain ⟨y, hy, z, hz, hxyz⟩ := hdecomp
    let d : Module.Dual ℝ V := (c / 2 : ℝ) • QuadraticMap.polarBilin q (b ik)
    have hd_b : ∀ i : Fin n, d (b i) = if i = ik then 1 else 0 := by
      intro i
      simp only [d, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply, smul_eq_mul,
        q, QuadraticMap.polar, smul_apply]
      split_ifs with hi
      · subst hi
        have h2b : Q (b ik + b ik) = 4 := by
          rw [← two_smul ℝ (b ik), QuadraticMap.map_smul, hb1]
          norm_num
        rw [h2b, hb1]
        linear_combination hcsq
      · have h0 : Q (b ik + b i) - Q (b ik) - Q (b i) = 0 := hb0 ik i (Ne.symm hi)
        linear_combination (c / 2 * c) * h0
    have hd_Ak : ∀ w ∈ A k, CliffordAlgebra.contractLeft d w = 0 := by
      intro w hw
      induction hw using Algebra.adjoin_induction with
      | mem u hu =>
        rcases hu with ⟨i, hi, rfl⟩
        rw [CliffordAlgebra.contractLeft_ι, hd_b i]
        have hne : i ≠ ik := fun heq => by have := congrArg Fin.val heq; simp [ik] at this; omega
        simp [hne]
      | algebraMap r => exact CliffordAlgebra.contractLeft_algebraMap (Q := q) d r
      | add w₁ w₂ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
      | mul w₁ w₂ _ _ ih₁ ih₂ => rw [contractLeft_mul, ih₁, ih₂, zero_mul, mul_zero, add_zero]
    have hdx : CliffordAlgebra.contractLeft d x = 0 := by
      have h1 : d = (c / 2 : ℝ) • QuadraticMap.polarBilin q (b ik) := rfl
      rw [h1, map_smul, LinearMap.smul_apply, hcontr_zero (b ik), smul_zero]
    have hz0 : z = 0 := by
      rw [hxyz, map_add, hd_Ak y hy, zero_add, CliffordAlgebra.contractLeft_ι_mul,
        hd_b ik, if_pos rfl, hd_Ak z hz, mul_zero, sub_zero, one_smul] at hdx
      exact hdx
    rw [hxyz, hz0, mul_zero, add_zero]
    exact hy
  have hx0 : x ∈ A 0 := by
    have hdesc : ∀ m : ℕ, m ≤ n → x ∈ A (n - m) := by
      intro m
      induction m with
      | zero => intro _; simpa using (hAn_top ▸ trivial : x ∈ A n)
      | succ m ih =>
        intro hm
        have hlt : n - (m + 1) < n := by omega
        have hprev : n - (m + 1) + 1 = n - m := by omega
        exact hstep (n - (m + 1)) hlt (hprev ▸ ih (by omega))
    simpa using hdesc n le_rfl
  have hA0 : A 0 = ⊥ := by
    have hempty : {y : CliffordAlgebra q | ∃ i : Fin n, i.val < 0 ∧ y = ι q (b i)} = ∅ := by
      ext y; simp
    simp only [A, hempty, Algebra.adjoin_empty]
  rw [hA0] at hx0
  obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hx0
  exact ⟨r, hr.symm⟩

private lemma reverse_mem_pinElements {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : QuadraticForm ℝ V) {x : CliffordAlgebra q} (hx : x ∈ pinElements q) :
    CliffordAlgebra.reverse x ∈ pinElements q := by
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    rcases Set.mem_insert_iff.mp hy with rfl | ⟨v, hv, rfl⟩
    · rw [map_neg, CliffordAlgebra.reverse.map_one]; exact Submonoid.subset_closure (Set.mem_insert _ _)
    · rw [CliffordAlgebra.reverse_ι]; exact Submonoid.subset_closure (Set.mem_insert_of_mem _ ⟨v, hv, rfl⟩)
  | one => rw [CliffordAlgebra.reverse.map_one]; exact one_mem _
  | mul a b _ _ iha ihb => rw [CliffordAlgebra.reverse.map_mul]; exact mul_mem ihb iha

private lemma reverse_mul_self_pinElements {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : QuadraticForm ℝ V) {x : CliffordAlgebra q} (hx : x ∈ pinElements q) :
    CliffordAlgebra.reverse x * x = 1 ∨ CliffordAlgebra.reverse x * x = -1 := by
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    rcases Set.mem_insert_iff.mp hy with rfl | ⟨v, hv, rfl⟩
    · left; simp
    · rw [CliffordAlgebra.reverse_ι, CliffordAlgebra.ι_sq_scalar]
      rcases hv with h1 | hm1
      · left; rw [h1, map_one]
      · right; rw [hm1, map_neg, map_one]
  | one => left; simp
  | mul a b _ _ iha ihb =>
    rw [CliffordAlgebra.reverse.map_mul, mul_assoc, ← mul_assoc (CliffordAlgebra.reverse a)]
    rcases iha with ha | ha <;> rcases ihb with hb | hb
    · left; rw [ha, one_mul, hb]
    · right; rw [ha, one_mul, hb]
    · right; rw [ha, neg_one_mul, mul_neg, hb]
    · left; rw [ha, neg_one_mul, mul_neg, hb, neg_neg]

private lemma mul_reverse_self_pinElements {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : QuadraticForm ℝ V) {x : CliffordAlgebra q} (hx : x ∈ pinElements q) :
    x * CliffordAlgebra.reverse x = 1 ∨ x * CliffordAlgebra.reverse x = -1 := by
  have h := reverse_mul_self_pinElements q (reverse_mem_pinElements q hx)
  rwa [CliffordAlgebra.reverse_reverse] at h

private lemma pinElements_twisted_ker {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (hQ : Q.PosDef)
    {c : ℝ} (hc : c = 1 ∨ c = -1) {x : CliffordAlgebra (c • Q)}
    (hx_pin : x ∈ pinElements (c • Q))
    (hx_comm : ∀ v : V, ι (c • Q) v * x = involute x * ι (c • Q) v) :
    x = 1 ∨ x = -1 := by
  obtain ⟨r, rfl⟩ := clifford_twisted_central_eq_scalar Q hQ hc x hx_comm
  have hnorm := reverse_mul_self_pinElements (c • Q) hx_pin
  have hrev_r : CliffordAlgebra.reverse (algebraMap ℝ (CliffordAlgebra (c • Q)) r) =
      algebraMap ℝ (CliffordAlgebra (c • Q)) r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, CliffordAlgebra.reverse.map_one]
  rw [hrev_r, ← map_mul] at hnorm
  rcases hnorm with h1 | hm1
  · have hr2 : r * r = 1 := algebraMap_clifford_injective (c • Q) (by simpa using h1)
    rcases mul_self_eq_one_iff.mp hr2 with rfl | rfl
    · left; simp
    · right; simp
  · have hr2 : r * r = -1 := algebraMap_clifford_injective (c • Q) (by simpa using hm1)
    exfalso
    nlinarith [mul_self_nonneg r]

/-! ### Section 3: Reflections, Cartan-Dieudonné, and construction of `Pin_±(V, Q)` -/

private noncomputable def orthRefl {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) {u : V} (hu : Q u = 1) : orthogonal Q :=
  let f : V →ₗ[ℝ] V :=
    { toFun := fun v => v - QuadraticMap.polar Q u v • u
      map_add' := fun v w => by rw [QuadraticMap.polar_add_right, add_smul]; abel
      map_smul' := fun r v => by
        simp only [RingHom.id_apply, QuadraticMap.polar_smul_right, smul_eq_mul, smul_sub, smul_smul] }
  have hinv : ∀ v : V, f (f v) = v := by
    intro v
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, QuadraticMap.polar_sub_right,
      QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hu, nsmul_eq_mul, Nat.cast_ofNat,
      mul_one, smul_eq_mul]
    rw [sub_smul, show QuadraticMap.polar Q u v * 2 =
      QuadraticMap.polar Q u v + QuadraticMap.polar Q u v by ring, add_smul]
    abel
  let e : V ≃ₗ[ℝ] V := LinearEquiv.ofLinearMap f f (LinearMap.ext hinv) (LinearMap.ext hinv)
  ⟨e, fun v => by
    change Q (v - QuadraticMap.polar Q u v • u) = Q v
    have hp : QuadraticMap.polar Q v (-(QuadraticMap.polar Q u v • u)) =
        Q (v + -(QuadraticMap.polar Q u v • u)) - Q v - Q (-(QuadraticMap.polar Q u v • u)) := rfl
    rw [← sub_eq_add_neg, QuadraticMap.map_neg, QuadraticMap.map_smul, hu, smul_eq_mul, mul_one,
      QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_comm Q v u,
      smul_eq_mul] at hp
    linarith⟩

private lemma orthRefl_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) {u : V} (hu : Q u = 1) (v : V) :
    (orthRefl Q hu).1 v = v - QuadraticMap.polar Q u v • u := rfl

private lemma orthRefl_mul_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) {u : V} (hu : Q u = 1) :
    orthRefl Q hu * orthRefl Q hu = 1 := by
  apply Subtype.ext
  ext v
  change (orthRefl Q hu).1 ((orthRefl Q hu).1 v) = v
  simp only [orthRefl_apply, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_self, hu, nsmul_eq_mul, Nat.cast_ofNat, mul_one, smul_eq_mul]
  rw [sub_smul, show QuadraticMap.polar Q u v * 2 =
    QuadraticMap.polar Q u v + QuadraticMap.polar Q u v by ring, add_smul]
  abel

private lemma orthRefl_twisted_action {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) {c : ℝ} (_hc : c = 1 ∨ c = -1) {u : V} (hu : Q u = 1) (v : V) :
    ι (c • Q) ((orthRefl Q hu).1 v) * ι (c • Q) u =
      involute (ι (c • Q) u) * ι (c • Q) v := by
  rw [orthRefl_apply, map_sub, map_smul, sub_mul, smul_mul_assoc, CliffordAlgebra.ι_sq_scalar,
    involute_ι, neg_mul]
  have hqu : (c • Q) u = c := by simp [hu]
  rw [hqu]
  have hswap := CliffordAlgebra.ι_mul_ι_add_swap v u (Q := c • Q)
  have hpol : QuadraticMap.polar (c • Q) v u = QuadraticMap.polar Q u v * c := by
    simp only [QuadraticMap.polar, smul_apply, smul_eq_mul]
    rw [add_comm v u]
    ring
  rw [hpol] at hswap
  have hsmul : QuadraticMap.polar Q u v • algebraMap ℝ (CliffordAlgebra (c • Q)) c =
      algebraMap ℝ (CliffordAlgebra (c • Q)) (QuadraticMap.polar Q u v * c) := by
    rw [Algebra.smul_def, ← map_mul]
  rw [hsmul]
  have h1 : ι (c • Q) v * ι (c • Q) u - algebraMap ℝ (CliffordAlgebra (c • Q))
      (QuadraticMap.polar Q u v * c) = -(ι (c • Q) u * ι (c • Q) v) := by
    calc ι (c • Q) v * ι (c • Q) u - algebraMap ℝ _ (QuadraticMap.polar Q u v * c)
        = ι (c • Q) v * ι (c • Q) u - (ι (c • Q) v * ι (c • Q) u + ι (c • Q) u * ι (c • Q) v) := by
          rw [hswap]
      _ = -(ι (c • Q) u * ι (c • Q) v) := by abel
  exact h1

/-- Cartan-Dieudonné: every element of `orthogonal Q` (for finite-dimensional positive-definite `Q`)
is a product of reflections `orthRefl Q hu`. -/
private lemma orthogonal_eq_closure_reflections {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (hQ : Q.PosDef) :
    Subgroup.closure {g : orthogonal Q | ∃ (u : V) (hu : Q u = 1), g = orthRefl Q hu} = ⊤ := by
  set R : Subgroup (orthogonal Q) :=
    Subgroup.closure {g : orthogonal Q | ∃ (u : V) (hu : Q u = 1), g = orthRefl Q hu}
  set n : ℕ := Module.finrank ℝ V
  obtain ⟨b, hb1, hb0⟩ := exists_orthonormal_basis_posDef Q hQ
  have hind : ∀ k : ℕ, k ≤ n → ∀ g : orthogonal Q,
      (∀ i : Fin n, i.val < k → g.1 (b i) = b i) → g ∈ R := by
    intro k hk
    -- Descend from `k = n` down to `k = 0`.
    suffices hdesc : ∀ m : ℕ, m ≤ n → ∀ g : orthogonal Q,
        (∀ i : Fin n, i.val < n - m → g.1 (b i) = b i) → g ∈ R by
      have hm : n - k ≤ n := Nat.sub_le n k
      have heq : n - (n - k) = k := Nat.sub_sub_self hk
      simpa [heq] using hdesc (n - k) hm
    intro m
    induction m with
    | zero =>
      intro _ g hg
      have hg1 : g = 1 := by
        apply Subtype.ext
        apply LinearEquiv.toLinearMap_injective
        apply b.ext
        intro i
        exact hg i (by omega)
      rw [hg1]
      exact R.one_mem
    | succ m ih =>
      intro hm g hg
      let k₀ : Fin n := ⟨n - (m + 1), by omega⟩
      by_cases hfix : g.1 (b k₀) = b k₀
      · apply ih (by omega) g
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show i.val < n - (m + 1) + 1 by omega) with hlt | heq
        · exact hg i hlt
        · have hik : i = k₀ := Fin.ext heq
          rwa [hik]
      · set v : V := b k₀
        set w : V := g.1 (b k₀)
        have hvw_ne : v - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hfix)
        have hQvw_pos : 0 < Q (v - w) := hQ (v - w) hvw_ne
        set s : ℝ := Real.sqrt (Q (v - w))
        have hs_pos : 0 < s := Real.sqrt_pos.mpr hQvw_pos
        have hs_sq : s * s = Q (v - w) := Real.mul_self_sqrt (le_of_lt hQvw_pos)
        set u : V := s⁻¹ • (v - w)
        have hu : Q u = 1 := by
          simp only [u, QuadraticMap.map_smul, smul_eq_mul]
          have hs0 : s ≠ 0 := ne_of_gt hs_pos
          calc s⁻¹ * s⁻¹ * Q (v - w) = (s * s)⁻¹ * (s * s) := by rw [← hs_sq, mul_inv]
            _ = 1 := inv_mul_cancel₀ (mul_ne_zero hs0 hs0)
        have hr_mem : orthRefl Q hu ∈ R := Subgroup.subset_closure ⟨u, hu, rfl⟩
        have hrg_mem : orthRefl Q hu * g ∈ R := by
          apply ih (by omega) (orthRefl Q hu * g)
          intro i hi
          change (orthRefl Q hu).1 (g.1 (b i)) = b i
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show i.val < n - (m + 1) + 1 by omega) with hlt | heq
          · rw [hg i hlt, orthRefl_apply]
            have hpol0 : QuadraticMap.polar Q u (b i) = 0 := by
              simp only [u, QuadraticMap.polar_smul_left, QuadraticMap.polar_sub_left, smul_eq_mul]
              have hgi : g.1 (b i) = b i := hg i hlt
              have hgw : QuadraticMap.polar Q w (b i) = QuadraticMap.polar Q v (b i) := by
                have hpres : ∀ x y : V, QuadraticMap.polar Q (g.1 x) (g.1 y) = QuadraticMap.polar Q x y := by
                  intro x y
                  simp only [QuadraticMap.polar, ← map_add]
                  rw [g.2, g.2, g.2]
                simpa [w, v, hgi] using hpres (b k₀) (b i)
              rw [hgw, sub_self, mul_zero]
            rw [hpol0, zero_smul, sub_zero]
          · have hik : i = k₀ := Fin.ext heq
            rw [hik]
            change (orthRefl Q hu).1 w = v
            rw [orthRefl_apply]
            have hQv : Q v = 1 := hb1 k₀
            have hQw : Q w = 1 := by rw [g.2 (b k₀)]; exact hb1 k₀
            have hQdiff : Q (v - w) = 2 - QuadraticMap.polar Q v w := by
              have hp : QuadraticMap.polar Q v (-w) = Q (v + -w) - Q v - Q (-w) := rfl
              rw [← sub_eq_add_neg, QuadraticMap.map_neg, hQv, hQw, QuadraticMap.polar_neg_right] at hp
              linarith
            have hpol_vw : QuadraticMap.polar Q (v - w) w = -Q (v - w) := by
              rw [QuadraticMap.polar_sub_left, QuadraticMap.polar_self, hQw, hQdiff]
              simp only [nsmul_eq_mul, Nat.cast_ofNat]
              ring
            have hpol_uw : QuadraticMap.polar Q u w = -s := by
              simp only [u, QuadraticMap.polar_smul_left, smul_eq_mul, hpol_vw]
              have hs0 : s ≠ 0 := ne_of_gt hs_pos
              rw [← hs_sq]
              field_simp [hs0]
            rw [hpol_uw]
            simp only [u, smul_smul]
            have hs0 : s ≠ 0 := ne_of_gt hs_pos
            have hcoeff : -s * s⁻¹ = -1 := by field_simp [hs0]
            rw [hcoeff, neg_one_smul, sub_neg_eq_add]
            abel
        have hg_eq : g = orthRefl Q hu * (orthRefl Q hu * g) := by
          rw [← mul_assoc, orthRefl_mul_self, one_mul]
        rw [hg_eq]
        exact R.mul_mem hr_mem hrg_mem
  rw [eq_top_iff]
  intro g _
  exact hind 0 (Nat.zero_le n) g (fun i hi => absurd hi (Nat.not_lt_zero _))

private noncomputable def pinGroupSubgroup {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : QuadraticForm ℝ V) : Subgroup (CliffordAlgebra q)ˣ where
  carrier := {u | (u : CliffordAlgebra q) ∈ pinElements q}
  one_mem' := by
    change ((1 : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) ∈ pinElements q
    exact one_mem _
  mul_mem' := fun ha hb => by
    change ((_ * _ : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) ∈ pinElements q
    exact mul_mem ha hb
  inv_mem' := by
    intro u hu
    have hrev := reverse_mem_pinElements q hu
    rcases reverse_mul_self_pinElements q hu with h1 | hm1
    · have heq : (u⁻¹ : (CliffordAlgebra q)ˣ).val = CliffordAlgebra.reverse (u : CliffordAlgebra q) := by
        calc (u⁻¹ : (CliffordAlgebra q)ˣ).val
            = 1 * (u⁻¹ : (CliffordAlgebra q)ˣ).val := (one_mul _).symm
          _ = (CliffordAlgebra.reverse (u : CliffordAlgebra q) * u) * u⁻¹ := by rw [h1]
          _ = CliffordAlgebra.reverse (u : CliffordAlgebra q) * ((u : CliffordAlgebra q) * u⁻¹) := mul_assoc _ _ _
          _ = CliffordAlgebra.reverse (u : CliffordAlgebra q) := by rw [Units.mul_inv, mul_one]
      change (u⁻¹ : (CliffordAlgebra q)ˣ).val ∈ pinElements q
      rw [heq]
      exact hrev
    · have heq : (u⁻¹ : (CliffordAlgebra q)ˣ).val = -CliffordAlgebra.reverse (u : CliffordAlgebra q) := by
        have hneg : (-CliffordAlgebra.reverse (u : CliffordAlgebra q)) * (u : CliffordAlgebra q) = 1 := by
          rw [neg_mul, hm1, neg_neg]
        calc (u⁻¹ : (CliffordAlgebra q)ˣ).val
            = 1 * (u⁻¹ : (CliffordAlgebra q)ˣ).val := (one_mul _).symm
          _ = (-CliffordAlgebra.reverse (u : CliffordAlgebra q) * u) * u⁻¹ := by rw [hneg]
          _ = -CliffordAlgebra.reverse (u : CliffordAlgebra q) * ((u : CliffordAlgebra q) * u⁻¹) := mul_assoc _ _ _
          _ = -CliffordAlgebra.reverse (u : CliffordAlgebra q) := by rw [Units.mul_inv, mul_one]
      change (u⁻¹ : (CliffordAlgebra q)ˣ).val ∈ pinElements q
      rw [heq, ← neg_one_mul]
      exact mul_mem (Submonoid.subset_closure (Set.mem_insert _ _)) hrev

/-- Construct the `Pin(c • Q)` central extension of `orthogonal Q` by `ℤˣ` (for `c = 1` or `c = -1`). -/
private theorem exists_pin_extension {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (hQ : Q.PosDef)
    {c : ℝ} (hc : c = 1 ∨ c = -1) :
    ∃ (E : Type) (_ : Group E) (S : GroupExtension ℤˣ E (orthogonal Q)),
      S.inl.range ≤ Subgroup.center E ∧ IsPinExtension Q (c • Q) S := by
  set q : QuadraticForm ℝ V := c • Q
  let E : Type := pinGroupSubgroup q
  -- Every `x ∈ pinElements q` induces a unique `g : orthogonal Q` via twisted conjugation.
  have hex_orth : ∀ x ∈ pinElements q,
      ∃ g : orthogonal Q, ∀ v : V, ι q (g.1 v) * x = involute x * ι q v := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      rcases Set.mem_insert_iff.mp hy with rfl | ⟨u, hu, rfl⟩
      · exact ⟨1, fun v => by simp⟩
      · have hu_ne0 : u ≠ 0 := by
          intro h0; subst h0; simp at hu
        have hQu_pos : 0 < Q u := hQ u hu_ne0
        have hQu1 : Q u = 1 := by
          simp only [q, smul_apply, smul_eq_mul] at hu
          rcases hc with rfl | rfl <;> rcases hu with h1 | hm1 <;> linarith
        exact ⟨orthRefl Q hQu1, fun v => orthRefl_twisted_action Q hc hQu1 v⟩
    | one => exact ⟨1, fun v => by simp⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨ga, hga⟩ := iha
      obtain ⟨gb, hgb⟩ := ihb
      refine ⟨ga * gb, fun v => ?_⟩
      change ι q (ga.1 (gb.1 v)) * (a * b) = involute (a * b) * ι q v
      rw [← mul_assoc, hga (gb.1 v), mul_assoc, hgb v, ← mul_assoc, map_mul]
  have huniq_orth : ∀ (u : E) (g₁ g₂ : orthogonal Q),
      (∀ v : V, ι q (g₁.1 v) * (u.1 : CliffordAlgebra q) = involute (u.1 : CliffordAlgebra q) * ι q v) →
      (∀ v : V, ι q (g₂.1 v) * (u.1 : CliffordAlgebra q) = involute (u.1 : CliffordAlgebra q) * ι q v) →
      g₁ = g₂ := by
    intro u g₁ g₂ h₁ h₂
    apply Subtype.ext
    ext v
    have hEq : ι q (g₁.1 v) * (u.1 : CliffordAlgebra q) = ι q (g₂.1 v) * (u.1 : CliffordAlgebra q) :=
      (h₁ v).trans (h₂ v).symm
    have hcancel : ι q (g₁.1 v) = ι q (g₂.1 v) := by
      have := congrArg (· * ((u.1⁻¹ : (CliffordAlgebra q)ˣ) : CliffordAlgebra q)) hEq
      simpa [mul_assoc] using this
    exact ι_clifford_injective Q hQ q hcancel
  let proj : E → orthogonal Q := fun u => Classical.choose (hex_orth u.1 u.2)
  have hproj_spec : ∀ (u : E) (v : V),
      ι q ((proj u).1 v) * (u.1 : CliffordAlgebra q) = involute (u.1 : CliffordAlgebra q) * ι q v :=
    fun u => Classical.choose_spec (hex_orth u.1 u.2)
  let rightHom : E →* orthogonal Q :=
    { toFun := proj
      map_one' := huniq_orth 1 (proj 1) 1 (hproj_spec 1) (fun v => by simp)
      map_mul' := fun a b => huniq_orth (a * b) (proj (a * b)) (proj a * proj b)
        (hproj_spec (a * b)) (fun v => by
          change ι q ((proj a).1 ((proj b).1 v)) * ((a.1 : CliffordAlgebra q) * (b.1 : CliffordAlgebra q)) =
            involute ((a.1 : CliffordAlgebra q) * (b.1 : CliffordAlgebra q)) * ι q v
          rw [← mul_assoc, hproj_spec a ((proj b).1 v), mul_assoc, hproj_spec b v, ← mul_assoc, map_mul]) }
  have hneg1_mem : (-1 : (CliffordAlgebra q)ˣ) ∈ pinGroupSubgroup q := by
    change (-1 : CliffordAlgebra q) ∈ pinElements q
    exact Submonoid.subset_closure (Set.mem_insert _ _)
  let inl : ℤˣ →* E :=
    { toFun := fun s => if s = 1 then 1 else ⟨-1, hneg1_mem⟩
      map_one' := by simp
      map_mul' := fun s₁ s₂ => by
        rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
          rcases Int.units_eq_one_or s₂ with rfl | rfl
        · simp
        · simp
        · simp
        · apply Subtype.ext; apply Units.ext
          change (1 : CliffordAlgebra q) = (-1) * (-1)
          simp }
  have hneg1_ne1 : (-1 : CliffordAlgebra q) ≠ 1 := by
    intro h
    have h1 : (-1 : ℝ) = 1 := algebraMap_clifford_injective q (by simpa using h)
    norm_num at h1
  have hinl_inj : Function.Injective inl := by
    intro s₁ s₂ h
    rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or s₂ with rfl | rfl
    · rfl
    · exfalso
      have hv : (1 : CliffordAlgebra q) = -1 := congrArg (fun x : E => (x.1 : CliffordAlgebra q)) h
      exact hneg1_ne1 hv.symm
    · exfalso
      have hv : (-1 : CliffordAlgebra q) = 1 := congrArg (fun x : E => (x.1 : CliffordAlgebra q)) h
      exact hneg1_ne1 hv
    · rfl
  have hker : inl.range = rightHom.ker := by
    ext u
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨s, rfl⟩
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact map_one rightHom
      · exact huniq_orth (inl (-1)) (proj (inl (-1))) 1 (hproj_spec (inl (-1))) (fun v => by
          have hv : ((inl (-1)).1 : CliffordAlgebra q) = -1 := by simp [inl]
          rw [hv]; simp)
    · intro hproj1
      have hcomm : ∀ v : V, ι q v * (u.1 : CliffordAlgebra q) = involute (u.1 : CliffordAlgebra q) * ι q v := by
        intro v
        have h := hproj_spec u v
        have h1 : (proj u).1 v = v := by change (rightHom u).1 v = v; rw [hproj1]; rfl
        rwa [h1] at h
      rcases pinElements_twisted_ker Q hQ hc u.2 hcomm with h1 | hm1
      · refine ⟨1, ?_⟩
        apply Subtype.ext; apply Units.ext
        exact h1.symm
      · refine ⟨-1, ?_⟩
        apply Subtype.ext; apply Units.ext
        change (-1 : CliffordAlgebra q) = u.1
        exact hm1.symm
  have hsurj : Function.Surjective rightHom := by
    intro g
    have hg_mem : g ∈ Subgroup.closure {r : orthogonal Q | ∃ (u : V) (hu : Q u = 1), r = orthRefl Q hu} := by
      rw [orthogonal_eq_closure_reflections Q hQ]; trivial
    have hle : Subgroup.closure {r : orthogonal Q | ∃ (u : V) (hu : Q u = 1), r = orthRefl Q hu} ≤ rightHom.range := by
      rw [Subgroup.closure_le]
      rintro _ ⟨u, hu, rfl⟩
      have hqu : q u = c := by simp [q, hu]
      have hiu_sq : ι q u * ι q u = algebraMap ℝ _ c := by rw [CliffordAlgebra.ι_sq_scalar, hqu]
      have hiu_pin : ι q u ∈ pinElements q :=
        Submonoid.subset_closure (Set.mem_insert_of_mem _ ⟨u, by change q u = 1 ∨ q u = -1; rw [hqu]; exact hc, rfl⟩)
      have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
      let unit_iu : (CliffordAlgebra q)ˣ :=
        { val := ι q u
          inv := algebraMap ℝ _ c * ι q u
          val_inv := by
            rw [← mul_assoc, ← Algebra.commutes c (ι q u), mul_assoc, hiu_sq, ← map_mul, hc2, map_one]
          inv_val := by
            rw [mul_assoc, hiu_sq, ← map_mul, hc2, map_one] }
      let e_iu : E := ⟨unit_iu, by change (unit_iu : CliffordAlgebra q) ∈ pinElements q; exact hiu_pin⟩
      refine ⟨e_iu, huniq_orth e_iu (proj e_iu) (orthRefl Q hu) (hproj_spec e_iu)
        (fun v => orthRefl_twisted_action Q hc hu v)⟩
    exact hle hg_mem
  let S : GroupExtension ℤˣ E (orthogonal Q) :=
    { inl := inl
      rightHom := rightHom
      inl_injective := hinl_inj
      range_inl_eq_ker_rightHom := hker
      rightHom_surjective := hsurj }
  have hcentral : S.inl.range ≤ Subgroup.center E := by
    rintro _ ⟨s, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro a
    apply Subtype.ext; apply Units.ext
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [S, inl]
    · change (a.1 : CliffordAlgebra q) * (-1) = (-1) * (a.1 : CliffordAlgebra q)
      simp
  let j : E →* CliffordAlgebra q := (Units.coeHom (CliffordAlgebra q)).comp (pinGroupSubgroup q).subtype
  have hj_inj : Function.Injective j := fun a b h => Subtype.ext (Units.ext h)
  have hj_neg1 : j (S.inl (-1)) = -1 := by
    change ((inl (-1)).1 : CliffordAlgebra q) = -1
    simp [inl]
  have hj_range : Set.range j = (pinElements q : Set (CliffordAlgebra q)) := by
    ext x
    simp only [Set.mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨a, rfl⟩
      change (a.1 : CliffordAlgebra q) ∈ pinElements q
      exact a.2
    · intro hx
      rcases reverse_mul_self_pinElements q hx with h1 | hm1
      · rcases mul_reverse_self_pinElements q hx with h2 | hm2
        · let ux : (CliffordAlgebra q)ˣ := ⟨x, CliffordAlgebra.reverse x, h2, h1⟩
          exact ⟨⟨ux, by change (ux : CliffordAlgebra q) ∈ pinElements q; exact hx⟩, rfl⟩
        · exfalso
          have h3 : (x * CliffordAlgebra.reverse x) * x = x * (CliffordAlgebra.reverse x * x) := mul_assoc _ _ _
          rw [hm2, h1, neg_one_mul, mul_one] at h3
          have h4 : (-1 : CliffordAlgebra q) = 1 := by
            have := congrArg (CliffordAlgebra.reverse x * ·) h3
            rw [mul_neg, h1] at this
            exact this
          exact hneg1_ne1 h4
      · rcases mul_reverse_self_pinElements q hx with h2 | hm2
        · exfalso
          have h3 : (x * CliffordAlgebra.reverse x) * x = x * (CliffordAlgebra.reverse x * x) := mul_assoc _ _ _
          rw [h2, hm1, one_mul, mul_neg, mul_one] at h3
          have h4 : (-1 : CliffordAlgebra q) = 1 := by
            have := congrArg (CliffordAlgebra.reverse x * ·) h3
            rw [hm1, mul_neg, hm1, neg_neg] at this
            exact this
          exact hneg1_ne1 h4
        · let ux : (CliffordAlgebra q)ˣ := ⟨x, -CliffordAlgebra.reverse x, by rw [mul_neg, hm2, neg_neg],
            by rw [neg_mul, hm1, neg_neg]⟩
          exact ⟨⟨ux, by change (ux : CliffordAlgebra q) ∈ pinElements q; exact hx⟩, rfl⟩
  exact ⟨E, inferInstance, S, hcentral, j, hj_inj, hj_neg1, hj_range, fun a v => hproj_spec a v⟩

/-! ### Section 4: Extension invariants, splitting criteria, and the 4 central extensions -/

private lemma isSplit_iff_extEquiv_split {E G : Type*} [Group E] [Group G]
    (S : GroupExtension ℤˣ E G) (hcent : S.inl.range ≤ Subgroup.center E) :
    IsSplitExtension S ↔ ExtEquiv S (splitExtension G) := by
  constructor
  · rintro ⟨s, hs⟩
    let φ : ℤˣ × G →* E :=
      { toFun := fun p => S.inl p.1 * s p.2
        map_one' := by simp
        map_mul' := fun p q => by
          simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
          have hcomm : s p.2 * S.inl q.1 = S.inl q.1 * s p.2 :=
            (Subgroup.mem_center_iff.mp (hcent ⟨q.1, rfl⟩) (s p.2))
          calc S.inl p.1 * S.inl q.1 * (s p.2 * s q.2)
              = S.inl p.1 * (S.inl q.1 * s p.2) * s q.2 := by simp [mul_assoc]
            _ = S.inl p.1 * (s p.2 * S.inl q.1) * s q.2 := by rw [← hcomm]
            _ = S.inl p.1 * s p.2 * (S.inl q.1 * s q.2) := by simp [mul_assoc] }
    have hbij : Function.Bijective φ := by
      constructor
      · intro p q hpq
        have hg : p.2 = q.2 := by
          have h1 := congrArg S.rightHom hpq
          have hinl0 : ∀ u : ℤˣ, S.rightHom (S.inl u) = 1 := fun u => by
            have : S.inl u ∈ S.rightHom.ker := S.range_inl_eq_ker_rightHom ▸ ⟨u, rfl⟩
            exact this
          simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, hinl0, one_mul, hs] at h1
          exact h1
        have hu : p.1 = q.1 := by
          have h1 : S.inl p.1 * s p.2 = S.inl q.1 * s p.2 := by simpa [φ, hg] using hpq
          exact S.inl_injective (mul_right_cancel h1)
        exact Prod.ext hu hg
      · intro a
        have hker : a * (s (S.rightHom a))⁻¹ ∈ S.rightHom.ker := by
          simp only [MonoidHom.mem_ker, map_mul, map_inv, hs, mul_inv_cancel]
        rw [← S.range_inl_eq_ker_rightHom] at hker
        obtain ⟨u, hu⟩ := hker
        refine ⟨(u, S.rightHom a), ?_⟩
        change S.inl u * s (S.rightHom a) = a
        rw [hu, inv_mul_cancel_right]
    let e : E ≃* ℤˣ × G := (MulEquiv.ofBijective φ hbij).symm
    refine ⟨e, ?_, ?_⟩
    · intro u
      apply (MulEquiv.ofBijective φ hbij).injective
      rw [MulEquiv.apply_symm_apply]
      change S.inl u = S.inl u * s 1
      simp
    · intro a
      obtain ⟨p, rfl⟩ := hbij.2 a
      have he : e (φ p) = p := (MulEquiv.ofBijective φ hbij).symm_apply_apply p
      rw [he]
      change p.2 = S.rightHom (S.inl p.1 * s p.2)
      have hinl0 : S.rightHom (S.inl p.1) = 1 := by
        change S.inl p.1 ∈ S.rightHom.ker
        rw [← S.range_inl_eq_ker_rightHom]
        exact ⟨p.1, rfl⟩
      rw [map_mul, hinl0, one_mul, hs]
  · rintro ⟨e, _, hr⟩
    refine ⟨e.symm.toMonoidHom.comp (MonoidHom.inr ℤˣ G), fun g => ?_⟩
    have h1 := hr (e.symm (1, g))
    rw [MulEquiv.apply_symm_apply] at h1
    exact h1.symm

/-- In a split central extension, EVERY lift of an involution `g` (`g * g = 1`) has square `1`. -/
private lemma sq_eq_one_of_isSplit {E G : Type*} [Group E] [Group G]
    (S : GroupExtension ℤˣ E G) (hsplit : IsSplitExtension S)
    {g : G} (hg : g * g = 1) :
    ∃ a : E, S.rightHom a = g ∧ a * a = 1 := by
  obtain ⟨s, hs⟩ := hsplit
  refine ⟨s g, hs g, ?_⟩
  rw [← map_mul, hg, map_one]

/-- Under `ExtEquiv S₁ S₂`, the sign `ε ∈ ℤˣ` of `a * a = S.inl ε` for a lift `a` of an involution
is preserved. -/
private lemma extEquiv_involution_sq {E₁ E₂ G : Type*} [Group E₁] [Group E₂] [Group G]
    {S₁ : GroupExtension ℤˣ E₁ G} {S₂ : GroupExtension ℤˣ E₂ G}
    (hcent₂ : S₂.inl.range ≤ Subgroup.center E₂)
    (heq : ExtEquiv S₁ S₂) {g : G} {a₁ : E₁} {a₂ : E₂} {ε₁ ε₂ : ℤˣ}
    (h1 : S₁.rightHom a₁ = g) (hsq₁ : a₁ * a₁ = S₁.inl ε₁)
    (h2 : S₂.rightHom a₂ = g) (hsq₂ : a₂ * a₂ = S₂.inl ε₂) :
    ε₁ = ε₂ := by
  obtain ⟨e, he_inl, he_right⟩ := heq
  have hdiff : e a₁ * a₂⁻¹ ∈ S₂.rightHom.ker := by
    simp only [MonoidHom.mem_ker, map_mul, map_inv, he_right, h1, h2, mul_inv_cancel]
  rw [← S₂.range_inl_eq_ker_rightHom] at hdiff
  obtain ⟨u, hu⟩ := hdiff
  have hea₁ : e a₁ = S₂.inl u * a₂ := by rw [hu, inv_mul_cancel_right]
  have hcomm : a₂ * S₂.inl u = S₂.inl u * a₂ :=
    Subgroup.mem_center_iff.mp (hcent₂ ⟨u, rfl⟩) a₂
  have hu2 : u * u = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  have hsq_eq : S₂.inl ε₁ = S₂.inl ε₂ := by
    calc S₂.inl ε₁ = e (S₁.inl ε₁) := (he_inl ε₁).symm
      _ = e (a₁ * a₁) := by rw [hsq₁]
      _ = e a₁ * e a₁ := map_mul e a₁ a₁
      _ = (S₂.inl u * a₂) * (S₂.inl u * a₂) := by rw [hea₁]
      _ = S₂.inl u * (a₂ * S₂.inl u) * a₂ := by simp [mul_assoc]
      _ = S₂.inl u * (S₂.inl u * a₂) * a₂ := by rw [hcomm]
      _ = (S₂.inl u * S₂.inl u) * (a₂ * a₂) := by simp [mul_assoc]
      _ = S₂.inl (u * u) * S₂.inl ε₂ := by rw [← map_mul, hsq₂]
      _ = S₂.inl ε₂ := by rw [hu2, map_one, one_mul]
  exact S₂.inl_injective hsq_eq

/-- Every lift in a `Pin(c • Q)` extension of a reflection `orthRefl Q hu` has square `c`
(i.e. `S.inl 1` for `c = 1`, `S.inl (-1)` for `c = -1`). -/
private lemma pin_refl_sq {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (hQ : Q.PosDef) {c : ℝ} (hc : c = 1 ∨ c = -1)
    {E : Type*} [Group E] {S : GroupExtension ℤˣ E (orthogonal Q)}
    (hpin : IsPinExtension Q (c • Q) S) {u : V} (hu : Q u = 1)
    {a : E} (ha : S.rightHom a = orthRefl Q hu) :
    (c = 1 → a * a = 1) ∧ (c = -1 → a * a = S.inl (-1)) := by
  set q : QuadraticForm ℝ V := c • Q
  obtain ⟨j, hj_inj, hj_neg1, hj_range, hj_act⟩ := hpin
  have hiu_pin : ι q u ∈ pinElements q :=
    Submonoid.subset_closure (Set.mem_insert_of_mem _ ⟨u, by simp [q, hu]; exact hc, rfl⟩)
  have hja_pin : j a ∈ pinElements q := by
    rw [← SetLike.mem_coe, ← hj_range]; exact ⟨a, rfl⟩
  have hneg1_pin : (-1 : CliffordAlgebra q) ∈ pinElements q :=
    Submonoid.subset_closure (Set.mem_insert _ _)
  -- Set `z := j a * ι q u ∈ pinElements q`; show `z` acts trivially by twisted conjugation!
  have hz_pin : j a * ι q u ∈ pinElements q := mul_mem hja_pin hiu_pin
  have hiu_sq : ι q u * ι q u = algebraMap ℝ (CliffordAlgebra q) c := by
    rw [CliffordAlgebra.ι_sq_scalar]; simp [q, hu]
  have hz_comm : ∀ v : V, ι q v * (j a * ι q u) = involute (j a * ι q u) * ι q v := by
    intro v
    have h1 := hj_act a ((orthRefl Q hu).1 v)
    rw [ha] at h1
    have h2 : (orthRefl Q hu).1 ((orthRefl Q hu).1 v) = v := by
      have := congrArg (fun g : orthogonal Q => g.1 v) (orthRefl_mul_self Q hu)
      exact this
    rw [h2] at h1
    have h3 := orthRefl_twisted_action Q hc hu v
    calc ι q v * (j a * ι q u)
        = (ι q v * j a) * ι q u := (mul_assoc _ _ _).symm
      _ = (involute (j a) * ι q ((orthRefl Q hu).1 v)) * ι q u := by rw [h1]
      _ = involute (j a) * (ι q ((orthRefl Q hu).1 v) * ι q u) := mul_assoc _ _ _
      _ = involute (j a) * (involute (ι q u) * ι q v) := by rw [h3]
      _ = involute (j a * ι q u) * ι q v := by rw [map_mul, mul_assoc]
  have hz_pm := pinElements_twisted_ker Q hQ hc hz_pin hz_comm
  have hcsq : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hja_eq : j a = algebraMap ℝ _ c * ι q u ∨ j a = -(algebraMap ℝ _ c * ι q u) := by
    rcases hz_pm with h1 | hm1
    · left
      have := congrArg (· * (algebraMap ℝ _ c * ι q u)) h1
      rw [one_mul, mul_assoc, ← mul_assoc (ι q u), ← Algebra.commutes c (ι q u), mul_assoc,
        hiu_sq, ← map_mul, hcsq, map_one, mul_one] at this
      exact this
    · right
      have := congrArg (· * (algebraMap ℝ _ c * ι q u)) hm1
      rw [neg_one_mul, mul_assoc, ← mul_assoc (ι q u), ← Algebra.commutes c (ι q u), mul_assoc,
        hiu_sq, ← map_mul, hcsq, map_one, mul_one] at this
      exact this
  have hja_sq : j (a * a) = algebraMap ℝ (CliffordAlgebra q) c := by
    rw [map_mul]
    rcases hja_eq with h | h
    · rw [h, mul_assoc, ← mul_assoc (ι q u), ← Algebra.commutes c (ι q u), mul_assoc, hiu_sq,
        ← mul_assoc, ← map_mul, hcsq, map_one, one_mul]
    · rw [h, neg_mul_neg, mul_assoc, ← mul_assoc (ι q u), ← Algebra.commutes c (ι q u), mul_assoc,
        hiu_sq, ← mul_assoc, ← map_mul, hcsq, map_one, one_mul]
  constructor
  · intro hc1
    apply hj_inj
    rw [hja_sq, hc1, map_one, map_one]
  · intro hcm1
    apply hj_inj
    rw [hja_sq, hcm1, map_neg, map_one, hj_neg1]

/-- Every lift in a `Pin(c • Q)` extension (`c = 1` or `c = -1`) of the 180-degree rotation
`orthRefl Q hu₁ * orthRefl Q hu₂` (for orthogonal unit vectors `u₁, u₂`) has square `S.inl (-1)`. -/
private lemma pin_rot180_sq {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (hQ : Q.PosDef) {c : ℝ} (hc : c = 1 ∨ c = -1)
    {E : Type*} [Group E] {S : GroupExtension ℤˣ E (orthogonal Q)}
    (hpin : IsPinExtension Q (c • Q) S) {u₁ u₂ : V} (hu₁ : Q u₁ = 1) (hu₂ : Q u₂ = 1)
    (hortho : QuadraticMap.polar Q u₁ u₂ = 0)
    {a : E} (ha : S.rightHom a = orthRefl Q hu₁ * orthRefl Q hu₂) :
    a * a = S.inl (-1) := by
  set q : QuadraticForm ℝ V := c • Q
  obtain ⟨j, hj_inj, hj_neg1, hj_range, hj_act⟩ := hpin
  have hu₁_pin : ι q u₁ ∈ pinElements q :=
    Submonoid.subset_closure (Set.mem_insert_of_mem _ ⟨u₁, by simp [q, hu₁]; exact hc, rfl⟩)
  have hu₂_pin : ι q u₂ ∈ pinElements q :=
    Submonoid.subset_closure (Set.mem_insert_of_mem _ ⟨u₂, by simp [q, hu₂]; exact hc, rfl⟩)
  have hja_pin : j a ∈ pinElements q := by
    rw [← SetLike.mem_coe, ← hj_range]; exact ⟨a, rfl⟩
  let w : CliffordAlgebra q := ι q u₁ * ι q u₂
  have hw_pin : w ∈ pinElements q := mul_mem hu₁_pin hu₂_pin
  have hswap : ι q u₂ * ι q u₁ = -(ι q u₁ * ι q u₂) := by
    have hsum := CliffordAlgebra.ι_mul_ι_add_swap u₂ u₁ (Q := q)
    have hpol : QuadraticMap.polar q u₂ u₁ = 0 := by
      simp only [QuadraticMap.polar, q, smul_apply, smul_eq_mul]
      have h0 : Q (u₂ + u₁) - Q u₂ - Q u₁ = 0 := by
        rw [add_comm u₂ u₁]
        change Q (u₁ + u₂) - Q u₁ - Q u₂ = 0 at hortho
        linarith
      linear_combination c * h0
    rw [hpol, map_zero] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have hcsq : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hiu₁_sq : ι q u₁ * ι q u₁ = algebraMap ℝ _ c := by rw [CliffordAlgebra.ι_sq_scalar]; simp [q, hu₁]
  have hiu₂_sq : ι q u₂ * ι q u₂ = algebraMap ℝ _ c := by rw [CliffordAlgebra.ι_sq_scalar]; simp [q, hu₂]
  have hw_sq : w * w = -1 := by
    calc w * w = ι q u₁ * (ι q u₂ * ι q u₁) * ι q u₂ := by simp only [w, mul_assoc]
      _ = ι q u₁ * (-(ι q u₁ * ι q u₂)) * ι q u₂ := by rw [hswap]
      _ = -((ι q u₁ * ι q u₁) * (ι q u₂ * ι q u₂)) := by noncomm_ring
      _ = -(algebraMap ℝ _ c * algebraMap ℝ _ c) := by rw [hiu₁_sq, hiu₂_sq]
      _ = -1 := by rw [← map_mul, hcsq, map_one]
  -- `w` acts as `R := orthRefl Q hu₁ * orthRefl Q hu₂`, and `R * R = 1`.
  have hR_comm : orthRefl Q hu₁ * orthRefl Q hu₂ = orthRefl Q hu₂ * orthRefl Q hu₁ := by
    apply Subtype.ext
    ext v
    change (orthRefl Q hu₁).1 ((orthRefl Q hu₂).1 v) = (orthRefl Q hu₂).1 ((orthRefl Q hu₁).1 v)
    simp only [orthRefl_apply, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right,
      hortho, QuadraticMap.polar_comm Q u₂ u₁, mul_zero, smul_eq_mul, sub_zero]
    abel
  have hR_sq : (orthRefl Q hu₁ * orthRefl Q hu₂) * (orthRefl Q hu₁ * orthRefl Q hu₂) = 1 := by
    calc (orthRefl Q hu₁ * orthRefl Q hu₂) * (orthRefl Q hu₁ * orthRefl Q hu₂)
        = orthRefl Q hu₁ * (orthRefl Q hu₂ * orthRefl Q hu₁) * orthRefl Q hu₂ := by simp [mul_assoc]
      _ = orthRefl Q hu₁ * (orthRefl Q hu₁ * orthRefl Q hu₂) * orthRefl Q hu₂ := by rw [← hR_comm]
      _ = (orthRefl Q hu₁ * orthRefl Q hu₁) * (orthRefl Q hu₂ * orthRefl Q hu₂) := by simp [mul_assoc]
      _ = 1 := by rw [orthRefl_mul_self, orthRefl_mul_self, one_mul]
  have hw_act : ∀ v : V, ι q ((orthRefl Q hu₁ * orthRefl Q hu₂).1 v) * w = involute w * ι q v := by
    intro v
    change ι q ((orthRefl Q hu₁).1 ((orthRefl Q hu₂).1 v)) * (ι q u₁ * ι q u₂) =
      involute (ι q u₁ * ι q u₂) * ι q v
    rw [← mul_assoc, orthRefl_twisted_action Q hc hu₁, mul_assoc,
      orthRefl_twisted_action Q hc hu₂, ← mul_assoc, map_mul]
  have hz_pin : j a * w ∈ pinElements q := mul_mem hja_pin hw_pin
  have hz_comm : ∀ v : V, ι q v * (j a * w) = involute (j a * w) * ι q v := by
    intro v
    have h1 := hj_act a ((orthRefl Q hu₁ * orthRefl Q hu₂).1 v)
    rw [ha] at h1
    have h2 : (orthRefl Q hu₁ * orthRefl Q hu₂).1 ((orthRefl Q hu₁ * orthRefl Q hu₂).1 v) = v := by
      have := congrArg (fun g : orthogonal Q => g.1 v) hR_sq
      exact this
    rw [h2] at h1
    calc ι q v * (j a * w)
        = (ι q v * j a) * w := (mul_assoc _ _ _).symm
      _ = (involute (j a) * ι q ((orthRefl Q hu₁ * orthRefl Q hu₂).1 v)) * w := by rw [h1]
      _ = involute (j a) * (ι q ((orthRefl Q hu₁ * orthRefl Q hu₂).1 v) * w) := mul_assoc _ _ _
      _ = involute (j a) * (involute w * ι q v) := by rw [hw_act v]
      _ = involute (j a * w) * ι q v := by rw [← mul_assoc]; simp only [w, map_mul]
  have hz_pm := pinElements_twisted_ker Q hQ hc hz_pin hz_comm
  have hja_eq : j a = -w ∨ j a = w := by
    rcases hz_pm with h1 | hm1
    · left
      have := congrArg (· * (-w)) h1
      rw [one_mul, mul_neg, mul_assoc, hw_sq, mul_neg, mul_one, neg_neg] at this
      exact this
    · right
      have := congrArg (· * (-w)) hm1
      rw [neg_one_mul, neg_neg, mul_neg, mul_assoc, hw_sq, mul_neg, mul_one, neg_neg] at this
      exact this
  apply hj_inj
  rw [map_mul, hj_neg1]
  rcases hja_eq with h | h
  · rw [h, neg_mul_neg, hw_sq]
  · rw [h, hw_sq]

private lemma det_orthRefl {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) {u : V} (hu : Q u = 1) :
    LinearMap.det ((orthRefl Q hu).1 : V →ₗ[ℝ] V) = -1 := by
  let W : Submodule ℝ V := LinearMap.ker (QuadraticMap.polarBilin Q u)
  have hcomp : IsCompl (Submodule.span ℝ {u}) W := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hx₁ hx₂
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
      have h0 : QuadraticMap.polar Q u (r • u) = 0 := hx₂
      rw [QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hu, nsmul_eq_mul,
        Nat.cast_ofNat, mul_one, smul_eq_mul] at h0
      have hr0 : r = 0 := by linarith
      rw [hr0, zero_smul]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : v = ((1 / 2 : ℝ) * QuadraticMap.polar Q u v) • u +
          (v - ((1 / 2 : ℝ) * QuadraticMap.polar Q u v) • u) := by abel
      rw [hv]
      refine Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩) ?_
      change QuadraticMap.polar Q u (v - ((1 / 2 : ℝ) * QuadraticMap.polar Q u v) • u) = 0
      rw [QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
        hu, nsmul_eq_mul, Nat.cast_ofNat, mul_one, smul_eq_mul]
      ring
  let bW := Module.Basis.ofVectorSpace ℝ W
  let bU : Module.Basis (Fin 1) ℝ (Submodule.span ℝ {u}) :=
    Module.Basis.singleton (Fin 1) ℝ |>.map
      (LinearEquiv.ofBijective
        { toFun := fun r => ⟨r • u, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩⟩
          map_add' := fun r₁ r₂ => Subtype.ext (add_smul r₁ r₂ u)
          map_smul' := fun r₁ r₂ => Subtype.ext (mul_smul r₁ r₂ u) }
        ⟨fun r₁ r₂ h => by
          have h1 : (r₁ - r₂) • u = 0 := by
            have := congrArg Subtype.val h
            rw [sub_smul, sub_eq_zero]; exact this
          have hu0 : u ≠ 0 := by intro h0; rw [h0, map_zero] at hu; norm_num at hu
          exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hu0),
         fun ⟨x, hx⟩ => by
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
          exact ⟨r, rfl⟩⟩)
  let eProd : (Submodule.span ℝ {u} × W) ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl _ _ hcomp
  let bAll : Module.Basis (Fin 1 ⊕ Module.Basis.ofVectorSpaceIndex ℝ W) ℝ V :=
    (bU.prod bW).map eProd
  have : Fintype (Module.Basis.ofVectorSpaceIndex ℝ W) := Fintype.ofFinite _
  rw [← LinearMap.det_toMatrix bAll]
  have heProd : ∀ (x : Submodule.span ℝ {u}) (y : W), eProd (x, y) = (x : V) + (y : V) :=
    fun _ _ => rfl
  have hbU : ∀ j : Fin 1, (bU j : V) = u := fun j => by
    simp only [bU, Module.Basis.map_apply, Module.Basis.singleton_apply]
    change (1 : ℝ) • u = u
    exact one_smul ℝ u
  have hdiag : LinearMap.toMatrix bAll bAll ((orthRefl Q hu).1 : V →ₗ[ℝ] V) =
      Matrix.diagonal (Sum.elim (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ))) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    cases j with
    | inl j =>
      have hbj : bAll (Sum.inl j) = u := by
        simp only [bAll, Module.Basis.map_apply, Module.Basis.prod_apply, heProd,
          Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, hbU, ZeroMemClass.coe_zero, add_zero]
      have hact : (orthRefl Q hu).1 u = -u := by
        rw [orthRefl_apply, QuadraticMap.polar_self, hu, nsmul_eq_mul, Nat.cast_ofNat, mul_one,
          two_smul]
        abel
      change (bAll.repr ((orthRefl Q hu).1 (bAll (Sum.inl j)))) i = _
      rw [hbj, hact, map_neg, ← hbj, bAll.repr_self, Finsupp.neg_apply, Finsupp.single_apply]
      cases i with
      | inl i => fin_cases i; fin_cases j; simp
      | inr i => simp
    | inr j =>
      have hbj_eq : bAll (Sum.inr j) = (bW j : V) := by
        simp only [bAll, Module.Basis.map_apply, Module.Basis.prod_apply, heProd,
          Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, ZeroMemClass.coe_zero, zero_add]
      have hbj_mem : bAll (Sum.inr j) ∈ W := by
        rw [hbj_eq]; exact (bW j).2
      have hact : (orthRefl Q hu).1 (bAll (Sum.inr j)) = bAll (Sum.inr j) := by
        rw [orthRefl_apply]
        have h0 : QuadraticMap.polar Q u (bAll (Sum.inr j)) = 0 := hbj_mem
        rw [h0, zero_smul, sub_zero]
      change (bAll.repr ((orthRefl Q hu).1 (bAll (Sum.inr j)))) i = _
      rw [hact, bAll.repr_self, Finsupp.single_apply]
      cases i with
      | inl i => simp
      | inr i => by_cases hij : i = j <;> simp [hij, Ne.symm]
  rw [hdiag, Matrix.det_diagonal]
  simp [Fintype.prod_sum_type]

/-- Determinant homomorphism `orthogonal Q →* ℤˣ` for finite-dimensional positive-definite `Q`. -/
private noncomputable def orthDet {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (hQ : Q.PosDef) : orthogonal Q →* ℤˣ := by
  have hdet_pm : ∀ g : orthogonal Q, LinearMap.det (g.1 : V →ₗ[ℝ] V) = 1 ∨
      LinearMap.det (g.1 : V →ₗ[ℝ] V) = -1 := by
    intro g
    have hg_mem : g ∈ Subgroup.closure {r : orthogonal Q | ∃ (u : V) (hu : Q u = 1), r = orthRefl Q hu} := by
      rw [orthogonal_eq_closure_reflections Q hQ]; trivial
    induction hg_mem using Subgroup.closure_induction with
    | mem r hr =>
      rcases hr with ⟨u, hu, rfl⟩
      right
      exact det_orthRefl Q hu
    | one => left; exact LinearMap.det_id
    | mul a b _ _ iha ihb =>
      change LinearMap.det ((a.1 : V →ₗ[ℝ] V).comp (b.1 : V →ₗ[ℝ] V)) = 1 ∨ _
      rw [LinearMap.det_comp]
      rcases iha with ha | ha <;> rcases ihb with hb | hb <;> simp [ha, hb]
    | inv a _ iha =>
      have hcomp : LinearMap.det ((a⁻¹).1 : V →ₗ[ℝ] V) * LinearMap.det (a.1 : V →ₗ[ℝ] V) = 1 := by
        rw [← LinearMap.det_comp]
        have h1 : ((a⁻¹).1 : V →ₗ[ℝ] V).comp (a.1 : V →ₗ[ℝ] V) = LinearMap.id := by
          ext v; change (a⁻¹ * a).1 v = v; rw [inv_mul_cancel]; rfl
        rw [h1, LinearMap.det_id]
      rcases iha with ha | ha
      · left; rw [ha] at hcomp; linarith
      · right; rw [ha] at hcomp; linarith
  refine
    { toFun := fun g => if LinearMap.det (g.1 : V →ₗ[ℝ] V) = 1 then 1 else -1
      map_one' := by
        change (if LinearMap.det (LinearMap.id : V →ₗ[ℝ] V) = 1 then (1 : ℤˣ) else -1) = 1
        simp [LinearMap.det_id]
      map_mul' := fun a b => by
        change (if LinearMap.det ((a.1 : V →ₗ[ℝ] V).comp (b.1 : V →ₗ[ℝ] V)) = 1 then (1 : ℤˣ) else -1) = _
        rw [LinearMap.det_comp]
        rcases hdet_pm a with ha | ha <;> rcases hdet_pm b with hb | hb <;>
          norm_num [ha, hb] }

private lemma orthDet_orthRefl {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (hQ : Q.PosDef)
    {u : V} (hu : Q u = 1) :
    orthDet Q hQ (orthRefl Q hu) = -1 := by
  change (if LinearMap.det ((orthRefl Q hu).1 : V →ₗ[ℝ] V) = 1 then (1 : ℤˣ) else -1) = -1
  rw [det_orthRefl Q hu]
  norm_num

/-- The non-split, non-Pin determinant-pullback extension `O(Q) ×_{C_2} C_4` (class `w_1^2`). -/
private def c4Mod2 : Multiplicative (ZMod 4) →* ℤˣ where
  toFun z := if (Multiplicative.toAdd z) = 0 ∨ (Multiplicative.toAdd z) = 2 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    change (if Multiplicative.toAdd a + Multiplicative.toAdd b = 0 ∨
      Multiplicative.toAdd a + Multiplicative.toAdd b = 2 then (1 : ℤˣ) else -1) =
      (if Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 2 then (1 : ℤˣ) else -1) *
      (if Multiplicative.toAdd b = 0 ∨ Multiplicative.toAdd b = 2 then (1 : ℤˣ) else -1)
    generalize Multiplicative.toAdd a = x
    generalize Multiplicative.toAdd b = y
    fin_cases x <;> fin_cases y <;> decide

private noncomputable def detPullbackSubgroup {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (hQ : Q.PosDef) :
    Subgroup (Multiplicative (ZMod 4) × orthogonal Q) where
  carrier := {p | c4Mod2 p.1 = orthDet Q hQ p.2}
  one_mem' := by simp
  mul_mem' := fun ha hb => by
    change c4Mod2 (_ * _) = orthDet Q hQ (_ * _)
    rw [map_mul, map_mul, ha, hb]
  inv_mem' := fun ha => by
    change c4Mod2 _⁻¹ = orthDet Q hQ _⁻¹
    rw [map_inv, map_inv, ha]

private noncomputable def detPullbackExt {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (hQ : Q.PosDef) :
    GroupExtension ℤˣ (detPullbackSubgroup Q hQ) (orthogonal Q) where
  inl :=
    { toFun := fun s =>
        if s = 1 then 1 else ⟨(Multiplicative.ofAdd (2 : ZMod 4), 1), by
          change c4Mod2 (Multiplicative.ofAdd (2 : ZMod 4)) = orthDet Q hQ 1
          simp [c4Mod2]⟩
      map_one' := by simp
      map_mul' := fun s₁ s₂ => by
        rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
          rcases Int.units_eq_one_or s₂ with rfl | rfl
        · simp
        · simp
        · simp
        · apply Subtype.ext
          apply Prod.ext
          · change (1 : Multiplicative (ZMod 4)) =
              Multiplicative.ofAdd (2 : ZMod 4) * Multiplicative.ofAdd (2 : ZMod 4)
            rw [← ofAdd_add]
            have h22 : (2 : ZMod 4) + 2 = 0 := by decide
            rw [h22]; rfl
          · simp }
  rightHom := (MonoidHom.snd _ _).comp (detPullbackSubgroup Q hQ).subtype
  inl_injective := fun s₁ s₂ h => by
    rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or s₂ with rfl | rfl
    · rfl
    · exfalso
      have h1 := congrArg (fun p : detPullbackSubgroup Q hQ => Multiplicative.toAdd p.1.1) h
      simp at h1
      exact absurd h1 (by decide)
    · exfalso
      have h1 := congrArg (fun p : detPullbackSubgroup Q hQ => Multiplicative.toAdd p.1.1) h
      simp at h1
      exact absurd h1 (by decide)
    · rfl
  range_inl_eq_ker_rightHom := by
    ext ⟨⟨z, g⟩, hzg⟩
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, MonoidHom.comp_apply,
      Subgroup.coe_subtype, MonoidHom.coe_snd]
    constructor
    · rintro ⟨s, hs⟩
      have := congrArg (fun p : detPullbackSubgroup Q hQ => p.1.2) hs
      rcases Int.units_eq_one_or s with rfl | rfl <;> simpa using this.symm
    · intro hg1
      have hz1 : c4Mod2 z = 1 := by
        have h : c4Mod2 z = orthDet Q hQ g := hzg
        rw [h, hg1, map_one]
      have hz02 : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 2 := by
        change (if Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 2 then (1 : ℤˣ) else -1) = 1 at hz1
        by_contra hnot
        rw [if_neg hnot] at hz1
        exact absurd hz1 (by decide)
      rcases hz02 with h0 | h2
      · refine ⟨1, ?_⟩
        apply Subtype.ext; apply Prod.ext
        · change (1 : Multiplicative (ZMod 4)) = z
          change Multiplicative.ofAdd (0 : ZMod 4) = z
          rw [← h0]; rfl
        · change (1 : orthogonal Q) = g
          exact hg1.symm
      · refine ⟨-1, ?_⟩
        apply Subtype.ext; apply Prod.ext
        · change (if (-1 : ℤˣ) = 1 then (1 : Multiplicative (ZMod 4)) else Multiplicative.ofAdd (2 : ZMod 4)) = z
          rw [if_neg (by decide)]
          rw [← h2]; rfl
        · change (if (-1 : ℤˣ) = 1 then (1 : orthogonal Q) else 1) = g
          rw [if_neg (by decide)]
          exact hg1.symm
  rightHom_surjective := fun g => by
    rcases Int.units_eq_one_or (orthDet Q hQ g) with h1 | hm1
    · exact ⟨⟨(1, g), by change c4Mod2 1 = orthDet Q hQ g; rw [map_one, h1]⟩, rfl⟩
    · refine ⟨⟨(Multiplicative.ofAdd (1 : ZMod 4), g), ?_⟩, rfl⟩
      change c4Mod2 (Multiplicative.ofAdd (1 : ZMod 4)) = orthDet Q hQ g
      rw [hm1]; decide

private lemma detPullbackExt_central {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (hQ : Q.PosDef) :
    (detPullbackExt Q hQ).inl.range ≤ Subgroup.center (detPullbackSubgroup Q hQ) := by
  rintro _ ⟨s, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro a
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [detPullbackExt]
  · apply Subtype.ext
    apply Prod.ext
    · change a.1.1 * Multiplicative.ofAdd (2 : ZMod 4) = Multiplicative.ofAdd (2 : ZMod 4) * a.1.1
      exact mul_comm _ _
    · change a.1.2 * 1 = 1 * a.1.2
      rw [mul_one, one_mul]

private lemma splitExtension_central (G : Type*) [Group G] :
    (splitExtension G).inl.range ≤ Subgroup.center (ℤˣ × G) := by
  rintro _ ⟨u, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro g
  refine Prod.ext (mul_comm _ _) ?_
  change g.2 * 1 = 1 * g.2
  rw [mul_one, one_mul]

/-! ### Section 5: Main theorems (Parts (ii), (iii), and (i)) -/

private lemma pin_plus_split_iff {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (hQ : Q.PosDef)
    {E : Type} [Group E] (S : GroupExtension ℤˣ E (orthogonal Q))
    (hpin : IsPinExtension Q Q S) :
    IsSplitExtension S ↔ Module.finrank ℝ V ≤ 1 := by
  have hpin' : IsPinExtension Q ((1 : ℝ) • Q) S := by simpa using hpin
  obtain ⟨b, hb1, hb0⟩ := exists_orthonormal_basis_posDef Q hQ
  constructor
  · intro hsplit
    by_contra hgt
    have hge2 : 2 ≤ Module.finrank ℝ V := by omega
    let i0 : Fin (Module.finrank ℝ V) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank ℝ V) := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have hu0 : Q (b i0) = 1 := hb1 i0
    have hu1 : Q (b i1) = 1 := hb1 i1
    have hortho : QuadraticMap.polar Q (b i0) (b i1) = 0 := hb0 i0 i1 hi01
    have hR_sq : (orthRefl Q hu0 * orthRefl Q hu1) * (orthRefl Q hu0 * orthRefl Q hu1) = 1 := by
      have hcomm : orthRefl Q hu0 * orthRefl Q hu1 = orthRefl Q hu1 * orthRefl Q hu0 := by
        apply Subtype.ext; ext v
        change (orthRefl Q hu0).1 ((orthRefl Q hu1).1 v) = (orthRefl Q hu1).1 ((orthRefl Q hu0).1 v)
        simp only [orthRefl_apply, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right,
          hortho, QuadraticMap.polar_comm Q (b i1) (b i0), mul_zero, smul_eq_mul, sub_zero]
        abel
      calc (orthRefl Q hu0 * orthRefl Q hu1) * (orthRefl Q hu0 * orthRefl Q hu1)
          = orthRefl Q hu0 * (orthRefl Q hu1 * orthRefl Q hu0) * orthRefl Q hu1 := by simp [mul_assoc]
        _ = orthRefl Q hu0 * (orthRefl Q hu0 * orthRefl Q hu1) * orthRefl Q hu1 := by rw [← hcomm]
        _ = (orthRefl Q hu0 * orthRefl Q hu0) * (orthRefl Q hu1 * orthRefl Q hu1) := by simp [mul_assoc]
        _ = 1 := by rw [orthRefl_mul_self, orthRefl_mul_self, one_mul]
    obtain ⟨a, ha_right, ha_sq⟩ := sq_eq_one_of_isSplit S hsplit hR_sq
    have hpin_sq := pin_rot180_sq Q hQ (Or.inl rfl) hpin' hu0 hu1 hortho ha_right
    have h1eq : S.inl 1 = S.inl (-1) := by rw [map_one, ← ha_sq, hpin_sq]
    exact absurd (S.inl_injective h1eq) (by decide)
  · intro hle1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · -- `dim V = 0`: `orthogonal Q` is trivial!
      refine ⟨1, fun g => ?_⟩
      apply Subtype.ext
      apply LinearEquiv.toLinearMap_injective
      apply b.ext
      intro i
      have := i.isLt
      omega
    · -- `dim V = 1`: `orthogonal Q = {1, orthRefl (b 0)}` and `Pin_+` lift of `orthRefl (b 0)` squares to `1`!
      let i0 : Fin (Module.finrank ℝ V) := ⟨0, by omega⟩
      have hu0 : Q (b i0) = 1 := hb1 i0
      have horth_cases : ∀ g : orthogonal Q, g = 1 ∨ g = orthRefl Q hu0 := by
        intro g
        have hgb : g.1 (b i0) = b.repr (g.1 (b i0)) i0 • b i0 := by
          conv_lhs => rw [← b.sum_repr (g.1 (b i0))]
          rw [Finset.sum_eq_single i0]
          · intro j _ hne; exfalso; apply hne; apply Fin.ext; omega
          · intro h; exact absurd (Finset.mem_univ i0) h
        set lam : ℝ := b.repr (g.1 (b i0)) i0
        have hlam2 : lam * lam = 1 := by
          have h1' : Q (g.1 (b i0)) = 1 := by rw [g.2]; exact hu0
          rw [hgb, QuadraticMap.map_smul, hu0, smul_eq_mul, mul_one] at h1'
          exact h1'
        rcases mul_self_eq_one_iff.mp hlam2 with hlam | hlam
        · left
          apply Subtype.ext; apply LinearEquiv.toLinearMap_injective; apply b.ext; intro j
          have hji : j = i0 := Fin.ext (by omega)
          rw [hji]
          change g.1 (b i0) = b i0
          rw [hgb, hlam, one_smul]
        · right
          apply Subtype.ext; apply LinearEquiv.toLinearMap_injective; apply b.ext; intro j
          have hji : j = i0 := Fin.ext (by omega)
          rw [hji]
          change g.1 (b i0) = (orthRefl Q hu0).1 (b i0)
          rw [hgb, hlam, neg_one_smul, orthRefl_apply, QuadraticMap.polar_self, hu0,
            nsmul_eq_mul, Nat.cast_ofNat, mul_one, two_smul]
          abel
      have hrefl_ne1 : orthRefl Q hu0 ≠ 1 := by
        intro heq
        have hv : (orthRefl Q hu0).1 (b i0) = b i0 := congrArg (fun g : orthogonal Q => g.1 (b i0)) heq
        rw [orthRefl_apply, QuadraticMap.polar_self, hu0, nsmul_eq_mul, Nat.cast_ofNat, mul_one,
          two_smul] at hv
        have hb0_eq0 : b i0 = 0 := by
          have h2 : (2 : ℝ) • b i0 = 0 := by
            rw [two_smul]
            have hneg : -b i0 = b i0 := by
              calc -b i0 = b i0 - (b i0 + b i0) := by abel
                _ = b i0 := hv
            calc b i0 + b i0 = -b i0 + b i0 := by rw [hneg]
              _ = 0 := neg_add_cancel _
          exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
        rw [hb0_eq0, map_zero] at hu0
        norm_num at hu0
      obtain ⟨a, ha⟩ := S.rightHom_surjective (orthRefl Q hu0)
      have ha_sq : a * a = 1 := (pin_refl_sq Q hQ (Or.inl rfl) hpin' hu0 ha).1 rfl
      refine ⟨{ toFun := fun g => if g = 1 then 1 else a
                map_one' := by simp
                map_mul' := fun g₁ g₂ => by
                  rcases horth_cases g₁ with rfl | rfl <;> rcases horth_cases g₂ with rfl | rfl
                  · simp
                  · simp [hrefl_ne1]
                  · simp [hrefl_ne1]
                  · simp [hrefl_ne1, orthRefl_mul_self, ha_sq] }, fun g => ?_⟩
      rcases horth_cases g with rfl | rfl
      · simp
      · simp [hrefl_ne1, ha]

private lemma neg_one_smul_qf {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V) :
    (-1 : ℝ) • Q = -Q := by
  ext v; simp

private lemma pin_minus_split_iff {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) (hQ : Q.PosDef)
    {E : Type} [Group E] (S : GroupExtension ℤˣ E (orthogonal Q))
    (hpin : IsPinExtension Q (-Q) S) :
    IsSplitExtension S ↔ Module.finrank ℝ V = 0 := by
  have hpin' : IsPinExtension Q ((-1 : ℝ) • Q) S := by rwa [neg_one_smul_qf]
  obtain ⟨b, hb1, _⟩ := exists_orthonormal_basis_posDef Q hQ
  constructor
  · intro hsplit
    by_contra hne0
    have hpos : 0 < Module.finrank ℝ V := Nat.pos_of_ne_zero hne0
    let i0 : Fin (Module.finrank ℝ V) := ⟨0, hpos⟩
    have hu0 : Q (b i0) = 1 := hb1 i0
    obtain ⟨a, ha_right, ha_sq⟩ := sq_eq_one_of_isSplit S hsplit (orthRefl_mul_self Q hu0)
    have hpin_sq := (pin_refl_sq Q hQ (Or.inr rfl) hpin' hu0 ha_right).2 rfl
    have h1eq : S.inl 1 = S.inl (-1) := by rw [map_one, ← ha_sq, hpin_sq]
    exact absurd (S.inl_injective h1eq) (by decide)
  · intro h0
    refine ⟨1, fun g => ?_⟩
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply b.ext
    intro i
    have := i.isLt
    omega

private theorem part2_pin_splitting :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), Q.PosDef →
      (∃ (E : Type) (_ : Group E) (S : GroupExtension ℤˣ E (orthogonal Q)),
        S.inl.range ≤ Subgroup.center E ∧ IsPinExtension Q Q S) ∧
      (∃ (E : Type) (_ : Group E) (S : GroupExtension ℤˣ E (orthogonal Q)),
        S.inl.range ≤ Subgroup.center E ∧ IsPinExtension Q (-Q) S) ∧
      (∀ (E : Type) [Group E] (S : GroupExtension ℤˣ E (orthogonal Q)),
        S.inl.range ≤ Subgroup.center E →
        (IsSplitExtension S ↔ ExtEquiv S (splitExtension (orthogonal Q)))) ∧
      (∀ (E : Type) [Group E] (S : GroupExtension ℤˣ E (orthogonal Q)),
        IsPinExtension Q Q S → (IsSplitExtension S ↔ Module.finrank ℝ V ≤ 1)) ∧
      (∀ (E : Type) [Group E] (S : GroupExtension ℤˣ E (orthogonal Q)),
        IsPinExtension Q (-Q) S → (IsSplitExtension S ↔ Module.finrank ℝ V = 0)) := by
  intro V _ _ _ Q hQ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨E, gE, S, hcent, hpin⟩ := exists_pin_extension Q hQ (Or.inl rfl)
    exact ⟨E, gE, S, hcent, by rwa [one_smul] at hpin⟩
  · obtain ⟨E, gE, S, hcent, hpin⟩ := exists_pin_extension Q hQ (Or.inr rfl)
    exact ⟨E, gE, S, hcent, by rwa [neg_one_smul_qf] at hpin⟩
  · intro E _ S hcent; exact isSplit_iff_extEquiv_split S hcent
  · intro E _ S hpin; exact pin_plus_split_iff Q hQ S hpin
  · intro E _ S hpin; exact pin_minus_split_iff Q hQ S hpin

private theorem part3_four_extensions :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), Q.PosDef → 2 ≤ Module.finrank ℝ V →
      ∃ (E : Fin 4 → Type) (_ : ∀ i, Group (E i))
        (S : ∀ i, GroupExtension ℤˣ (E i) (orthogonal Q)),
        (∀ i, (S i).inl.range ≤ Subgroup.center (E i)) ∧
        IsSplitExtension (S 0) ∧
        (¬ IsSplitExtension (S 1) ∧ ¬ IsPinExtension Q Q (S 1) ∧ ¬ IsPinExtension Q (-Q) (S 1)) ∧
        IsPinExtension Q Q (S 2) ∧
        IsPinExtension Q (-Q) (S 3) ∧
        ∀ i j : Fin 4, i ≠ j → ¬ ExtEquiv (S i) (S j) := by
  intro V _ _ _ Q hQ hge2
  obtain ⟨E₂, gE₂, S₂, hcent₂, hpin₂⟩ := exists_pin_extension Q hQ (Or.inl rfl)
  obtain ⟨E₃, gE₃, S₃, hcent₃, hpin₃⟩ := exists_pin_extension Q hQ (Or.inr rfl)
  have hpin₂' : IsPinExtension Q Q S₂ := by rwa [one_smul] at hpin₂
  have hpin₃' : IsPinExtension Q (-Q) S₃ := by rwa [neg_one_smul_qf] at hpin₃
  let E : Fin 4 → Type := fun i =>
    match i with
    | ⟨0, _⟩ => ℤˣ × orthogonal Q
    | ⟨1, _⟩ => detPullbackSubgroup Q hQ
    | ⟨2, _⟩ => E₂
    | ⟨3, _⟩ => E₃
  let instG : ∀ i : Fin 4, Group (E i) := fun i =>
    match i with
    | ⟨0, _⟩ => inferInstance
    | ⟨1, _⟩ => inferInstance
    | ⟨2, _⟩ => gE₂
    | ⟨3, _⟩ => gE₃
  let S : ∀ i : Fin 4, GroupExtension ℤˣ (E i) (orthogonal Q) := fun i =>
    match i with
    | ⟨0, _⟩ => splitExtension (orthogonal Q)
    | ⟨1, _⟩ => detPullbackExt Q hQ
    | ⟨2, _⟩ => S₂
    | ⟨3, _⟩ => S₃
  -- Construct the two commuting involutions `r₁ = orthRefl (b 0)` and `R₁₂ = orthRefl (b 0) * orthRefl (b 1)`.
  obtain ⟨b, hb1, hb0⟩ := exists_orthonormal_basis_posDef Q hQ
  let i0 : Fin (Module.finrank ℝ V) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℝ V) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hu0 : Q (b i0) = 1 := hb1 i0
  have hu1 : Q (b i1) = 1 := hb1 i1
  have hortho : QuadraticMap.polar Q (b i0) (b i1) = 0 := hb0 i0 i1 hi01
  let r₁ : orthogonal Q := orthRefl Q hu0
  let R₁₂ : orthogonal Q := orthRefl Q hu0 * orthRefl Q hu1
  have hr₁_sq : r₁ * r₁ = 1 := orthRefl_mul_self Q hu0
  have hR₁₂_sq : R₁₂ * R₁₂ = 1 := by
    have hcomm : orthRefl Q hu0 * orthRefl Q hu1 = orthRefl Q hu1 * orthRefl Q hu0 := by
      apply Subtype.ext; ext v
      change (orthRefl Q hu0).1 ((orthRefl Q hu1).1 v) = (orthRefl Q hu1).1 ((orthRefl Q hu0).1 v)
      simp only [orthRefl_apply, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right,
        hortho, QuadraticMap.polar_comm Q (b i1) (b i0), mul_zero, smul_eq_mul, sub_zero]
      abel
    calc (orthRefl Q hu0 * orthRefl Q hu1) * (orthRefl Q hu0 * orthRefl Q hu1)
        = orthRefl Q hu0 * (orthRefl Q hu1 * orthRefl Q hu0) * orthRefl Q hu1 := by simp [mul_assoc]
      _ = orthRefl Q hu0 * (orthRefl Q hu0 * orthRefl Q hu1) * orthRefl Q hu1 := by rw [← hcomm]
      _ = (orthRefl Q hu0 * orthRefl Q hu0) * (orthRefl Q hu1 * orthRefl Q hu1) := by simp [mul_assoc]
      _ = 1 := by rw [orthRefl_mul_self, orthRefl_mul_self, one_mul]
  -- Lifts and exact square signs `(ε(r₁), ε(R₁₂))` in all 4 extensions!
  -- `S 0`: `(+1, +1)`
  have hS0_r₁ : ∃ a : E 0, (S 0).rightHom a = r₁ ∧ a * a = (S 0).inl 1 :=
    ⟨(1, r₁), rfl, Prod.ext (one_mul 1) hr₁_sq⟩
  have hS0_R₁₂ : ∃ a : E 0, (S 0).rightHom a = R₁₂ ∧ a * a = (S 0).inl 1 :=
    ⟨(1, R₁₂), rfl, Prod.ext (one_mul 1) hR₁₂_sq⟩
  -- `S 1`: `(-1, +1)`
  have hdet_r₁ : orthDet Q hQ r₁ = -1 := orthDet_orthRefl Q hQ hu0
  have hdet_R₁₂ : orthDet Q hQ R₁₂ = 1 := by
    simp only [R₁₂, map_mul, orthDet_orthRefl Q hQ hu0, orthDet_orthRefl Q hQ hu1]; decide
  let a1_r₁ : detPullbackSubgroup Q hQ :=
    ⟨(Multiplicative.ofAdd (1 : ZMod 4), r₁), by
      change c4Mod2 (Multiplicative.ofAdd (1 : ZMod 4)) = orthDet Q hQ r₁
      rw [hdet_r₁]; decide⟩
  let a1_R₁₂ : detPullbackSubgroup Q hQ :=
    ⟨(1, R₁₂), by change c4Mod2 1 = orthDet Q hQ R₁₂; rw [map_one, hdet_R₁₂]⟩
  have hS1_r₁ : (S 1).rightHom a1_r₁ = r₁ ∧ a1_r₁ * a1_r₁ = (S 1).inl (-1) := by
    refine ⟨rfl, ?_⟩
    apply Subtype.ext; apply Prod.ext
    · change Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd (1 : ZMod 4) =
        Multiplicative.ofAdd (2 : ZMod 4)
      rw [← ofAdd_add]
      have h11 : (1 : ZMod 4) + 1 = 2 := by decide
      rw [h11]
    · exact hr₁_sq
  have hS1_R₁₂ : (S 1).rightHom a1_R₁₂ = R₁₂ ∧ a1_R₁₂ * a1_R₁₂ = (S 1).inl 1 := by
    refine ⟨rfl, ?_⟩
    apply Subtype.ext; apply Prod.ext
    · change (1 : Multiplicative (ZMod 4)) * 1 = 1; simp
    · exact hR₁₂_sq
  -- `S 2` (`Pin_+`): `(+1, -1)`
  obtain ⟨a2_r₁, ha2_r₁⟩ := S₂.rightHom_surjective r₁
  have hS2_r₁_sq : a2_r₁ * a2_r₁ = S₂.inl 1 := by
    rw [map_one]; exact (pin_refl_sq Q hQ (Or.inl rfl) hpin₂ hu0 ha2_r₁).1 rfl
  obtain ⟨a2_R₁₂, ha2_R₁₂⟩ := S₂.rightHom_surjective R₁₂
  have hS2_R₁₂_sq : a2_R₁₂ * a2_R₁₂ = S₂.inl (-1) :=
    pin_rot180_sq Q hQ (Or.inl rfl) hpin₂ hu0 hu1 hortho ha2_R₁₂
  -- `S 3` (`Pin_-`): `(-1, -1)`
  obtain ⟨a3_r₁, ha3_r₁⟩ := S₃.rightHom_surjective r₁
  have hS3_r₁_sq : a3_r₁ * a3_r₁ = S₃.inl (-1) :=
    (pin_refl_sq Q hQ (Or.inr rfl) hpin₃ hu0 ha3_r₁).2 rfl
  obtain ⟨a3_R₁₂, ha3_R₁₂⟩ := S₃.rightHom_surjective R₁₂
  have hS3_R₁₂_sq : a3_R₁₂ * a3_R₁₂ = S₃.inl (-1) :=
    pin_rot180_sq Q hQ (Or.inr rfl) hpin₃ hu0 hu1 hortho ha3_R₁₂
  have hcent : ∀ i : Fin 4, (S i).inl.range ≤ Subgroup.center (E i) := by
    intro i; fin_cases i
    · exact splitExtension_central (orthogonal Q)
    · exact detPullbackExt_central Q hQ
    · exact hcent₂
    · exact hcent₃
  have hS1_notsplit : ¬ IsSplitExtension (S 1) := by
    intro hsp
    have heq := (isSplit_iff_extEquiv_split (S 1) (hcent 1)).mp hsp
    obtain ⟨a0, ha0r, ha0sq⟩ := hS0_r₁
    have hε := extEquiv_involution_sq (hcent 0) heq hS1_r₁.1 hS1_r₁.2 ha0r ha0sq
    exact absurd hε (by decide)
  have hS1_notPinP : ¬ IsPinExtension Q Q (S 1) := by
    intro hp
    have hp' : IsPinExtension Q ((1 : ℝ) • Q) (S 1) := by rwa [one_smul]
    have hsq := pin_rot180_sq Q hQ (Or.inl rfl) hp' hu0 hu1 hortho hS1_R₁₂.1
    have h1eq : (S 1).inl 1 = (S 1).inl (-1) := hS1_R₁₂.2.symm.trans hsq
    exact absurd ((S 1).inl_injective h1eq) (by decide)
  have hS1_notPinM : ¬ IsPinExtension Q (-Q) (S 1) := by
    intro hp
    have hp' : IsPinExtension Q ((-1 : ℝ) • Q) (S 1) := by rwa [neg_one_smul_qf]
    have hsq := pin_rot180_sq Q hQ (Or.inr rfl) hp' hu0 hu1 hortho hS1_R₁₂.1
    have h1eq : (S 1).inl 1 = (S 1).inl (-1) := hS1_R₁₂.2.symm.trans hsq
    exact absurd ((S 1).inl_injective h1eq) (by decide)
  refine ⟨E, instG, S, hcent, ⟨MonoidHom.inr ℤˣ (orthogonal Q), fun _ => rfl⟩,
    ⟨hS1_notsplit, hS1_notPinP, hS1_notPinM⟩, hpin₂', hpin₃', ?_⟩
  intro i j hij heq
  obtain ⟨a0_r, ha0_r, ha0_rsq⟩ := hS0_r₁
  obtain ⟨a0_R, ha0_R, ha0_Rsq⟩ := hS0_R₁₂
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact absurd (extEquiv_involution_sq (hcent 1) heq ha0_r ha0_rsq hS1_r₁.1 hS1_r₁.2) (by decide)
  · exact absurd (extEquiv_involution_sq (hcent 2) heq ha0_R ha0_Rsq ha2_R₁₂ hS2_R₁₂_sq) (by decide)
  · exact absurd (extEquiv_involution_sq (hcent 3) heq ha0_r ha0_rsq ha3_r₁ hS3_r₁_sq) (by decide)
  · exact absurd (extEquiv_involution_sq (hcent 0) heq hS1_r₁.1 hS1_r₁.2 ha0_r ha0_rsq) (by decide)
  · exact hij rfl
  · exact absurd (extEquiv_involution_sq (hcent 2) heq hS1_r₁.1 hS1_r₁.2 ha2_r₁ hS2_r₁_sq) (by decide)
  · exact absurd (extEquiv_involution_sq (hcent 3) heq hS1_R₁₂.1 hS1_R₁₂.2 ha3_R₁₂ hS3_R₁₂_sq) (by decide)
  · exact absurd (extEquiv_involution_sq (hcent 0) heq ha2_R₁₂ hS2_R₁₂_sq ha0_R ha0_Rsq) (by decide)
  · exact absurd (extEquiv_involution_sq (hcent 1) heq ha2_r₁ hS2_r₁_sq hS1_r₁.1 hS1_r₁.2) (by decide)
  · exact hij rfl
  · exact absurd (extEquiv_involution_sq (hcent 3) heq ha2_r₁ hS2_r₁_sq ha3_r₁ hS3_r₁_sq) (by decide)
  · exact absurd (extEquiv_involution_sq (hcent 0) heq ha3_r₁ hS3_r₁_sq ha0_r ha0_rsq) (by decide)
  · exact absurd (extEquiv_involution_sq (hcent 1) heq ha3_R₁₂ hS3_R₁₂_sq hS1_R₁₂.1 hS1_R₁₂.2) (by decide)
  · exact absurd (extEquiv_involution_sq (hcent 2) heq ha3_r₁ hS3_r₁_sq ha2_r₁ hS2_r₁_sq) (by decide)
  · exact hij rfl

private theorem part1_parent :
    ¬ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), (Q.PosDef ∨ (-Q).PosDef) →
      ∀ (E : Type) [Group E] (S : GroupExtension ℤˣ E (orthogonal Q)),
        S.inl.range ≤ Subgroup.center E →
        ∃ q : QuadraticForm ℝ V, (q = Q ∨ q = -Q) ∧
          ∃ j : E →* CliffordAlgebra q, Function.Injective j ∧
            j (S.inl (-1)) = -1 ∧ Set.range j = (pinElements q : Set (CliffordAlgebra q)) ∧
            ∀ a v, CliffordAlgebra.ι q ((S.rightHom a).1 v) * j a =
              (CliffordAlgebra.involute (j a)) * CliffordAlgebra.ι q v := by
  intro hall
  let V : Type := ℝ × ℝ
  let Q : QuadraticForm ℝ V := CliffordAlgebraQuaternion.Q (1 : ℝ) 1
  have hQ : Q.PosDef := by
    rintro ⟨a, b⟩ hv
    have hval : Q (a, b) = a * a + b * b := by
      change CliffordAlgebraQuaternion.Q (1 : ℝ) 1 (a, b) = a * a + b * b
      simp [CliffordAlgebraQuaternion.Q_apply]
    rw [hval]
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (Prod.ext h.1 h.2)
    rcases hne with h0 | h1
    · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg b]
    · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg a]
  have hfin : Module.finrank ℝ V = 2 := by
    simp only [V, Module.finrank_prod, Module.finrank_self]
  obtain ⟨q, hq, j, hj_inj, hj_neg1, hj_range, hj_act⟩ :=
    hall V Q (Or.inl hQ) (ℤˣ × orthogonal Q) (splitExtension (orthogonal Q))
      (splitExtension_central (orthogonal Q))
  have hsplit : IsSplitExtension (splitExtension (orthogonal Q)) :=
    ⟨MonoidHom.inr ℤˣ (orthogonal Q), fun _ => rfl⟩
  rcases hq with rfl | rfl
  · have hle := (pin_plus_split_iff Q hQ (splitExtension (orthogonal Q))
      ⟨j, hj_inj, hj_neg1, hj_range, hj_act⟩).mp hsplit
    omega
  · have h0 := (pin_minus_split_iff Q hQ (splitExtension (orthogonal Q))
      ⟨j, hj_inj, hj_neg1, hj_range, hj_act⟩).mp hsplit
    omega

end OMA.S_mo_378115_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_378115_c2.main :=
  ⟨OMA.S_mo_378115_c2.Proof.part1_parent,
   OMA.S_mo_378115_c2.Proof.part2_pin_splitting,
   OMA.S_mo_378115_c2.Proof.part3_four_extensions⟩
