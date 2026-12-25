import OMAStatements.S_mo_285397
import Mathlib

namespace OMA_H_S
open OMA.S_mo_285397 Filter Topology

noncomputable def R {d : ℕ} (g : G d) : L2 (G d) →L[ℂ] L2 (G d) := (rmul g).toContinuousLinearMap

theorem R_apply {d : ℕ} (g : G d) (f : L2 (G d)) : R g f = rmul g f := rfl

theorem zc {d : ℕ} (g : G d) : Commute g z := by
  refine Prod.ext ?_ (mul_comm _ _)
  change g.1 * 1 = 1 * g.1
  rw [mul_one, one_mul]

theorem RZ {d : ℕ} (g : G d) : Commute (R g) (R (z : G d)) := by
  ext f a
  change f (a * g⁻¹ * z⁻¹) = f (a * z⁻¹ * g⁻¹)
  rw [mul_assoc, (zc (d := d) g).inv_inv.eq, ← mul_assoc]

theorem fixed {d : ℕ} (f : L2 (G d)) (hf : R (z : G d) f = f) : f = 0 := by
  apply lp.ext
  funext a
  change f a = 0
  have h1 : ∀ b : G d, f (b * z⁻¹) = f b := fun b => congrArg (fun v : L2 (G d) => v b) hf
  have h2 : ∀ n : ℕ, f (a * (z⁻¹) ^ n) = f a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, h1, ih]
  have inj : Function.Injective (fun n : ℕ => a * (z⁻¹ : G d) ^ n) := by
    intro m n h
    have := congrArg (fun g : G d => Multiplicative.toAdd g.2) (mul_left_cancel h)
    simpa [z] using this
  have s := (memℓp_gen_iff (p := 2) (by norm_num)).1 (lp.memℓp f)
  have t := (s.comp_injective inj).tendsto_atTop_zero
  simp only [Function.comp_def, h2] at t
  have := tendsto_nhds_unique tendsto_const_nhds t
  have h3 := (Real.rpow_eq_zero (norm_nonneg _) (by norm_num)).1 this
  exact norm_eq_zero.1 h3

noncomputable def A {d : ℕ} (n : ℕ) : L2 (G d) →L[ℂ] L2 (G d) :=
  (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, R (z : G d) ^ k

noncomputable def Q {d : ℕ} (n : ℕ) : L2 (G d) →L[ℂ] L2 (G d) :=
  (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, R (z : G d) ^ j

theorem QA {d : ℕ} (n : ℕ) (hn : n ≠ 0) : (1 - R (z : G d)) * Q n = 1 - A n := by
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp only [Q, A, mul_smul_comm, Finset.mul_sum (Finset.range n), mul_neg_geom_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hn']

theorem Qc {d : ℕ} (n : ℕ) (T : L2 (G d) →L[ℂ] L2 (G d)) (h : Commute T (R (z : G d))) :
    Commute T (Q n) :=
  (Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ => h.pow_right _).smul_right _

theorem lim {d : ℕ} (v : L2 (G d)) : Tendsto (fun n => A n v) atTop (𝓝 0) := by
  have h := ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection (𝕜 := ℂ)
    (R (z : G d)) (LinearIsometry.norm_toContinuousLinearMap_le _) v
  obtain ⟨w, hw, h⟩ : ∃ w, R (z : G d) w = w ∧
      Tendsto (birkhoffAverage ℂ (R (z : G d)) _root_.id · v) atTop (𝓝 w) :=
    by
      refine ⟨_, ?_, h⟩
      exact LinearMap.mem_eqLocus.1 (SetLike.coe_mem _)
  rw [fixed w hw] at h
  refine h.congr fun n => ?_
  simp [birkhoffAverage, birkhoffSum, A, ContinuousLinearMap.coe_pow']

theorem aug {X : Type} (p : ℕ) (a b : FreeGroup X) :
    ZassenhausGE p 2 (a * b * a⁻¹ * b⁻¹) := by
  unfold ZassenhausGE
  let o := MonoidAlgebra.of (ZMod p) (FreeGroup X)
  have m : ∀ g, o g - 1 ∈ augSpan p X := fun g => Submodule.subset_span ⟨g, rfl⟩
  have m2 : ∀ g h : FreeGroup X, (o g - 1) * o h ∈ augSpan p X := by
    intro g h
    have : (o g - 1) * o h = (o (g * h) - 1) - (o h - 1) := by
      rw [sub_mul, one_mul, map_mul]; abel
    rw [this]; exact sub_mem (m _) (m _)
  have key : o (a * b * a⁻¹ * b⁻¹) - 1 =
      (o a - 1) * ((o b - 1) * o (a⁻¹ * b⁻¹)) - (o b - 1) * ((o a - 1) * o (a⁻¹ * b⁻¹)) := by
    have h1 : o (b * a) * o (a⁻¹ * b⁻¹) = 1 := by
      rw [← map_mul, show b * a * (a⁻¹ * b⁻¹) = 1 by group, map_one]
    have h2 : o (a * b * a⁻¹ * b⁻¹) = o a * o b * o (a⁻¹ * b⁻¹) := by
      rw [← map_mul, ← map_mul]; congr 1; group
    rw [h2]
    rw [map_mul o b a] at h1
    generalize o (a⁻¹ * b⁻¹) = g at h1 ⊢
    calc o a * o b * g - 1 = o a * o b * g - o b * o a * g := by rw [h1]
      _ = _ := by noncomm_ring
  change o _ - 1 ∈ _
  rw [key, pow_two]
  exact sub_mem (Submodule.mul_mem_mul (m _) (m2 _ _)) (Submodule.mul_mem_mul (m _) (m2 _ _))

end OMA_H_S

open OMA.S_mo_285397 OMA_H_S Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_285397.main := by
  intro d hd
  have lim' : ∀ v : L2 (G d), Tendsto (fun n => v - A n v) atTop (𝓝 v) := by
    intro v
    simpa using (tendsto_const_nhds (x := v)).sub (lim v)
  have QA' : ∀ (n : ℕ), n ≠ 0 → ∀ v : L2 (G d), Q n v - R z (Q n v) = v - A n v := by
    intro n hn v
    exact congrArg (fun T : L2 (G d) →L[ℂ] L2 (G d) => T v) (QA n hn)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _
    let r : Fin d → FreeGroup (Option (Fin d)) := fun i =>
      FreeGroup.of (some i) * FreeGroup.of none * (FreeGroup.of (some i))⁻¹ * (FreeGroup.of none)⁻¹
    refine ⟨Option (Fin d), Fin d, inferInstance, inferInstance, r, fun _ => 2,
      fun i => ⟨by norm_num, aug p _ _⟩, ?_, 3/4, by norm_num, by norm_num, ?_⟩
    swap
    · have : (2:ℝ) ≤ d := by exact_mod_cast hd
      simp [Fintype.card_option]
      nlinarith
    let gen : Option (Fin d) → G d := fun o => o.elim z x
    have hr : ∀ w ∈ Set.range r, FreeGroup.lift gen w = 1 := by
      rintro _ ⟨i, rfl⟩
      simp only [r, map_mul, map_inv, FreeGroup.lift_apply_of, gen, Option.elim]
      rw [(zc (x i)).eq]; group
    let φ := PresentedGroup.toGroup hr
    let o : Option (Fin d) → PresentedGroup (Set.range r) := PresentedGroup.of
    have rel : ∀ i, Commute (o (some i)) (o none) := by
      intro i
      have : PresentedGroup.mk (Set.range r) (r i) = 1 :=
        (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨i, rfl⟩)
      simp only [r, map_mul, map_inv] at this
      change o (some i) * o none * (o (some i))⁻¹ * (o none)⁻¹ = 1 at this
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
      exact this
    let α : FreeGroup (Fin d) →* PresentedGroup (Set.range r) := FreeGroup.lift fun i => o (some i)
    let β : Multiplicative ℤ →* PresentedGroup (Set.range r) := zpowersHom _ (o none)
    have c : ∀ a b, Commute (α a) (β b) := by
      intro a b
      have : ∀ a, Commute (α a) (o none) := by
        intro a
        induction a using FreeGroup.induction_on with
        | C1 => simp
        | of i => simpa [α] using rel i
        | inv_of i ih => rw [map_inv]; exact ih.inv_left
        | mul u v hu hv => rw [map_mul]; exact hu.mul_left hv
      exact (this a).zpow_right _
    let ψ : G d →* PresentedGroup (Set.range r) := MonoidHom.noncommCoprod α β c
    have h1 : ψ.comp φ = MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro k
      change ψ (φ (PresentedGroup.of k)) = o k
      rw [PresentedGroup.toGroup.of]
      cases k with
      | none => simp [gen, ψ, z, α, β, MonoidHom.noncommCoprod_apply]
      | some i => simp [gen, ψ, x, α, β, MonoidHom.noncommCoprod_apply]
    have h2 : φ.comp ψ = MonoidHom.id (G d) := by
      have a1 : (φ.comp ψ).comp (MonoidHom.inl _ _) = MonoidHom.inl (FreeGroup (Fin d)) (Multiplicative ℤ) := by
        apply FreeGroup.ext_hom
        intro i
        have : ψ (FreeGroup.of i, 1) = o (some i) := by
          simp [ψ, α, β, MonoidHom.noncommCoprod_apply]
        change φ (ψ (FreeGroup.of i, 1)) = (FreeGroup.of i, 1)
        rw [this]
        exact PresentedGroup.toGroup.of hr
      have a2 : (φ.comp ψ).comp (MonoidHom.inr _ _) = MonoidHom.inr (FreeGroup (Fin d)) (Multiplicative ℤ) := by
        apply MonoidHom.ext_mint
        have : ψ (1, Multiplicative.ofAdd 1) = o none := by
          simp [ψ, α, β, MonoidHom.noncommCoprod_apply]
        change φ (ψ (1, Multiplicative.ofAdd 1)) = (1, Multiplicative.ofAdd 1)
        rw [this]
        exact PresentedGroup.toGroup.of hr
      apply MonoidHom.ext
      rintro ⟨u, v⟩
      have e1 := DFunLike.congr_fun a1 u
      have e2 := DFunLike.congr_fun a2 v
      simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply] at e1 e2
      have : ((u, v) : G d) = (u, 1) * (1, v) := by simp
      rw [MonoidHom.id_apply, this, map_mul]
      exact congrArg₂ (· * ·) e1 e2
    exact ⟨(MonoidHom.toMulEquiv φ ψ h1 h2).symm⟩
  · intro v
    refine mem_closure_of_tendsto (lim' v) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    refine ⟨(0, -(Q n v)), ?_⟩
    change ∑ i : Fin d, (R (x i) 0 - 0) + (R z (-(Q n v)) - -(Q n v)) = _
    rw [← QA' n hn]
    simp only [map_zero, sub_zero, Finset.sum_const_zero, zero_add, map_neg]
    abel
  · apply Set.Subset.antisymm
    · rintro ⟨a, c⟩ h
      change ∑ i, (R (x i) (a i) - a i) + (R z c - c) = 0 at h
      have t : Tendsto (fun n => ((fun i => a i - A n (a i)), c - A n c)) atTop (𝓝 (a, c)) :=
        (tendsto_pi_nhds.2 fun i => lim' (a i)).prodMk_nhds (lim' c)
      refine mem_closure_of_tendsto t ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      refine ⟨fun i => Q n (a i), Prod.ext (funext fun i => QA' n hn (a i)) ?_⟩
      change ∑ i, (R (x i) (Q n (a i)) - Q n (a i)) = c - A n c
      have hc : ∀ i, R (x i) (Q n (a i)) = Q n (R (x i) (a i)) := fun i =>
        congrArg (fun T : L2 (G d) →L[ℂ] L2 (G d) => T (a i)) (Qc n _ (RZ (x i))).eq
      simp only [hc, ← map_sub, ← map_sum]
      rw [eq_neg_of_add_eq_zero_left h, neg_sub, map_sub, ← QA' n hn]
      have : Q n (R z c) = R z (Q n c) :=
        (congrArg (fun T : L2 (G d) →L[ℂ] L2 (G d) => T c) (Qc n _ (Commute.refl (R z))).eq).symm
      rw [this]
    · refine closure_minimal ?_ (isClosed_eq ?_ continuous_const)
      · rintro _ ⟨b, rfl⟩
        change ∑ i, (R (x i) (b i - R z (b i)) - (b i - R z (b i))) +
          (R z (∑ i, (R (x i) (b i) - b i)) - ∑ i, (R (x i) (b i) - b i)) = 0
        rw [map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => ?_
        have : R (x i) (R z (b i)) = R z (R (x i) (b i)) :=
          congrArg (fun T : L2 (G d) →L[ℂ] L2 (G d) => T (b i)) (RZ (x i)).eq
        simp only [map_sub, this]
        abel
      · change Continuous fun w : (Fin d → L2 (G d)) × L2 (G d) =>
          ∑ i, (R (x i) (w.1 i) - w.1 i) + (R z w.2 - w.2)
        fun_prop
  · intro b b' h
    funext i
    have h1 := congrFun (congrArg Prod.fst h) i
    change b i - R z (b i) = b' i - R z (b' i) at h1
    have : R z (b i - b' i) = b i - b' i := by
      rw [map_sub]
      rw [sub_eq_sub_iff_sub_eq_sub] at h1
      exact h1.symm
    exact sub_eq_zero.1 (fixed _ this)
