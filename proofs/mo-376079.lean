import OMAStatements.S_mo_376079
import Mathlib

namespace W213c
open OMA.S_mo_376079

lemma pow_smul_inj {G X : Type*} [Group G] [MulAction G X] (g : G)
    (hfree : ∀ n : ℕ, 1 ≤ n → ∀ x : X, g ^ n • x ≠ x) (x0 : X) :
    Function.Injective (fun b : ℕ => g ^ b • x0) := by
  have key : ∀ i j : ℕ, i < j → g ^ i • x0 ≠ g ^ j • x0 := by
    intro i j hlt hij
    have e : g ^ j = g ^ i * g ^ (j - i) := by rw [← pow_add]; congr 1; omega
    rw [e, mul_smul] at hij
    exact hfree (j - i) (by omega) x0 (smul_left_cancel _ hij).symm
  intro i j hij
  simp only at hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (key i j h)
  · exact h
  · exact absurd hij.symm (key j i h)

lemma exists_exit {G X : Type*} [Group G] [MulAction G X] (g : G)
    (hfree : ∀ n : ℕ, 1 ≤ n → ∀ x : X, g ^ n • x ≠ x) (T : Finset X) (x0 : X) (h0 : x0 ∈ T) :
    ∃ b : ℕ, g ^ b • x0 ∈ T ∧ g ^ (b + 1) • x0 ∉ T := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ b : ℕ, g ^ b • x0 ∈ T := by
    intro b
    induction b with
    | zero => simpa using h0
    | succ b ih => exact hcon b ih
  exact (Set.infinite_of_injective_forall_mem (pow_smul_inj g hfree x0) (s := (T : Set X))
    (fun b => hall b)) T.finite_toSet

noncomputable def zc (p : ℕ) [Fact p.Prime] : G p :=
  Matrix.GeneralLinearGroup.scalar (Fin 2)
    (Units.mk0 (p : ℚ_[p]) (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

lemma zc_pow_not_mem (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) : zc p ^ n ∉ K p := by
  rintro ⟨M, hM⟩
  have h1 := congrArg (fun u : G p => ((Matrix.GeneralLinearGroup.det u : ℚ_[p]ˣ) : ℚ_[p])) hM
  simp only [Matrix.GeneralLinearGroup.map_det, zc, map_pow,
    Matrix.GeneralLinearGroup.det_scalar, Units.coe_map, Units.val_pow_eq_pow_val,
    Units.val_mk0, Fintype.card_fin, MonoidHom.coe_coe, PadicInt.algebraMap_apply] at h1
  have h2 := congrArg norm h1
  have hu : ‖((Matrix.GeneralLinearGroup.det M : ℤ_[p]ˣ) : ℤ_[p])‖ = 1 :=
    PadicInt.isUnit_iff.mp (Units.isUnit _)
  rw [← PadicInt.norm_def, hu, norm_pow, norm_pow, Padic.norm_p] at h2
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h3 : ((p : ℝ)⁻¹ ^ 2) ^ n < 1 := by
    apply pow_lt_one₀ (by positivity) _ (by omega)
    apply pow_lt_one₀ (by positivity) _ (by norm_num)
    exact inv_lt_one_of_one_lt₀ (by linarith)
  linarith

lemma zfree (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (x : Cosets p) : zc p ^ n • x ≠ x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    intro h
    have h2 : ((zc p ^ n * g : G p) : Cosets p) = (g : Cosets p) := h
    rw [QuotientGroup.eq] at h2
    have hc : zc p ^ n * g = g * zc p ^ n :=
      (Commute.pow_left (Matrix.GeneralLinearGroup.scalar_commute _ g) n).eq
    rw [hc, mul_inv_rev, inv_mul_cancel_right] at h2
    exact zc_pow_not_mem p n hn ((K p).inv_mem_iff.mp h2)

end W213c

open OMA.S_mo_376079 W213c in
theorem OMA.solution : type_of% @OMA.S_mo_376079.main := by
  intro p _ k _ _
  rintro ⟨W, hst, hne, hmin⟩
  obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hne
  have hfin : {n : ℕ | ∃ x ∈ v.support, zc p ^ n • x ∈ v.support}.Finite := by
    have hsub : {n : ℕ | ∃ x ∈ v.support, zc p ^ n • x ∈ v.support} ⊆
        ⋃ x ∈ (v.support : Set (Cosets p)), ⋃ y ∈ (v.support : Set (Cosets p)),
          {n : ℕ | zc p ^ n • x = y} := by
      rintro n ⟨x, hx, hy⟩
      simp only [Set.mem_iUnion]
      exact ⟨x, hx, _, hy, rfl⟩
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.biUnion v.support.finite_toSet (fun x _ =>
      Set.Finite.biUnion v.support.finite_toSet (fun y _ => Set.Subsingleton.finite ?_))
    intro i hi j hj
    exact pow_smul_inj (zc p) (zfree p) x (hi.trans hj.symm)
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have hN : ∀ n : ℕ, B + 1 ≤ n → ∀ x ∈ v.support, zc p ^ n • x ∉ v.support := by
    intro n hn x hx hy
    have := hB ⟨x, hx, hy⟩
    omega
  set τ : G p := zc p ^ (B + 1) with hτ
  have hτc : ∀ g : G p, τ * g = g * τ := fun g =>
    (Commute.pow_left (Matrix.GeneralLinearGroup.scalar_commute _ g) (B + 1)).eq
  have hτfree : ∀ n : ℕ, 1 ≤ n → ∀ x : Cosets p, τ ^ n • x ≠ x := by
    intro n hn x
    rw [hτ, ← pow_mul]
    exact zfree p _ (Nat.mul_pos (by omega) (by omega)) x
  have hτfree' : ∀ n : ℕ, 1 ≤ n → ∀ x : Cosets p, τ⁻¹ ^ n • x ≠ x := by
    intro n hn x h
    rw [inv_pow, inv_smul_eq_iff] at h
    exact hτfree n hn x h.symm
  have heval : ∀ (g : G p) (w : Cosets p →₀ k) (x : Cosets p),
      translate g w (g • x) = w x := fun g w x =>
    Finsupp.mapDomain_apply (MulAction.injective g) w x
  have hcomm : ∀ (g : G p) (u : Cosets p →₀ k),
      translate g (translate τ u) = translate τ (translate g u) := by
    intro g u
    simp only [OMA.S_mo_376079.translate, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    congr 1
    funext x
    simp only [Function.comp, smul_smul, hτc]
  set U : Submodule k (Cosets p →₀ k) := W.map (translate τ - LinearMap.id) with hU
  have hUle : U ≤ W := by
    rintro _ ⟨w, hw, rfl⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply]
    exact W.sub_mem (hst τ w hw) hw
  have hUst : stable U := by
    rintro g _ ⟨w, hw, rfl⟩
    refine ⟨translate g w, hst g w hw, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hcomm]
  have hUne : U ≠ ⊥ := by
    intro hbot
    have hm : (translate τ - LinearMap.id : (Cosets p →₀ k) →ₗ[k] (Cosets p →₀ k)) v ∈ U := ⟨v, hvW, rfl⟩
    rw [hbot, Submodule.mem_bot, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hm
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hv0
    have h1 := heval τ v x
    rw [hm] at h1
    have hx' : τ • x ∈ v.support := by
      rw [Finsupp.mem_support_iff, h1]
      exact Finsupp.mem_support_iff.mp hx
    exact hN (B + 1) le_rfl x hx hx'
  rcases hmin U hUst hUle with h | h
  · exact hUne h
  have hvU : v ∈ U := by rw [h]; exact hvW
  obtain ⟨w, hwW, hwv⟩ := hvU
  have hveval : ∀ x : Cosets p, v (τ • x) = w x - w (τ • x) := by
    intro x
    rw [← hwv]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, Finsupp.sub_apply, heval]
  have hw0 : w ≠ 0 := by
    rintro rfl
    apply hv0
    rw [← hwv]; simp
  obtain ⟨x0, hx0⟩ := Finsupp.support_nonempty_iff.mpr hw0
  obtain ⟨a, ha1, ha2⟩ := exists_exit τ⁻¹ hτfree' w.support x0 hx0
  set y := τ⁻¹ ^ a • x0 with hy
  rw [pow_succ', mul_smul, ← hy] at ha2
  have hyv : y ∈ v.support := by
    have h1 := hveval (τ⁻¹ • y)
    rw [smul_inv_smul] at h1
    rw [Finsupp.mem_support_iff, h1, Finsupp.notMem_support_iff.mp ha2, zero_sub]
    exact neg_ne_zero.mpr (Finsupp.mem_support_iff.mp ha1)
  obtain ⟨b, hb1, hb2⟩ := exists_exit τ hτfree w.support y ha1
  have hyv2 : τ ^ (b + 1) • y ∈ v.support := by
    have h1 := hveval (τ ^ b • y)
    rw [← mul_smul, ← pow_succ'] at h1
    rw [Finsupp.mem_support_iff, h1, Finsupp.notMem_support_iff.mp hb2, sub_zero]
    exact Finsupp.mem_support_iff.mp hb1
  rw [hτ, ← pow_mul] at hyv2
  exact hN _ (by nlinarith) y hyv hyv2
