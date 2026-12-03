import OMAStatements.S_mo_314916
import Mathlib

namespace OMA.W314916

variable (k : Type) [Field k]

abbrev CA := TrivSqZeroExt (Polynomial k) (Polynomial k)

abbrev CB := TrivSqZeroExt k k

noncomputable def D0 : Submodule k (CA k) where
  carrier := {a | a.snd = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, TrivSqZeroExt.snd_add] at *
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq, TrivSqZeroExt.snd_smul] at *
    rw [ha, smul_zero]

noncomputable def D1 : Submodule k (CA k) where
  carrier := {a | a.fst = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, TrivSqZeroExt.fst_add] at *
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq, TrivSqZeroExt.fst_smul] at *
    rw [ha, smul_zero]

noncomputable def degA (i : ℤ) : Submodule k (CA k) :=
  if i = 0 then D0 k else if i = -1 then D1 k else ⊥

theorem memA {i : ℤ} {a : CA k} :
    a ∈ degA k i ↔ (i = 0 ∧ a.snd = 0) ∨ (i = -1 ∧ a.fst = 0) ∨ a = 0 := by
  unfold degA
  split_ifs with h0 h1
  · subst h0
    constructor
    · intro h; exact Or.inl ⟨rfl, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | h)
      · exact h
      · omega
      · subst h; exact (D0 k).zero_mem
  · subst h1
    constructor
    · intro h; exact Or.inr (Or.inl ⟨rfl, h⟩)
    · rintro (⟨h, -⟩ | ⟨-, h⟩ | h)
      · omega
      · exact h
      · subst h; exact (D1 k).zero_mem
  · rw [Submodule.mem_bot]
    constructor
    · intro h; exact Or.inr (Or.inr h)
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | h)
      · exact absurd h h0
      · exact absurd h h1
      · exact h

noncomputable def P0 : CA k →ₗ[k] CA k where
  toFun a := TrivSqZeroExt.inl a.fst
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp

noncomputable def P1 : CA k →ₗ[k] CA k where
  toFun a := TrivSqZeroExt.inr a.snd
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp

noncomputable def decA : CA k →ₗ[k] DirectSum ℤ (fun i => degA k i) :=
  (DirectSum.lof k ℤ (fun i => degA k i) 0).comp
      (LinearMap.codRestrict (degA k 0) (P0 k) (fun a => (memA k).mpr (Or.inl ⟨rfl, by simp [P0]⟩)))
    + (DirectSum.lof k ℤ (fun i => degA k i) (-1)).comp
      (LinearMap.codRestrict (degA k (-1)) (P1 k)
        (fun a => (memA k).mpr (Or.inr (Or.inl ⟨rfl, by simp [P1]⟩))))

noncomputable instance gA : GradedAlgebra (degA k) where
  toDecomposition := DirectSum.Decomposition.ofLinearMap _ (decA k)
    (by
      apply LinearMap.ext
      intro a
      simp only [decA, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
        map_add, DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.id_apply]
      simp only [P0, P1, LinearMap.coe_mk, AddHom.coe_mk]
      exact TrivSqZeroExt.inl_fst_add_inr_snd_eq a)
    (by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro x
      simp only [LinearMap.coe_comp, Function.comp_apply, DirectSum.coeLinearMap_lof,
        LinearMap.id_comp]
      rcases (memA k).mp x.2 with ⟨hi, hx⟩ | ⟨hi, hx⟩ | hx
      · subst hi
        simp only [decA, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply]
        have e1 : LinearMap.codRestrict (degA k 0) (P0 k)
            (fun a => (memA k).mpr (Or.inl ⟨rfl, by simp [P0]⟩)) (x : CA k) = x := by
          apply Subtype.ext
          simp only [LinearMap.codRestrict_apply, P0, LinearMap.coe_mk, AddHom.coe_mk]
          ext <;> simp [hx]
        have e2 : LinearMap.codRestrict (degA k (-1)) (P1 k)
            (fun a => (memA k).mpr (Or.inr (Or.inl ⟨rfl, by simp [P1]⟩))) (x : CA k) = 0 := by
          apply Subtype.ext
          simp only [LinearMap.codRestrict_apply, P1, LinearMap.coe_mk, AddHom.coe_mk]
          simp [hx]
        rw [e1, e2, map_zero, add_zero]
      · subst hi
        simp only [decA, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply]
        have e1 : LinearMap.codRestrict (degA k 0) (P0 k)
            (fun a => (memA k).mpr (Or.inl ⟨rfl, by simp [P0]⟩)) (x : CA k) = 0 := by
          apply Subtype.ext
          simp only [LinearMap.codRestrict_apply, P0, LinearMap.coe_mk, AddHom.coe_mk]
          simp [hx]
        have e2 : LinearMap.codRestrict (degA k (-1)) (P1 k)
            (fun a => (memA k).mpr (Or.inr (Or.inl ⟨rfl, by simp [P1]⟩))) (x : CA k) = x := by
          apply Subtype.ext
          simp only [LinearMap.codRestrict_apply, P1, LinearMap.coe_mk, AddHom.coe_mk]
          ext <;> simp [hx]
        rw [e1, e2, map_zero, zero_add]
      · have : x = 0 := Subtype.ext hx
        subst this
        simp)
  one_mem := (memA k).mpr (Or.inl ⟨rfl, by simp⟩)
  mul_mem := by
    intro i j a b ha hb
    rw [memA] at ha hb ⊢
    rcases ha with ⟨hi, ha⟩ | ⟨hi, ha⟩ | ha <;> rcases hb with ⟨hj, hb⟩ | ⟨hj, hb⟩ | hb
    · left; refine ⟨by omega, ?_⟩; simp [TrivSqZeroExt.snd_mul, ha, hb]
    · right; left; refine ⟨by omega, ?_⟩; simp [TrivSqZeroExt.fst_mul, hb]
    · right; right; simp [hb]
    · right; left; refine ⟨by omega, ?_⟩; simp [TrivSqZeroExt.fst_mul, ha]
    · right; right; ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ha, hb]
    · right; right; simp [hb]
    · right; right; simp [ha]
    · right; right; simp [ha]
    · right; right; simp [ha]

noncomputable def degB (i : ℤ) : Submodule k (CB k) := if i = 0 then ⊤ else ⊥

theorem memB {i : ℤ} {a : CB k} : a ∈ degB k i ↔ i = 0 ∨ a = 0 := by
  unfold degB
  split_ifs with h0
  · simp [h0]
  · simp [h0]

noncomputable def decB : CB k →ₗ[k] DirectSum ℤ (fun i => degB k i) :=
  (DirectSum.lof k ℤ (fun i => degB k i) 0).comp
    (LinearMap.codRestrict (degB k 0) LinearMap.id (fun a => (memB k).mpr (Or.inl rfl)))

noncomputable instance gB : GradedAlgebra (degB k) where
  toDecomposition := DirectSum.Decomposition.ofLinearMap _ (decB k)
    (by
      apply LinearMap.ext
      intro a
      simp [decB])
    (by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro x
      simp only [LinearMap.coe_comp, Function.comp_apply, DirectSum.coeLinearMap_lof,
        LinearMap.id_comp]
      rcases (memB k).mp x.2 with hi | hx
      · subst hi
        simp only [decB, LinearMap.coe_comp, Function.comp_apply]
        congr 1
      · have : x = 0 := Subtype.ext hx
        subst this
        simp)
  one_mem := (memB k).mpr (Or.inl rfl)
  mul_mem := by
    intro i j a b ha hb
    rw [memB] at ha hb ⊢
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · left; omega
    · right; simp [hb]
    · right; simp [ha]
    · right; simp [ha]

noncomputable def dA : CA k →ₗ[k] CA k where
  toFun a := TrivSqZeroExt.inl (Polynomial.X ^ 2 * a.snd)
  map_add' a b := by ext <;> simp [mul_add]
  map_smul' c a := by ext <;> simp

noncomputable def cdgaA : OMA.S_mo_314916.CDGA k where
  carrier := CA k
  deg := degA k
  graded := gA k
  d := dA k
  d_mem := by
    intro i a ha
    rw [memA] at ha ⊢
    rcases ha with ⟨hi, ha⟩ | ⟨hi, ha⟩ | ha
    · right; right; ext <;> simp [dA, ha]
    · left; refine ⟨by omega, ?_⟩; simp [dA]
    · right; right; simp [ha]
  d_d := by intro a; ext <;> simp [dA]
  leibniz := by
    intro i a b ha
    rw [memA] at ha
    rcases ha with ⟨hi, ha⟩ | ⟨hi, ha⟩ | ha
    · subst hi
      ext <;> simp [dA, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ha] <;> ring
    · subst hi
      ext <;> simp [dA, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ha] <;> ring
    · subst ha; simp
  comm := by
    intro i j a b ha hb
    rw [memA] at ha hb
    rcases ha with ⟨hi, ha⟩ | ⟨hi, ha⟩ | ha
    · subst hi; simp [mul_comm a b]
    · rcases hb with ⟨hj, hb⟩ | ⟨hj, hb⟩ | hb
      · subst hj; simp [mul_comm a b]
      · subst hi hj
        ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ha, hb]
      · subst hb; simp
    · subst ha; simp
  sq_zero := by
    intro i a ha hodd
    rw [memA] at ha
    rcases ha with ⟨hi, ha⟩ | ⟨hi, ha⟩ | ha
    · subst hi; exact absurd hodd (by decide)
    · ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ha]
    · simp [ha]

noncomputable def cdgaB : OMA.S_mo_314916.CDGA k where
  carrier := CB k
  deg := degB k
  graded := gB k
  d := 0
  d_mem := by intro i a _; simp
  d_d := by intro a; simp
  leibniz := by intro i a b _; simp
  comm := by
    intro i j a b ha hb
    rw [memB] at ha hb
    rcases ha with hi | ha
    · subst hi; simp [mul_comm a b]
    · subst ha; simp
  sq_zero := by
    intro i a ha hodd
    rw [memB] at ha
    rcases ha with hi | ha
    · subst hi; exact absurd hodd (by decide)
    · simp [ha]

noncomputable def phi : CA k →ₐ[k] CB k :=
  (Polynomial.aeval (DualNumber.eps : DualNumber k)).comp
    (TrivSqZeroExt.fstHom k (Polynomial k) (Polynomial k))

theorem aeval_eps (f : Polynomial k) :
    Polynomial.aeval (DualNumber.eps : DualNumber k) f
      = TrivSqZeroExt.inl (f.coeff 0) + TrivSqZeroExt.inr (f.coeff 1) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, Polynomial.coeff_add, Polynomial.coeff_add, TrivSqZeroExt.inl_add,
      TrivSqZeroExt.inr_add]
    abel
  | monomial n a =>
    rw [Polynomial.aeval_monomial, TrivSqZeroExt.algebraMap_eq_inl]
    rcases n with _ | _ | n
    · ext <;> simp [Polynomial.coeff_monomial]
    · rw [pow_one]
      ext
      · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, DualNumber.fst_eps]
        simp [Polynomial.coeff_monomial]
      · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, DualNumber.snd_eps,
          DualNumber.fst_eps, TrivSqZeroExt.snd_inl]
        simp [Polynomial.coeff_monomial]
    · have : (DualNumber.eps : DualNumber k) ^ (n + 2) = 0 := by
        rw [pow_add, pow_two, DualNumber.eps_mul_eps, mul_zero]
      rw [this, mul_zero]
      ext <;> simp [Polynomial.coeff_monomial]

noncomputable def epsA : CA k →+* k :=
  Polynomial.constantCoeff.comp (TrivSqZeroExt.fstHom k (Polynomial k) (Polynomial k)).toRingHom

theorem epsA_apply (a : CA k) : epsA k a = Polynomial.constantCoeff a.fst := rfl

theorem mA_max : (RingHom.ker (epsA k)).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  exact ⟨TrivSqZeroExt.inl (Polynomial.C c), by simp [epsA_apply]⟩

theorem mA_two : (RingHom.ker (epsA k)).IsTwoSided := by
  constructor
  intro a b ha
  rw [RingHom.mem_ker] at ha ⊢
  rw [map_mul, ha, zero_mul]

theorem nB_max : (RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  exact ⟨TrivSqZeroExt.inl c, by simp⟩

theorem nB_two : (RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom).IsTwoSided := by
  constructor
  intro a b ha
  rw [RingHom.mem_ker] at ha ⊢
  rw [map_mul, ha, zero_mul]

theorem sq_snd (z : CA k) (hz : z ∈ OMA.S_mo_314916.sq (k := k) (RingHom.ker (epsA k))) :
    Polynomial.constantCoeff z.snd = 0 := by
  let S : Submodule k (CA k) :=
    { carrier := {z | Polynomial.constantCoeff z.snd = 0}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, TrivSqZeroExt.snd_add, map_add] at *
        rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_setOf_eq, TrivSqZeroExt.snd_smul] at *
        rw [Polynomial.smul_eq_C_mul, map_mul, ha, mul_zero] }
  have hle : OMA.S_mo_314916.sq (k := k) (RingHom.ker (epsA k)) ≤ S := by
    unfold OMA.S_mo_314916.sq
    rw [Submodule.span_le]
    rintro x ⟨a, ha, b, hb, rfl⟩
    rw [RingHom.mem_ker, epsA_apply] at ha hb
    show Polynomial.constantCoeff (a * b).snd = 0
    simp at ha hb
    simp [TrivSqZeroExt.snd_mul, ha, hb]
  exact hle hz

theorem hA : ∀ i : ℤ, 0 < i → degA k i = ⊥ := by
  intro i hi
  unfold degA
  rw [if_neg (by omega), if_neg (by omega)]

theorem hB : ∀ i : ℤ, 0 < i → degB k i = ⊥ := by
  intro i hi
  unfold degB
  rw [if_neg (by omega)]

theorem homA : Ideal.IsHomogeneous (degA k) (RingHom.ker (epsA k)) := by
  intro i r hr
  rw [RingHom.mem_ker, epsA_apply] at hr
  have hsplit : (DirectSum.decompose (degA k) r i : CA k)
      = (DirectSum.decompose (degA k) (TrivSqZeroExt.inl r.fst) i : CA k)
        + (DirectSum.decompose (degA k) (TrivSqZeroExt.inr r.snd) i : CA k) := by
    conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq r]
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
  have hl : TrivSqZeroExt.inl r.fst ∈ degA k 0 := (memA k).mpr (Or.inl ⟨rfl, by simp⟩)
  have hr' : TrivSqZeroExt.inr r.snd ∈ degA k (-1) :=
    (memA k).mpr (Or.inr (Or.inl ⟨rfl, by simp⟩))
  rw [hsplit]
  apply Ideal.add_mem
  · by_cases hi : i = 0
    · subst hi
      rw [DirectSum.decompose_of_mem_same _ hl, RingHom.mem_ker, epsA_apply]
      simpa using hr
    · rw [DirectSum.decompose_of_mem_ne _ hl (Ne.symm hi)]
      exact Ideal.zero_mem _
  · by_cases hi : i = -1
    · subst hi
      rw [DirectSum.decompose_of_mem_same _ hr', RingHom.mem_ker, epsA_apply]
      simp
    · rw [DirectSum.decompose_of_mem_ne _ hr' (Ne.symm hi)]
      exact Ideal.zero_mem _

theorem homB : Ideal.IsHomogeneous (degB k) (RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom) := by
  intro i r hr
  have hm : r ∈ degB k 0 := (memB k).mpr (Or.inl rfl)
  by_cases hi : i = 0
  · subst hi
    rw [DirectSum.decompose_of_mem_same _ hm]; exact hr
  · rw [DirectSum.decompose_of_mem_ne _ hm (Ne.symm hi)]
    exact Ideal.zero_mem _

theorem dA_ker : ∀ a ∈ RingHom.ker (epsA k), dA k a ∈ RingHom.ker (epsA k) := by
  intro a _
  rw [RingHom.mem_ker, epsA_apply]
  simp [dA]

theorem dB_ker : ∀ b ∈ RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom,
    (0 : CB k →ₗ[k] CB k) b ∈ RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom := by
  intro b _
  rw [LinearMap.zero_apply]
  exact Ideal.zero_mem _

theorem phi_deg : ∀ (i : ℤ) (a : CA k), a ∈ degA k i → phi k a ∈ degB k i := by
  intro i a ha
  rw [memB]
  rw [memA] at ha
  rcases ha with ⟨hi, -⟩ | ⟨-, ha⟩ | ha
  · exact Or.inl hi
  · right; simp [phi, ha]
  · right; simp [ha]

theorem phi_d : ∀ a : CA k, phi k (dA k a) = (0 : CB k →ₗ[k] CB k) (phi k a) := by
  intro a
  rw [LinearMap.zero_apply]
  simp only [phi, dA, AlgHom.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_inl, map_mul, map_pow,
    Polynomial.aeval_X]
  rw [pow_two, DualNumber.eps_mul_eps, zero_mul]

theorem phi_ker : ∀ a ∈ RingHom.ker (epsA k),
    phi k a ∈ RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom := by
  intro a ha
  rw [RingHom.mem_ker, epsA_apply] at ha
  rw [RingHom.mem_ker]
  simp only [phi, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
    TrivSqZeroExt.fstHom_apply, aeval_eps]
  simpa using ha

theorem qiso : OMA.S_mo_314916.InducesQuasiIso (k := k) (dA k) (0 : CB k →ₗ[k] CB k)
    (phi k).toLinearMap ⊥ ⊥ := by
  constructor
  · intro y _
    refine ⟨TrivSqZeroExt.inl (Polynomial.C y.fst + Polynomial.C y.snd * Polynomial.X),
      ?_, 0, ?_⟩
    · rw [Submodule.mem_bot]
      ext <;> simp [dA]
    · rw [Submodule.mem_bot, LinearMap.zero_apply, sub_zero, AlgHom.toLinearMap_apply]
      simp only [phi, AlgHom.comp_apply, TrivSqZeroExt.fstHom_apply,
        TrivSqZeroExt.fst_inl, aeval_eps]
      ext <;> simp [Polynomial.coeff_C, Polynomial.coeff_X]
  · intro x hx hz
    obtain ⟨z, hz⟩ := hz
    rw [Submodule.mem_bot] at hx hz
    rw [LinearMap.zero_apply, sub_zero, AlgHom.toLinearMap_apply] at hz
    simp only [phi, AlgHom.comp_apply, TrivSqZeroExt.fstHom_apply, aeval_eps] at hz
    have h0 : x.fst.coeff 0 = 0 := by
      have := congrArg TrivSqZeroExt.fst hz; simpa using this
    have h1 : x.fst.coeff 1 = 0 := by
      have := congrArg TrivSqZeroExt.snd hz; simpa using this
    have hs : x.snd = 0 := by
      have := congrArg TrivSqZeroExt.fst hx
      simp only [dA, LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_zero] at this
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (pow_ne_zero 2 Polynomial.X_ne_zero)
      · exact h
    obtain ⟨q, hq⟩ : Polynomial.X ^ 2 ∣ x.fst := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      interval_cases d
      · exact h0
      · exact h1
    refine ⟨TrivSqZeroExt.inr q, ?_⟩
    rw [Submodule.mem_bot]
    ext <;> simp [dA, hq, hs]

theorem not_qiso : ¬ OMA.S_mo_314916.InducesQuasiIso (k := k) (dA k) (0 : CB k →ₗ[k] CB k)
    (phi k).toLinearMap (OMA.S_mo_314916.sq (RingHom.ker (epsA k)))
    (OMA.S_mo_314916.sq (RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom)) := by
  intro key
  obtain ⟨w, hw⟩ := key.2 (TrivSqZeroExt.inr 1)
    (by
      apply Submodule.subset_span
      refine ⟨TrivSqZeroExt.inl Polynomial.X, ?_, TrivSqZeroExt.inl Polynomial.X, ?_, ?_⟩
      · rw [RingHom.mem_ker, epsA_apply]; simp
      · rw [RingHom.mem_ker, epsA_apply]; simp
      · ext <;> simp [dA, pow_two])
    ⟨0, by
      rw [LinearMap.zero_apply, sub_zero, AlgHom.toLinearMap_apply]
      have : phi k (TrivSqZeroExt.inr 1) = 0 := by simp [phi]
      rw [this]
      exact Submodule.zero_mem _⟩
  have := sq_snd k _ hw
  simp [dA] at this

end OMA.W314916

theorem OMA.solution : type_of% @OMA.S_mo_314916.main := by
  intro k _ h
  exact OMA.W314916.not_qiso k (h (OMA.W314916.cdgaA k) (OMA.W314916.cdgaB k)
    (RingHom.ker (OMA.W314916.epsA k)) (RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom)
    (OMA.W314916.phi k) (OMA.W314916.hA k) (OMA.W314916.hB k) (OMA.W314916.mA_max k)
    (OMA.W314916.mA_two k) (OMA.W314916.homA k) (OMA.W314916.dA_ker k) (OMA.W314916.nB_max k)
    (OMA.W314916.nB_two k) (OMA.W314916.homB k) (OMA.W314916.dB_ker k)
    (OMA.W314916.phi_deg k) (OMA.W314916.phi_d k) (OMA.W314916.qiso k) (OMA.W314916.phi_ker k))
