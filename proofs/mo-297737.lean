import OMAStatements.S_mo_297737
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MO297737Proof

open OMA.S_mo_297737

-- Part 1: Conductor index & annihilation
private theorem part1 (R : Type) [CommRing R] (O : Subring R) [O.toAddSubgroup.FiniteIndex] :
    O.toAddSubgroup.index ≠ 0 ∧ ((O.toAddSubgroup.index : R) ∈ conductorIdeal O) := by
  refine ⟨AddSubgroup.index_ne_zero_of_finite, fun r => ?_⟩
  have h := AddSubgroup.nsmul_index_mem O.toAddSubgroup r
  simpa [nsmul_eq_mul] using h

-- Part 2: Coprime ideal norm-preservation & bijection (O -> R direction)
private theorem part2 (R : Type) [CommRing R] (O : Subring R) (I : Ideal O)
    (hcop : I ⊔ conductorSubIdeal O = ⊤) :
    Ideal.map O.subtype I ⊔ conductorIdeal O = ⊤ ∧
    Ideal.comap O.subtype (Ideal.map O.subtype I) = I ∧
    Nonempty (O ⧸ I ≃+* R ⧸ Ideal.map O.subtype I) ∧
    Nat.card (O ⧸ I) = Nat.card (R ⧸ Ideal.map O.subtype I) := by
  have h1 : (1 : O) ∈ I ⊔ conductorSubIdeal O := by rw [hcop]; trivial
  rw [Submodule.mem_sup] at h1
  rcases h1 with ⟨x, hxI, c, hcC, hxc⟩
  have hxcR : (x : R) + (c : R) = 1 := congrArg Subtype.val hxc
  have hmap_cop : Ideal.map O.subtype I ⊔ conductorIdeal O = ⊤ := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
    exact ⟨(x : R), Ideal.mem_map_of_mem O.subtype hxI, (c : R), hcC, hxcR⟩
  have hcomap_map : Ideal.comap O.subtype (Ideal.map O.subtype I) = I := by
    apply le_antisymm _ Ideal.le_comap_map
    intro y hy
    have hyR : (y : R) ∈ Ideal.map O.subtype I := hy
    have hyc : y * c ∈ I := by
      have hmul : ∀ z ∈ Ideal.map O.subtype I,
          ∀ (c' : O) (hc' : c' ∈ conductorSubIdeal O), (⟨(c' : R) * z, hc' z⟩ : O) ∈ I := by
        intro z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨a, haI, rfl⟩ c' hc'
          have hEq : (⟨(c' : R) * O.subtype a, hc' (O.subtype a)⟩ : O) = c' * a := rfl
          rw [hEq]
          exact I.mul_mem_left c' haI
        · intro c' hc'
          have hEq : (⟨(c' : R) * (0 : R), hc' 0⟩ : O) = 0 := by ext; simp
          rw [hEq]
          exact I.zero_mem
        · intro u v _ _ ihu ihv c' hc'
          have hEq : (⟨(c' : R) * (u + v), hc' (u + v)⟩ : O) =
              ⟨(c' : R) * u, hc' u⟩ + ⟨(c' : R) * v, hc' v⟩ := by ext; simp [mul_add]
          rw [hEq]
          exact I.add_mem (ihu c' hc') (ihv c' hc')
        · intro r u _ ihu c' hc'
          have hcrC : (c' : R) * r ∈ conductorIdeal O :=
            (conductorIdeal O).mul_mem_right r hc'
          let c'' : O := ⟨(c' : R) * r, hc' r⟩
          have hEq : (⟨(c' : R) * (r • u), hc' (r • u)⟩ : O) =
              ⟨(c'' : R) * u, hcrC u⟩ := by ext; simp [c'', smul_eq_mul, mul_assoc]
          rw [hEq]
          exact ihu c'' hcrC
      have h1 := hmul (y : R) hyR c hcC
      have hEq : (⟨(c : R) * (y : R), hcC (y : R)⟩ : O) = y * c := by ext; simp [mul_comm]
      rwa [hEq] at h1
    have hyx : y * x ∈ I := I.mul_mem_left y hxI
    have hy_eq : y = y * x + y * c := by rw [← mul_add, hxc, mul_one]
    rw [hy_eq]
    exact I.add_mem hyx hyc
  -- Ring isomorphism O ⧸ I ≃+* R ⧸ Ideal.map O.subtype I
  let φ : O ⧸ I →+* R ⧸ Ideal.map O.subtype I :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk (Ideal.map O.subtype I)).comp O.subtype)
      (fun a ha => by
        simp only [RingHom.comp_apply, Subring.coe_subtype, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem O.subtype ha)
  have hφ_inj : Function.Injective φ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro q hq
    rcases Ideal.Quotient.mk_surjective q with ⟨a, rfl⟩
    have ha : (a : R) ∈ Ideal.map O.subtype I := by
      simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using hq
    have haI : a ∈ I := by rw [← hcomap_map]; exact ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr haI
  have hφ_surj : Function.Surjective φ := by
    intro q
    rcases Ideal.Quotient.mk_surjective q with ⟨r, rfl⟩
    refine ⟨Ideal.Quotient.mk I ⟨(c : R) * r, hcC r⟩, ?_⟩
    simp only [φ, Ideal.Quotient.lift_mk, RingHom.comp_apply, Subring.coe_subtype]
    rw [Ideal.Quotient.eq]
    have hdiff : (c : R) * r - r = -(r * (x : R)) := by
      calc (c : R) * r - r = (c : R) * r - ((x : R) + (c : R)) * r := by rw [hxcR, one_mul]
        _ = -(r * (x : R)) := by ring
    rw [hdiff]
    exact (Ideal.map O.subtype I).neg_mem
      ((Ideal.map O.subtype I).mul_mem_left r (Ideal.mem_map_of_mem O.subtype hxI))
  let e : O ⧸ I ≃+* R ⧸ Ideal.map O.subtype I := RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  exact ⟨hmap_cop, hcomap_map, ⟨e⟩, Nat.card_congr e.toEquiv⟩

-- Part 3: Coprime ideal bijection (R -> O direction)
private theorem part3 (R : Type) [CommRing R] (O : Subring R) (J : Ideal R)
    (hcop : J ⊔ conductorIdeal O = ⊤) :
    Ideal.comap O.subtype J ⊔ conductorSubIdeal O = ⊤ ∧
    Ideal.map O.subtype (Ideal.comap O.subtype J) = J := by
  have h1 : (1 : R) ∈ J ⊔ conductorIdeal O := by rw [hcop]; trivial
  rw [Submodule.mem_sup] at h1
  rcases h1 with ⟨j, hjJ, c, hcC, hjc⟩
  have hcO : c ∈ O := by simpa using hcC 1
  have hjO : j ∈ O := by
    have hj_eq : j = 1 - c := eq_sub_of_add_eq hjc
    rw [hj_eq]
    exact O.sub_mem O.one_mem hcO
  have hcomap_cop : Ideal.comap O.subtype J ⊔ conductorSubIdeal O = ⊤ := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
    refine ⟨⟨j, hjO⟩, hjJ, ⟨c, hcO⟩, hcC, ?_⟩
    ext
    exact hjc
  have hmap_comap : Ideal.map O.subtype (Ideal.comap O.subtype J) = J := by
    apply le_antisymm Ideal.map_comap_le
    intro r hrJ
    have hrcO : c * r ∈ O := hcC r
    have hrcJ : c * r ∈ J := J.mul_mem_left c hrJ
    have hrc_map : c * r ∈ Ideal.map O.subtype (Ideal.comap O.subtype J) :=
      Ideal.mem_map_of_mem O.subtype (x := ⟨c * r, hrcO⟩) hrcJ
    have hrj_map : r * j ∈ Ideal.map O.subtype (Ideal.comap O.subtype J) :=
      (Ideal.map O.subtype (Ideal.comap O.subtype J)).mul_mem_left r
        (Ideal.mem_map_of_mem O.subtype (x := ⟨j, hjO⟩) hjJ)
    have hr_eq : r = r * j + c * r := by
      calc r = (j + c) * r := by rw [hjc, one_mul]
        _ = r * j + c * r := by ring
    rw [hr_eq]
    exact (Ideal.map O.subtype (Ideal.comap O.subtype J)).add_mem hrj_map hrc_map
  exact ⟨hcomap_cop, hmap_comap⟩

-- Part 4: Unit-index divisibility via conductor quotients
private theorem part4 (R : Type) [CommRing R] (O : Subring R) :
    MonoidHom.ker (Units.map (Ideal.Quotient.mk (conductorIdeal O)).toMonoidHom) ≤
      unitSubgroup O ∧
    (Finite (R ⧸ conductorIdeal O)ˣ →
      (unitSubgroup O).FiniteIndex ∧
      (unitSubgroup O).index ∣ Nat.card (R ⧸ conductorIdeal O)ˣ) := by
  let φ : Rˣ →* (R ⧸ conductorIdeal O)ˣ :=
    Units.map (Ideal.Quotient.mk (conductorIdeal O)).toMonoidHom
  have hle : φ.ker ≤ unitSubgroup O := by
    intro u hu
    rw [MonoidHom.mem_ker] at hu
    have hu1 : Ideal.Quotient.mk (conductorIdeal O) (u : R) = 1 :=
      congrArg Units.val hu
    have huinv1 : Ideal.Quotient.mk (conductorIdeal O) ((u⁻¹ : Rˣ) : R) = 1 :=
      congrArg (fun v => (v⁻¹ : (R ⧸ conductorIdeal O)ˣ).val) hu
    have hsub1 : (u : R) - 1 ∈ conductorIdeal O := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hu1, map_one, sub_self]
    have hsub2 : ((u⁻¹ : Rˣ) : R) - 1 ∈ conductorIdeal O := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, huinv1, map_one, sub_self]
    have hm1 : (u : R) - 1 ∈ O := by simpa using hsub1 1
    have hm2 : ((u⁻¹ : Rˣ) : R) - 1 ∈ O := by simpa using hsub2 1
    refine ⟨?_, ?_⟩
    · have : (u : R) = ((u : R) - 1) + 1 := by ring
      rw [this]; exact O.add_mem hm1 O.one_mem
    · have : ((u⁻¹ : Rˣ) : R) = (((u⁻¹ : Rˣ) : R) - 1) + 1 := by ring
      rw [this]; exact O.add_mem hm2 O.one_mem
  refine ⟨hle, fun hfin => ?_⟩
  haveI : Finite (R ⧸ conductorIdeal O)ˣ := hfin
  have hker_fin : φ.ker.FiniteIndex := by
    haveI : Finite (Rˣ ⧸ φ.ker) :=
      Finite.of_injective _ (QuotientGroup.kerLift_injective φ)
    exact Subgroup.finiteIndex_of_finite_quotient
  haveI : φ.ker.FiniteIndex := hker_fin
  have hU_fin : (unitSubgroup O).FiniteIndex := Subgroup.finiteIndex_of_le hle
  haveI : (unitSubgroup O).FiniteIndex := hU_fin
  refine ⟨hU_fin, ?_⟩
  have hdvd1 : (unitSubgroup O).index ∣ φ.ker.index := Subgroup.index_dvd_of_le hle
  have hdvd2 : φ.ker.index ∣ Nat.card (R ⧸ conductorIdeal O)ˣ := by
    have h1 : φ.ker.index = Nat.card φ.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [h1]
    exact Subgroup.card_subgroup_dvd_card φ.range
  exact dvd_trans hdvd1 hdvd2

-- Part 5: Multiplier ring properties
private theorem part5 (R : Type) [CommRing R] (O : Subring R) (I : Ideal O) :
    O ≤ multiplierRing O I ∧
    (∀ a : O, (∀ r : R, r * (a : R) = 0 → r = 0) →
      I = Ideal.span {a} → multiplierRing O I = O) := by
  refine ⟨fun r hr x hx => ⟨⟨r, hr⟩ * x, I.mul_mem_left ⟨r, hr⟩ hx, rfl⟩, ?_⟩
  intro a hreg hI
  apply le_antisymm _ (fun r hr x hx => ⟨⟨r, hr⟩ * x, I.mul_mem_left ⟨r, hr⟩ hx, rfl⟩)
  intro r hr
  have haI : a ∈ I := by rw [hI]; exact Ideal.subset_span (Set.mem_singleton a)
  obtain ⟨y, hyI, hry⟩ := hr a haI
  rw [hI, Ideal.mem_span_singleton] at hyI
  rcases hyI with ⟨b, rfl⟩
  have hdiff : (r - (b : R)) * (a : R) = 0 := by
    rw [sub_mul, hry]
    change (a : R) * (b : R) - (b : R) * (a : R) = 0
    ring
  have hrb : r = (b : R) := sub_eq_zero.mp (hreg (r - (b : R)) hdiff)
  rw [hrb]
  exact b.2

private lemma eisenstein_eq {a b : EisensteinInt} (hr : a.re = b.re) (hi : a.im = b.im) :
    a = b := by
  cases a; cases b; exact congrArg₂ EisensteinInt.mk hr hi

-- Part 6: Parameterized Eisenstein orders Z[mω] ⊂ Z[ω] for m ≥ 2
private theorem part6 (m : ℕ) (hm : 2 ≤ m) :
    (eisensteinOrder m).toAddSubgroup.index = m ∧
    conductorIdeal (eisensteinOrder m) = Ideal.span {(m : EisensteinInt)} ∧
    Nat.card (eisensteinOrder m ⧸ conductorSubIdeal (eisensteinOrder m)) = m ∧
    multiplierRing (eisensteinOrder m) (conductorSubIdeal (eisensteinOrder m)) = ⊤ ∧
    multiplierRing (eisensteinOrder m) (conductorSubIdeal (eisensteinOrder m)) ≠
      eisensteinOrder m := by
  have hm0 : m ≠ 0 := by omega
  haveI : NeZero m := ⟨hm0⟩
  have hnatCast : ∀ k : ℕ, (k : EisensteinInt) = ⟨(k : ℤ), 0⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      push_cast
      rw [ih]
      rfl
  -- (6a) additive index = m
  have hidx : (eisensteinOrder m).toAddSubgroup.index = m := by
    let ψ : EisensteinInt →+ ZMod m :=
      { toFun := fun a => (a.im : ZMod m)
        map_zero' := by change ((0 : ℤ) : ZMod m) = 0; simp
        map_add' := fun a b => by change ((a.im + b.im : ℤ) : ZMod m) = _; push_cast; rfl }
    have hker : ψ.ker = (eisensteinOrder m).toAddSubgroup := by
      ext a
      simp only [AddMonoidHom.mem_ker, ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      rfl
    have hsurj : Function.Surjective ψ := by
      intro z
      refine ⟨⟨0, z.val⟩, ?_⟩
      simp [ψ]
    rw [← hker, AddSubgroup.index_eq_card]
    have heq := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv
    rw [heq, Nat.card_eq_fintype_card, ZMod.card]
  -- (6b) conductorIdeal = Ideal.span {m}
  have hcond : conductorIdeal (eisensteinOrder m) = Ideal.span {(m : EisensteinInt)} := by
    apply le_antisymm
    · intro x hx
      rw [Ideal.mem_span_singleton]
      have hx1 : (m : ℤ) ∣ x.im := by simpa [eisensteinOrder] using hx 1
      have hxω : (m : ℤ) ∣ (x * ⟨0, 1⟩).im := hx ⟨0, 1⟩
      have hxim : (x * ⟨0, 1⟩).im = x.re - x.im := by
        change x.re * 1 + x.im * 0 - x.im * 1 = x.re - x.im; ring
      rw [hxim] at hxω
      have hxre : (m : ℤ) ∣ x.re := by
        have := dvd_add hxω hx1
        simpa using this
      rcases hxre with ⟨kr, hkr⟩
      rcases hx1 with ⟨ki, hki⟩
      refine ⟨⟨kr, ki⟩, ?_⟩
      rw [hnatCast m]
      apply eisenstein_eq
      · change x.re = (m : ℤ) * kr - 0 * ki; linarith
      · change x.im = (m : ℤ) * ki + 0 * kr - 0 * ki; linarith
    · rw [Ideal.span_singleton_le_iff_mem]
      intro r
      rw [hnatCast m]
      refine ⟨r.im, ?_⟩
      change (m : ℤ) * r.im + 0 * r.re - 0 * r.im = (m : ℤ) * r.im
      ring
  -- (6c) Nat.card (O_m ⧸ conductorSubIdeal O_m) = m
  have hcard : Nat.card (eisensteinOrder m ⧸ conductorSubIdeal (eisensteinOrder m)) = m := by
    let π : eisensteinOrder m →+* ZMod m :=
      { toFun := fun a => (a.1.re : ZMod m)
        map_one' := by change ((1 : ℤ) : ZMod m) = 1; simp
        map_mul' := fun a b => by
          rcases a.2 with ⟨ka, hka⟩
          rcases b.2 with ⟨kb, hkb⟩
          change ((a.1.re * b.1.re - a.1.im * b.1.im : ℤ) : ZMod m) = _
          rw [hka, hkb]
          push_cast
          simp
        map_zero' := by change ((0 : ℤ) : ZMod m) = 0; simp
        map_add' := fun a b => by
          change ((a.1.re + b.1.re : ℤ) : ZMod m) = _
          push_cast; rfl }
    have hker : RingHom.ker π = conductorSubIdeal (eisensteinOrder m) := by
      ext ⟨a, ha⟩
      simp only [RingHom.mem_ker, π, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        ZMod.intCast_zmod_eq_zero_iff_dvd, conductorSubIdeal, Ideal.mem_comap,
        Subring.coe_subtype, hcond, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨kr, hkr⟩
        rcases ha with ⟨ki, hki⟩
        refine ⟨⟨kr, ki⟩, ?_⟩
        rw [hnatCast m]
        apply eisenstein_eq
        · change a.re = (m : ℤ) * kr - 0 * ki; linarith
        · change a.im = (m : ℤ) * ki + 0 * kr - 0 * ki; linarith
      · rintro ⟨q, hq⟩
        rw [hnatCast m] at hq
        refine ⟨q.re, ?_⟩
        have hre := congrArg EisensteinInt.re hq
        change a.re = (m : ℤ) * q.re - 0 * q.im at hre
        linarith
    have hsurj : Function.Surjective π := by
      intro z
      refine ⟨⟨⟨z.val, 0⟩, ⟨0, by simp⟩⟩, ?_⟩
      simp [π]
    have heq := Nat.card_congr
      (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv
    rw [hker] at heq
    rw [heq, Nat.card_eq_fintype_card, ZMod.card]
  -- (6d) multiplierRing O_m (conductorSubIdeal O_m) = ⊤
  have hmult : multiplierRing (eisensteinOrder m) (conductorSubIdeal (eisensteinOrder m)) = ⊤ := by
    rw [eq_top_iff]
    intro r _ x hx
    have hxC : (x : EisensteinInt) ∈ conductorIdeal (eisensteinOrder m) := hx
    have hrxC : r * (x : EisensteinInt) ∈ conductorIdeal (eisensteinOrder m) :=
      (conductorIdeal (eisensteinOrder m)).mul_mem_left r hxC
    have hrxO : r * (x : EisensteinInt) ∈ eisensteinOrder m := by simpa using hrxC 1
    exact ⟨⟨r * (x : EisensteinInt), hrxO⟩, hrxC, rfl⟩
  -- (6e) ≠ eisensteinOrder m
  have hne : multiplierRing (eisensteinOrder m) (conductorSubIdeal (eisensteinOrder m)) ≠
      eisensteinOrder m := by
    rw [hmult]
    intro htop
    have hmem : (⟨0, 1⟩ : EisensteinInt) ∈ eisensteinOrder m := by rw [← htop]; trivial
    rcases hmem with ⟨k, hk⟩
    change (1 : ℤ) = (m : ℤ) * k at hk
    have h1 : (m : ℤ) ∣ 1 := ⟨k, hk⟩
    have hle : (m : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) h1
    omega
  exact ⟨hidx, hcond, hcard, hmult, hne⟩

-- Part 7: Explicit m = 2 calculations
private def eisensteinNorm (a : EisensteinInt) : ℤ :=
  a.re * a.re - a.re * a.im + a.im * a.im

private lemma eisensteinNorm_mul (a b : EisensteinInt) :
    eisensteinNorm (a * b) = eisensteinNorm a * eisensteinNorm b := by
  unfold eisensteinNorm
  change (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im) -
    (a.re * b.re - a.im * b.im) * (a.re * b.im + a.im * b.re - a.im * b.im) +
    (a.re * b.im + a.im * b.re - a.im * b.im) * (a.re * b.im + a.im * b.re - a.im * b.im) = _
  ring

private lemma eisensteinNorm_unit (u : EisensteinIntˣ) :
    eisensteinNorm (u : EisensteinInt) = 1 := by
  have h1 : eisensteinNorm (u : EisensteinInt) * eisensteinNorm ((u⁻¹ : EisensteinIntˣ) : EisensteinInt) = 1 := by
    rw [← eisensteinNorm_mul, Units.mul_inv]
    decide
  have hnn : 0 ≤ eisensteinNorm (u : EisensteinInt) := by
    unfold eisensteinNorm
    nlinarith [sq_nonneg (2 * (u : EisensteinInt).re - (u : EisensteinInt).im),
      sq_nonneg (u : EisensteinInt).im]
  have hdvd : eisensteinNorm (u : EisensteinInt) ∣ 1 := ⟨_, h1.symm⟩
  have hle : eisensteinNorm (u : EisensteinInt) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
  have hne0 : eisensteinNorm (u : EisensteinInt) ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; omega
  omega

private theorem part7 :
    (unitSubgroup (eisensteinOrder 2)).index = 3 ∧
    Nat.card (EisensteinInt ⧸ conductorIdeal (eisensteinOrder 2))ˣ = 3 ∧
    Nat.card (eisensteinOrder 2 ⧸ conductorSubIdeal (eisensteinOrder 2))ˣ = 1 := by
  have hcond2 : conductorIdeal (eisensteinOrder 2) = Ideal.span {(2 : EisensteinInt)} :=
    (part6 2 (le_refl 2)).2.1
  have h2cast : (2 : EisensteinInt) = ⟨2, 0⟩ := rfl
  -- (7a) (unitSubgroup (eisensteinOrder 2)).index = 3
  -- Map EisensteinIntˣ →* (EisensteinInt ⧸ conductorIdeal (eisensteinOrder 2))ˣ is surjective
  -- with kernel = unitSubgroup (eisensteinOrder 2)!
  -- Let's also compute Nat.card (EisensteinInt ⧸ conductorIdeal (eisensteinOrder 2))ˣ = 3 directly!
  let Q2 := EisensteinInt ⧸ conductorIdeal (eisensteinOrder 2)
  have hQ2_card : Nat.card Q2 = 4 := by
    let ψ : EisensteinInt →+ ZMod 2 × ZMod 2 :=
      { toFun := fun a => ((a.re : ZMod 2), (a.im : ZMod 2))
        map_zero' := by ext <;> rfl
        map_add' := fun a b => by
          ext
          · change ((a.re + b.re : ℤ) : ZMod 2) = _; push_cast; rfl
          · change ((a.im + b.im : ℤ) : ZMod 2) = _; push_cast; rfl }
    have hker : ψ.ker = (conductorIdeal (eisensteinOrder 2)).toAddSubgroup := by
      ext a
      simp only [AddMonoidHom.mem_ker, ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero,
        ZMod.intCast_zmod_eq_zero_iff_dvd, Submodule.mem_toAddSubgroup, hcond2,
        Ideal.mem_span_singleton, h2cast]
      constructor
      · rintro ⟨⟨kr, hkr⟩, ⟨ki, hki⟩⟩
        refine ⟨⟨kr, ki⟩, ?_⟩
        apply eisenstein_eq
        · change a.re = 2 * kr - 0 * ki; omega
        · change a.im = 2 * ki + 0 * kr - 0 * ki; omega
      · rintro ⟨q, hq⟩
        refine ⟨⟨q.re, ?_⟩, ⟨q.im, ?_⟩⟩
        · have h := congrArg EisensteinInt.re hq; change a.re = 2 * q.re - 0 * q.im at h; omega
        · have h := congrArg EisensteinInt.im hq; change a.im = 2 * q.im + 0 * q.re - 0 * q.im at h; omega
    have hsurj : Function.Surjective ψ := by
      intro ⟨z1, z2⟩
      refine ⟨⟨z1.val, z2.val⟩, ?_⟩
      ext <;> simp [ψ]
    have heq := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv
    rw [hker] at heq
    have hcard4 : Nat.card (ZMod 2 × ZMod 2) = 4 := by
      rw [Nat.card_eq_fintype_card]; decide
    exact heq.trans hcard4
  -- Show every nonzero element of Q2 is a unit (in fact, Q2 has 4 elements: 0, 1, ω, 1+ω, and ω^3 = 1)
  have hQ2_units : Nat.card Q2ˣ = 3 := by
    let mk : EisensteinInt →+* Q2 := Ideal.Quotient.mk (conductorIdeal (eisensteinOrder 2))
    let ω : EisensteinInt := ⟨0, 1⟩
    have hω_unit : IsUnit (mk ω) := by
      refine ⟨⟨mk ω, mk ⟨-1, -1⟩, ?_, ?_⟩, rfl⟩
      · rw [← map_mul, ← mk.map_one]; congr 1
      · rw [← map_mul, ← mk.map_one]; congr 1
    have hω2_unit : IsUnit (mk ⟨-1, -1⟩) := by
      refine ⟨⟨mk ⟨-1, -1⟩, mk ω, ?_, ?_⟩, rfl⟩
      · rw [← map_mul, ← mk.map_one]; congr 1
      · rw [← map_mul, ← mk.map_one]; congr 1
    have hmem2 : ∀ a : EisensteinInt, mk a = 0 ∨ mk a = 1 ∨ mk a = mk ω ∨ mk a = mk ⟨-1, -1⟩ := by
      intro a
      have hr : a.re % 2 = 0 ∨ a.re % 2 = 1 := by omega
      have hi : a.im % 2 = 0 ∨ a.im % 2 = 1 := by omega
      have hmk_eq : ∀ x y : EisensteinInt, (2 : ℤ) ∣ (x.re - y.re) → (2 : ℤ) ∣ (x.im - y.im) →
          mk x = mk y := by
        intro x y ⟨kr, hkr⟩ ⟨ki, hki⟩
        rw [Ideal.Quotient.eq, hcond2, Ideal.mem_span_singleton, h2cast]
        refine ⟨⟨kr, ki⟩, ?_⟩
        apply eisenstein_eq
        · change x.re - y.re = 2 * kr - 0 * ki; linarith
        · change x.im - y.im = 2 * ki + 0 * kr - 0 * ki; linarith
      rcases hr with hr0 | hr1 <;> rcases hi with hi0 | hi1
      · left; exact hmk_eq a 0 ⟨a.re / 2, by change a.re - 0 = _; omega⟩
          ⟨a.im / 2, by change a.im - 0 = _; omega⟩
      · right; right; left; exact hmk_eq a ω ⟨a.re / 2, by change a.re - 0 = _; omega⟩
          ⟨a.im / 2, by change a.im - 1 = _; omega⟩
      · right; left; exact hmk_eq a 1 ⟨a.re / 2, by change a.re - 1 = _; omega⟩
          ⟨a.im / 2, by change a.im - 0 = _; omega⟩
      · right; right; right
        exact hmk_eq a ⟨-1, -1⟩ ⟨a.re / 2 + 1, by change a.re - (-1) = _; omega⟩
          ⟨a.im / 2 + 1, by change a.im - (-1) = _; omega⟩
    have hne : ∀ x y : EisensteinInt, (¬ (2 : ℤ) ∣ (x.re - y.re) ∨ ¬ (2 : ℤ) ∣ (x.im - y.im)) →
        mk x ≠ mk y := by
      intro x y hnot heq
      rw [Ideal.Quotient.eq, hcond2, Ideal.mem_span_singleton, h2cast] at heq
      rcases heq with ⟨q, hq⟩
      have hre := congrArg EisensteinInt.re hq
      have him := congrArg EisensteinInt.im hq
      change x.re - y.re = 2 * q.re - 0 * q.im at hre
      change x.im - y.im = 2 * q.im + 0 * q.re - 0 * q.im at him
      rcases hnot with hnr | hni
      · exact hnr ⟨q.re, by linarith⟩
      · exact hni ⟨q.im, by linarith⟩
    have h01 : mk 0 ≠ mk 1 := hne 0 1 (Or.inl (by decide))
    have h1ω : (1 : Q2) ≠ mk ω := by simpa [map_one] using hne 1 ω (Or.inl (by decide))
    have h1ω2 : (1 : Q2) ≠ mk ⟨-1, -1⟩ := by simpa [map_one] using hne 1 ⟨-1, -1⟩ (Or.inr (by decide))
    have hωω2 : mk ω ≠ mk ⟨-1, -1⟩ := hne ω ⟨-1, -1⟩ (Or.inl (by decide))
    classical
    let e : Fin 3 ≃ Q2ˣ :=
      { toFun := fun i => match i with
          | 0 => 1
          | 1 => hω_unit.unit
          | 2 => hω2_unit.unit
        invFun := fun u =>
          if u.val = 1 then 0 else if u.val = mk ω then 1 else 2
        left_inv := fun i => by
          fin_cases i
          · simp
          · simp [h1ω.symm]
          · simp [h1ω2.symm, hωω2.symm]
        right_inv := fun u => by
          rcases Ideal.Quotient.mk_surjective u.val with ⟨a, ha⟩
          rcases hmem2 a with h0 | h1 | h2 | h3
          · exfalso
            have hu0 : u.val = 0 := by rw [← ha, h0]
            have : (1 : Q2) = 0 := by rw [← u.mul_inv, hu0, zero_mul]
            exact h01 this.symm
          · have hu1 : u.val = 1 := by rw [← ha, h1]
            ext; simp [hu1]
          · have hu2 : u.val = mk ω := by rw [← ha, h2]
            ext; simp [hu2, h1ω.symm]
          · have hu3 : u.val = mk ⟨-1, -1⟩ := by rw [← ha, h3]
            ext; simp [hu3, h1ω2.symm, hωω2.symm] }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  -- (7a) unitSubgroup (eisensteinOrder 2) has index 3 in EisensteinIntˣ
  have hunit_idx : (unitSubgroup (eisensteinOrder 2)).index = 3 := by
    let φ : EisensteinIntˣ →* Q2ˣ :=
      Units.map (Ideal.Quotient.mk (conductorIdeal (eisensteinOrder 2))).toMonoidHom
    have hker : φ.ker = unitSubgroup (eisensteinOrder 2) := by
      apply le_antisymm (part4 EisensteinInt (eisensteinOrder 2)).1
      intro u hu
      rw [MonoidHom.mem_ker]
      ext
      have hnorm := eisensteinNorm_unit u
      rcases hu.1 with ⟨k, hk⟩
      have hre2 : (u : EisensteinInt).re * (u : EisensteinInt).re -
          (u : EisensteinInt).re * (2 * k) + (2 * k) * (2 * k) = 1 := by
        unfold eisensteinNorm at hnorm; rw [hk] at hnorm; exact hnorm
      -- Since 2 * k is even, re must be odd!
      have hodd : (2 : ℤ) ∣ ((u : EisensteinInt).re - 1) := by
        have hmod : ((u : EisensteinInt).re) % 2 = 1 := by
          by_contra hne
          have hev : (u : EisensteinInt).re % 2 = 0 := by omega
          have h2 : (2 : ℤ) ∣ (u : EisensteinInt).re := Int.dvd_of_emod_eq_zero hev
          rcases h2 with ⟨r, hr⟩
          rw [hr] at hre2
          have h4 : 2 * (2 * r * r - 2 * r * k + 2 * k * k) = 1 := by linarith
          omega
        exact ⟨(u : EisensteinInt).re / 2, by omega⟩
      change Ideal.Quotient.mk (conductorIdeal (eisensteinOrder 2)) (u : EisensteinInt) =
        Ideal.Quotient.mk (conductorIdeal (eisensteinOrder 2)) 1
      rw [Ideal.Quotient.eq, hcond2, Ideal.mem_span_singleton, h2cast]
      rcases hodd with ⟨kr, hkr⟩
      refine ⟨⟨kr, k⟩, ?_⟩
      apply eisenstein_eq
      · change (u : EisensteinInt).re - 1 = 2 * kr - 0 * k; omega
      · change (u : EisensteinInt).im - 0 = 2 * k + 0 * kr - 0 * k; omega
    have hsurj : Function.Surjective φ := by
      intro q
      rcases Ideal.Quotient.mk_surjective q.val with ⟨a, ha⟩
      let mk : EisensteinInt →+* Q2 := Ideal.Quotient.mk (conductorIdeal (eisensteinOrder 2))
      have hmk_eq : ∀ x y : EisensteinInt, (2 : ℤ) ∣ (x.re - y.re) → (2 : ℤ) ∣ (x.im - y.im) →
          mk x = mk y := by
        intro x y ⟨kr, hkr⟩ ⟨ki, hki⟩
        rw [Ideal.Quotient.eq, hcond2, Ideal.mem_span_singleton, h2cast]
        refine ⟨⟨kr, ki⟩, ?_⟩
        apply eisenstein_eq
        · change x.re - y.re = 2 * kr - 0 * ki; linarith
        · change x.im - y.im = 2 * ki + 0 * kr - 0 * ki; linarith
      have hr : a.re % 2 = 0 ∨ a.re % 2 = 1 := by omega
      have hi : a.im % 2 = 0 ∨ a.im % 2 = 1 := by omega
      rcases hr with hr0 | hr1 <;> rcases hi with hi0 | hi1
      · exfalso
        have h0 : q.val = 0 := by
          rw [← ha]
          exact hmk_eq a 0 ⟨a.re / 2, by change a.re - 0 = _; omega⟩
            ⟨a.im / 2, by change a.im - 0 = _; omega⟩
        have h10 : (1 : Q2) = 0 := by rw [← q.mul_inv, h0, zero_mul]
        have hne01 : mk 0 ≠ mk 1 := by
          intro heq
          rw [Ideal.Quotient.eq, hcond2, Ideal.mem_span_singleton, h2cast] at heq
          rcases heq with ⟨b, hb⟩
          have hre := congrArg EisensteinInt.re hb
          change (0 : ℤ) - 1 = 2 * b.re - 0 * b.im at hre
          omega
        exact hne01 h10.symm
      · refine ⟨⟨⟨0, 1⟩, ⟨-1, -1⟩, rfl, rfl⟩, ?_⟩
        ext
        rw [← ha]
        exact (hmk_eq a ⟨0, 1⟩ ⟨a.re / 2, by change a.re - 0 = _; omega⟩
          ⟨a.im / 2, by change a.im - 1 = _; omega⟩).symm
      · refine ⟨1, ?_⟩
        ext
        rw [← ha]
        exact (hmk_eq a 1 ⟨a.re / 2, by change a.re - 1 = _; omega⟩
          ⟨a.im / 2, by change a.im - 0 = _; omega⟩).symm
      · refine ⟨⟨⟨-1, -1⟩, ⟨0, 1⟩, rfl, rfl⟩, ?_⟩
        ext
        rw [← ha]
        exact (hmk_eq a ⟨-1, -1⟩ ⟨a.re / 2 + 1, by change a.re - (-1) = _; omega⟩
          ⟨a.im / 2 + 1, by change a.im - (-1) = _; omega⟩).symm
    rw [← hker, Subgroup.index_eq_card]
    have heq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
    rw [heq, hQ2_units]
  -- (7c) Nat.card (eisensteinOrder 2 ⧸ conductorSubIdeal (eisensteinOrder 2))ˣ = 1
  have hO2_units : Nat.card (eisensteinOrder 2 ⧸ conductorSubIdeal (eisensteinOrder 2))ˣ = 1 := by
    let π : eisensteinOrder 2 →+* ZMod 2 :=
      { toFun := fun a => (a.1.re : ZMod 2)
        map_one' := by simp; rfl
        map_mul' := fun a b => by
          rcases a.2 with ⟨ka, hka⟩
          rcases b.2 with ⟨kb, hkb⟩
          change ((a.1.re * b.1.re - a.1.im * b.1.im : ℤ) : ZMod 2) = _
          rw [hka, hkb]
          push_cast
          simp [show (2 : ZMod 2) = 0 from rfl]
        map_zero' := by simp; rfl
        map_add' := fun a b => by
          change ((a.1.re + b.1.re : ℤ) : ZMod 2) = _
          push_cast; rfl }
    have hker : RingHom.ker π = conductorSubIdeal (eisensteinOrder 2) := by
      ext ⟨a, ha⟩
      simp only [RingHom.mem_ker, π, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        ZMod.intCast_zmod_eq_zero_iff_dvd, conductorSubIdeal, Ideal.mem_comap,
        Subring.coe_subtype, hcond2, Ideal.mem_span_singleton, h2cast]
      constructor
      · rintro ⟨kr, hkr⟩
        rcases ha with ⟨ki, hki⟩
        refine ⟨⟨kr, ki⟩, ?_⟩
        apply eisenstein_eq
        · change a.re = 2 * kr - 0 * ki; omega
        · change a.im = 2 * ki + 0 * kr - 0 * ki; omega
      · rintro ⟨q, hq⟩
        refine ⟨q.re, ?_⟩
        have hre := congrArg EisensteinInt.re hq
        change a.re = 2 * q.re - 0 * q.im at hre
        omega
    have hsurj : Function.Surjective π := by
      intro z
      refine ⟨⟨⟨z.val, 0⟩, ⟨0, by simp⟩⟩, ?_⟩
      simp [π]
    let e2 : (eisensteinOrder 2 ⧸ conductorSubIdeal (eisensteinOrder 2)) ≃+* ZMod 2 :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    rw [Nat.card_congr (Units.mapEquiv e2.toMulEquiv).toEquiv, Nat.card_eq_fintype_card]
    decide
  exact ⟨hunit_idx, hQ2_units, hO2_units⟩

theorem main_proof : type_of% @OMA.S_mo_297737.main :=
  ⟨part1, part2, part3, part4, part5, part6, part7⟩

end MO297737Proof

theorem OMA.solution : type_of% @OMA.S_mo_297737.main := MO297737Proof.main_proof
