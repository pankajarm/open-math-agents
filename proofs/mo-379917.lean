import OMAStatements.S_mo_379917
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases

open OMA.S_mo_379917

private lemma hasFaithfulPerm_of_subgroups {G : Type} [Group G] [Finite G] (n : ℕ)
    (k : ℕ) (H : Fin k → Subgroup G)
    (hcore : ∀ g : G, (∀ i : Fin k, ∀ x : G, x * g * x⁻¹ ∈ H i) → g = 1)
    (hsum : (∑ i : Fin k, (H i).index) ≤ n) :
    HasFaithfulPerm G n := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  let Ω := Σ i : Fin k, G ⧸ H i
  have hcard : Fintype.card Ω ≤ n := by
    have heq : Fintype.card Ω = ∑ i : Fin k, Fintype.card (G ⧸ H i) := Fintype.card_sigma
    rw [heq]
    have hidx : ∀ i : Fin k, Fintype.card (G ⧸ H i) = (H i).index := by
      intro i
      rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    simp_rw [hidx]
    exact hsum
  let emb : Ω ↪ Fin n :=
    (Fintype.equivFin Ω).toEmbedding.trans (Fin.castLEEmb hcard)
  let act : G →* Equiv.Perm Ω := {
    toFun := fun g => {
      toFun := fun p => ⟨p.1, g • p.2⟩
      invFun := fun p => ⟨p.1, g⁻¹ • p.2⟩
      left_inv := fun p => by simp
      right_inv := fun p => by simp
    }
    map_one' := Equiv.ext fun p => Sigma.ext rfl (by simp)
    map_mul' := fun g1 g2 => Equiv.ext fun p => Sigma.ext rfl (by simp [mul_smul])
  }
  have hact_inj : Function.Injective act := by
    rw [injective_iff_map_eq_one]
    intro g hg
    apply hcore g
    intro i x
    have hp := congrArg (fun σ : Equiv.Perm Ω => σ ⟨i, (x⁻¹ : G)⟩) hg
    have hp2 : g • ((x⁻¹ : G) : G ⧸ H i) = ((x⁻¹ : G) : G ⧸ H i) := eq_of_heq (Sigma.mk.inj hp).2
    have hq : ((g * x⁻¹ : G) : G ⧸ H i) = ((x⁻¹ : G) : G ⧸ H i) := hp2
    rw [QuotientGroup.eq] at hq
    simpa [mul_assoc] using (H i).inv_mem hq
  let embEquiv : Ω ≃ Set.range emb := Equiv.ofInjective emb emb.injective
  let extend : Equiv.Perm Ω →* Equiv.Perm (Fin n) := Equiv.Perm.extendDomainHom embEquiv
  refine ⟨extend.comp act, ?_⟩
  have hext_inj : Function.Injective extend := by
    intro σ1 σ2 h
    apply Equiv.ext
    intro p
    have hp := congrArg (fun τ : Equiv.Perm (Fin n) => τ (emb p)) h
    have hp' : (extend σ1) (embEquiv p) = (extend σ2) (embEquiv p) := hp
    simp only [extend, Equiv.Perm.extendDomainHom_apply, Equiv.Perm.extendDomain_apply_image] at hp'
    exact emb.injective hp'
  exact hext_inj.comp hact_inj

private lemma subgroups_of_hasFaithfulPerm {G : Type} [Group G] [Finite G] (n : ℕ)
    (hf : HasFaithfulPerm G n) :
    ∃ (k : ℕ) (H : Fin k → Subgroup G),
      (∀ g : G, (∀ i : Fin k, ∀ x : G, x * g * x⁻¹ ∈ H i) → g = 1) ∧
      (∑ i : Fin k, (H i).index) ≤ n := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  obtain ⟨f, hfinj⟩ := hf
  letI : MulAction G (Fin n) := MulAction.compHom (Fin n) f
  let s := MulAction.orbitRel G (Fin n)
  let Q := Quotient s
  haveI : Fintype Q := inferInstance
  let k := Fintype.card Q
  let e : Fin k ≃ Q := (Fintype.equivFin Q).symm
  let rep : Fin k → Fin n := fun i => (e i).out
  let H : Fin k → Subgroup G := fun i => MulAction.stabilizer G (rep i)
  refine ⟨k, H, ?_, ?_⟩
  · intro g hg
    apply hfinj
    ext a
    simp only [MonoidHom.map_one, Equiv.Perm.coe_one, id_eq]
    let i : Fin k := e.symm (Quotient.mk s a)
    have hsame : Quotient.mk s (rep i) = Quotient.mk s a := by
      simp only [rep, i, Quotient.out_eq, Equiv.apply_symm_apply]
    obtain ⟨x, hx⟩ := Quotient.exact hsame
    have hmem : x * g * x⁻¹ ∈ H i := hg i x
    change f (x * g * x⁻¹) (rep i) = rep i at hmem
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hmem
    have h2 : f x a = rep i := hx
    have h3 : f x⁻¹ (rep i) = a := by
      rw [← h2, map_inv]
      simp
    rw [h3] at hmem
    have h4 : f x (f g a) = f x a := hmem.trans h2.symm
    exact congrArg Fin.val ((f x).injective h4)
  · have hidx : ∀ i : Fin k, (H i).index = Fintype.card (MulAction.orbit G (rep i)) := by
      intro i
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (MulAction.orbitEquivQuotientStabilizer G (rep i)).symm
    simp_rw [hidx]
    have hbij : Fintype.card (Σ i : Fin k, MulAction.orbit G (rep i)) = Fintype.card (Fin n) := by
      refine Fintype.card_congr {
        toFun := fun p => p.2.1
        invFun := fun a =>
          let i := e.symm (Quotient.mk s a)
          ⟨i, ⟨a, by
            have hsame : Quotient.mk s (rep i) = Quotient.mk s a := by
              simp only [rep, i, Quotient.out_eq, Equiv.apply_symm_apply]
            obtain ⟨x, hx⟩ := Quotient.exact hsame
            exact ⟨x⁻¹, by dsimp only; rw [← hx, inv_smul_smul]⟩⟩⟩
        left_inv := by
          rintro ⟨i, ⟨a, x, rfl⟩⟩
          have hi : e.symm (Quotient.mk s (x • rep i)) = i := by
            have hq : Quotient.mk s (x • rep i) = e i := by
              have h1 : Quotient.mk s (x • rep i) = Quotient.mk s (rep i) :=
                Quotient.sound ⟨x, rfl⟩
              rw [h1]
              exact Quotient.out_eq (e i)
            rw [hq, Equiv.symm_apply_apply]
          apply Sigma.ext hi
          have hheq : ∀ {i1 i2 : Fin k} (h : i1 = i2) (a : Fin n)
              (ha1 : a ∈ MulAction.orbit G (rep i1)) (ha2 : a ∈ MulAction.orbit G (rep i2)),
              (⟨a, ha1⟩ : MulAction.orbit G (rep i1)) ≍ (⟨a, ha2⟩ : MulAction.orbit G (rep i2)) := by
            rintro i1 _ rfl a _ _; rfl
          exact hheq hi (x • rep i) _ _
        right_inv := fun a => rfl
      }
    rw [Fintype.card_sigma, Fintype.card_fin] at hbij
    exact hbij.le

theorem OMA.solution : type_of% @OMA.S_mo_379917.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Universal Johnson-Wright orbit-core criterion
    intro G _ _ n
    exact ⟨subgroups_of_hasFaithfulPerm n, fun ⟨k, H, hcore, hsum⟩ =>
      hasFaithfulPerm_of_subgroups n k H hcore hsum⟩
  · -- Part 2: Exact minimal degree theorem for finite simple groups
    intro G _ _ _ n
    have h1 : HasFaithfulPerm G n ↔ ∃ H : Subgroup G, H < ⊤ ∧ H.index ≤ n := by
      constructor
      · intro hf
        obtain ⟨k, H, hcore, hsum⟩ := subgroups_of_hasFaithfulPerm n hf
        obtain ⟨g, hg⟩ := exists_ne (1 : G)
        have hex : ∃ i : Fin k, ∃ x : G, x * g * x⁻¹ ∉ H i := by
          by_contra hall
          push_neg at hall
          exact hg (hcore g hall)
        obtain ⟨i, x, hx⟩ := hex
        refine ⟨H i, ?_, ?_⟩
        · rw [lt_top_iff_ne_top]
          intro htop
          rw [htop] at hx
          exact hx trivial
        · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum
      · rintro ⟨H, hHlt, hHidx⟩
        refine hasFaithfulPerm_of_subgroups n 1 (fun _ => H) ?_ (by simpa using hHidx)
        let K : Subgroup G := {
          carrier := { g | ∀ x : G, x * g * x⁻¹ ∈ H }
          mul_mem' := fun {a b} ha hb x => by
            have := H.mul_mem (ha x) (hb x)
            simpa [mul_assoc] using this
          one_mem' := fun x => by simp
          inv_mem' := fun {a} ha x => by
            have := H.inv_mem (ha x)
            simpa [mul_assoc] using this
        }
        have hKnorm : K.Normal := {
          conj_mem := fun g hg y x => by
            have := hg (x * y)
            simpa [mul_assoc] using this
        }
        have hKlt : K ≠ ⊤ := by
          intro htop
          have hHtop : H = ⊤ := by
            rw [eq_top_iff]
            intro g _
            have : g ∈ K := by rw [htop]; trivial
            simpa using this 1
          exact hHlt.ne hHtop
        have hKbot : K = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal K hKnorm).resolve_right hKlt
        intro g hg
        have hgK : g ∈ K := fun x => hg 0 x
        rw [hKbot, Subgroup.mem_bot] at hgK
        exact hgK
    refine ⟨h1, ?_⟩
    rw [h1]
    constructor
    · rintro ⟨H, hHlt, hHidx⟩
      haveI : Finite (Subgroup G) := Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
      obtain ⟨M, hHM, hMmax⟩ := Finite.exists_le_maximal (p := fun K : Subgroup G => K ≠ ⊤) hHlt.ne
      refine ⟨M, ?_, ?_⟩
      · refine ⟨hMmax.1, fun K hMK => ?_⟩
        by_contra hKtop
        exact not_le_of_gt hMK (hMmax.2 hKtop hMK.le)
      · have hdvd : M.index ∣ H.index := Subgroup.index_dvd_of_le hHM
        have hpos : 0 < H.index := Subgroup.index_ne_zero_of_finite.bot_lt
        exact (Nat.le_of_dvd hpos hdvd).trans hHidx
    · rintro ⟨M, hM, hMidx⟩
      exact ⟨M, hM.1.lt_top, hMidx⟩
  · -- Part 3: Alternating-group factorization & prime/Lagrange bounds
    intro G _ _ _ ⟨a, b, hab⟩ n f hfinj
    have hsign : ∀ g : G, Equiv.Perm.sign (f g) = 1 := by
      let φ : G →* ℤˣ := Equiv.Perm.sign.comp f
      have hker : φ.ker = ⊤ := by
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker φ.normal_ker with hbot | htop
        · exfalso
          have hφinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hbot
          apply hab
          apply hφinj
          rw [map_mul, map_mul, mul_comm]
        · exact htop
      intro g
      have : g ∈ φ.ker := by rw [hker]; trivial
      exact this
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hcard : Fintype.card (Equiv.Perm (Fin n)) ≤ 1 := by
        rw [Fintype.card_perm, Fintype.card_fin]
        interval_cases n <;> simp
      have hsub : Subsingleton (Equiv.Perm (Fin n)) := Fintype.card_le_one_iff_subsingleton.mp hcard
      exact hab (hfinj (Subsingleton.elim (f (a * b)) (f (b * a))))
    have hA_card : 2 * Nat.card (alternatingGroup (Fin n)) = Nat.factorial n := by
      haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
      have hsign_surj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ) := by
        intro u
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨1, map_one _⟩
        · obtain ⟨x, y, hxy⟩ := exists_pair_ne (Fin n)
          exact ⟨Equiv.swap x y, Equiv.Perm.sign_swap hxy⟩
      have hidx2 : (alternatingGroup (Fin n)).index = 2 := by
        have hker : alternatingGroup (Fin n) = Equiv.Perm.sign.ker := rfl
        rw [hker, Subgroup.index_eq_card]
        have heq := QuotientGroup.quotientKerEquivOfSurjective Equiv.Perm.sign hsign_surj
        rw [Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card]
        decide
      have hmul := Subgroup.card_mul_index (alternatingGroup (Fin n))
      rw [hidx2, mul_comm] at hmul
      rw [hmul, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    let fA : G →* alternatingGroup (Fin n) := f.codRestrict (alternatingGroup (Fin n)) hsign
    have hfA_inj : Function.Injective fA := fun x y h => hfinj (congrArg Subtype.val h)
    have hdvdA : Nat.card G ∣ Nat.card (alternatingGroup (Fin n)) := by
      have hrange : Nat.card fA.range = Nat.card G :=
        Nat.card_congr (Equiv.ofBijective fA.rangeRestrict
          ⟨fun x y h => hfA_inj (congrArg Subtype.val h), fA.rangeRestrict_surjective⟩).symm
      rw [← hrange]
      exact Subgroup.card_subgroup_dvd_card fA.range
    have h2G : 2 * Nat.card G ∣ Nat.factorial n := by
      rw [← hA_card]
      exact mul_dvd_mul_left 2 hdvdA
    refine ⟨hsign, h2G, fun p hp hpdvd => ?_⟩
    have hpfac : p ∣ Nat.factorial n := dvd_trans hpdvd (dvd_trans (dvd_mul_left _ 2) h2G)
    exact hp.dvd_factorial.mp hpfac
  · -- Part 4: Sharpness of simplicity via C_4
    refine ⟨?_, ?_, ?_, ?_⟩
    · let M : Subgroup (Multiplicative (ZMod 4)) :=
        Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
      have hMcard : Nat.card M = 2 := by
        rw [Nat.card_zpowers, orderOf_eq_iff (by norm_num)]
        constructor
        · decide
        · intro m hm hm2
          interval_cases m
          decide
      have hMidx : M.index = 2 := by
        have hmul := Subgroup.card_mul_index M
        rw [hMcard, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hmul
        omega
      refine ⟨M, ?_, hMidx⟩
      refine ⟨fun htop => by rw [htop, Subgroup.index_top] at hMidx; omega, fun K hMK => ?_⟩
      have hdvd : K.index ∣ M.index := Subgroup.index_dvd_of_le hMK.le
      rw [hMidx] at hdvd
      have hne : K.index ≠ 2 := by
        intro h2
        have hcard_eq : Nat.card K = Nat.card M := by
          have h1 := Subgroup.card_mul_index K
          have h2' := Subgroup.card_mul_index M
          rw [h2] at h1
          rw [hMidx] at h2'
          omega
        have hK_eq : K = M := (Subgroup.eq_of_le_of_card_ge hMK.le hcard_eq.le).symm
        exact hMK.ne' hK_eq
      have h1 : K.index = 1 := by
        have hle := Nat.le_of_dvd (by norm_num) hdvd
        have hpos : 0 < K.index := Subgroup.index_ne_zero_of_finite.bot_lt
        omega
      exact Subgroup.index_eq_one.mp h1
    · rintro ⟨f, hfinj⟩
      have hle := Fintype.card_le_of_injective f hfinj
      rw [Fintype.card_multiplicative, ZMod.card, Fintype.card_perm, Fintype.card_fin] at hle
      norm_num at hle
    · rintro ⟨f, hfinj⟩
      have hdvd : Nat.card (Multiplicative (ZMod 4)) ∣ Nat.card (Equiv.Perm (Fin 3)) := by
        have hrange : Nat.card f.range = Nat.card (Multiplicative (ZMod 4)) :=
          Nat.card_congr (Equiv.ofBijective f.rangeRestrict
            ⟨fun x y h => hfinj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩).symm
        rw [← hrange]
        exact Subgroup.card_subgroup_dvd_card f.range
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
          ZMod.card, Fintype.card_perm, Fintype.card_fin] at hdvd
      exact absurd hdvd (by decide)
    · refine ⟨{
        toFun := fun x => {
          toFun := fun i => ⟨(i.val + (Multiplicative.toAdd x).val) % 4, Nat.mod_lt _ (by norm_num)⟩
          invFun := fun i => ⟨(i.val + (4 - (Multiplicative.toAdd x).val)) % 4, Nat.mod_lt _ (by norm_num)⟩
          left_inv := fun i => by
            ext
            have h1 := (Multiplicative.toAdd x).val_lt
            have h2 := i.isLt
            dsimp only
            omega
          right_inv := fun i => by
            ext
            have h1 := (Multiplicative.toAdd x).val_lt
            have h2 := i.isLt
            dsimp only
            omega
        }
        map_one' := by
          ext i
          have h2 := i.isLt
          simp [Nat.mod_eq_of_lt h2]
        map_mul' := fun x y => by
          ext i
          have hx := (Multiplicative.toAdd x).val_lt
          have hy := (Multiplicative.toAdd y).val_lt
          have hi := i.isLt
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk, toAdd_mul,
            ZMod.val_add]
          omega
      }, ?_⟩
      intro x y h
      have h0 := congrArg (fun σ : Equiv.Perm (Fin 4) => (σ 0).val) h
      have hx := (Multiplicative.toAdd x).val_lt
      have hy := (Multiplicative.toAdd y).val_lt
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, Fin.val_zero, zero_add,
        Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h0
      exact Multiplicative.toAdd.injective (ZMod.val_injective 4 h0)
