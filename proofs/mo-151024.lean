import OMAStatements.S_mo_151024
import Mathlib

open OMA.S_mo_151024

theorem W15g_p1 {G : Type} [Group G] [Fintype G] (act : G → ℂ →+* ℂ) (u : ℂ) (ω : G →* ℂˣ)
    (h : G) (hmul : ∀ g₁ g₂ z, act (g₁ * g₂) z = act g₁ (act g₂ z))
    (hfix : ∀ g, act h (ω g : ℂ) = (ω g : ℂ)) :
    act h (lagrangeResolvent (fun g z => act g z) u ω) =
      (ω h : ℂ) * lagrangeResolvent (fun g z => act g z) u ω := by
  unfold lagrangeResolvent
  rw [map_sum, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g => (ω h : ℂ) * (((ω g)⁻¹ : ℂ) * act g u))]
  apply Finset.sum_congr rfl
  intro g _
  simp only [Equiv.coe_mulLeft, map_mul, map_inv₀, hfix, hmul, Units.val_mul]
  have h1 : (ω h : ℂ) ≠ 0 := Units.ne_zero _
  have h2 : (ω g : ℂ) ≠ 0 := Units.ne_zero _
  field_simp

theorem W15g_p2 {G : Type} [Group G] [Fintype G] (ω : G →* ℂˣ) :
    ∑ g : G, (ω g : ℂ) = if (∀ g : G, ω g = 1) then (Fintype.card G : ℂ) else 0 := by
  classical
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨g, hg⟩ := h
    have hf : (Units.coeHom ℂ).comp ω ≠ 1 := by
      intro hf
      apply hg
      have := congrArg (fun f => f g) hf
      simp only [MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.one_apply] at this
      exact Units.ext this
    have := sum_hom_units_eq_zero ((Units.coeHom ℂ).comp ω) hf
    simpa using this

theorem W15g_p3a (p k r : ℕ) [NeZero p] {G : Type} [CommGroup G] [Fintype G]
    (χ_tame : G →* ℂˣ) (χ_cyc : G →* (ZMod (p ^ k))ˣ) (act : G → ℂ → ℂ) (α ζ : ℂ)
    (ω : G →* ℂˣ)
    (hact : ∀ g : G, act g (α ^ r * ζ) =
        (χ_tame g : ℂ) ^ r * α ^ r * ζ ^ (χ_cyc g : ZMod (p ^ k)).val)
    (h : G) (hh : h ∈ χ_cyc.ker) (hne : ω h ≠ χ_tame h ^ r) :
    lagrangeResolvent act (α ^ r * ζ) ω = 0 := by
  unfold lagrangeResolvent
  have hh' : χ_cyc h = 1 := hh
  set S := ∑ g : G, ((ω g)⁻¹ : ℂ) * act g (α ^ r * ζ) with hSdef
  have hS : S = ((ω h : ℂ)⁻¹ * (χ_tame h : ℂ) ^ r) * S := by
    conv_lhs => rw [hSdef, ← Equiv.sum_comp (Equiv.mulLeft h)]
    rw [hSdef, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    simp only [Equiv.coe_mulLeft, hact, map_mul, hh', one_mul, Units.val_mul, mul_pow]
    have h1 : (ω h : ℂ) ≠ 0 := Units.ne_zero _
    have h2 : (ω g : ℂ) ≠ 0 := Units.ne_zero _
    field_simp
  have hc : ((ω h : ℂ)⁻¹ * (χ_tame h : ℂ) ^ r) ≠ 1 := by
    intro hc
    apply hne
    apply Units.ext
    have h1 : (ω h : ℂ) ≠ 0 := Units.ne_zero _
    rw [Units.val_pow_eq_pow_val]
    field_simp at hc
    exact hc.symm
  have : (1 - ((ω h : ℂ)⁻¹ * (χ_tame h : ℂ) ^ r)) * S = 0 := by
    rw [sub_mul, one_mul, ← hS, sub_self]
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd (sub_eq_zero.mp h0).symm hc
  · exact h0

theorem W15g_fiber {G K : Type} [Group G] [Fintype G] [Group K] [Fintype K] [DecidableEq K]
    (φ : G →* K) (hsurj : Function.Surjective φ) (F : K → ℂ) :
    ∑ g : G, F (φ g) = (Nat.card φ.ker : ℂ) * ∑ a : K, F a := by
  classical
  rw [Finset.sum_comp]
  have himg : Finset.univ.image φ = Finset.univ := by
    ext a; simp [hsurj a]
  rw [himg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hcard : (Finset.univ.filter (fun g => φ g = a)).card =
      (Finset.univ.filter (fun g => φ g = 1)).card :=
    MonoidHom.card_fiber_eq_of_mem_range φ (hsurj a) ⟨1, map_one φ⟩
  have hker : Nat.card φ.ker = (Finset.univ.filter (fun g => φ g = 1)).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => MonoidHom.mem_ker))
  rw [hcard, hker, nsmul_eq_mul]

theorem W15g_p3b (p k r : ℕ) [NeZero p] {G : Type} [CommGroup G] [Fintype G]
    (χ_tame : G →* ℂˣ) (χ_cyc : G →* (ZMod (p ^ k))ˣ) (act : G → ℂ → ℂ) (α ζ : ℂ)
    (ω : G →* ℂˣ) (hsurj : Function.Surjective χ_cyc)
    (hact : ∀ g : G, act g (α ^ r * ζ) =
        (χ_tame g : ℂ) ^ r * α ^ r * ζ ^ (χ_cyc g : ZMod (p ^ k)).val)
    (ψ : (ZMod (p ^ k))ˣ →* ℂˣ) (hψ : ∀ g : G, ψ (χ_cyc g) = ω g * (χ_tame g ^ r)⁻¹) :
    lagrangeResolvent act (α ^ r * ζ) ω =
      (Nat.card χ_cyc.ker : ℂ) * α ^ r * OMA.S_mo_151024.gaussSum (p ^ k) ψ⁻¹ ζ := by
  unfold lagrangeResolvent OMA.S_mo_151024.gaussSum
  have hterm : ∀ g, ((ω g)⁻¹ : ℂ) * act g (α ^ r * ζ) =
      α ^ r * ((((ψ⁻¹ (χ_cyc g)) : ℂˣ) : ℂ) * ζ ^ ((χ_cyc g : ZMod (p ^ k)).val)) := by
    intro g
    rw [hact, MonoidHom.inv_apply, hψ]
    have h1 : (ω g : ℂ) ≠ 0 := Units.ne_zero _
    have h2 : (χ_tame g : ℂ) ≠ 0 := Units.ne_zero _
    simp only [mul_inv_rev, inv_inv, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    field_simp
  rw [Finset.sum_congr rfl (fun g _ => hterm g), ← Finset.mul_sum]
  rw [W15g_fiber χ_cyc hsurj (fun a => (((ψ⁻¹ a) : ℂˣ) : ℂ) * ζ ^ ((a : ZMod (p ^ k)).val))]
  ring

theorem W15g_p4 (p k : ℕ) {G : Type} [CommGroup G] [Fintype G]
    (χ_tame : G →* ℂˣ) (χ_cyc : G →* (ZMod (p ^ k))ˣ) (ω : G →* ℂˣ)
    (hinj : Function.Injective (fun h : χ_cyc.ker => χ_tame h.1)) :
    ∃ r < Nat.card χ_cyc.ker, ∀ h ∈ χ_cyc.ker, ω h = χ_tame h ^ r := by
  classical
  set H := χ_cyc.ker
  let f : H →* ℂ := (Units.coeHom ℂ).comp (χ_tame.comp H.subtype)
  have hf : Function.Injective f := by
    intro a b hab
    apply hinj
    exact Units.ext hab
  have : IsCyclic H := isCyclic_of_injective_ringHom f hf
  obtain ⟨h₀, hgen⟩ := IsCyclic.exists_generator (α := H)
  set n := Nat.card H with hn
  have hnpos : 0 < n := Nat.card_pos
  have : NeZero n := ⟨hnpos.ne'⟩
  have hord : orderOf h₀ = n := orderOf_eq_card_of_forall_mem_zpowers hgen
  have hprim : IsPrimitiveRoot (f h₀) n := by
    rw [← hord, ← orderOf_injective f hf h₀]
    exact IsPrimitiveRoot.orderOf (f h₀)
  have hw : ((ω h₀.1 : ℂˣ) : ℂ) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← Subgroup.coe_pow, hn, pow_card_eq_one']
    simp
  obtain ⟨r, hr, hzr⟩ := hprim.eq_pow_of_pow_eq_one hw
  refine ⟨r, hr, fun h hh => ?_⟩
  obtain ⟨j, hj⟩ := hgen ⟨h, hh⟩
  have hj' : h = (h₀.1) ^ j := by
    have := congrArg Subtype.val hj
    simp only [Subgroup.coe_zpow] at this
    exact this.symm
  have hzr' : (χ_tame h₀.1) ^ r = ω h₀.1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hzr
  rw [hj', map_zpow, map_zpow, ← hzr', ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
    mul_comm]

theorem W15g_sum_units {N : ℕ} [NeZero N] (χ' : MulChar (ZMod N) ℂ) (f : ZMod N → ℂ) :
    ∑ a : ZMod N, χ' a * f a = ∑ u : (ZMod N)ˣ, χ' u * f u := by
  classical
  have hm := Finset.sum_map (Finset.univ : Finset (ZMod N)ˣ) ⟨Units.val, Units.val_injective⟩
    (fun a => χ' a * f a)
  simp only [Function.Embedding.coeFn_mk] at hm
  rw [← hm]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ ha
  have hnu : ¬ IsUnit a := by
    rintro ⟨u, rfl⟩
    exact ha (Finset.mem_map_of_mem _ (Finset.mem_univ u))
  rw [MulChar.map_nonunit χ' hnu, zero_mul]

theorem W15g_prim (p k : ℕ) [NeZero p] (hp : p.Prime) (ψ : (ZMod (p ^ k))ˣ →* ℂˣ)
    (hψ : IsPrimitiveModPrimePow p k ψ) :
    DirichletCharacter.IsPrimitive (MulChar.ofUnitHom ψ : DirichletCharacter ℂ (p ^ k)) := by
  set χ : DirichletCharacter ℂ (p ^ k) := MulChar.ofUnitHom ψ with hχ
  obtain ⟨u, hu1, hu2⟩ := hψ
  rw [DirichletCharacter.isPrimitive_def]
  obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow hp).mp (DirichletCharacter.conductor_dvd_level χ)
  rcases Nat.lt_or_ge j k with hlt | hge
  · exfalso
    have hd : p ^ (k - 1) ∣ p ^ k := pow_dvd_pow p (Nat.sub_le k 1)
    have hft : χ.FactorsThrough (p ^ (k - 1)) := by
      have h0 := DirichletCharacter.factorsThrough_conductor χ
      rw [hjeq] at h0
      exact DirichletCharacter.FactorsThrough.mono χ h0 (pow_dvd_pow p (by omega)) hd
    have hker := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mp hft
    have hmem : u ∈ (ZMod.unitsMap hd).ker := by
      rw [MonoidHom.mem_ker]
      apply Units.ext
      rw [ZMod.unitsMap_def]
      simpa using hu1
    have h2 := hker hmem
    rw [MonoidHom.mem_ker] at h2
    apply hu2
    apply Units.ext
    have h3 := congrArg Units.val h2
    rw [MulChar.coe_toUnitHom, hχ, MulChar.ofUnitHom_coe] at h3
    simpa using h3
  · have : j = k := le_antisymm hj hge
    rw [hjeq, this]

theorem W15g_gauss {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (e : AddChar (ZMod N) ℂ) (he : e.IsPrimitive) :
    _root_.gaussSum χ e * _root_.gaussSum χ⁻¹ e = χ (-1) * N := by
  classical
  have key : ∀ y : ZMod N, χ⁻¹ y * _root_.gaussSum χ e = _root_.gaussSum χ (e.mulShift y) := by
    intro y
    rw [gaussSum_mulShift_of_isPrimitive e hχ y]
  calc _root_.gaussSum χ e * _root_.gaussSum χ⁻¹ e
      = ∑ y : ZMod N, e y * (χ⁻¹ y * _root_.gaussSum χ e) := by
        rw [show _root_.gaussSum χ⁻¹ e = ∑ a, χ⁻¹ a * e a from rfl, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        ring
    _ = ∑ y : ZMod N, e y * _root_.gaussSum χ (e.mulShift y) := by simp_rw [key]
    _ = ∑ x : ZMod N, χ x * ∑ y : ZMod N, e (y * (x + 1)) := by
        simp only [_root_.gaussSum, AddChar.mulShift_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [mul_add, mul_one, AddChar.map_add_eq_mul]
        ring
    _ = χ (-1) * N := by
        have hiff : ∀ x : ZMod N, (x + 1 = 0) ↔ (x = -1) := fun x => eq_neg_iff_add_eq_zero.symm
        simp_rw [AddChar.sum_mulShift _ he, hiff, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq' Finset.univ (-1 : ZMod N)]
        simp [ZMod.card]

theorem W15g_p5 (p k : ℕ) [NeZero p] (ψ : (ZMod (p ^ k))ˣ →* ℂˣ) (ζ : ℂ)
    (hp : p.Prime) (hζ : IsPrimitiveRoot ζ (p ^ k)) (hψ : IsPrimitiveModPrimePow p k ψ) :
    OMA.S_mo_151024.gaussSum (p ^ k) ψ ζ * OMA.S_mo_151024.gaussSum (p ^ k) ψ⁻¹ ζ =
      (ψ (-1) : ℂ) * (p ^ k : ℂ) := by
  set χ : DirichletCharacter ℂ (p ^ k) := MulChar.ofUnitHom ψ with hχ
  have hprim := W15g_prim p k hp ψ hψ
  let e : AddChar (ZMod (p ^ k)) ℂ := AddChar.zmodChar (p ^ k) hζ.pow_eq_one
  have he : e.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root (p ^ k) hζ
  have h := W15g_gauss χ hprim e he
  have c1 : OMA.S_mo_151024.gaussSum (p ^ k) ψ ζ = _root_.gaussSum χ e := by
    rw [_root_.gaussSum, W15g_sum_units]
    unfold OMA.S_mo_151024.gaussSum
    apply Finset.sum_congr rfl
    intro u _
    rw [hχ, MulChar.ofUnitHom_coe]
    rfl
  have c2 : OMA.S_mo_151024.gaussSum (p ^ k) ψ⁻¹ ζ = _root_.gaussSum χ⁻¹ e := by
    rw [_root_.gaussSum, W15g_sum_units]
    unfold OMA.S_mo_151024.gaussSum
    apply Finset.sum_congr rfl
    intro u _
    rw [MulChar.inv_apply_eq_inv, hχ, MulChar.ofUnitHom_coe, Ring.inverse_eq_inv']
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    rfl
  rw [c1, c2, h, hχ]
  have : ((-1 : ZMod (p ^ k))) = (((-1 : (ZMod (p ^ k))ˣ)) : ZMod (p ^ k)) := by simp
  rw [this, MulChar.ofUnitHom_coe]
  push_cast
  ring

theorem W15g_p3 (p k r : ℕ) [NeZero p] {G : Type} [CommGroup G] [Fintype G]
    (χ_tame : G →* ℂˣ) (χ_cyc : G →* (ZMod (p ^ k))ˣ) (act : G → ℂ → ℂ) (α ζ : ℂ)
    (ω : G →* ℂˣ) (hsurj : Function.Surjective χ_cyc)
    (hact : ∀ g : G, act g (α ^ r * ζ) =
        (χ_tame g : ℂ) ^ r * α ^ r * ζ ^ (χ_cyc g : ZMod (p ^ k)).val) :
    ((∃ h ∈ χ_cyc.ker, ω h ≠ χ_tame h ^ r) → lagrangeResolvent act (α ^ r * ζ) ω = 0) ∧
    ((∀ h ∈ χ_cyc.ker, ω h = χ_tame h ^ r) →
        ∃! ψ : (ZMod (p ^ k))ˣ →* ℂˣ,
          (∀ g : G, ψ (χ_cyc g) = ω g * (χ_tame g ^ r)⁻¹) ∧
          lagrangeResolvent act (α ^ r * ζ) ω =
            (Nat.card χ_cyc.ker : ℂ) * α ^ r * OMA.S_mo_151024.gaussSum (p ^ k) ψ⁻¹ ζ) := by
  refine ⟨fun ⟨h, hh, hne⟩ => W15g_p3a p k r χ_tame χ_cyc act α ζ ω hact h hh hne,
    fun hker => ?_⟩
  let ρ : G →* ℂˣ := ω * (χ_tame ^ r)⁻¹
  have hρ : χ_cyc.ker ≤ ρ.ker := by
    intro h hh
    rw [MonoidHom.mem_ker]
    simp [ρ, hker h hh]
  let ψ := MonoidHom.liftOfSurjective χ_cyc hsurj ⟨ρ, hρ⟩
  have hψ : ∀ g, ψ (χ_cyc g) = ω g * (χ_tame g ^ r)⁻¹ := by
    intro g
    have := MonoidHom.liftOfRightInverse_comp_apply χ_cyc (Function.surjInv hsurj)
      (Function.rightInverse_surjInv hsurj) ⟨ρ, hρ⟩ g
    rw [this]
    simp [ρ]
  refine ⟨ψ, ⟨hψ, W15g_p3b p k r χ_tame χ_cyc act α ζ ω hsurj hact ψ hψ⟩, ?_⟩
  rintro ψ' ⟨hψ', _⟩
  ext1 a
  obtain ⟨g, rfl⟩ := hsurj a
  rw [hψ', hψ]

theorem W15g_p6 (p n k r : ℕ) [NeZero p] {G : Type} [CommGroup G] [Fintype G]
    (χ_tame : G →* ℂˣ) (χ_cyc : G →* (ZMod (p ^ k))ˣ)
    (act : G → ℂ → ℂ) (α ζ : ℂ) (ω : G →* ℂˣ) (ψ : (ZMod (p ^ k))ˣ →* ℂˣ)
    (hp : p.Prime) (hr : r ≤ p ^ n - 1)
    (hsurj : Function.Surjective χ_cyc) (hζ : IsPrimitiveRoot ζ (p ^ k))
    (hα : α ^ (p ^ n - 1) = -(p : ℂ)) (htame : ∀ g : G, χ_tame g ^ (p ^ n - 1) = 1)
    (hact : ∀ s : ℕ, ∀ g : G, act g (α ^ s * ζ) =
        (χ_tame g : ℂ) ^ s * α ^ s * ζ ^ (χ_cyc g : ZMod (p ^ k)).val)
    (hψ : ∀ g : G, ψ (χ_cyc g) = ω g * (χ_tame g ^ r)⁻¹)
    (hprim : IsPrimitiveModPrimePow p k ψ) :
    lagrangeResolvent act (α ^ r * ζ) ω *
        lagrangeResolvent act (α ^ (p ^ n - 1 - r) * ζ) ω⁻¹ =
      -((Nat.card χ_cyc.ker : ℂ) ^ 2) * (ψ (-1) : ℂ) * (p ^ (k + 1) : ℂ) := by
  have h1 := W15g_p3b p k r χ_tame χ_cyc act α ζ ω hsurj (hact r) ψ hψ
  have hψ2 : ∀ g : G, ψ⁻¹ (χ_cyc g) = ω⁻¹ g * (χ_tame g ^ (p ^ n - 1 - r))⁻¹ := by
    intro g
    have hinv : χ_tame g ^ r = (χ_tame g ^ (p ^ n - 1 - r))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, Nat.add_sub_cancel' hr, htame]
    rw [MonoidHom.inv_apply, hψ, MonoidHom.inv_apply, hinv, inv_inv, mul_inv]
  have h2 := W15g_p3b p k (p ^ n - 1 - r) χ_tame χ_cyc act α ζ ω⁻¹ hsurj (hact _) ψ⁻¹ hψ2
  have hii : ψ⁻¹⁻¹ = ψ := by ext a; simp
  rw [h1, h2, hii]
  have h5 := W15g_p5 p k ψ ζ hp hζ hprim
  have hαα : α ^ r * α ^ (p ^ n - 1 - r) = -(p : ℂ) := by
    rw [← pow_add, Nat.add_sub_cancel' hr, hα]
  calc _ = (Nat.card χ_cyc.ker : ℂ) ^ 2 * (α ^ r * α ^ (p ^ n - 1 - r)) *
        (OMA.S_mo_151024.gaussSum (p ^ k) ψ ζ * OMA.S_mo_151024.gaussSum (p ^ k) ψ⁻¹ ζ) := by
          ring
    _ = _ := by rw [hαα, h5]; ring

theorem OMA.solution : type_of% @OMA.S_mo_151024.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ act u ω h hmul hfix
    exact W15g_p1 act u ω h hmul hfix
  · intro G _ _ ω
    convert W15g_p2 ω
  · intro p k r _ G _ _ χ_tame χ_cyc act α ζ ω hsurj hact
    exact W15g_p3 p k r χ_tame χ_cyc act α ζ ω hsurj hact
  · intro p k G _ _ χ_tame χ_cyc ω hinj
    exact W15g_p4 p k χ_tame χ_cyc ω hinj
  · intro p k _ ψ ζ hp _ hζ hψ
    exact W15g_p5 p k ψ ζ hp hζ hψ
  · intro p n k r _ G _ _ χ_tame χ_cyc act α ζ ω ψ hp _ hr hsurj hζ hα htame hact hψ hprim
    exact W15g_p6 p n k r χ_tame χ_cyc act α ζ ω ψ hp hr hsurj hζ hα htame hact hψ hprim
