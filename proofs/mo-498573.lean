import OMAStatements.S_mo_498573

namespace OMA.S_mo_498573.Sol5

theorem sep {X : Type} [AddCommGroup X] [Finite X] (n : ℕ) [NeZero n]
    (hX : ∀ x : X, n • x = 0) (x : X) (hx : x ≠ 0) : ∃ φ : X →+ ZMod n, φ x ≠ 0 := by
  classical
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.2 hx
  have hζ := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have hpow : ∀ y, (ψ y) ^ n = 1 := fun y => by
    rw [← AddChar.map_nsmul_eq_pow, hX, AddChar.map_zero_eq_one]
  choose i hi hiζ using fun y => hζ.eq_pow_of_pow_eq_one (hpow y)
  refine ⟨{ toFun := fun y => (i y : ZMod n), map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · have := hiζ 0
    rw [AddChar.map_zero_eq_one] at this
    exact (ZMod.natCast_eq_zero_iff _ _).2 ((hζ.pow_eq_one_iff_dvd _).1 this)
  · intro a b
    show ((i (a+b) : ℕ) : ZMod n) = (i a : ZMod n) + (i b : ZMod n)
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
    have h : Complex.exp (2 * Real.pi * Complex.I / n) ^ (i (a+b)) =
        Complex.exp (2 * Real.pi * Complex.I / n) ^ (i a + i b) := by
      rw [pow_add, hiζ, hiζ, hiζ, AddChar.map_add_eq_mul]
    have h' : Complex.exp (2 * Real.pi * Complex.I / n) ^ (i a + i b) =
        Complex.exp (2 * Real.pi * Complex.I / n) ^ ((i a + i b) % n) := by
      conv_lhs => rw [← Nat.mod_add_div (i a + i b) n, pow_add, pow_mul, hζ.pow_eq_one, one_pow,
        mul_one]
    have := hζ.pow_inj (hi _) (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))) (h.trans h')
    unfold Nat.ModEq
    rw [this, Nat.mod_mod]
  · intro h
    apply hψ
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
    rw [← hiζ x]
    exact (hζ.pow_eq_one_iff_dvd _).2 ((ZMod.natCast_eq_zero_iff _ _).1 h)

theorem cardle {Y : Type} [AddCommGroup Y] [Finite Y] (n : ℕ) [NeZero n] :
    Nat.card (Y →+ ZMod n) ≤ Nat.card Y := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  let f : (Y →+ ZMod n) → AddChar Y ℂ := fun φ =>
    Circle.coeHom.compAddChar (ZMod.toCircle.compAddMonoidHom φ)
  have hf : Function.Injective f := by
    intro φ ψ h
    ext y
    have := DFunLike.congr_fun h y
    simp only [f, MonoidHom.compAddChar_apply] at this
    exact ZMod.injective_toCircle (Subtype.ext this)
  calc Nat.card (Y →+ ZMod n) ≤ Nat.card (AddChar Y ℂ) := Nat.card_le_card_of_injective f hf
    _ = Nat.card Y := by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]

theorem finHom (Y : Type) [AddCommGroup Y] [Finite Y] (n : ℕ) [NeZero n] :
    Finite (Y →+ ZMod n) := Finite.of_injective _ DFunLike.coe_injective

theorem evbij (G : Type) [AddCommGroup G] [Finite G] (n : ℕ) [NeZero n] :
    Function.Bijective (evalModN G n) := by
  have tors : ∀ x : ModN G n, n • x = 0 := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H g =>
      rw [← QuotientAddGroup.mk_nsmul]
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨g, rfl⟩
  have : Finite (ModN G n) := inferInstance
  have h1 := finHom G n
  have h2 := finHom (G →+ ZMod n) n
  have h3 := finHom (ModN G n) n
  have inj : Function.Injective (evalModN G n) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    intro z hz
    by_contra hne
    obtain ⟨φ, hφ⟩ := sep n tors z hne
    apply hφ
    induction z using QuotientAddGroup.induction_on with
    | H g =>
      have := DFunLike.congr_fun hz (φ.comp (QuotientAddGroup.mk' _))
      simpa [evalModN] using this
  refine inj.bijective_of_nat_card_le ?_
  have hres : Nat.card (G →+ ZMod n) ≤ Nat.card (ModN G n →+ ZMod n) := by
    refine Nat.card_le_card_of_injective (fun χ => QuotientAddGroup.lift _ χ ?_) ?_
    · rintro _ ⟨x, rfl⟩
      simp [map_nsmul]
    · intro χ1 χ2 h
      ext g
      have := DFunLike.congr_fun h (QuotientAddGroup.mk g)
      simpa using this
  calc Nat.card ((G →+ ZMod n) →+ ZMod n) ≤ Nat.card (G →+ ZMod n) := cardle n
    _ ≤ Nat.card (ModN G n →+ ZMod n) := hres
    _ ≤ Nat.card (ModN G n) := cardle n

end OMA.S_mo_498573.Sol5

open OMA.S_mo_498573.Sol5 in
theorem OMA.solution : type_of% @OMA.S_mo_498573.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A E B _ _ _ n q d h1 h2 h3
    let qbar : OMA.S_mo_498573.ModN A n →+ E :=
      QuotientAddGroup.lift _ q (by
        intro a ha
        obtain ⟨x, rfl⟩ := ha
        exact (h1 _).2 ⟨x, rfl⟩)
    have inj : Function.Injective qbar := by
      refine (injective_iff_map_eq_zero _).2 ?_
      intro z hz
      induction z using QuotientAddGroup.induction_on with
      | H a =>
        obtain ⟨x, rfl⟩ := (h1 a).1 hz
        exact (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩
    refine ⟨qbar, inj, ?_, fun b hb => (h3 b).1 hb, ?_⟩
    · ext e
      constructor
      · rintro ⟨z, rfl⟩
        induction z using QuotientAddGroup.induction_on with
        | H a => exact (h2 _).2 ⟨a, rfl⟩
      · intro he
        obtain ⟨a, rfl⟩ := (h2 e).1 he
        exact ⟨QuotientAddGroup.mk a, rfl⟩
    · intro hB
      refine ⟨inj, fun e => ?_⟩
      have : d e = 0 := hB _ ((h3 (d e)).2 ⟨e, rfl⟩)
      obtain ⟨a, rfl⟩ := (h2 e).1 this
      exact ⟨QuotientAddGroup.mk a, rfl⟩
  · intro G _ _ n _
    exact evbij G n
  · intro A G _ _ _ n _ r
    refine ⟨fun a χ => rfl, fun χ a => rfl, ?_⟩
    rw [AddMonoidHom.coe_comp]
    exact (evbij G n).of_comp_iff' _
