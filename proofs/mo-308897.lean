import OMAStatements.S_mo_308897

namespace OMA.S_mo_308897

private lemma perm_fin2_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  by_cases h0 : σ 0 = 0
  · left
    ext i
    match i with
    | ⟨0, _⟩ => exact congrArg Fin.val h0
    | ⟨1, _⟩ =>
      have h1 : σ 1 ≠ 0 := by
        intro h1
        have := σ.injective (h1.trans h0.symm)
        exact absurd this (by decide)
      have hlt : (σ 1).val < 2 := (σ 1).isLt
      have hne : (σ 1).val ≠ 0 := fun hv => h1 (Fin.ext hv)
      show (σ 1).val = 1
      omega
  · right
    have h0' : σ 0 = 1 := by
      have hlt : (σ 0).val < 2 := (σ 0).isLt
      have hne : (σ 0).val ≠ 0 := fun hv => h0 (Fin.ext hv)
      exact Fin.ext (by omega)
    ext i
    match i with
    | ⟨0, _⟩ => exact congrArg Fin.val h0'
    | ⟨1, _⟩ =>
      have h1 : σ 1 ≠ 1 := by
        intro h1
        have := σ.injective (h1.trans h0'.symm)
        exact absurd this (by decide)
      have hlt : (σ 1).val < 2 := (σ 1).isLt
      have hne : (σ 1).val ≠ 1 := fun hv => h1 (Fin.ext hv)
      show (σ 1).val = 0
      omega

private lemma swap01_mul_swap01 :
    (Equiv.swap (0 : Fin 2) 1) * (Equiv.swap (0 : Fin 2) 1) = 1 :=
  Equiv.swap_mul_self (0 : Fin 2) 1

private lemma s2Act_one {P E : Type 0} [AddCommGroup P] [Ring E] [StarRing E]
    (x : P × P × E) : s2Act (P := P) (E := E) 1 x = x := by
  simp [s2Act]

private lemma s2Act_swap {P E : Type 0} [AddCommGroup P] [Ring E] [StarRing E]
    (x : P × P × E) : s2Act (P := P) (E := E) (Equiv.swap 0 1) x = (x.2.1, x.1, star x.2.2) := by
  have h : (Equiv.swap (0 : Fin 2) 1) 0 ≠ 0 := by decide
  simp [s2Act, h]

private lemma s2Act_mul {P E : Type 0} [AddCommGroup P] [Ring E] [StarRing E]
    (σ τ : Equiv.Perm (Fin 2)) (x : P × P × E) :
    s2Act (P := P) (E := E) (σ * τ) x = s2Act σ (s2Act τ x) := by
  rcases perm_fin2_cases σ with rfl | rfl <;> rcases perm_fin2_cases τ with rfl | rfl
  · simp [s2Act_one]
  · simp [s2Act_one]
  · simp [s2Act_one]
  · rw [swap01_mul_swap01, s2Act_one, s2Act_swap, s2Act_swap]
    simp [star_star]

private lemma s2Act_add {P E : Type 0} [AddCommGroup P] [Ring E] [StarRing E]
    (σ : Equiv.Perm (Fin 2)) (x y : P × P × E) :
    s2Act (P := P) (E := E) σ (x + y) = s2Act σ x + s2Act σ y := by
  dsimp [s2Act]
  split_ifs
  · rfl
  · simp [star_add]

private lemma mem_s2Invariants_iff {P E : Type 0} [AddCommGroup P] [Ring E] [StarRing E]
    (x : P × P × E) :
    x ∈ s2Invariants P E ↔ x.2.1 = x.1 ∧ star x.2.2 = x.2.2 := by
  constructor
  · intro hx
    have h := hx (Equiv.swap 0 1)
    rw [s2Act_swap] at h
    exact ⟨congrArg Prod.fst h, congrArg (fun p : P × P × E => p.2.2) h⟩
  · rintro ⟨h1, h2⟩ σ
    rcases perm_fin2_cases σ with rfl | rfl
    · exact s2Act_one x
    · rw [s2Act_swap]
      rcases x with ⟨a, b, c⟩
      dsimp at h1 h2
      rw [h1, h2]

private def s2InvariantsEquiv (P E : Type 0) [AddCommGroup P] [Ring E] [StarRing E] :
    s2Invariants P E ≃+ P × selfAdjoint E where
  toFun x :=
    (x.1.1, ⟨x.1.2.2, ((mem_s2Invariants_iff x.1).mp x.2).2⟩)
  invFun y :=
    ⟨picPullback P E y, (mem_s2Invariants_iff (picPullback P E y)).mpr ⟨rfl, y.2.2⟩⟩
  left_inv x := by
    apply Subtype.ext
    rcases x with ⟨⟨a, b, c⟩, hx⟩
    have h := (mem_s2Invariants_iff (a, b, c)).mp hx
    dsimp [picPullback] at h ⊢
    rw [h.1]
  right_inv y := by
    rcases y with ⟨a, ⟨c, hc⟩⟩
    rfl
  map_add' x y := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      rfl

private def mkChar {k : Type 0} [Field k] (ε : kˣ) (hε : ε * ε = 1) :
    Equiv.Perm (Fin 2) →* kˣ where
  toFun σ := if σ 0 = 0 then 1 else ε
  map_one' := by simp
  map_mul' σ τ := by
    rcases perm_fin2_cases σ with rfl | rfl <;> rcases perm_fin2_cases τ with rfl | rfl
    · simp
    · simp
    · simp
    · rw [swap01_mul_swap01]
      have h : (Equiv.swap (0 : Fin 2) 1) 0 ≠ 0 := by decide
      simp [h, hε]

private lemma star_invOf_two {E : Type 0} [Ring E] [StarRing E] [Invertible (2 : E)] :
    star (⅟(2 : E)) = ⅟(2 : E) := by
  have h2 : star (2 : E) = (2 : E) := by
    rw [show (2 : E) = 1 + 1 from one_add_one_eq_two.symm, star_add, star_one]
  have hmul : star (⅟(2 : E)) * (2 : E) = 1 := by
    calc
      star (⅟(2 : E)) * (2 : E) = star (⅟(2 : E)) * star (2 : E) := by rw [h2]
      _ = star ((2 : E) * ⅟(2 : E)) := (star_mul (2 : E) (⅟(2 : E))).symm
      _ = star (1 : E) := by rw [mul_invOf_self]
      _ = 1 := star_one E
  calc
    star (⅟(2 : E)) = star (⅟(2 : E)) * ((2 : E) * ⅟(2 : E)) := by rw [mul_invOf_self, mul_one]
    _ = (star (⅟(2 : E)) * (2 : E)) * ⅟(2 : E) := by rw [mul_assoc]
    _ = ⅟(2 : E) := by rw [hmul, one_mul]

end OMA.S_mo_308897

theorem OMA.solution : type_of% @OMA.S_mo_308897.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P E _ _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro σ τ x
      exact OMA.S_mo_308897.s2Act_mul σ τ x
    · intro x
      exact OMA.S_mo_308897.s2Act_one x
    · intro σ x y
      exact OMA.S_mo_308897.s2Act_add σ x y
    · exact ⟨OMA.S_mo_308897.s2InvariantsEquiv P E⟩
  · intro P E _ _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨a₁, ⟨c₁, hc₁⟩⟩ ⟨a₂, ⟨c₂, hc₂⟩⟩ h
      simp only [OMA.S_mo_308897.picPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Prod.mk.injEq] at h
      exact Prod.ext h.1 (Subtype.ext h.2.2)
    · ext x
      simp only [Set.mem_range, SetLike.mem_coe, OMA.S_mo_308897.mem_s2Invariants_iff]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨rfl, y.2.2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨(x.1, ⟨x.2.2, h2⟩), ?_⟩
        rcases x with ⟨a, b, c⟩
        dsimp [OMA.S_mo_308897.picPullback] at h1 ⊢
        rw [h1]
    · intro y
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change y.2.1 + star y.2.1 = y.2.1 + y.2.1
        rw [y.2.2.star_eq]
    · intro x
      rw [OMA.S_mo_308897.s2Act_swap]
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · exact add_comm x.1 x.2.1
        · rfl
  · intro k _ h2
    constructor
    · refine ⟨1, OMA.S_mo_308897.mkChar (-1 : kˣ) (by simp), ?_⟩
      intro heq
      have hval := congrArg (fun f : Equiv.Perm (Fin 2) →* kˣ => (f (Equiv.swap 0 1) : k)) heq
      have hswap : (Equiv.swap (0 : Fin 2) 1) 0 ≠ 0 := by decide
      simp [OMA.S_mo_308897.mkChar, hswap] at hval
      apply h2
      have hadd : (1 : k) + 1 = 0 := by
        calc
          (1 : k) + 1 = -1 + 1 := by rw [← hval]
          _ = 0 := neg_add_cancel 1
      rwa [one_add_one_eq_two] at hadd
    · intro ε hε
      refine ⟨OMA.S_mo_308897.mkChar ε hε, ?_, ?_⟩
      · have hswap : (Equiv.swap (0 : Fin 2) 1) 0 ≠ 0 := by decide
        simp [OMA.S_mo_308897.mkChar, hswap, hε]
      · intro χ hχ
        ext σ
        rcases OMA.S_mo_308897.perm_fin2_cases σ with rfl | rfl
        · simp
        · have hswap : (Equiv.swap (0 : Fin 2) 1) 0 ≠ 0 := by decide
          have h1 : χ (Equiv.swap 0 1) = ε := by
            calc
              χ (Equiv.swap 0 1) = χ (Equiv.swap 0 1) * (ε * ε) := by rw [hε, mul_one]
              _ = (χ (Equiv.swap 0 1) * ε) * ε := by rw [mul_assoc]
              _ = ε := by rw [hχ, one_mul]
          simp [OMA.S_mo_308897.mkChar, hswap, h1]
  · intro E _ _ _ φ
    have h2star : star (⅟(2 : E)) = ⅟(2 : E) := OMA.S_mo_308897.star_invOf_two
    have hcomm : ⅟(2 : E) * (φ + star φ) = (φ + star φ) * ⅟(2 : E) := by
      have h2c : (2 : E) * (φ + star φ) = (φ + star φ) * (2 : E) := by
        rw [two_mul, mul_two]
      calc
        ⅟(2 : E) * (φ + star φ)
            = ⅟(2 : E) * ((φ + star φ) * (2 : E)) * ⅟(2 : E) := by
                rw [mul_assoc, mul_assoc, mul_invOf_self, mul_one]
        _ = ⅟(2 : E) * ((2 : E) * (φ + star φ)) * ⅟(2 : E) := by rw [h2c]
        _ = (φ + star φ) * ⅟(2 : E) := by rw [← mul_assoc, invOf_mul_self, one_mul]
    have hcomm_sub : ⅟(2 : E) * (φ - star φ) = (φ - star φ) * ⅟(2 : E) := by
      have h2c : (2 : E) * (φ - star φ) = (φ - star φ) * (2 : E) := by
        rw [two_mul, mul_two]
      calc
        ⅟(2 : E) * (φ - star φ)
            = ⅟(2 : E) * ((φ - star φ) * (2 : E)) * ⅟(2 : E) := by
                rw [mul_assoc, mul_assoc, mul_invOf_self, mul_one]
        _ = ⅟(2 : E) * ((2 : E) * (φ - star φ)) * ⅟(2 : E) := by rw [h2c]
        _ = (φ - star φ) * ⅟(2 : E) := by rw [← mul_assoc, invOf_mul_self, one_mul]
    let s : selfAdjoint E := ⟨⅟(2 : E) * (φ + star φ), by
      change star (⅟(2 : E) * (φ + star φ)) = ⅟(2 : E) * (φ + star φ)
      rw [star_mul, star_add, star_star, h2star, add_comm, hcomm]⟩
    let k : skewAdjoint E := ⟨⅟(2 : E) * (φ - star φ), by
      change star (⅟(2 : E) * (φ - star φ)) = -(⅟(2 : E) * (φ - star φ))
      rw [star_mul, star_sub, star_star, h2star, ← neg_sub φ (star φ), neg_mul, hcomm_sub]⟩
    refine ⟨(s, k), ?_, ?_⟩
    · change ⅟(2 : E) * (φ + star φ) + ⅟(2 : E) * (φ - star φ) = φ
      rw [← mul_add]
      have hsum : (φ + star φ) + (φ - star φ) = (2 : E) * φ := by
        rw [two_mul, sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero]
      rw [hsum, ← mul_assoc, invOf_mul_self, one_mul]
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
      dsimp at hab
      have hstar : star φ = a - b := by
        rw [← hab, star_add, ha.star_eq, hb, sub_eq_add_neg]
      have ha_eq : a = ⅟(2 : E) * (φ + star φ) := by
        have h2a : (2 : E) * a = φ + star φ := by
          rw [two_mul, hstar, ← hab, sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero]
        calc
          a = ⅟(2 : E) * ((2 : E) * a) := by rw [← mul_assoc, invOf_mul_self, one_mul]
          _ = ⅟(2 : E) * (φ + star φ) := by rw [h2a]
      have hb_eq : b = ⅟(2 : E) * (φ - star φ) := by
        have h2b : (2 : E) * b = φ - star φ := by
          rw [two_mul, hstar, ← hab, sub_eq_add_neg, neg_sub, sub_eq_add_neg,
            add_comm b (-a), add_add_add_comm, add_neg_cancel, zero_add]
        calc
          b = ⅟(2 : E) * ((2 : E) * b) := by rw [← mul_assoc, invOf_mul_self, one_mul]
          _ = ⅟(2 : E) * (φ - star φ) := by rw [h2b]
      exact Prod.ext (Subtype.ext ha_eq) (Subtype.ext hb_eq)
