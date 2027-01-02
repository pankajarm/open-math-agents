import OMAStatements.S_mo_158312_c2

namespace OMA.S_mo_158312_c2.Proof

open Classical

/-! ### Section 1: Generic `AdicCompletion` representative lemmas -/

private noncomputable def adicRep {R : Type*} [CommRing R] (I : Ideal R)
    (a : AdicCompletion I R) (n : ℕ) : R :=
  Quotient.out (AdicCompletion.evalₐ I n a)

private lemma mk_adicRep {R : Type*} [CommRing R] (I : Ideal R)
    (a : AdicCompletion I R) (n : ℕ) :
    Ideal.Quotient.mk (I ^ n) (adicRep I a n) = AdicCompletion.evalₐ I n a :=
  Quotient.out_eq (AdicCompletion.evalₐ I n a)

private lemma mk_adicRep_le {R : Type*} [CommRing R] (I : Ideal R)
    (a : AdicCompletion I R) {m n : ℕ} (hmn : m ≤ n) :
    Ideal.Quotient.mk (I ^ m) (adicRep I a n) = AdicCompletion.evalₐ I m a := by
  have hpow : I ^ n ≤ I ^ m := Ideal.pow_le_pow_right hmn
  have hfac : Ideal.Quotient.factor hpow (AdicCompletion.evalₐ I n a) =
      AdicCompletion.evalₐ I m a := by
    have htr := a.property hmn
    have hm_eq : (I ^ m • ⊤ : Ideal R) = I ^ m := by ext x; simp
    have hn_eq : (I ^ n • ⊤ : Ideal R) = I ^ n := by ext x; simp
    apply (Ideal.quotientEquivAlgOfEq R hm_eq).symm.injective
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (a.val n)
    have hL : (Ideal.quotientEquivAlgOfEq R hm_eq).symm
        (Ideal.Quotient.factor hpow (AdicCompletion.evalₐ I n a)) =
        Ideal.Quotient.mk (I ^ m • ⊤) r := by
      simp only [AdicCompletion.evalₐ, AlgHom.coe_comp, Function.comp_apply]
      change (Ideal.quotientEquivAlgOfEq R hm_eq).symm
        (Ideal.Quotient.factor hpow
          (Ideal.quotientEquivAlgOfEq R hn_eq (a.val n))) = _
      rw [← hr]
      rfl
    have hR : (Ideal.quotientEquivAlgOfEq R hm_eq).symm
        (AdicCompletion.evalₐ I m a) = a.val m := by
      simp only [AdicCompletion.evalₐ, AlgHom.coe_comp, Function.comp_apply]
      exact (Ideal.quotientEquivAlgOfEq R hm_eq).symm_apply_apply _
    rw [hL, hR, ← htr, ← hr]
    rfl
  rw [← hfac, ← mk_adicRep I a n]
  rfl

private def mkAdic {R : Type*} [CommRing R] (I : Ideal R)
    (g : ℕ → R) (hcompat : ∀ {m n : ℕ}, m ≤ n → g n - g m ∈ I ^ m) :
    AdicCompletion I R :=
  ⟨fun n => Ideal.Quotient.mk (I ^ n • ⊤) (g n), by
    intro m n hmn
    change Ideal.Quotient.mk (I ^ m • ⊤) (g n) = Ideal.Quotient.mk (I ^ m • ⊤) (g m)
    rw [Ideal.Quotient.eq]
    simpa using hcompat hmn⟩

private lemma evalₐ_mkAdic {R : Type*} [CommRing R] (I : Ideal R)
    (g : ℕ → R) (hcompat : ∀ {m n : ℕ}, m ≤ n → g n - g m ∈ I ^ m) (n : ℕ) :
    AdicCompletion.evalₐ I n (mkAdic I g hcompat) =
      Ideal.Quotient.mk (I ^ n) (g n) := rfl

/-! ### Section 2: `AddMonoidAlgebra k (Fin d → ℤ)` is an integral domain -/

private lemma lex_add_lt_add_right {d : ℕ} {a b : Lex (Fin d → ℤ)} (h : a < b)
    (c : Lex (Fin d → ℤ)) : toLex (ofLex a + ofLex c) < toLex (ofLex b + ofLex c) := by
  obtain ⟨i, hi_eq, hi_lt⟩ := h
  refine ⟨i, fun j hj => ?_, ?_⟩
  · change ofLex a j + ofLex c j = ofLex b j + ofLex c j
    have hj_eq : ofLex a j = ofLex b j := hi_eq j hj
    rw [hj_eq]
  · change ofLex a i + ofLex c i < ofLex b i + ofLex c i
    have hi_lt' : ofLex a i < ofLex b i := hi_lt
    omega

private lemma lex_add_le_add {d : ℕ} {a₁ a₂ b₁ b₂ : Lex (Fin d → ℤ)}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    toLex (ofLex a₁ + ofLex b₁) ≤ toLex (ofLex a₂ + ofLex b₂) := by
  rcases eq_or_lt_of_le ha with rfl | hlt_a
  · rcases eq_or_lt_of_le hb with rfl | hlt_b
    · exact le_rfl
    · have h1 := lex_add_lt_add_right hlt_b a₁
      rw [add_comm (ofLex b₁), add_comm (ofLex b₂)] at h1
      exact le_of_lt h1
  · have h1 := lex_add_lt_add_right hlt_a b₁
    rcases eq_or_lt_of_le hb with rfl | hlt_b
    · exact le_of_lt h1
    · have h2 := lex_add_lt_add_right hlt_b a₂
      rw [add_comm (ofLex b₁), add_comm (ofLex b₂)] at h2
      exact le_of_lt (h1.trans h2)

private lemma lex_add_lt_of_lt_of_le {d : ℕ} {a₁ a₂ b₁ b₂ : Lex (Fin d → ℤ)}
    (ha : a₁ < a₂) (hb : b₁ ≤ b₂) :
    toLex (ofLex a₁ + ofLex b₁) < toLex (ofLex a₂ + ofLex b₂) := by
  have h1 := lex_add_lt_add_right ha b₁
  rcases eq_or_lt_of_le hb with rfl | hlt_b
  · exact h1
  · have h2 := lex_add_lt_add_right hlt_b a₂
    rw [add_comm (ofLex b₁), add_comm (ofLex b₂)] at h2
    exact h1.trans h2

private lemma isDomain_laurent (k : Type*) [CommRing k] [IsDomain k] (d : ℕ) :
    IsDomain (AddMonoidAlgebra k (Fin d → ℤ)) := by
  have hnd : NoZeroDivisors (AddMonoidAlgebra k (Fin d → ℤ)) := by
    refine ⟨fun {f g} hfg => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨hf, hg⟩ := hne
    have hf' : f.coeff ≠ 0 := fun h => hf (AddMonoidAlgebra.ext (h.trans AddMonoidAlgebra.coeff_zero.symm))
    have hg' : g.coeff ≠ 0 := fun h => hg (AddMonoidAlgebra.ext (h.trans AddMonoidAlgebra.coeff_zero.symm))
    have hfs : (f.coeff.support.image toLex).Nonempty :=
      Finset.image_nonempty.mpr (Finsupp.support_nonempty_iff.mpr hf')
    have hgs : (g.coeff.support.image toLex).Nonempty :=
      Finset.image_nonempty.mpr (Finsupp.support_nonempty_iff.mpr hg')
    let m₁L : Lex (Fin d → ℤ) := (f.coeff.support.image toLex).max' hfs
    let m₂L : Lex (Fin d → ℤ) := (g.coeff.support.image toLex).max' hgs
    let m₁ : Fin d → ℤ := ofLex m₁L
    let m₂ : Fin d → ℤ := ofLex m₂L
    have hm₁_mem : m₁ ∈ f.coeff.support := by
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (Finset.max'_mem _ hfs)
      have : x = m₁ := by rw [← ofLex_toLex x, hxe]
      rwa [← this]
    have hm₂_mem : m₂ ∈ g.coeff.support := by
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (Finset.max'_mem _ hgs)
      have : x = m₂ := by rw [← ofLex_toLex x, hxe]
      rwa [← this]
    have hm₁_max : ∀ a ∈ f.coeff.support, toLex a ≤ m₁L := fun a ha =>
      Finset.le_max' _ (toLex a) (Finset.mem_image_of_mem toLex ha)
    have hm₂_max : ∀ b ∈ g.coeff.support, toLex b ≤ m₂L := fun b hb =>
      Finset.le_max' _ (toLex b) (Finset.mem_image_of_mem toLex hb)
    have hcoeff : (f * g).coeff (m₁ + m₂) = f.coeff m₁ * g.coeff m₂ := by
      rw [AddMonoidAlgebra.coeff_mul]
      rw [Finsupp.sum, Finset.sum_eq_single m₁]
      · rw [Finsupp.sum, Finset.sum_eq_single m₂]
        · simp
        · intro b hb hne_b
          rw [if_neg]
          intro heq
          exact hne_b (add_left_cancel heq)
        · intro h; exact absurd hm₂_mem h
      · intro a ha hne_a
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [if_neg]
        intro heq
        have ha_lt : toLex a < m₁L := lt_of_le_of_ne (hm₁_max a ha) fun h =>
          hne_a (by rw [← ofLex_toLex a, h])
        have hlt := lex_add_lt_of_lt_of_le ha_lt (hm₂_max b hb)
        rw [ofLex_toLex, ofLex_toLex, heq] at hlt
        exact lt_irrefl _ hlt
      · intro h; exact absurd hm₁_mem h
    have hzero : (f * g).coeff (m₁ + m₂) = 0 := by rw [hfg, AddMonoidAlgebra.coeff_zero]; rfl
    rw [hzero] at hcoeff
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hm₁_mem)
      (Finsupp.mem_support_iff.mp hm₂_mem) hcoeff.symm
  have hnt : Nontrivial (AddMonoidAlgebra k (Fin d → ℤ)) :=
    ⟨⟨AddMonoidAlgebra.single 0 1, 0, fun h => by
      have h0 := congrArg (fun p : AddMonoidAlgebra k (Fin d → ℤ) => p.coeff 0) h
      simp only [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero,
        Finsupp.single_eq_same, Finsupp.zero_apply] at h0
      exact one_ne_zero h0⟩⟩
  exact NoZeroDivisors.to_isDomain _

/-! ### Section 3: Part (ii) — General affine toric theorem -/

private noncomputable def coneMap {d r : ℕ} (v : Fin r → (Fin d → ℤ)) :
    dualConeMonoid v →+ (Fin r →₀ ℕ) where
  toFun m := Finsupp.equivFunOnFinite.symm fun j => (latticeDot m.1 (v j)).toNat
  map_zero' := by
    ext j
    simp [latticeDot]
  map_add' m₁ m₂ := by
    ext j
    have hadd : latticeDot (m₁.1 + m₂.1) (v j) = latticeDot m₁.1 (v j) + latticeDot m₂.1 (v j) := by
      simp only [latticeDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    change (latticeDot (m₁.1 + m₂.1) (v j)).toNat =
      (latticeDot m₁.1 (v j)).toNat + (latticeDot m₂.1 (v j)).toNat
    rw [hadd]
    exact Int.toNat_add (m₁.2 j) (m₂.2 j)

private lemma coneMap_apply {d r : ℕ} (v : Fin r → (Fin d → ℤ)) (m : dualConeMonoid v) (j : Fin r) :
    coneMap v m j = (latticeDot m.1 (v j)).toNat := rfl

private noncomputable def minVal {r : ℕ} (hr : 0 < r) (e : Fin r →₀ ℕ) : ℕ :=
  (Finset.univ.image e).min' (Finset.image_nonempty.mpr ⟨⟨0, hr⟩, Finset.mem_univ _⟩)

private lemma minVal_le {r : ℕ} (hr : 0 < r) (e : Fin r →₀ ℕ) (j : Fin r) :
    minVal hr e ≤ e j :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem e (Finset.mem_univ j))

private lemma le_minVal_iff {r : ℕ} (hr : 0 < r) (e : Fin r →₀ ℕ) (n : ℕ) :
    n ≤ minVal hr e ↔ ∀ j : Fin r, n ≤ e j := by
  constructor
  · intro h j; exact h.trans (minVal_le hr e j)
  · intro h
    refine Finset.le_min' _ _ _ ?_
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact h j

private lemma minVal_mono {r : ℕ} (hr : 0 < r) {e₁ e₂ : Fin r →₀ ℕ}
    (h : ∀ j : Fin r, e₁ j ≤ e₂ j) : minVal hr e₁ ≤ minVal hr e₂ :=
  (le_minVal_iff hr e₂ _).mpr fun j => (minVal_le hr e₁ j).trans (h j)

private lemma coeff_eq_zero_of_mem_toric_pow {k : Type*} [CommRing k] {d r : ℕ} (hr : 0 < r)
    (v : Fin r → (Fin d → ℤ)) :
    ∀ (n : ℕ) (p : AddMonoidAlgebra k (dualConeMonoid v)),
      p ∈ toricBoundaryIdeal k v ^ n →
      ∀ m : dualConeMonoid v, minVal hr (coneMap v m) < n → p.coeff m = 0 := by
  intro n
  induction n with
  | zero => intro p _ m hm; omega
  | succ n ih =>
    intro p hp
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro a ha b hb
      refine Submodule.span_induction (p := fun b _ =>
        ∀ m : dualConeMonoid v, minVal hr (coneMap v m) < n + 1 → (a * b).coeff m = 0) ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨u, hu_pos, rfl⟩ m hm
        rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum]
        refine Finset.sum_eq_zero fun m' _ => ?_
        rw [Finsupp.sum_single_index (by simp)]
        split_ifs with heq
        · have hlt : minVal hr (coneMap v m') < n := by
            have hle : minVal hr (coneMap v m') + 1 ≤ minVal hr (coneMap v m) := by
              rw [le_minVal_iff]
              intro j
              rw [← heq, map_add, Finsupp.add_apply]
              have h1 : minVal hr (coneMap v m') ≤ coneMap v m' j := minVal_le hr _ j
              have h2 : 1 ≤ coneMap v u j := by
                rw [coneMap_apply]
                have := hu_pos j
                omega
              omega
            omega
          rw [ih a ha m' hlt, zero_mul]
        · rfl
      · intro m _; rw [mul_zero, AddMonoidAlgebra.coeff_zero]; rfl
      · intro x y _ _ ihx ihy m hm
        rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihx m hm, ihy m hm, add_zero]
      · intro c x _ ihx m hm
        rw [smul_eq_mul, mul_left_comm]
        rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
        refine Finset.sum_eq_zero fun m₁ _ => ?_
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun m₂ _ => ?_
        split_ifs with heq
        · have hle : minVal hr (coneMap v m₂) ≤ minVal hr (coneMap v m) := by
            apply minVal_mono hr
            intro j
            rw [← heq, map_add, Finsupp.add_apply]
            omega
          rw [ihx m₂ (lt_of_le_of_lt hle hm), mul_zero]
        · rfl
    · intro x y ihx ihy m hm
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihx m hm, ihy m hm, add_zero]

private lemma mem_toric_pow_of_minVal_ge {k : Type*} [CommRing k] {d r : ℕ} (hr : 0 < r)
    (v : Fin r → (Fin d → ℤ)) (u₀ : dualConeMonoid v)
    (hu₀ : ∀ j : Fin r, 0 < latticeDot u₀.1 (v j))
    (C : ℕ) (hC : ∀ j : Fin r, coneMap v u₀ j ≤ C)
    (n : ℕ) (p : AddMonoidAlgebra k (dualConeMonoid v))
    (hp : ∀ m ∈ p.coeff.support, C * n ≤ minVal hr (coneMap v m)) :
    p ∈ toricBoundaryIdeal k v ^ n := by
  have hsingle : ∀ m : dualConeMonoid v, C * n ≤ minVal hr (coneMap v m) →
      AddMonoidAlgebra.single m (1 : k) ∈ toricBoundaryIdeal k v ^ n := by
    intro m hm
    let s_val : Fin d → ℤ := fun i => m.1 i - (n : ℤ) * u₀.1 i
    have hs_mem : s_val ∈ dualConeMonoid v := by
      intro j
      have hdot : latticeDot s_val (v j) = latticeDot m.1 (v j) - (n : ℤ) * latticeDot u₀.1 (v j) := by
        simp only [latticeDot, s_val, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hdot]
      have h1 : C * n ≤ (latticeDot m.1 (v j)).toNat := (le_minVal_iff hr _ _).mp hm j
      have h2 : (latticeDot u₀.1 (v j)).toNat ≤ C := hC j
      have h3 : 0 ≤ latticeDot m.1 (v j) := m.2 j
      have h4 : 0 ≤ latticeDot u₀.1 (v j) := u₀.2 j
      have h1' : (C * n : ℤ) ≤ latticeDot m.1 (v j) := by omega
      have h2' : latticeDot u₀.1 (v j) ≤ (C : ℤ) := by omega
      nlinarith
    let s : dualConeMonoid v := ⟨s_val, hs_mem⟩
    have hm_eq : m = n • u₀ + s := by
      apply Subtype.ext
      ext i
      change m.1 i = (n : ℤ) * u₀.1 i + (m.1 i - (n : ℤ) * u₀.1 i)
      ring
    have hu₀_mem : AddMonoidAlgebra.single u₀ (1 : k) ∈ toricBoundaryIdeal k v :=
      Ideal.subset_span ⟨u₀, hu₀, rfl⟩
    have hpow_mem : (AddMonoidAlgebra.single u₀ (1 : k)) ^ n ∈ toricBoundaryIdeal k v ^ n :=
      Ideal.pow_mem_pow hu₀_mem n
    have hpow_eq : ∀ t : ℕ, (AddMonoidAlgebra.single u₀ (1 : k)) ^ t = AddMonoidAlgebra.single (t • u₀) (1 : k) := by
      intro t
      induction t with
      | zero => simp [AddMonoidAlgebra.one_def]
      | succ t ih =>
        rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
    rw [hm_eq, ← mul_one (1 : k), ← AddMonoidAlgebra.single_mul_single, ← hpow_eq n]
    exact Ideal.mul_mem_right _ _ hpow_mem
  have hsum : p = ∑ m ∈ p.coeff.support, p.coeff m • AddMonoidAlgebra.single m (1 : k) := by
    apply AddMonoidAlgebra.ext
    ext m
    simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases hm : m ∈ p.coeff.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro a _ hne; simp [hne]
      · intro h; exact absurd hm h
    · rw [Finset.sum_eq_zero]
      · exact Finsupp.notMem_support_iff.mp hm
      · intro a ha
        have hne : a ≠ m := fun h => hm (h ▸ ha)
        simp [hne]
  rw [hsum]
  exact Submodule.sum_mem _ fun m hm =>
    Ideal.mul_mem_left _ (AddMonoidAlgebra.single 0 (p.coeff m)) (hsingle m (hp m hm)) |> fun h => by
      have heq : p.coeff m • AddMonoidAlgebra.single m (1 : k) =
          AddMonoidAlgebra.single 0 (p.coeff m) * AddMonoidAlgebra.single m (1 : k) := by
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        apply AddMonoidAlgebra.ext
        ext a
        simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      rwa [heq]

private noncomputable def toricSlice {k : Type*} [CommRing k] {d r : ℕ}
    (v : Fin r → (Fin d → ℤ)) (p : AddMonoidAlgebra k (dualConeMonoid v)) (e : Fin r →₀ ℕ) :
    AddMonoidAlgebra k (Fin d → ℤ) :=
  ∑ m ∈ p.coeff.support.filter (fun m => coneMap v m = e), AddMonoidAlgebra.single m.1 (p.coeff m)

private lemma toricSlice_apply {k : Type*} [CommRing k] {d r : ℕ}
    (v : Fin r → (Fin d → ℤ)) (p : AddMonoidAlgebra k (dualConeMonoid v)) (e : Fin r →₀ ℕ)
    (z : Fin d → ℤ) :
    (toricSlice v p e).coeff z =
      if hz : z ∈ dualConeMonoid v then
        if coneMap v ⟨z, hz⟩ = e then p.coeff ⟨z, hz⟩ else 0
      else 0 := by
  unfold toricSlice
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hz : z ∈ dualConeMonoid v
  · rw [dif_pos hz]
    by_cases he : coneMap v ⟨z, hz⟩ = e
    · rw [if_pos he]
      let m₀ : dualConeMonoid v := ⟨z, hz⟩
      by_cases hm₀ : m₀ ∈ p.coeff.support
      · rw [Finset.sum_eq_single m₀]
        · simp [AddMonoidAlgebra.coeff_single, m₀]
        · intro m _ hne
          have hv : m.1 ≠ z := fun hv => hne (Subtype.ext hv)
          simp [AddMonoidAlgebra.coeff_single, hv]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_filter.mpr ⟨hm₀, he⟩)
      · rw [Finset.sum_eq_zero]
        · exact (Finsupp.notMem_support_iff.mp hm₀).symm
        · intro m hm
          have hv : m.1 ≠ z := by
            intro heq
            have hmeq : m = m₀ := Subtype.ext heq
            exact hm₀ (hmeq ▸ (Finset.mem_filter.mp hm).1)
          simp [AddMonoidAlgebra.coeff_single, hv]
    · rw [if_neg he]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hv : m.1 ≠ z := by
        intro hmz
        apply he
        have heq : (⟨z, hz⟩ : dualConeMonoid v) = m := Subtype.ext hmz.symm
        rw [heq]
        exact (Finset.mem_filter.mp hm).2
      simp [AddMonoidAlgebra.coeff_single, hv]
  · rw [dif_neg hz]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hv : m.1 ≠ z := fun hmz => hz (hmz ▸ m.2)
    simp [AddMonoidAlgebra.coeff_single, hv]

private lemma toricSlice_apply_mem {k : Type*} [CommRing k] {d r : ℕ}
    (v : Fin r → (Fin d → ℤ)) (p : AddMonoidAlgebra k (dualConeMonoid v)) (e : Fin r →₀ ℕ)
    (m : dualConeMonoid v) :
    (toricSlice v p e).coeff m.1 = if coneMap v m = e then p.coeff m else 0 := by
  rw [toricSlice_apply, dif_pos m.2]

private lemma toricSlice_eq_of_mk_eq {k : Type*} [CommRing k] {d r : ℕ} (hr : 0 < r)
    (v : Fin r → (Fin d → ℤ)) {n : ℕ} {p q : AddMonoidAlgebra k (dualConeMonoid v)}
    (h : Ideal.Quotient.mk (toricBoundaryIdeal k v ^ n) p =
      Ideal.Quotient.mk (toricBoundaryIdeal k v ^ n) q)
    {e : Fin r →₀ ℕ} (he : minVal hr e < n) :
    toricSlice v p e = toricSlice v q e := by
  have hsub : p - q ∈ toricBoundaryIdeal k v ^ n := Ideal.Quotient.eq.mp h
  apply AddMonoidAlgebra.ext
  ext z
  rw [toricSlice_apply, toricSlice_apply]
  split_ifs with hz hce
  · have h0 := coeff_eq_zero_of_mem_toric_pow hr v n (p - q) hsub ⟨z, hz⟩ (hce.symm ▸ he)
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at h0
    exact h0
  · rfl
  · rfl

private noncomputable def embedToricFun (k : Type*) [CommRing k] {d r : ℕ} (hr : 0 < r)
    (v : Fin r → (Fin d → ℤ))
    (a : AdicCompletion (toricBoundaryIdeal k v) (AddMonoidAlgebra k (dualConeMonoid v))) :
    MvPowerSeries (Fin r) (AddMonoidAlgebra k (Fin d → ℤ)) :=
  fun e => toricSlice v (adicRep (toricBoundaryIdeal k v) a (minVal hr e + 1)) e

private lemma embedToricFun_one (k : Type*) [CommRing k] {d r : ℕ} (hr : 0 < r)
    (v : Fin r → (Fin d → ℤ)) :
    embedToricFun k hr v 1 = 1 := by
  apply MvPowerSeries.ext
  intro e
  apply AddMonoidAlgebra.ext
  ext z
  change (toricSlice v (adicRep (toricBoundaryIdeal k v) 1 (minVal hr e + 1)) e).coeff z =
    (MvPowerSeries.coeff e (1 : MvPowerSeries (Fin r) (AddMonoidAlgebra k (Fin d → ℤ)))).coeff z
  have hmk : Ideal.Quotient.mk (toricBoundaryIdeal k v ^ (minVal hr e + 1))
      (adicRep (toricBoundaryIdeal k v) 1 (minVal hr e + 1)) =
      Ideal.Quotient.mk (toricBoundaryIdeal k v ^ (minVal hr e + 1))
        (1 : AddMonoidAlgebra k (dualConeMonoid v)) := by
    rw [mk_adicRep, _root_.map_one]; rfl
  rw [toricSlice_eq_of_mk_eq hr v hmk (Nat.lt_succ_self _), toricSlice_apply,
    MvPowerSeries.coeff_one]
  by_cases he0 : e = 0
  · subst he0
    simp only [ite_true]
    by_cases hz0 : z = 0
    · subst hz0
      rw [dif_pos (dualConeMonoid v).zero_mem]
      have hcz : coneMap v ⟨0, (dualConeMonoid v).zero_mem⟩ = 0 := map_zero (coneMap v)
      rw [if_pos hcz]
      change ((1 : AddMonoidAlgebra k (dualConeMonoid v)).coeff (0 : dualConeMonoid v)) =
        ((1 : AddMonoidAlgebra k (Fin d → ℤ)).coeff 0)
      simp [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    · split_ifs with hz hce
      · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.one_def,
          AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
        have hne : (0 : dualConeMonoid v) ≠ ⟨z, hz⟩ := fun heq =>
          hz0 (congrArg Subtype.val heq).symm
        simp [hne, Ne.symm hz0]
      · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hz0]
      · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hz0]
  · simp only [he0, ite_false, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hz hce
    · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
      have hne : (0 : dualConeMonoid v) ≠ ⟨z, hz⟩ := by
        intro heq
        apply he0
        rw [← hce, ← heq, map_zero]
      simp [hne]
    · rfl
    · rfl

private lemma embedToricFun_zero (k : Type*) [CommRing k] {d r : ℕ} (hr : 0 < r)
    (v : Fin r → (Fin d → ℤ)) :
    embedToricFun k hr v 0 = 0 := by
  apply MvPowerSeries.ext
  intro e
  change toricSlice v (adicRep (toricBoundaryIdeal k v) 0 (minVal hr e + 1)) e = 0
  have hmk : Ideal.Quotient.mk (toricBoundaryIdeal k v ^ (minVal hr e + 1))
      (adicRep (toricBoundaryIdeal k v) 0 (minVal hr e + 1)) =
      Ideal.Quotient.mk (toricBoundaryIdeal k v ^ (minVal hr e + 1))
        (0 : AddMonoidAlgebra k (dualConeMonoid v)) := by
    rw [mk_adicRep, _root_.map_zero]; rfl
  rw [toricSlice_eq_of_mk_eq hr v hmk (Nat.lt_succ_self _)]
  apply AddMonoidAlgebra.ext
  ext z
  rw [toricSlice_apply]
  split_ifs <;> simp [AddMonoidAlgebra.coeff_zero]

private lemma embedToricFun_add (k : Type*) [CommRing k] {d r : ℕ} (hr : 0 < r)
    (v : Fin r → (Fin d → ℤ))
    (a b : AdicCompletion (toricBoundaryIdeal k v) (AddMonoidAlgebra k (dualConeMonoid v))) :
    embedToricFun k hr v (a + b) = embedToricFun k hr v a + embedToricFun k hr v b := by
  apply MvPowerSeries.ext
  intro e
  apply AddMonoidAlgebra.ext
  ext z
  let I := toricBoundaryIdeal k v
  let n := minVal hr e + 1
  change (toricSlice v (adicRep I (a + b) n) e).coeff z =
    (toricSlice v (adicRep I a n) e + toricSlice v (adicRep I b n) e).coeff z
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hmk : Ideal.Quotient.mk (I ^ n) (adicRep I (a + b) n) =
      Ideal.Quotient.mk (I ^ n) (adicRep I a n + adicRep I b n) := by
    rw [mk_adicRep, map_add, ← mk_adicRep I a n, ← mk_adicRep I b n, map_add]
  rw [toricSlice_eq_of_mk_eq hr v hmk (Nat.lt_succ_self _),
    toricSlice_apply, toricSlice_apply, toricSlice_apply]
  split_ifs <;> simp [AddMonoidAlgebra.coeff_add]

private lemma embedToricFun_mul (k : Type*) [CommRing k] {d r : ℕ} (hr : 0 < r)
    (v : Fin r → (Fin d → ℤ))
    (a b : AdicCompletion (toricBoundaryIdeal k v) (AddMonoidAlgebra k (dualConeMonoid v))) :
    embedToricFun k hr v (a * b) = embedToricFun k hr v a * embedToricFun k hr v b := by
  apply MvPowerSeries.ext
  intro e
  apply AddMonoidAlgebra.ext
  ext z
  let n := minVal hr e + 1
  let I := toricBoundaryIdeal k v
  let p := adicRep I a n
  let q := adicRep I b n
  have hmk : Ideal.Quotient.mk (I ^ n) (adicRep I (a * b) n) = Ideal.Quotient.mk (I ^ n) (p * q) := by
    rw [mk_adicRep, map_mul, ← mk_adicRep I a n, ← mk_adicRep I b n, map_mul]
  rw [MvPowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  change (toricSlice v (adicRep I (a * b) n) e).coeff z =
    ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal e,
      (toricSlice v (adicRep I a (minVal hr uv.1 + 1)) uv.1 *
        toricSlice v (adicRep I b (minVal hr uv.2 + 1)) uv.2).coeff z
  rw [toricSlice_eq_of_mk_eq hr v hmk (Nat.lt_succ_self _)]
  have hslice_eq : ∀ uv ∈ Finset.HasAntidiagonal.antidiagonal e,
      (toricSlice v (adicRep I a (minVal hr uv.1 + 1)) uv.1 *
        toricSlice v (adicRep I b (minVal hr uv.2 + 1)) uv.2).coeff z =
      (toricSlice v p uv.1 * toricSlice v q uv.2).coeff z := by
    intro uv huv
    have huv_add : uv.1 + uv.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    have h1 : minVal hr uv.1 + 1 ≤ n := by
      have := minVal_mono hr (e₁ := uv.1) (e₂ := e) (fun j => by rw [← huv_add]; simp)
      omega
    have h2 : minVal hr uv.2 + 1 ≤ n := by
      have := minVal_mono hr (e₁ := uv.2) (e₂ := e) (fun j => by rw [← huv_add]; simp)
      omega
    have ha_mk : Ideal.Quotient.mk (I ^ (minVal hr uv.1 + 1)) p =
        Ideal.Quotient.mk _ (adicRep I a (minVal hr uv.1 + 1)) := by
      rw [mk_adicRep_le I a h1, mk_adicRep]
    have hb_mk : Ideal.Quotient.mk (I ^ (minVal hr uv.2 + 1)) q =
        Ideal.Quotient.mk _ (adicRep I b (minVal hr uv.2 + 1)) := by
      rw [mk_adicRep_le I b h2, mk_adicRep]
    rw [toricSlice_eq_of_mk_eq hr v ha_mk.symm (Nat.lt_succ_self _),
      toricSlice_eq_of_mk_eq hr v hb_mk.symm (Nat.lt_succ_self _)]
  rw [Finset.sum_congr rfl hslice_eq]
  have hterm : ∀ uv ∈ Finset.HasAntidiagonal.antidiagonal e,
      (toricSlice v p uv.1 * toricSlice v q uv.2).coeff z =
        ∑ m₁ ∈ p.coeff.support.filter (fun m => coneMap v m = uv.1),
          ∑ m₂ ∈ q.coeff.support.filter (fun m => coneMap v m = uv.2),
            if m₁.1 + m₂.1 = z then p.coeff m₁ * q.coeff m₂ else 0 := by
    intro uv _
    unfold toricSlice
    rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm]
  have hcollapse :
      (∑ uv ∈ Finset.HasAntidiagonal.antidiagonal e,
        ∑ m₁ ∈ p.coeff.support.filter (fun m => coneMap v m = uv.1),
          ∑ m₂ ∈ q.coeff.support.filter (fun m => coneMap v m = uv.2),
            if m₁.1 + m₂.1 = z then p.coeff m₁ * q.coeff m₂ else 0) =
      ∑ m₁ ∈ p.coeff.support, ∑ m₂ ∈ q.coeff.support,
        if coneMap v (m₁ + m₂) = e ∧ m₁.1 + m₂.1 = z then p.coeff m₁ * q.coeff m₂ else 0 := by
    calc (∑ uv ∈ Finset.HasAntidiagonal.antidiagonal e,
            ∑ m₁ ∈ p.coeff.support.filter (fun m => coneMap v m = uv.1),
              ∑ m₂ ∈ q.coeff.support.filter (fun m => coneMap v m = uv.2),
                if m₁.1 + m₂.1 = z then p.coeff m₁ * q.coeff m₂ else 0)
        = ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal e,
            ∑ m₁ ∈ p.coeff.support, ∑ m₂ ∈ q.coeff.support,
              if coneMap v m₁ = uv.1 ∧ coneMap v m₂ = uv.2 ∧ m₁.1 + m₂.1 = z
                then p.coeff m₁ * q.coeff m₂ else 0 := by
          refine Finset.sum_congr rfl fun uv _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          split_ifs with h1
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun m₂ _ => ?_
            split_ifs <;> simp_all
          · symm
            refine Finset.sum_eq_zero fun m₂ _ => ?_
            simp [h1]
      _ = ∑ m₁ ∈ p.coeff.support, ∑ m₂ ∈ q.coeff.support,
            ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal e,
              if coneMap v m₁ = uv.1 ∧ coneMap v m₂ = uv.2 ∧ m₁.1 + m₂.1 = z
                then p.coeff m₁ * q.coeff m₂ else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
      _ = ∑ m₁ ∈ p.coeff.support, ∑ m₂ ∈ q.coeff.support,
            if coneMap v (m₁ + m₂) = e ∧ m₁.1 + m₂.1 = z then p.coeff m₁ * q.coeff m₂ else 0 := by
          refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
          by_cases hsum : coneMap v (m₁ + m₂) = e
          · have hmem : (coneMap v m₁, coneMap v m₂) ∈ Finset.HasAntidiagonal.antidiagonal e := by
              rw [Finset.HasAntidiagonal.mem_antidiagonal, ← map_add]; exact hsum
            rw [Finset.sum_eq_single (coneMap v m₁, coneMap v m₂)]
            · simp [hsum]
            · intro uv _ hne
              rw [if_neg]
              rintro ⟨h1, h2, _⟩
              exact hne (Prod.ext h1.symm h2.symm)
            · intro hnot; exact absurd hmem hnot
          · rw [if_neg (fun h => hsum h.1)]
            refine Finset.sum_eq_zero fun uv huv => ?_
            rw [if_neg]
            rintro ⟨h1, h2, _⟩
            apply hsum
            rw [map_add, h1, h2]
            exact Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  rw [hcollapse, toricSlice_apply]
  split_ifs with hz hce
  · rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    by_cases hadd : m₁ + m₂ = ⟨z, hz⟩
    · have hval : m₁.1 + m₂.1 = z := congrArg Subtype.val hadd
      simp [hadd, hval, hce]
    · have hval : m₁.1 + m₂.1 ≠ z := fun h => hadd (Subtype.ext h)
      simp [hadd, hval]
  · symm
    refine Finset.sum_eq_zero fun m₁ _ => Finset.sum_eq_zero fun m₂ _ => ?_
    rw [if_neg]
    rintro ⟨hcone, hval⟩
    apply hce
    have heq : (⟨z, hz⟩ : dualConeMonoid v) = m₁ + m₂ := Subtype.ext hval.symm
    rw [heq]
    exact hcone
  · symm
    refine Finset.sum_eq_zero fun m₁ _ => Finset.sum_eq_zero fun m₂ _ => ?_
    rw [if_neg]
    rintro ⟨_, hval⟩
    exact hz (hval ▸ (m₁ + m₂).2)

private noncomputable def embedToricPS (k : Type*) [CommRing k] {d r : ℕ} (hr : 0 < r)
    (v : Fin r → (Fin d → ℤ)) :
    AdicCompletion (toricBoundaryIdeal k v) (AddMonoidAlgebra k (dualConeMonoid v)) →+*
      MvPowerSeries (Fin r) (AddMonoidAlgebra k (Fin d → ℤ)) where
  toFun := embedToricFun k hr v
  map_one' := embedToricFun_one k hr v
  map_zero' := embedToricFun_zero k hr v
  map_add' := embedToricFun_add k hr v
  map_mul' := embedToricFun_mul k hr v

private lemma embedToricPS_injective (k : Type*) [CommRing k] {d r : ℕ} (hr : 0 < r)
    (v : Fin r → (Fin d → ℤ)) :
    Function.Injective (embedToricPS k hr v) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  let I := toricBoundaryIdeal k v
  by_cases hex : ∃ u₀ : dualConeMonoid v, ∀ j : Fin r, 0 < latticeDot u₀.1 (v j)
  · obtain ⟨u₀, hu₀⟩ := hex
    let C : ℕ := (Finset.univ.image (coneMap v u₀)).max'
      (Finset.image_nonempty.mpr ⟨⟨0, hr⟩, Finset.mem_univ _⟩) + 1
    have hC_ge1 : 1 ≤ C := Nat.succ_le_succ (Nat.zero_le _)
    have hC_bound : ∀ j : Fin r, coneMap v u₀ j ≤ C := fun j =>
      (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).trans (Nat.le_succ _)
    apply AdicCompletion.ext_evalₐ
    intro n
    have hle_n : n ≤ C * n := by nlinarith
    rw [map_zero, ← mk_adicRep_le I a hle_n, Ideal.Quotient.eq_zero_iff_mem]
    refine mem_toric_pow_of_minVal_ge hr v u₀ hu₀ C hC_bound n (adicRep I a (C * n)) ?_
    intro m hm
    by_contra hlt
    push Not at hlt
    have hle : minVal hr (coneMap v m) + 1 ≤ C * n := by omega
    have hmk : Ideal.Quotient.mk (I ^ (minVal hr (coneMap v m) + 1)) (adicRep I a (C * n)) =
        Ideal.Quotient.mk _ (adicRep I a (minVal hr (coneMap v m) + 1)) := by
      rw [mk_adicRep_le I a hle, mk_adicRep]
    have hsl := toricSlice_eq_of_mk_eq hr v hmk (Nat.lt_succ_self _)
    have ha0 : toricSlice v (adicRep I a (minVal hr (coneMap v m) + 1)) (coneMap v m) = 0 :=
      congrArg (fun f => MvPowerSeries.coeff (coneMap v m) f) ha
    rw [ha0] at hsl
    have h0 : (toricSlice v (adicRep I a (C * n)) (coneMap v m)).coeff m.1 = 0 := by
      rw [hsl, AddMonoidAlgebra.coeff_zero]; rfl
    rw [toricSlice_apply_mem, if_pos rfl] at h0
    exact Finsupp.mem_support_iff.mp hm h0
  · -- Empty boundary ideal `I = ⊥`
    have hI_bot : I = ⊥ := by
      have hempty : {x : AddMonoidAlgebra k (dualConeMonoid v) |
          ∃ m : dualConeMonoid v, (∀ j : Fin r, 0 < latticeDot m.1 (v j)) ∧
            x = AddMonoidAlgebra.single m (1 : k)} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨m, hm, _⟩
        exact hex ⟨m, hm⟩
      simp only [I, toricBoundaryIdeal, hempty, Ideal.span_empty]
    apply AdicCompletion.ext_evalₐ
    intro n
    rcases n with _ | n
    · rw [map_zero, ← mk_adicRep I a 0, Ideal.Quotient.eq_zero_iff_mem, pow_zero, Ideal.one_eq_top]
      trivial
    · rw [map_zero, ← mk_adicRep I a (n + 1), Ideal.Quotient.eq_zero_iff_mem]
      have hpow_bot : I ^ (n + 1) = ⊥ := by
        rw [hI_bot, ← Ideal.zero_eq_bot, zero_pow (Nat.succ_ne_zero n), Ideal.zero_eq_bot]
      rw [hpow_bot, Ideal.mem_bot]
      apply AddMonoidAlgebra.ext
      ext m
      set k_ord := minVal hr (coneMap v m) + 1
      have hpow_1 : I ^ 1 = ⊥ := by rw [hI_bot, pow_one]
      have h1 : Ideal.Quotient.mk (I ^ 1) (adicRep I a (n + 1)) =
          Ideal.Quotient.mk (I ^ 1) (adicRep I a k_ord) := by
        rw [mk_adicRep_le I a (Nat.succ_le_succ (Nat.zero_le n)),
          mk_adicRep_le I a (Nat.succ_le_succ (Nat.zero_le _))]
      have hsub : adicRep I a (n + 1) - adicRep I a k_ord ∈ I ^ 1 := Ideal.Quotient.eq.mp h1
      rw [hpow_1, Ideal.mem_bot, sub_eq_zero] at hsub
      rw [hsub]
      have ha0 : toricSlice v (adicRep I a k_ord) (coneMap v m) = 0 :=
        congrArg (fun f => MvPowerSeries.coeff (coneMap v m) f) ha
      have h0 : (toricSlice v (adicRep I a k_ord) (coneMap v m)).coeff m.1 = 0 := by
        rw [ha0, AddMonoidAlgebra.coeff_zero]; rfl
      rw [toricSlice_apply_mem, if_pos rfl] at h0
      rw [AddMonoidAlgebra.coeff_zero]
      exact h0

private theorem part2_toric_domain :
    ∀ (k : Type*) [CommRing k] [IsDomain k] (d r : ℕ), 0 < r →
      ∀ (v : Fin r → (Fin d → ℤ)),
        IsDomain (AdicCompletion (toricBoundaryIdeal k v)
          (AddMonoidAlgebra k (dualConeMonoid v))) := by
  intro k _ _ d r hr v
  have : IsDomain (AddMonoidAlgebra k (Fin d → ℤ)) := isDomain_laurent k d
  have : IsDomain (MvPowerSeries (Fin r) (AddMonoidAlgebra k (Fin d → ℤ))) :=
    NoZeroDivisors.to_isDomain _
  exact (embedToricPS_injective k hr v).isDomain (embedToricPS k hr v)

/-! ### Section 4: Part (i) — Parent statement derived directly from Part (ii) -/

private theorem part1_parent :
    ∀ (k : Type*) [CommRing k] [IsDomain k],
      IsDomain (AdicCompletion
        (Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)})
        (MvPolynomial (Fin 2) k)) := by
  intro k _ _
  let v : Fin 2 → (Fin 2 → ℤ) := ![ ![1, 0], ![0, 1] ]
  let S := dualConeMonoid v
  have hS_iff : ∀ m : Fin 2 → ℤ, m ∈ S ↔ 0 ≤ m 0 ∧ 0 ≤ m 1 := by
    intro m
    constructor
    · intro hm
      have h0 := hm 0
      have h1 := hm 1
      simp only [latticeDot, v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, mul_zero, add_zero, zero_add] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩ j
      fin_cases j <;>
        simp [latticeDot, v, Fin.sum_univ_two, h0, h1]
  -- Explicit `AddEquiv` between `Fin 2 →₀ ℕ` and `S = dualConeMonoid v`.
  let eMon : (Fin 2 →₀ ℕ) ≃+ S :=
    { toFun := fun f => ⟨fun i => (f i : ℤ), (hS_iff _).mpr ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩⟩
      invFun := fun m => Finsupp.equivFunOnFinite.symm fun i => (m.1 i).toNat
      left_inv := fun f => by ext i; simp
      right_inv := fun m => by
        apply Subtype.ext; ext i
        have hm := (hS_iff m.1).mp m.2
        fin_cases i
        · exact Int.toNat_of_nonneg hm.1
        · exact Int.toNat_of_nonneg hm.2
      map_add' := fun f g => by apply Subtype.ext; ext i; simp }
  let eRing : MvPolynomial (Fin 2) k ≃+* AddMonoidAlgebra k S :=
    AddMonoidAlgebra.domCongr k k eMon
  set I₁ : Ideal (MvPolynomial (Fin 2) k) :=
    Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)}
  set I₂ : Ideal (AddMonoidAlgebra k S) := toricBoundaryIdeal k v
  have hmap_I : Ideal.map (eRing : MvPolynomial (Fin 2) k →+* AddMonoidAlgebra k S) I₁ = I₂ := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ rfl
      change eRing (MvPolynomial.X 0 * MvPolynomial.X 1) ∈ I₂
      have hxy : eRing (MvPolynomial.X 0 * MvPolynomial.X 1) =
          AddMonoidAlgebra.single (eMon (Finsupp.single 0 1 + Finsupp.single 1 1)) (1 : k) := by
        have h1 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) =
            AddMonoidAlgebra.single (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) (1 : k) := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]; rfl
        rw [h1]
        exact AddMonoidAlgebra.domCongr_single (R := k) (A := k) eMon _ (1 : k)
      rw [hxy]
      refine Ideal.subset_span ⟨eMon (Finsupp.single 0 1 + Finsupp.single 1 1), ?_, rfl⟩
      intro j
      fin_cases j <;> simp [eMon, latticeDot, v, Fin.sum_univ_two]
    · change Ideal.span _ ≤ Ideal.map (eRing : MvPolynomial (Fin 2) k →+* AddMonoidAlgebra k S) I₁
      rw [Ideal.span_le]
      rintro _ ⟨m, hm_pos, rfl⟩
      have h0 : 1 ≤ m.1 0 := by
        have := hm_pos 0
        simp only [latticeDot, v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_one, mul_zero, add_zero] at this
        omega
      have h1 : 1 ≤ m.1 1 := by
        have := hm_pos 1
        simp only [latticeDot, v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_one, mul_zero, zero_add] at this
        omega
      let f : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![((m.1 0 - 1).toNat), ((m.1 1 - 1).toNat)]
      have heq_mon : m = eMon (Finsupp.single 0 1 + Finsupp.single 1 1 + f) := by
        apply Subtype.ext; ext i
        fin_cases i
        · simp [eMon, f]; omega
        · simp [eMon, f]; omega
      have hmem : MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.monomial f (1 : k) ∈ I₁ :=
        Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      have himg : eRing (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.monomial f (1 : k)) =
          AddMonoidAlgebra.single m (1 : k) := by
        have hmul : MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.monomial f (1 : k) =
            AddMonoidAlgebra.single (Finsupp.single 0 1 + Finsupp.single 1 1 + f) (1 : k) := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
            one_mul, one_mul]; rfl
        rw [hmul, heq_mon]
        exact AddMonoidAlgebra.domCongr_single (R := k) (A := k) eMon _ (1 : k)
      rw [← himg]
      exact Ideal.mem_map_of_mem _ hmem
  have hmap_pow : ∀ n : ℕ, Ideal.map (eRing : MvPolynomial (Fin 2) k →+* AddMonoidAlgebra k S) (I₁ ^ n) = I₂ ^ n := by
    intro n; rw [Ideal.map_pow, hmap_I]
  -- Induced injective ring hom `AdicCompletion I₁ →+* AdicCompletion I₂`.
  have hmap_mem : ∀ (n : ℕ) {x : MvPolynomial (Fin 2) k}, x ∈ I₁ ^ n ↔ eRing x ∈ I₂ ^ n := by
    intro n x
    constructor
    · intro hx; rw [← hmap_pow n]; exact Ideal.mem_map_of_mem _ hx
    · intro hx
      rw [← hmap_pow n] at hx
      -- Since `eRing` is an equivalence, `Ideal.mem_map_iff_of_surjective` or `eRing.symm` gives `x ∈ I₁ ^ n`.
      have hle : Ideal.map (eRing.symm : AddMonoidAlgebra k S →+* MvPolynomial (Fin 2) k)
          (Ideal.map (eRing : MvPolynomial (Fin 2) k →+* AddMonoidAlgebra k S) (I₁ ^ n)) ≤ I₁ ^ n := by
        rw [Ideal.map_map]
        have hcomp : (eRing.symm : AddMonoidAlgebra k S →+* MvPolynomial (Fin 2) k).comp
            (eRing : MvPolynomial (Fin 2) k →+* AddMonoidAlgebra k S) = RingHom.id _ := by
          apply RingHom.ext
          intro y
          exact eRing.symm_apply_apply y
        rw [hcomp, Ideal.map_id]
      have hx' := hle (Ideal.mem_map_of_mem _ hx)
      simpa using hx'
  let liftE : AdicCompletion I₁ (MvPolynomial (Fin 2) k) →+* AdicCompletion I₂ (AddMonoidAlgebra k S) :=
    { toFun := fun a =>
        mkAdic I₂ (fun n => eRing (adicRep I₁ a n)) (fun {m n} hmn => by
          have h1 : Ideal.Quotient.mk (I₁ ^ m) (adicRep I₁ a n) =
              Ideal.Quotient.mk (I₁ ^ m) (adicRep I₁ a m) := by
            rw [mk_adicRep_le I₁ a hmn, mk_adicRep]
          have hsub : adicRep I₁ a n - adicRep I₁ a m ∈ I₁ ^ m := Ideal.Quotient.eq.mp h1
          rw [← map_sub]
          exact (hmap_mem m).mp hsub)
      map_one' := by
        apply AdicCompletion.ext_evalₐ
        intro n
        have h1 : Ideal.Quotient.mk (I₁ ^ n) (adicRep I₁ 1 n) = Ideal.Quotient.mk (I₁ ^ n) 1 := by
          rw [mk_adicRep, _root_.map_one]; rfl
        have hsub : eRing (adicRep I₁ 1 n) - 1 ∈ I₂ ^ n := by
          have := (hmap_mem n).mp (Ideal.Quotient.eq.mp h1)
          simpa using this
        have hmk : Ideal.Quotient.mk (I₂ ^ n) (eRing (adicRep I₁ 1 n)) = Ideal.Quotient.mk (I₂ ^ n) 1 :=
          Ideal.Quotient.eq.mpr hsub
        rw [evalₐ_mkAdic, _root_.map_one]
        exact hmk
      map_zero' := by
        apply AdicCompletion.ext_evalₐ
        intro n
        have h1 : Ideal.Quotient.mk (I₁ ^ n) (adicRep I₁ 0 n) = Ideal.Quotient.mk (I₁ ^ n) 0 := by
          rw [mk_adicRep, _root_.map_zero]; rfl
        have hsub : eRing (adicRep I₁ 0 n) - 0 ∈ I₂ ^ n := by
          have := (hmap_mem n).mp (Ideal.Quotient.eq.mp h1)
          simpa using this
        have hmk : Ideal.Quotient.mk (I₂ ^ n) (eRing (adicRep I₁ 0 n)) = Ideal.Quotient.mk (I₂ ^ n) 0 :=
          Ideal.Quotient.eq.mpr hsub
        rw [evalₐ_mkAdic, map_zero]
        exact hmk
      map_add' := fun a b => by
        apply AdicCompletion.ext_evalₐ
        intro n
        have h1 : Ideal.Quotient.mk (I₁ ^ n) (adicRep I₁ (a + b) n) =
            Ideal.Quotient.mk (I₁ ^ n) (adicRep I₁ a n + adicRep I₁ b n) := by
          rw [mk_adicRep, map_add, ← mk_adicRep I₁ a n, ← mk_adicRep I₁ b n, map_add]
        have hsub : eRing (adicRep I₁ (a + b) n) - (eRing (adicRep I₁ a n) + eRing (adicRep I₁ b n)) ∈ I₂ ^ n := by
          have := (hmap_mem n).mp (Ideal.Quotient.eq.mp h1)
          simpa using this
        have hmk : Ideal.Quotient.mk (I₂ ^ n) (eRing (adicRep I₁ (a + b) n)) =
            Ideal.Quotient.mk (I₂ ^ n) (eRing (adicRep I₁ a n)) +
              Ideal.Quotient.mk (I₂ ^ n) (eRing (adicRep I₁ b n)) := by
          rw [← map_add]; exact Ideal.Quotient.eq.mpr hsub
        rw [map_add, evalₐ_mkAdic, evalₐ_mkAdic, evalₐ_mkAdic]
        exact hmk
      map_mul' := fun a b => by
        apply AdicCompletion.ext_evalₐ
        intro n
        have h1 : Ideal.Quotient.mk (I₁ ^ n) (adicRep I₁ (a * b) n) =
            Ideal.Quotient.mk (I₁ ^ n) (adicRep I₁ a n * adicRep I₁ b n) := by
          rw [mk_adicRep, map_mul, ← mk_adicRep I₁ a n, ← mk_adicRep I₁ b n, map_mul]
        have hsub : eRing (adicRep I₁ (a * b) n) - eRing (adicRep I₁ a n) * eRing (adicRep I₁ b n) ∈ I₂ ^ n := by
          have := (hmap_mem n).mp (Ideal.Quotient.eq.mp h1)
          simpa using this
        have hmk : Ideal.Quotient.mk (I₂ ^ n) (eRing (adicRep I₁ (a * b) n)) =
            Ideal.Quotient.mk (I₂ ^ n) (eRing (adicRep I₁ a n)) *
              Ideal.Quotient.mk (I₂ ^ n) (eRing (adicRep I₁ b n)) := by
          rw [← map_mul]; exact Ideal.Quotient.eq.mpr hsub
        rw [map_mul, evalₐ_mkAdic, evalₐ_mkAdic, evalₐ_mkAdic]
        exact hmk }
  have hlift_inj : Function.Injective liftE := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    apply AdicCompletion.ext_evalₐ
    intro n
    have h2 : Ideal.Quotient.mk (I₂ ^ n) (eRing (adicRep I₁ a n)) = 0 := by
      have := congrArg (AdicCompletion.evalₐ I₂ n) ha
      rw [map_zero] at this
      exact this
    have hmem2 : eRing (adicRep I₁ a n) ∈ I₂ ^ n := Ideal.Quotient.eq_zero_iff_mem.mp h2
    have hmem1 : adicRep I₁ a n ∈ I₁ ^ n := (hmap_mem n).mpr hmem2
    rw [map_zero, ← mk_adicRep I₁ a n, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem1
  have : IsDomain (AdicCompletion I₂ (AddMonoidAlgebra k S)) :=
    part2_toric_domain k 2 2 (by norm_num) v
  exact hlift_inj.isDomain liftE

/-! ### Section 5: Part (iii) — Disconnected ideal `(X * (X - 1))` in `Polynomial k` -/

private theorem part3_disconnected_not_domain :
    ∀ (k : Type*) [CommRing k] [IsDomain k],
      ¬ IsDomain (AdicCompletion
        (Ideal.span {(Polynomial.X * (Polynomial.X - 1) : Polynomial k)})
        (Polynomial k)) := by
  intro k _ _ hdom
  set I : Ideal (Polynomial k) := Ideal.span {(Polynomial.X * (Polynomial.X - 1) : Polynomial k)}
  have hcop1 : IsCoprime (Polynomial.X : Polynomial k) (Polynomial.X - 1) :=
    ⟨1, -1, by ring⟩
  have hcop : ∀ n : ℕ, IsCoprime ((Polynomial.X : Polynomial k) ^ n) ((Polynomial.X - 1) ^ n) :=
    fun n => (hcop1.pow_left).pow_right
  let u : ℕ → Polynomial k := fun n => Classical.choose (hcop n)
  let w : ℕ → Polynomial k := fun n => Classical.choose (Classical.choose_spec (hcop n))
  have huw : ∀ n : ℕ, u n * Polynomial.X ^ n + w n * (Polynomial.X - 1) ^ n = 1 :=
    fun n => Classical.choose_spec (Classical.choose_spec (hcop n))
  let ePoly : ℕ → Polynomial k := fun n => u n * Polynomial.X ^ n
  have he_compat : ∀ {m n : ℕ}, m ≤ n → ePoly n - ePoly m ∈ I ^ m := by
    intro m n hmn
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, mul_pow]
    refine (hcop m).mul_dvd ?_ ?_
    · have h1 : (Polynomial.X : Polynomial k) ^ m ∣ (Polynomial.X : Polynomial k) ^ n :=
        pow_dvd_pow _ hmn
      exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_left _ _)
    · have h1 : (Polynomial.X - 1 : Polynomial k) ^ m ∣ (Polynomial.X - 1 : Polynomial k) ^ n :=
        pow_dvd_pow _ hmn
      have heq : ePoly n - ePoly m = w m * (Polynomial.X - 1) ^ m - w n * (Polynomial.X - 1) ^ n := by
        have h1' := huw n
        have h2' := huw m
        simp only [ePoly]
        linear_combination h1' - h2'
      rw [heq]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right h1 _)
  let e : AdicCompletion I (Polynomial k) :=
    mkAdic I ePoly (fun {m n} hmn => he_compat hmn)
  have he_idem : e * (1 - e) = 0 := by
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_mul, map_sub, _root_.map_one, map_zero]
    have hmem : ePoly n * (1 - ePoly n) ∈ I ^ n := by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, mul_pow]
      refine ⟨u n * w n, ?_⟩
      have h1 : 1 - ePoly n = w n * (Polynomial.X - 1) ^ n := by
        simp only [ePoly]; linear_combination -(huw n)
      rw [h1]
      simp only [ePoly]; ring
    have hmk : Ideal.Quotient.mk (I ^ n) (ePoly n) *
        (1 - Ideal.Quotient.mk (I ^ n) (ePoly n)) = 0 := by
      rw [← _root_.map_one (Ideal.Quotient.mk (I ^ n)), ← map_sub, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hmem
    rw [evalₐ_mkAdic]
    exact hmk
  have he_ne0 : e ≠ 0 := by
    intro h0
    have h1 : Ideal.Quotient.mk (I ^ 1) (ePoly 1) = 0 := by
      have := congrArg (AdicCompletion.evalₐ I 1) h0
      rw [evalₐ_mkAdic, map_zero] at this
      exact this
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, Ideal.mem_span_singleton] at h1
    obtain ⟨q, hq⟩ := h1
    have hev1 : Polynomial.eval (1 : k) (ePoly 1) = 0 := by
      rw [hq]; simp
    have hev2 : Polynomial.eval (1 : k) (ePoly 1) = 1 := by
      have h := congrArg (Polynomial.eval (1 : k)) (huw 1)
      simp only [pow_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one, sub_self, mul_zero, add_zero] at h
      simpa [ePoly] using h
    exact one_ne_zero (hev2.symm.trans hev1)
  have h1e_ne0 : 1 - e ≠ 0 := by
    intro h0
    have h1 : Ideal.Quotient.mk (I ^ 1) (1 - ePoly 1) = 0 := by
      have := congrArg (AdicCompletion.evalₐ I 1) h0
      rw [map_sub, _root_.map_one, map_zero, evalₐ_mkAdic] at this
      rwa [← _root_.map_one (Ideal.Quotient.mk (I ^ 1)), ← map_sub] at this
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, Ideal.mem_span_singleton] at h1
    obtain ⟨q, hq⟩ := h1
    have hev1 : Polynomial.eval (0 : k) (1 - ePoly 1) = 0 := by
      rw [hq]; simp
    have hev2 : Polynomial.eval (0 : k) (1 - ePoly 1) = 1 := by
      simp [ePoly]
    exact one_ne_zero (hev2.symm.trans hev1)
  exact (mul_eq_zero.mp he_idem).elim he_ne0 h1e_ne0

end OMA.S_mo_158312_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_158312_c2.main :=
  ⟨OMA.S_mo_158312_c2.Proof.part1_parent,
   OMA.S_mo_158312_c2.Proof.part2_toric_domain,
   OMA.S_mo_158312_c2.Proof.part3_disconnected_not_domain⟩
