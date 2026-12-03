import OMAStatements.S_arxiv_2507_13154

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_13154.main := by
  intro A _ _ _ _
  have hbij_iff : Function.Bijective (fun x : A => x + x) ↔ Odd (Fintype.card A) := by
    rw [← Finite.injective_iff_bijective]
    have hinj_iff : Function.Injective (fun x : A => x + x) ↔ ∀ x : A, x + x = 0 → x = 0 := by
      constructor
      · intro hinj x hx
        exact hinj (by simpa using hx)
      · intro h0 x y hxy
        dsimp only at hxy
        have hsub : (x - y) + (x - y) = 0 := by
          have : (x - y) + (x - y) = (x + x) - (y + y) := by abel
          rw [this, hxy, sub_self]
        exact sub_eq_zero.mp (h0 (x - y) hsub)
    rw [hinj_iff]
    constructor
    · intro h0
      rw [Nat.odd_iff]
      by_contra hne
      have hmod0 : Fintype.card A % 2 = 0 := by omega
      have h2dvd : 2 ∣ Fintype.card A := Nat.dvd_of_mod_eq_zero hmod0
      have hcard : Fintype.card (Multiplicative A) = Fintype.card A :=
        Fintype.card_congr Multiplicative.toAdd
      have h2dvd' : 2 ∣ Fintype.card (Multiplicative A) := hcard.symm ▸ h2dvd
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 2 h2dvd'
      have hg2 : g ^ 2 = 1 := by rw [← hg, pow_orderOf_eq_one]
      have hgne : g ≠ 1 := by
        intro h1
        rw [h1, orderOf_one] at hg
        omega
      let x : A := Multiplicative.toAdd g
      have hx_add : x + x = 0 := by
        change Multiplicative.toAdd (g * g) = 0
        have : g * g = 1 := by simpa [sq] using hg2
        rw [this]
        rfl
      have hx0 : x = 0 := h0 x hx_add
      apply hgne
      exact Multiplicative.toAdd.injective hx0
    · intro hodd x hx
      by_contra hxne
      have h2x : (2 : ℕ) • x = 0 := by simpa [two_nsmul] using hx
      have hdvd2 : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2x
      have hpos : 0 < addOrderOf x := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite x)
      have hne1 : addOrderOf x ≠ 1 := by
        intro h1
        apply hxne
        have h := addOrderOf_nsmul_eq_zero (x := x)
        rw [h1, one_nsmul] at h
        exact h
      have hord2 : addOrderOf x = 2 := by
        have hle : addOrderOf x ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
        omega
      have hord_dvd : addOrderOf x ∣ Fintype.card A := addOrderOf_dvd_card
      rw [hord2] at hord_dvd
      rcases hodd with ⟨k, hk⟩
      rcases hord_dvd with ⟨m, hm⟩
      omega
  refine ⟨hbij_iff, fun hodd => ?_⟩
  have hbij : Function.Bijective (fun x : A => x + x) := hbij_iff.mpr hodd
  let e : A ≃ A := Equiv.ofBijective (fun x : A => x + x) hbij
  have hmeas : Measurable (fun x : A => x + x) := measurable_of_finite _
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.count_apply (hs.preimage hmeas), Measure.count_apply hs]
  have hpre : (fun x : A => x + x) ⁻¹' s = e.symm '' s := by
    ext x
    constructor
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change e (e.symm y) ∈ s
      simpa using hy
  rw [hpre]
  exact congrArg (fun t : ENat => (t : ENNReal)) (e.symm.injective.encard_image s)
