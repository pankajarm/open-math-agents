import OMAStatements.S_mo_394454

theorem OMA.solution : type_of% @OMA.S_mo_394454.main := by
  intro B I coeff mult hT
  have key : ∀ b, ∃ d : Int, ∀ i, coeff b i = d * mult b i := by
    intro b
    obtain ⟨m, h, edge, ⟨hm, he⟩, ⟨i0, hi0⟩, hconn, Scalar, z, Pic, H, K, zero, ell, pow, cl, res,
      zeroK, PicF, ofK, toF, hv, hpow, hres, hell, hK, triv, htriv, ⟨hrestriv, hresinj⟩,
      R, ord, val, hval, hu⟩ := hT b
    obtain ⟨v, hvedge, hvz, hvpow⟩ := hv (h i0) hi0
    have hv0 : v i0 ≠ z := fun h' => Int.lt_irrefl _ ((hvz i0).1 h')
    have hall : ∀ j, v j = v i0 := hconn i0 (fun j => v j = v i0) rfl
      (fun j k hjk hj => (hvedge j k hjk).symm.trans hj)
    have hp : pow m ell = zero := hvpow (fun i => by rw [hall i]; exact hv0)
    obtain ⟨x, hx⟩ := hpow hp
    have h1 : ofK (res x) = toF zero := by rw [hres, hx, hell]
    have h2 : res x = res triv := by rw [hK _ h1, hrestriv]
    have h3 : x = triv := hresinj _ _ h2
    have hellz : ell = zero := by rw [← hx, h3, htriv]
    obtain ⟨u, hu'⟩ := hu hellz
    exact ⟨ord u, fun i => by rw [hu' i, hval]⟩
  exact ⟨fun b => Classical.choose (key b), fun b => Classical.choose_spec (key b)⟩
