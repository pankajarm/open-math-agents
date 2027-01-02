import OMAStatements.S_mo_392449_c2
open OMA.S_mo_392449_c2 Polynomial
open scoped Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_392449_c2.main := by
  have join (n : ℕ) (S : Set (MvPolynomial (Fin 2 × Fin n) ℂ))
      (x : Pairs n) (hx : x ∈ good S) (y : Pairs n) (hy : y ∈ good S) :
      JoinedIn (good S) x y := by
    let L : ℂ → Pairs n := fun z i => x i + z * (y i - x i)
    have h0 : L 0 = x := by ext i; simp [L]
    have h1 : L 1 = y := by ext i; simp [L]
    let bad := {z : ℂ | L z ∉ good S}
    obtain ⟨p,hp,hpx⟩ := hx
    let φ := MvPolynomial.eval₂Hom (C : ℂ →+* ℂ[X])
      (fun i : Fin 2 × Fin n => C (x i) + X * C (y i - x i))
    have calcL (z : ℂ) : (evalRingHom z).comp φ = MvPolynomial.eval (L z) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [φ]
      · intro i
        simp [φ, L, MvPolynomial.eval₂Hom_X']
    have evalL (z : ℂ) : eval z (φ p) = MvPolynomial.eval (L z) p :=
      DFunLike.congr_fun (calcL z) p
    have hn : φ p ≠ 0 := by
      intro h
      apply hpx
      simpa [h0, h] using (evalL 0).symm
    have hf : bad.Finite := by
      apply (finite_setOfPred_isRoot hn).subset
      intro z hz
      change eval z (φ p) = 0
      rw [evalL]
      by_contra h
      exact hz ⟨p,hp,h⟩
    have hc := hf.countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact_mod_cast (show (1 : ℕ) < 2 by decide))
    have hx' : (0 : ℂ) ∈ badᶜ := fun h => h (h0.symm ▸ (show x ∈ good S from ⟨p,hp,hpx⟩))
    have hy' : (1 : ℂ) ∈ badᶜ := fun h => h (h1.symm ▸ hy)
    have hcL : Continuous L := by unfold L; fun_prop
    have hj := ((hc.joinedIn 0 hx' 1 hy').map hcL).mono (V := good S) (by
      rintro _ ⟨z,hz,rfl⟩
      exact not_not.mp hz)
    rwa [h0, h1] at hj
  refine ⟨join, ?_⟩
  intro I D _ n S family hpath hsur
  choose i x hx using hsur
  have hi : Function.Injective i := by
    intro a b hab
    obtain ⟨u, hu⟩ : ∃ u, family (i a) u = b := hab.symm ▸ (show ∃ u, family (i b) u = b from ⟨x b, hx b⟩)
    exact (hx a).symm.trans ((hpath (i a) (x a) u
      (join _ _ _ (x a).property _ u.property)).trans hu)
  exact ⟨Finite.of_injective i hi, Nat.card_le_card_of_injective i hi⟩
