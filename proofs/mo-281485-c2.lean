import OMAStatements.S_mo_281485_c2
import Mathlib

open scoped TensorProduct
open OMA.S_mo_281485_c2 Polynomial

namespace P281485

variable (p : ℕ) [hp : Fact p.Prime]

lemma algMap_eq (z : ℤ_[p]) : algebraMap ℤ_[p] (ZMod p) z = PadicInt.toZMod z := rfl

/-- The kernel of `M → F_p ⊗ M` is `p M`. -/
lemma ker_red (M : Type) [AddCommGroup M] [Module ℤ_[p] M] (m : M)
    (h : (1 : ZMod p) ⊗ₜ[ℤ_[p]] m = 0) : ∃ n : M, m = (p : ℤ_[p]) • n := by
  have hex : Function.Exact (LinearMap.lsmul ℤ_[p] ℤ_[p] (p : ℤ_[p]))
      (Algebra.linearMap ℤ_[p] (ZMod p)) := by
    intro z
    constructor
    · intro hz
      have h1 : z ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := hz
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h1
      obtain ⟨c, hc⟩ := h1
      exact ⟨c, by simp [hc]⟩
    · rintro ⟨c, rfl⟩
      simp [algMap_eq]
  have hsurj : Function.Surjective (Algebra.linearMap ℤ_[p] (ZMod p)) := by
    intro z
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective z
    exact ⟨(n : ℤ_[p]), by simp⟩
  have hE := rTensor_exact M hex hsurj
  have h2 : (Algebra.linearMap ℤ_[p] (ZMod p)).rTensor M ((1 : ℤ_[p]) ⊗ₜ[ℤ_[p]] m) = 0 := by
    simpa using h
  obtain ⟨t, ht⟩ := (hE _).1 h2
  refine ⟨TensorProduct.lid ℤ_[p] M t, ?_⟩
  have h3 : ∀ t : ℤ_[p] ⊗[ℤ_[p]] M, TensorProduct.lid ℤ_[p] M
      ((LinearMap.lsmul ℤ_[p] ℤ_[p] (p : ℤ_[p])).rTensor M t) =
      (p : ℤ_[p]) • TensorProduct.lid ℤ_[p] M t := by
    intro t
    induction t with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
    | tmul a b => simp [mul_smul]
  rw [← h3, ht]
  simp

lemma red_surj (M : Type) [AddCommGroup M] [Module ℤ_[p] M] (x : (ZMod p) ⊗[ℤ_[p]] M) :
    ∃ m : M, (1 : ZMod p) ⊗ₜ[ℤ_[p]] m = x := by
  induction x with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨m, rfl⟩ := ha
    obtain ⟨n, rfl⟩ := hb
    exact ⟨m + n, by rw [TensorProduct.tmul_add]⟩
  | tmul a b =>
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
    refine ⟨(n : ℤ_[p]) • b, ?_⟩
    rw [← TensorProduct.smul_tmul, Algebra.smul_def]
    simp

section nolift

variable (H : Type) [CommRing H] [HopfAlgebra ℤ_[p] H]

/-- `H ⊗ H → (F ⊗ H) ⊗ (F ⊗ H)`. -/
noncomputable def rho : H ⊗[ℤ_[p]] H →+*
    ((ZMod p) ⊗[ℤ_[p]] H) ⊗[ZMod p] ((ZMod p) ⊗[ℤ_[p]] H) :=
  Algebra.TensorProduct.mapRingHom (algebraMap ℤ_[p] (ZMod p))
        (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := ZMod p) (B := H)))
        (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := ZMod p) (B := H)))
        (by simp [← IsScalarTower.algebraMap_eq])
        (by simp [← IsScalarTower.algebraMap_eq])

lemma rho_tmul (a b : H) : rho p H (a ⊗ₜ b) = (1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b) := by
  simp [rho]

lemma rho_comul (h : H) : rho p H (Coalgebra.comul (R := ℤ_[p]) h) =
    Coalgebra.comul (R := ZMod p) ((1 : ZMod p) ⊗ₜ[ℤ_[p]] h) :=
  (RingHom.congr_fun (Bialgebra.comul_includeRight (R := ℤ_[p]) (A := ZMod p) (B := H)) h).symm

lemma rho_ker (t : H ⊗[ℤ_[p]] H) (h : rho p H t = 0) : ∃ n, t = (p : ℤ_[p]) • n := by
  apply ker_red
  apply (TensorProduct.AlgebraTensorModule.distribBaseChange ℤ_[p] (ZMod p) H H).injective
  rw [map_zero, ← h]
  clear h
  induction t with
  | zero => simp
  | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]
  | tmul a b => rw [rho_tmul, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]

/-- The divided Frobenius relation: a lift of a primitive element with `x ^ p = 0` gives `y` whose
coboundary is the Witt cocycle. -/
lemma cocycle [Module.Flat ℤ_[p] H] (x : (ZMod p) ⊗[ℤ_[p]] H) (hx : x ^ p = 0)
    (hc : Coalgebra.comul (R := ZMod p) x = x ⊗ₜ[ZMod p] 1 + 1 ⊗ₜ[ZMod p] x) :
    ∃ y : (ZMod p) ⊗[ℤ_[p]] H, Coalgebra.comul (R := ZMod p) y = y ⊗ₜ[ZMod p] 1 + 1 ⊗ₜ[ZMod p] y +
      ∑ k ∈ Finset.Ioo 0 p, ((x ^ k) ⊗ₜ[ZMod p] (x ^ (p - k))) * ((p.choose k / p : ℕ) :
        ((ZMod p) ⊗[ℤ_[p]] H) ⊗[ZMod p] ((ZMod p) ⊗[ℤ_[p]] H)) := by
  obtain ⟨u, rfl⟩ := red_surj p H x
  have h1 : (1 : ZMod p) ⊗ₜ[ℤ_[p]] (u ^ p) = 0 := by
    rw [← hx, Algebra.TensorProduct.tmul_pow, one_pow]
  obtain ⟨y, hy⟩ := ker_red p H _ h1
  obtain ⟨w, hw⟩ := rho_ker p H (Coalgebra.comul (R := ℤ_[p]) u - (u ⊗ₜ 1 + 1 ⊗ₜ u)) (by
    rw [map_sub, rho_comul, hc, map_add, rho_tmul, rho_tmul]; simp [Algebra.TensorProduct.one_def])
  have h2 := dvd_sub_pow_of_dvd_sub (R := H ⊗[ℤ_[p]] H) (p := p)
    (a := Coalgebra.comul (R := ℤ_[p]) u) (b := u ⊗ₜ 1 + 1 ⊗ₜ u)
    ⟨w, by rw [hw, Algebra.smul_def]; simp⟩ 1
  obtain ⟨z, hz⟩ := h2
  rw [pow_one, add_pow_prime_eq' hp.out, ← Bialgebra.comul_pow, hy, map_smul] at hz
  simp only [Algebra.TensorProduct.tmul_pow, one_pow, hy, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one] at hz
  have h3 : (p : ℤ_[p]) • (Coalgebra.comul (R := ℤ_[p]) y) = (p : ℤ_[p]) •
      (y ⊗ₜ[ℤ_[p]] (1 : H) + (1 : H) ⊗ₜ[ℤ_[p]] y + ∑ k ∈ Finset.Ioo 0 p,
        ((u ^ k) ⊗ₜ[ℤ_[p]] (u ^ (p - k))) * ((p.choose k / p : ℕ) : H ⊗[ℤ_[p]] H) + (p : H ⊗[ℤ_[p]] H) * z) := by
    rw [sub_eq_iff_eq_add] at hz
    rw [hz, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    simp only [Algebra.smul_def, map_natCast]
    ring
  have h4 : Coalgebra.comul (R := ℤ_[p]) y = _ :=
    (Module.Flat.isSMulRegular_of_isRegular (M := H ⊗[ℤ_[p]] H)
      (IsRegular.of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero))) h3
  refine ⟨1 ⊗ₜ y, ?_⟩
  rw [← rho_comul, h4]
  have h5 : ((p : ℕ) : ((ZMod p) ⊗[ℤ_[p]] H) ⊗[ZMod p] ((ZMod p) ⊗[ℤ_[p]] H)) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) _)]; simp
  simp only [map_add, map_mul, map_sum, map_natCast, rho_tmul, h5, zero_mul, add_zero,
    Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.one_def]

end nolift

/-- In the coordinate ring of `α_p` the Witt cocycle is not a coboundary. -/
lemma no_coboundary (A : Type) [CommRing A] [HopfAlgebra (ZMod p) A] (x : A)
    (hc : Coalgebra.comul (R := ZMod p) x = x ⊗ₜ[ZMod p] (1 : A) + (1 : A) ⊗ₜ[ZMod p] x)
    (hli : LinearIndependent (ZMod p) (fun i : Fin p => x ^ (i : ℕ)))
    (hsp : Submodule.span (ZMod p) (Set.range fun i : Fin p => x ^ (i : ℕ)) = ⊤) (y : A)
    (hy : Coalgebra.comul (R := ZMod p) y = y ⊗ₜ[ZMod p] 1 + 1 ⊗ₜ[ZMod p] y +
      ∑ k ∈ Finset.Ioo 0 p, ((x ^ k) ⊗ₜ[ZMod p] (x ^ (p - k))) * ((p.choose k / p : ℕ) :
        A ⊗[ZMod p] A)) : False := by
  have h2 := hp.out.two_le
  let b : Module.Basis (Fin p) (ZMod p) A := Module.Basis.mk hli hsp.ge
  have hb : ∀ i : Fin p, b i = x ^ (i : ℕ) := fun i => by simp [b]
  have hco : ∀ (i : Fin p) (k : ℕ), k < p → b.coord i (x ^ k) = if k = i then 1 else 0 := by
    intro i k hk
    rw [show x ^ k = b ⟨k, hk⟩ from (hb ⟨k, hk⟩).symm, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    simp [Fin.ext_iff]
  let φ : A ⊗[ZMod p] A →ₗ[ZMod p] ZMod p :=
    LinearMap.mul' (ZMod p) (ZMod p) ∘ₗ
      TensorProduct.map (b.coord ⟨1, by omega⟩) (b.coord ⟨p - 1, by omega⟩)
  have hφ : ∀ i j : ℕ, i < p → j < p → φ ((x ^ i) ⊗ₜ (x ^ j)) = if i = 1 ∧ j = p - 1 then 1 else 0 := by
    intro i j hi hj
    simp only [φ, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, hco _ _ hi, hco _ _ hj]
    split_ifs <;> simp_all
  have hone1 : b.coord ⟨1, by omega⟩ 1 = 0 := by
    have := hco ⟨1, by omega⟩ 0 (by omega)
    simpa using this
  have hone2 : b.coord ⟨p - 1, by omega⟩ 1 = 0 := by
    have := hco ⟨p - 1, by omega⟩ 0 (by omega)
    rw [pow_zero] at this
    rw [this, if_neg]
    simp; omega
  have hL : φ (Coalgebra.comul (R := ZMod p) y) = 0 := by
    have hz : (φ ∘ₗ Coalgebra.comul (R := ZMod p) (A := A)) = 0 := by
      apply b.ext
      intro i
      rw [hb, LinearMap.comp_apply, Bialgebra.comul_pow, hc, add_pow, map_sum, LinearMap.zero_apply]
      apply Finset.sum_eq_zero
      intro k hk
      have hk' : k < i + 1 := Finset.mem_range.1 hk
      have hi := i.2
      rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
        Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, one_mul, mul_one, mul_comm,
        ← nsmul_eq_mul, map_nsmul, hφ _ _ (by omega) (by omega), if_neg (by omega), smul_zero]
    exact LinearMap.congr_fun hz y
  have hR := congrArg φ hy
  rw [hL, map_add, map_add, map_sum] at hR
  have e1 : φ (y ⊗ₜ 1) = 0 := by
    simp only [φ, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, hone2, mul_zero]
  have e2 : φ (1 ⊗ₜ y) = 0 := by
    simp only [φ, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, hone1, zero_mul]
  rw [e1, e2, Finset.sum_eq_single 1] at hR
  · rw [mul_comm, ← nsmul_eq_mul, map_nsmul, hφ _ _ (by omega) (by omega), if_pos ⟨rfl, rfl⟩,
      Nat.choose_one_right, Nat.div_self hp.out.pos] at hR
    simp at hR
  · intro k hk hk1
    have := Finset.mem_Ioo.1 hk
    rw [mul_comm, ← nsmul_eq_mul, map_nsmul, hφ _ _ (by omega) (by omega), if_neg (by omega), smul_zero]
  · intro h
    exact absurd (Finset.mem_Ioo.2 ⟨by omega, by omega⟩) h

lemma isAlpha_pull (A B : Type) [CommRing A] [HopfAlgebra (ZMod p) A] [CommRing B] [HopfAlgebra (ZMod p) B]
    (e : B ≃ₐc[ZMod p] A) (h : IsAlphaP p A) : IsAlphaP p B := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  have hs : ∀ i : Fin p, (e.symm x) ^ (i : ℕ) = e.symm (x ^ (i : ℕ)) := fun i => (map_pow _ _ _).symm
  let l : A ≃ₗ[ZMod p] B := (e.symm : A ≃ₐc[ZMod p] B).toCoalgEquiv.toLinearEquiv
  have hl : ∀ a, l a = e.symm a := fun _ => rfl
  refine ⟨e.symm x, by rw [← map_pow, h1, map_zero], ?_, ?_, ?_⟩
  · have := CoalgHomClass.map_comp_comul_apply (e.symm : A ≃ₐc[ZMod p] B) x
    rw [← this, h2]
    simp
  · simp_rw [hs, ← hl]
    exact h3.map' l.toLinearMap l.ker
  · simp_rw [hs, ← hl]
    have : (Set.range fun i : Fin p => l (x ^ (i : ℕ))) = l.toLinearMap '' (Set.range fun i : Fin p => x ^ (i : ℕ)) := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, h4, Submodule.map_top]
    exact l.range

lemma flat_lift (A : Type) [CommRing A] [HopfAlgebra (ZMod p) A] (h : IsAlphaP p A) :
    ∃ (Y : Type) (_ : CommRing Y) (_ : Algebra ℤ_[p] Y), Module.Flat ℤ_[p] Y ∧
        Nonempty ((ZMod p) ⊗[ℤ_[p]] Y ≃ₐ[ZMod p] A) := by
  obtain ⟨x, h1, -, h3, h4⟩ := h
  have hm : (X ^ p : ℤ_[p][X]).Monic := monic_X_pow p
  haveI := hm.free_adjoinRoot
  refine ⟨AdjoinRoot (X ^ p : ℤ_[p][X]), inferInstance, inferInstance, inferInstance, ?_⟩
  letI : Algebra ℤ_[p] A := ((algebraMap (ZMod p) A).comp (algebraMap ℤ_[p] (ZMod p))).toAlgebra
  haveI : IsScalarTower ℤ_[p] (ZMod p) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : AdjoinRoot (X ^ p : ℤ_[p][X]) →ₐ[ℤ_[p]] A :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) x (by simp [h1])
  let G : (ZMod p) ⊗[ℤ_[p]] AdjoinRoot (X ^ p : ℤ_[p][X]) →ₐ[ZMod p] A :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) g (fun _ _ => Commute.all _ _)
  let pb := AdjoinRoot.powerBasis' hm
  have hd : pb.dim = p := by simp [pb]
  let b1 := (pb.basis.baseChange (ZMod p)).reindex (finCongr hd)
  let b2 : Module.Basis (Fin p) (ZMod p) A := Module.Basis.mk h3 h4.ge
  have hG : ∀ i, G.toLinearMap (b1 i) = b2 i := by
    intro i
    simp [b1, b2, G, g, pb]
  have he : G.toLinearMap = (b1.equiv b2 (Equiv.refl _)).toLinearMap := by
    apply b1.ext
    intro i
    rw [hG]; simp
  refine ⟨AlgEquiv.ofBijective G ?_⟩
  have : (G : _ → A) = (b1.equiv b2 (Equiv.refl _)) := by
    ext t; exact LinearMap.congr_fun he t
  rw [this]
  exact (b1.equiv b2 (Equiv.refl _)).bijective

/-- The coordinate ring of `α_p`. -/
abbrev Al := AdjoinRoot (X ^ p : (ZMod p)[X])

lemma root_pow : (AdjoinRoot.root (X ^ p : (ZMod p)[X])) ^ p = 0 := by
  have := AdjoinRoot.eval₂_root (X ^ p : (ZMod p)[X])
  simpa using this

noncomputable def De : Al p →ₐ[ZMod p] Al p ⊗[ZMod p] Al p :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _)
    (AdjoinRoot.root _ ⊗ₜ 1 + 1 ⊗ₜ AdjoinRoot.root _) (by
      haveI : CharP (Al p ⊗[ZMod p] Al p) p := by
        haveI : Nontrivial (Al p) := AdjoinRoot.nontrivial _ (by simp [hp.out.ne_zero])
        exact charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
      simp [add_pow_char, root_pow, Algebra.TensorProduct.tmul_pow])

noncomputable def ep : Al p →ₐ[ZMod p] ZMod p :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) 0 (by simp [hp.out.ne_zero])

noncomputable def an : Al p →ₐ[ZMod p] Al p :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (-AdjoinRoot.root _) (by
    have h : ∀ {R : Type} [CommRing R] (r : R), r ^ p = 0 → (-r) ^ p = 0 := fun r hr => by
      rw [neg_pow, hr, mul_zero]
    simpa using h _ (root_pow p))

noncomputable instance : Bialgebra (ZMod p) (Al p) :=
  Bialgebra.ofAlgHom (De p) (ep p)
    (by ext; simp [De, TensorProduct.add_tmul, TensorProduct.tmul_add, Algebra.TensorProduct.one_def, add_assoc])
    (by ext; simp [De, ep])
    (by ext; simp [De, ep])

noncomputable instance : HopfAlgebra (ZMod p) (Al p) :=
  HopfAlgebra.ofAlgHom (an p)
    (by ext; change Algebra.TensorProduct.lift _ _ (fun _ _ => Commute.all _ _) (De p _) = algebraMap _ _ (ep p _); simp [De, ep, an])
    (by ext; change Algebra.TensorProduct.lift _ _ (fun _ _ => Commute.all _ _) (De p _) = algebraMap _ _ (ep p _); simp [De, ep, an])

lemma exists_alpha : IsAlphaP p (Al p) := by
  have hm : (X ^ p : (ZMod p)[X]).Monic := monic_X_pow p
  let pb := AdjoinRoot.powerBasis' hm
  have hd : pb.dim = p := by simp [pb]
  let b := pb.basis.reindex (finCongr hd)
  have hb : (fun i : Fin p => (AdjoinRoot.root (X ^ p : (ZMod p)[X])) ^ (i : ℕ)) = b := by
    ext i; simp [b, pb]
  refine ⟨AdjoinRoot.root _, root_pow p, ?_, ?_, ?_⟩
  · change De p (AdjoinRoot.root (X ^ p : (ZMod p)[X])) = _
    simp [De]
  · rw [hb]; exact b.linearIndependent
  · rw [hb]; exact b.span_eq

end P281485

theorem OMA.solution : type_of% @OMA.S_mo_281485_c2.main := by
  intro p hp
  refine ⟨⟨P281485.Al p, inferInstance, inferInstance, P281485.exists_alpha p⟩, ?_⟩
  intro A _ _ hA
  refine ⟨P281485.flat_lift p A hA, ?_⟩
  rintro ⟨H, _, _, hfl, ⟨e⟩⟩
  obtain ⟨x, h1, h2, h3, h4⟩ := P281485.isAlpha_pull p A _ e hA
  obtain ⟨y, hy⟩ := P281485.cocycle p H x h1 h2
  exact P281485.no_coboundary p _ x h2 h3 h4 y hy
