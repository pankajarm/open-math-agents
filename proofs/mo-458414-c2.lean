import OMAStatements.S_mo_458414_c2
open OMA.S_mo_458414_c2 Polynomial

variable {R : Type} [CommRing R] {n : ℕ} {a b : Rˣ}

private lemma pow_t (n : ℕ) (a : Rˣ) :
    t n a ^ n = algebraMap R _ (a : R) := by
  have h : aeval (t n a) (poly n a) = 0 := by
    unfold t
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simpa [poly, sub_eq_zero] using h

private lemma represent {S : Type} [CommRing S] [Algebra R S] (x : S) :
    x ^ n = algebraMap R S (a : R) ↔ ∃! f : Roots n a →ₐ[R] S, f (t n a) = x := by
  constructor
  · intro hx
    have h : (poly n a).eval₂ (Algebra.ofId R S) x = 0 := by
      change aeval x (poly n a) = 0
      simp [poly,hx]
    refine ⟨AdjoinRoot.liftAlgHom (poly n a) (Algebra.ofId R S) x h, ?_, ?_⟩
    · exact AdjoinRoot.liftAlgHom_root _ _ _ h
    · intro f hf
      apply AdjoinRoot.algHom_ext
      exact hf.trans (AdjoinRoot.liftAlgHom_root _ _ _ h).symm
  · rintro ⟨f,rfl,_⟩
    rw [← map_pow, pow_t, f.commutes]

private lemma scale (c : Rˣ) (h : a = c ^ n * b) :
    ∃ f : Roots n a →ₐ[R] Roots n b, f (t n a) = algebraMap R _ (c : R) * t n b := by
  apply ExistsUnique.exists
  apply (represent _).mp
  rw [mul_pow, pow_t, ← map_pow, ← map_mul, h, Units.val_mul, Units.val_pow_eq_pow_val]

private lemma reverseScale (c : Rˣ) (f : Roots n a →ₐ[R] Roots n b)
    (g : Roots n b →ₐ[R] Roots n a)
    (hf : f (t n a) = algebraMap R _ (c : R) * t n b)
    (hg : g (t n b) = algebraMap R _ (↑(c⁻¹) : R) * t n a) :
    g.comp f = AlgHom.id R (Roots n a) := by
  apply AdjoinRoot.algHom_ext
  change g (f (t n a)) = t n a
  rw [hf, map_mul, g.commutes, hg, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

private lemma deg [IsDomain R] (hn : 0 < n) (a : Rˣ) : (poly n a).degree ≠ 0 := by
  rw [poly, degree_X_pow_sub_C hn]
  exact_mod_cast hn.ne'

theorem OMA.solution : type_of% @OMA.S_mo_458414_c2.main := by
  intro R _ _ n hn a
  have hm : (poly n a).Monic := monic_X_pow_sub_C _ hn.ne'
  let _ : Nontrivial (Roots n a) := AdjoinRoot.nontrivial _ (deg hn a)
  let _ : Module.Free R (Roots n a) := hm.free_adjoinRoot
  refine ⟨hm.finite_adjoinRoot, inferInstance, inferInstance, ?_, ?_⟩
  · intro S _ _
    refine ⟨fun x => represent x, ?_⟩
    intro x y hx hy
    have hu : IsUnit x := (isUnit_pow_iff hn.ne').mp
      (hx.symm ▸ a.isUnit.map (algebraMap R S))
    obtain ⟨u,rfl⟩ := hu
    have he : (y * (↑(u⁻¹) : S)) * (u : S) = y := by
      rw [mul_assoc, Units.inv_mul, mul_one]
    refine ⟨_, ⟨?_, he⟩, ?_⟩
    · rw [mul_pow, hy, ← hx, ← mul_pow, Units.mul_inv, one_pow]
    · rintro z ⟨_,hz⟩
      rw [← hz, mul_assoc, Units.mul_inv, mul_one]
  · intro b
    constructor
    · rintro ⟨e,c,h⟩
      refine ⟨c, Units.ext ?_⟩
      have hi : Function.Injective (algebraMap R (Roots n b)) :=
        AdjoinRoot.of.injective_of_degree_ne_zero (deg hn b)
      apply hi
      rw [← e.commutes, ← pow_t, map_pow, h, mul_pow, pow_t,
        Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
    · rintro ⟨c,h⟩
      obtain ⟨f,hf⟩ := scale c h
      obtain ⟨g,hg⟩ := scale c⁻¹ (show b = (c⁻¹) ^ n * a by
        rw [h, inv_pow, inv_mul_cancel_left])
      exact ⟨AlgEquiv.ofAlgHom f g (reverseScale c⁻¹ g f hg (by rw [inv_inv]; exact hf))
        (reverseScale c f g hf hg), c, hf⟩
