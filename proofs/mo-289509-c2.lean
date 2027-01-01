import OMAStatements.S_mo_289509_c2
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.GroupTheory.OrderOfElement

private lemma liftDiv {A G : Type} [AddCommGroup A] [AddCommGroup G]
    (r : A →+ G) (d : ℕ) (hc : d.Coprime (Nat.card G))
    (h : Function.Bijective (fun z : r.ker => d • z)) (x : A) :
    ∃! z : A, d • z = x := by
  let m := Nat.card G
  obtain ⟨a, b, hab⟩ := hc.isCoprime
  have decomp (y : A) : a • (d • y) + b • (m • y) = y := by
    simpa only [add_smul, mul_smul, natCast_zsmul, one_smul, m] using
      congrArg (fun u : ℤ => u • y) hab
  have ker (y : A) : m • y ∈ r.ker := by
    rw [AddMonoidHom.mem_ker, map_nsmul]
    exact card_nsmul_eq_zero'
  obtain ⟨v, hv⟩ := h.surjective ⟨m • x, ker x⟩
  have hv' : d • (v : A) = m • x := congrArg Subtype.val hv
  let z := a • x + b • (v : A)
  have hz : d • z = x := by
    unfold z
    rw [smul_add, smul_comm d a, smul_comm d b, hv', decomp]
  refine ⟨z, hz, ?_⟩
  intro w hw
  have he : d • (w - z) = 0 := by rw [smul_sub, hw, hz, sub_self]
  have hm : (⟨m • (w - z), ker _⟩ : r.ker) = 0 := by
    apply h.injective
    apply Subtype.ext
    change d • (m • (w - z)) = d • (0 : A)
    rw [smul_comm d m, he, smul_zero, smul_zero]
  have hm' : m • (w - z) = 0 := congrArg Subtype.val hm
  apply sub_eq_zero.mp
  simpa only [he, hm', smul_zero, add_zero] using (decomp (w - z)).symm

theorem OMA.solution : type_of% @OMA.S_mo_289509_c2.main := by
  intro ℓ p hl K κ _ _ _ _ E F red _ hp hne hm n s c hc y B
  have hu : IsUnit ((p ^ n : ℕ) : ℤ_[ℓ]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact ((Nat.coprime_primes hl.out hp).mpr hne).pow_right n
  have hk : Function.Bijective (fun z : red.ker => (p ^ n : ℕ) • z) := by
    simpa only [Nat.cast_smul_eq_nsmul] using (hu.smul_bijective (β := red.ker))
  let M := p * ℓ * ∏ j, c j
  have hM : 0 < M := Nat.mul_pos (Nat.mul_pos hp.pos hl.out.pos)
    (Finset.prod_pos fun j _ => hc j)
  obtain ⟨q, hq, pr⟩ := Nat.exists_infinite_primes (max B M + 1)
  have hq' := Nat.lt_of_succ_le hq
  refine ⟨q, lt_of_le_of_lt (le_max_left _ _) hq', pr, ?_, ?_⟩
  · exact fun h => (not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) hq')) (Nat.le_of_dvd hM h)
  · exact fun j => liftDiv red _ (hm.pow_left n) hk (y (c j * q))
