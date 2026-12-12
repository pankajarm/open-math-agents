import OMAStatements.S_mo_326918
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_326918
noncomputable section

lemma aug_of (R : Type*) [CommRing R] (H : Type*) [Group H] (h : H) :
    augHom R H (MonoidAlgebra.single h 1) = 1 := by
  unfold augHom
  rw [MonoidAlgebra.liftNCRingHom_single]
  simp

lemma aug_single (R : Type*) [CommRing R] (H : Type*) [Group H] (h : H) (c : R) :
    augHom R H (MonoidAlgebra.single h c) = c := by
  unfold augHom
  rw [MonoidAlgebra.liftNCRingHom_single]
  simp

lemma smul_eq_single_mul (R : Type*) [CommRing R] (H : Type*) [Group H] (c : R)
    (β : MonoidAlgebra R H) : c • β = MonoidAlgebra.single (1 : H) c * β := by
  induction β using MonoidAlgebra.induction_on with
  | of δ =>
    change c • MonoidAlgebra.single δ (1 : R) = MonoidAlgebra.single (1 : H) c * MonoidAlgebra.single δ 1
    rw [MonoidAlgebra.smul_single', MonoidAlgebra.single_mul_single, one_mul]
  | add u v ihu ihv => rw [smul_add, mul_add, ihu, ihv]
  | smul r u ihu => rw [smul_smul, mul_comm c r, ← smul_smul, ihu, mul_smul_comm]

lemma aug_smul (R : Type*) [CommRing R] (H : Type*) [Group H] (c : R) (β : MonoidAlgebra R H) :
    augHom R H (c • β) = c * augHom R H β := by
  rw [smul_eq_single_mul, map_mul, aug_single]

section triv
variable (p : ℕ) [Fact p.Prime] (Δ : Type*) [Group Δ] [Fintype Δ]
    (hcop : p.Coprime (Fintype.card Δ))

lemma of_mul_triv (δ : Δ) :
    MonoidAlgebra.single δ (1 : ℤ_[p]) * trivialIdem p Δ hcop = trivialIdem p Δ hcop := by
  unfold trivialIdem
  simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft δ) _ _ (fun _ => rfl)

lemma triv_mul_of (δ : Δ) :
    trivialIdem p Δ hcop * MonoidAlgebra.single δ (1 : ℤ_[p]) = trivialIdem p Δ hcop := by
  unfold trivialIdem
  simp only [Finset.sum_mul, MonoidAlgebra.single_mul_single, mul_one]
  exact Fintype.sum_equiv (Equiv.mulRight δ) _ _ (fun _ => rfl)

lemma mul_triv (x : MonoidAlgebra ℤ_[p] Δ) :
    x * trivialIdem p Δ hcop = augHom ℤ_[p] Δ x • trivialIdem p Δ hcop := by
  induction x using MonoidAlgebra.induction_on with
  | of δ =>
    change MonoidAlgebra.single δ (1 : ℤ_[p]) * _ = augHom ℤ_[p] Δ (MonoidAlgebra.single δ 1) • _
    rw [of_mul_triv, aug_of, one_smul]
  | add u v ihu ihv => rw [add_mul, ihu, ihv, map_add, add_smul]
  | smul r u ihu => rw [smul_mul_assoc, ihu, aug_smul, smul_smul]

lemma triv_mul (x : MonoidAlgebra ℤ_[p] Δ) :
    trivialIdem p Δ hcop * x = augHom ℤ_[p] Δ x • trivialIdem p Δ hcop := by
  induction x using MonoidAlgebra.induction_on with
  | of δ =>
    change _ * MonoidAlgebra.single δ (1 : ℤ_[p]) = augHom ℤ_[p] Δ (MonoidAlgebra.single δ 1) • _
    rw [triv_mul_of, aug_of, one_smul]
  | add u v ihu ihv => rw [mul_add, ihu, ihv, map_add, add_smul]
  | smul r u ihu => rw [mul_smul_comm, ihu, aug_smul, smul_smul]

lemma aug_triv : augHom ℤ_[p] Δ (trivialIdem p Δ hcop) = 1 := by
  unfold trivialIdem
  simp only [map_sum, aug_single, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact IsUnit.mul_val_inv _

lemma aug_prim_zero (e : MonoidAlgebra ℤ_[p] Δ) (he : IsPrimitiveIdem e)
    (hne : e ≠ trivialIdem p Δ hcop) : augHom ℤ_[p] Δ e = 0 := by
  obtain ⟨hee, _, hprim⟩ := he
  set e1 := trivialIdem p Δ hcop
  have ha : augHom ℤ_[p] Δ e * augHom ℤ_[p] Δ e = augHom ℤ_[p] Δ e := by
    rw [← map_mul, hee]
  have h01 : augHom ℤ_[p] Δ e = 0 ∨ augHom ℤ_[p] Δ e = 1 := by
    have : augHom ℤ_[p] Δ e * (augHom ℤ_[p] Δ e - 1) = 0 := by rw [mul_sub, ha, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases h01 with h | h
  · exact h
  exfalso
  have h1 : e * e1 = e1 := by rw [mul_triv, h, one_smul]
  have h2 : e1 * e = e1 := by rw [triv_mul, h, one_smul]
  have h3 : e1 * e1 = e1 := by rw [mul_triv, aug_triv, one_smul]
  rcases hprim e1 (e - e1) h3 (by rw [mul_sub, sub_mul, sub_mul, hee, h1, h2, h3]; abel)
    (by rw [mul_sub, h2, h3, sub_self]) (by abel) with h4 | h4
  · have := aug_triv p Δ hcop
    rw [← show e1 = trivialIdem p Δ hcop from rfl, h4, map_zero] at this
    exact zero_ne_one this
  · exact hne (sub_eq_zero.mp h4)

end triv

section part1
variable (K E F : Type*) [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
    (p : ℕ) [Fact p.Prime] (n : ℕ)

lemma aug_phi_single (δ : F ≃ₐ[E] F) (c : ℤ_[p]) :
    augHom (ZMod (p ^ n)) (F ≃ₐ[K] F) (padicToZModGroupHom K E F p n (MonoidAlgebra.single δ c)) =
      PadicInt.toZModPow n c := by
  unfold padicToZModGroupHom
  rw [MonoidAlgebra.liftNCRingHom_single, map_mul]
  simp [aug_single, aug_of]

lemma aug_phi (x : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F)) :
    augHom (ZMod (p ^ n)) (F ≃ₐ[K] F) (padicToZModGroupHom K E F p n x) =
      PadicInt.toZModPow n (augHom ℤ_[p] _ x) := by
  induction x using MonoidAlgebra.induction_on with
  | of δ =>
    change augHom (ZMod (p ^ n)) (F ≃ₐ[K] F) (padicToZModGroupHom K E F p n
      (MonoidAlgebra.single δ 1)) = PadicInt.toZModPow n (augHom ℤ_[p] _ (MonoidAlgebra.single δ 1))
    rw [aug_phi_single, aug_single]
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv, map_add, map_add]
  | smul c u ih =>
    rw [smul_eq_single_mul, map_mul, map_mul, aug_phi_single, ih, map_mul, aug_single, map_mul]

end part1

section part2
variable (E F : Type*) [Field E] [Field F] [NumberField F] [Algebra E F]
    (p : ℕ) [Fact p.Prime]

lemma hkill' (m : ℕ) (x : UnitModPow F p m) : (p ^ m) • x = 0 := by
  refine QuotientAddGroup.induction_on x (fun u => ?_)
  change (QuotientAddGroup.mk ((p ^ m) • u) : UnitModPow F p m) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨u, rfl⟩

lemma zval_add (m : ℕ) (a b : ZMod (p ^ m)) (y : UnitModPow F p m) :
    (a + b).val • y = a.val • y + b.val • y := by
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  exact congrArg (fun f : AddMonoid.End (UnitModPow F p m) => f y)
    (map_add (zmodEnd (UnitModPow F p m) (p ^ m) (hkill' F p m)) a b)

lemma zval_mul (m : ℕ) (a b : ZMod (p ^ m)) (y : UnitModPow F p m) :
    (a * b).val • y = a.val • (b.val • y) := by
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero⟩
  exact congrArg (fun f : AddMonoid.End (UnitModPow F p m) => f y)
    (map_mul (zmodEnd (UnitModPow F p m) (p ^ m) (hkill' F p m)) a b)

lemma act_single (k : ℕ) (δ : F ≃ₐ[E] F) (c : ℤ_[p]) (y : UnitModPow F p k) :
    actModPow E F p k (MonoidAlgebra.single δ c) y =
      (PadicInt.toZModPow k c).val • (galActModPow E F p k δ y) := by
  unfold actModPow
  rw [MonoidAlgebra.liftNCRingHom_single]
  rfl

lemma act_fixed (m : ℕ) (y : UnitModPow F p m) (hy : ∀ δ, galActModPow E F p m δ y = y)
    (α : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F)) :
    actModPow E F p m α y = (PadicInt.toZModPow m (augHom ℤ_[p] _ α)).val • y := by
  induction α using MonoidAlgebra.induction_on with
  | of δ =>
    change actModPow E F p m (MonoidAlgebra.single δ 1) y =
      (PadicInt.toZModPow m (augHom ℤ_[p] _ (MonoidAlgebra.single δ 1))).val • y
    rw [act_single, hy, aug_single]
  | add u v ihu ihv =>
    rw [map_add, map_add, map_add, zval_add]
    change actModPow E F p m u y + actModPow E F p m v y = _
    rw [ihu, ihv]
  | smul c u ih =>
    rw [smul_eq_single_mul, map_mul, map_mul, map_mul, aug_single, zval_mul]
    change actModPow E F p m (MonoidAlgebra.single 1 c) (actModPow E F p m u y) = _
    rw [act_single, map_one, ih]
    rfl

end part2


section fin
variable (K E F : Type*) [Field K] [Field E] [Field F]
    [NumberField K] [NumberField F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
    (p : ℕ) [Fact p.Prime]

lemma incl_fixed (δ : F ≃ₐ[E] F) (u : UnitAdd K) :
    galActUnit E F δ (inclUnits K F u) = inclUnits K F u := by
  apply Additive.toMul.injective
  apply Units.ext
  apply NumberField.RingOfIntegers.ext
  change δ (algebraMap K F (((Additive.toMul u : (NumberField.RingOfIntegers K)ˣ) :
    NumberField.RingOfIntegers K) : K)) = algebraMap K F _
  rw [IsScalarTower.algebraMap_apply K E F, AlgEquiv.commutes]

lemma modpow_fixed (m : ℕ) (δ : F ≃ₐ[E] F) (u : UnitAdd K) :
    galActModPow E F p m δ (mapOKModPow K F p m u) = mapOKModPow K F p m u := by
  change (QuotientAddGroup.mk (galActUnit E F δ (inclUnits K F u)) : UnitModPow F p m) =
    QuotientAddGroup.mk (inclUnits K F u)
  rw [incl_fixed]

lemma ok_zero (e : MonoidAlgebra ℤ_[p] (F ≃ₐ[E] F)) (he : augHom ℤ_[p] _ e = 0) (m : ℕ)
    (u : UnitAdd K) (h : actModPow E F p m e (mapOKModPow K F p m u) = mapOKModPow K F p m u) :
    mapOKModPow K F p m u = 0 := by
  rw [← h, act_fixed E F p m _ (fun δ => modpow_fixed K E F p m δ u) e, he, map_zero,
    ZMod.val_zero, zero_smul]

lemma pu_ext (a b : PadicUnits F p) (h : ∀ m, a.val m = b.val m) : a = b := by
  cases a; cases b; congr 1; exact funext h

end fin

end
end OMA.S_mo_326918

open OMA.S_mo_326918 in
theorem OMA.solution : type_of% @OMA.S_mo_326918.main := by
  intro p _ K E F _ _ _ _ _ _ _ _ _ _ _ _ hcop e he hne n
  have ha := aug_prim_zero p _ hcop e he hne
  refine ⟨fun y => ?_, fun W hW => ⟨?_, ?_⟩⟩
  · rw [RingHom.mem_ker, map_mul, aug_phi, ha, map_zero, zero_mul]
  · intro u v h
    induction v using QuotientAddGroup.induction_on with
    | H w =>
    have hw : actPadic E F p e w.1 = w.1 := hW w.2
    have h2 : actModPow E F p n e (w.1.val n) = w.1.val n :=
      congrArg (fun z => PadicUnits.val z n) hw
    change mapOKModPow K F p n u = w.1.val n at h
    rw [← h] at h2
    exact ok_zero K E F p e ha n u h2
  · intro u w hwW hw
    subst hw
    have hw : actPadic E F p e (mapOKPadic K F p u) = mapOKPadic K F p u := hW hwW
    exact pu_ext F p _ _ (fun m => ok_zero K E F p e ha m u
      (congrArg (fun z => PadicUnits.val z m) hw))
