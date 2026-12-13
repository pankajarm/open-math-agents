import OMAStatements.S_mo_270846
import Mathlib
-- Credit: @pankajarm

namespace OMA.X213W2A

def consAdd (n : ℕ) : ℤ × (Fin n → ℤ) ≃+ (Fin (n + 1) → ℤ) :=
  { Fin.consEquiv (fun _ : Fin (n + 1) => ℤ) with
    map_add' := by
      intro a b
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [Fin.consEquiv]
      · intro j; simp [Fin.consEquiv] }

theorem h2iso (g : ℕ) (hg : 2 ≤ g) {H2 : Type*} [AddCommGroup H2]
    (i2 : ℤ →+ H2) (p2 : H2 →+ (Fin (2 * g) → ℤ))
    (hk2 : ∀ m : ℤ, i2 m = 0 ↔ ∃ n : ℤ, ((2 : ℤ) - 2 * (g : ℤ)) * n = m)
    (hp2 : ∀ x : H2, p2 x = 0 ↔ ∃ m : ℤ, i2 m = x)
    (hs : Function.Surjective p2) :
    Nonempty (H2 ≃+ (Fin (2 * g) → ℤ) × ZMod (2 * g - 2)) := by
  classical
  have hcast : (((2 * g - 2 : ℕ)) : ℤ) = 2 * (g : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hz : i2 ((2 * g - 2 : ℕ) : ℤ) = 0 := by
    rw [hk2]; exact ⟨-1, by rw [hcast]; ring⟩
  let j : ZMod (2 * g - 2) →+ H2 := ZMod.lift (2 * g - 2) ⟨i2, hz⟩
  have hj : ∀ m : ℤ, j (m : ZMod (2 * g - 2)) = i2 m := by
    intro m; simp [j, ZMod.lift_coe]
  choose c hc using fun k : Fin (2 * g) => hs (Pi.single k 1)
  let s : (Fin (2 * g) → ℤ) →+ H2 :=
    ((Pi.basisFun ℤ (Fin (2 * g))).constr ℤ c).toAddMonoidHom
  have hps : ∀ y, p2 (s y) = y := by
    intro y
    have : (p2.toIntLinearMap ∘ₗ (Pi.basisFun ℤ (Fin (2 * g))).constr ℤ c) = LinearMap.id := by
      apply (Pi.basisFun ℤ (Fin (2 * g))).ext
      intro k
      simp [hc]
    exact congrArg (fun f => f y) this
  have hpj : ∀ z, p2 (j z) = 0 := by
    intro z
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
    rw [hp2]; exact ⟨m, (hj m).symm⟩
  let φ : (Fin (2 * g) → ℤ) × ZMod (2 * g - 2) →+ H2 :=
    (s.comp (AddMonoidHom.fst _ _)) + (j.comp (AddMonoidHom.snd _ _))
  have hφ : ∀ y z, φ (y, z) = s y + j z := fun _ _ => rfl
  have hbij : Function.Bijective φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨y, z⟩ h
      rw [hφ] at h
      have hy : y = 0 := by
        have := congrArg p2 h
        rwa [map_add, hps, hpj, add_zero, map_zero] at this
      subst hy
      rw [map_zero, zero_add] at h
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
      rw [hj, hk2] at h
      obtain ⟨n, rfl⟩ := h
      refine Prod.ext rfl ?_
      show (((2 - 2 * (g : ℤ)) * n : ℤ) : ZMod (2 * g - 2)) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hcast]
      exact ⟨-n, by ring⟩
    · intro x
      obtain ⟨m, hm⟩ := (hp2 (x - s (p2 x))).1 (by rw [map_sub, hps, sub_self])
      refine ⟨(p2 x, (m : ZMod (2 * g - 2))), ?_⟩
      rw [hφ, hj, hm]; abel
  exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩

theorem solution' :
    ∀ (g : ℕ), 2 ≤ g →
      ∀ {H0 H1 H2 H3 K0 K1 : Type*}
        [AddCommGroup H0] [AddCommGroup H1] [AddCommGroup H2] [AddCommGroup H3]
        [AddCommGroup K0] [AddCommGroup K1]
        (i1 : (Fin (2 * g) → ℤ) →+ H1)
        (d1 : H1 →+ ℤ)
        (i2 : ℤ →+ H2)
        (p2 : H2 →+ (Fin (2 * g) → ℤ)),
        Function.Injective i1 →
        (∀ x : H1, d1 x = 0 ↔ ∃ y : Fin (2 * g) → ℤ, i1 y = x) →
        (∀ n : ℤ, ((2 : ℤ) - 2 * (g : ℤ)) * n = 0 ↔ ∃ x : H1, d1 x = n) →
        (∀ m : ℤ, i2 m = 0 ↔ ∃ n : ℤ, ((2 : ℤ) - 2 * (g : ℤ)) * n = m) →
        (∀ x : H2, p2 x = 0 ↔ ∃ m : ℤ, i2 m = x) →
        Function.Surjective p2 →
        Nonempty (H0 ≃+ ℤ) →
        Nonempty (H3 ≃+ ℤ) →
        Nonempty (K0 ≃+ H0 × H2) →
        Nonempty (K1 ≃+ H1 × H3) →
        Nonempty (H1 ≃+ (Fin (2 * g) → ℤ)) ∧
        Nonempty (H2 ≃+ (Fin (2 * g) → ℤ) × ZMod (2 * g - 2)) ∧
        Nonempty (K0 ≃+ (Fin (2 * g + 1) → ℤ) × ZMod (2 * g - 2)) ∧
        Nonempty (K1 ≃+ (Fin (2 * g + 1) → ℤ)) := by
  intro g hg H0 H1 H2 H3 K0 K1 _ _ _ _ _ _ i1 d1 i2 p2 hi1 hk1 hd1 hk2 hp2 hs
    ⟨e0⟩ ⟨e3⟩ ⟨f0⟩ ⟨f1⟩
  have hne : ((2 : ℤ) - 2 * (g : ℤ)) ≠ 0 := by omega
  have hd0 : ∀ x, d1 x = 0 := by
    intro x
    obtain h := (hd1 (d1 x)).2 ⟨x, rfl⟩
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hne
    · exact h
  have hbij : Function.Bijective i1 :=
    ⟨hi1, fun x => (hk1 x).1 (hd0 x)⟩
  let E1 : H1 ≃+ (Fin (2 * g) → ℤ) := (AddEquiv.ofBijective i1 hbij).symm
  obtain ⟨E2⟩ := h2iso g hg i2 p2 hk2 hp2 hs
  refine ⟨⟨E1⟩, ⟨E2⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact f0.trans ((e0.prodCongr E2).trans
      ((AddEquiv.prodAssoc (M := ℤ) (N := Fin (2 * g) → ℤ) (P := ZMod (2 * g - 2))).symm.trans
        ((consAdd (2 * g)).prodCongr (AddEquiv.refl _))))
  · exact f1.trans ((E1.prodCongr e3).trans
      ((AddEquiv.prodComm).trans (consAdd (2 * g))))

end OMA.X213W2A

theorem OMA.solution : type_of% @OMA.S_mo_270846.main := OMA.X213W2A.solution'
