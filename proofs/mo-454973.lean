import OMAStatements.S_mo_454973
import Mathlib

namespace OMA.S_mo_454973.Aux

theorem redA : ∀ p q r s : Fin 3,
    let M := fun x y : Fin 3 => ![![0,1,2],![1,p,q],![2,r,s]] x y
    ((∀ x y z, M x y = M x z → y = z) ∧ (∀ x y z, M y x = M z x → y = z)) →
    p = 2 ∧ q = 0 ∧ r = 0 ∧ s = 1 := by decide

theorem redB : ∀ p0 p1 p2 q0 q1 q2 : Fin 3,
    let M := fun x y : Fin 3 => ![![0,1,2],![p0,p1,p2],![q0,q1,q2]] x y
    ((∀ x y z, M x y = M x z → y = z) ∧ (∀ x y z, M y x = M z x → y = z)) →
    (∀ x y x' y' : Fin 3, x + y = x' + y' → M x y = M x' y' → x = x') →
    p0 = 2 ∧ p1 = 0 ∧ p2 = 1 ∧ q0 = 1 ∧ q1 = 2 ∧ q2 = 0 := by decide

theorem two : ∀ a b c d : Fin 2, a ≠ b → a ≠ c → d ≠ b → d ≠ c → a = d := by decide

def T0fun (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 := (p.1 + p.2, 2 * p.1 + p.2)
def T0inv (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 := (p.2 - p.1, 2 * p.1 - p.2)

def T0 : Equiv.Perm (Fin 3 × Fin 3) where
  toFun := T0fun
  invFun := T0inv
  left_inv := by intro p; revert p; decide
  right_inv := by intro p; revert p; decide

theorem T0_wm : OMA.S_mo_454973.WellMixing T0 := by
  unfold OMA.S_mo_454973.WellMixing OMA.S_mo_454973.Latin
  show (_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _)
  simp only [T0, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  decide

theorem sub_perm {n : ℕ} (hn : n ≤ 1) (S T : Equiv.Perm (OMA.S_mo_454973.Square n)) : S = T := by
  have : Subsingleton (Fin n) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl <;> infer_instance
  ext p <;> exact congrArg _ (Subsingleton.elim _ _)

theorem part3 (S : Equiv.Perm (OMA.S_mo_454973.Square 3)) (hS : OMA.S_mo_454973.WellMixing S) :
    OMA.S_mo_454973.Isotopic T0 S := by
  obtain ⟨hA, hB, -, -⟩ := hS
  set A : Fin 3 → Fin 3 → Fin 3 := fun x y => (S (x, y)).1 with hAdef
  set B : Fin 3 → Fin 3 → Fin 3 := fun x y => (S (x, y)).2 with hBdef
  let r : Equiv.Perm (Fin 3) := Equiv.ofBijective (fun y => A 0 y)
    (Finite.injective_iff_bijective.mp (fun y z h => hA.1 0 y z h))
  have hr : ∀ y, r.symm (A 0 y) = y := fun y => r.symm_apply_apply y
  have cinj : Function.Injective (fun x => r.symm (A x 0)) := by
    intro x z h
    exact hA.2 0 x z (r.symm.injective h)
  let c : Equiv.Perm (Fin 3) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp cinj)
  have hc : ∀ x, r.symm (A (c.symm x) 0) = x := fun x => c.apply_symm_apply x
  have hc0 : c.symm 0 = 0 := by
    apply c.injective
    rw [c.apply_symm_apply]
    exact (hr 0).symm
  have binj : Function.Injective (fun y => B (c.symm 0) y) := fun y z h => hB.1 _ y z h
  let ρ : Equiv.Perm (Fin 3) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp binj)
  have hρ : ∀ y, ρ.symm (B (c.symm 0) y) = y := fun y => ρ.symm_apply_apply y
  set a : Fin 3 → Fin 3 → Fin 3 := fun x y => r.symm (A (c.symm x) y) with ha
  set b : Fin 3 → Fin 3 → Fin 3 := fun x y => ρ.symm (B (c.symm x) y) with hb
  have aL : (∀ x y z, a x y = a x z → y = z) ∧ (∀ x y z, a y x = a z x → y = z) := by
    refine ⟨fun x y z h => hA.1 _ y z (r.symm.injective h), fun x y z h => ?_⟩
    exact c.symm.injective (hA.2 x _ _ (r.symm.injective h))
  have bL : (∀ x y z, b x y = b x z → y = z) ∧ (∀ x y z, b y x = b z x → y = z) := by
    refine ⟨fun x y z h => hB.1 _ y z (ρ.symm.injective h), fun x y z h => ?_⟩
    exact c.symm.injective (hB.2 x _ _ (ρ.symm.injective h))
  have a0y : ∀ y, a 0 y = y := by intro y; simp only [ha, hc0]; exact hr y
  have ax0 : ∀ x, a x 0 = x := hc
  have b0y : ∀ y, b 0 y = y := hρ
  have orth : ∀ x y x' y', a x y = a x' y' → b x y = b x' y' → x = x' ∧ y = y' := by
    intro x y x' y' h1 h2
    have e1 := r.symm.injective h1
    have e2 := ρ.symm.injective h2
    have : S (c.symm x, y) = S (c.symm x', y') := Prod.ext e1 e2
    have := Prod.ext_iff.1 (S.injective this)
    exact ⟨c.symm.injective this.1, this.2⟩
  have aM : a = fun x y : Fin 3 => ![![0,1,2],![1,a 1 1,a 1 2],![2,a 2 1,a 2 2]] x y := by
    funext x y
    fin_cases x <;> fin_cases y <;> simp [a0y, ax0]
  have hav := redA (a 1 1) (a 1 2) (a 2 1) (a 2 2) (by rw [← aM]; exact aL)
  have aval : ∀ x y, a x y = x + y := by
    intro x y
    rw [aM]
    obtain ⟨e1, e2, e3, e4⟩ := hav
    rw [e1, e2, e3, e4]
    revert x y
    decide
  have bM : b = fun x y : Fin 3 =>
      ![![0,1,2],![b 1 0, b 1 1, b 1 2],![b 2 0, b 2 1, b 2 2]] x y := by
    funext x y
    fin_cases x <;> fin_cases y <;> simp [b0y]
  have hbv := redB (b 1 0) (b 1 1) (b 1 2) (b 2 0) (b 2 1) (b 2 2) (by rw [← bM]; exact bL)
    (by
      intro x y x' y' h1 h2
      rw [← bM] at h2
      exact (orth x y x' y' (by rw [aval, aval]; exact h1) h2).1)
  have bval : ∀ x y, b x y = 2 * x + y := by
    intro x y
    rw [bM]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hbv
    rw [e1, e2, e3, e4, e5, e6]
    revert x y
    decide
  refine ⟨r.symm, ρ.symm, c.symm, Equiv.refl _, Equiv.refl _, Equiv.refl _,
    Or.inl rfl, Or.inl rfl, ?_⟩
  apply Equiv.ext
  rintro ⟨x, y⟩
  apply Prod.ext
  · show (T0fun (x, y)).1 = _
    simp only [Equiv.trans_apply, Equiv.refl_apply, Equiv.prodCongr_apply, Prod.map]
    exact (aval x y).symm
  · show (T0fun (x, y)).2 = _
    simp only [Equiv.trans_apply, Equiv.refl_apply, Equiv.prodCongr_apply, Prod.map]
    exact (bval x y).symm

end OMA.S_mo_454973.Aux

theorem OMA.solution : type_of% @OMA.S_mo_454973.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have : Subsingleton (Fin n) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl <;> infer_instance
    refine ⟨Equiv.refl _, ⟨⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩,
      ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩,
      ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩,
      ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩⟩, ?_⟩
    intro S _
    exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.refl _,
      Or.inl rfl, Or.inl rfl, OMA.S_mo_454973.Aux.sub_perm hn _ _⟩
  · intro T hT
    obtain ⟨hA, hB, -, -⟩ := hT
    have e1 : (T (0, 0)).1 = (T (1, 1)).1 := by
      apply OMA.S_mo_454973.Aux.two
      · intro h; exact absurd (hA.1 0 0 1 h) (by decide)
      · intro h; exact absurd (hA.2 0 0 1 h) (by decide)
      · intro h; exact absurd (hA.2 1 1 0 h) (by decide)
      · intro h; exact absurd (hA.1 1 1 0 h) (by decide)
    have e2 : (T (0, 0)).2 = (T (1, 1)).2 := by
      apply OMA.S_mo_454973.Aux.two
      · intro h; exact absurd (hB.1 0 0 1 h) (by decide)
      · intro h; exact absurd (hB.2 0 0 1 h) (by decide)
      · intro h; exact absurd (hB.2 1 1 0 h) (by decide)
      · intro h; exact absurd (hB.1 1 1 0 h) (by decide)
    have := T.injective (Prod.ext e1 e2)
    exact absurd this (by decide)
  · exact ⟨OMA.S_mo_454973.Aux.T0, OMA.S_mo_454973.Aux.T0_wm,
      fun S hS => OMA.S_mo_454973.Aux.part3 S hS⟩
