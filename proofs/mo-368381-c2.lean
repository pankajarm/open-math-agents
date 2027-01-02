import OMAStatements.S_mo_368381_c2
open Filter OMA.S_mo_368381_c2

private lemma increasing {U V : Ultrafilter ℕ} (e : Hyper U ≃+* Hyper V) :
    Monotone e := by
  have sq (x : Hyper U) (hx : 0 ≤ x) : ∃ y : Hyper U, y*y = x := by
    induction x using Germ.inductionOn with
    | _ g =>
      refine ⟨(fun n => Real.sqrt (g n) : ℕ → ℝ), ?_⟩
      exact Germ.coe_eq.mpr ((Germ.coe_nonneg.mp hx).mono fun n hn => Real.mul_self_sqrt hn)
  intro x y hxy
  obtain ⟨z,hz⟩ := sq (y-x) (sub_nonneg.mpr hxy)
  apply sub_nonneg.mp
  rw [← map_sub, ← hz, map_mul]
  exact mul_self_nonneg _

private def natValue (U : Ultrafilter ℕ) (a : ℕ → ℕ) : Hyper U :=
  (fun n => (a n : ℝ) : ℕ → ℝ)

private lemma bigger {U : Ultrafilter ℕ} (x : Hyper U) :
    ∃ g : ℕ → ℕ, x ≤ natValue U g := by
  induction x using Germ.inductionOn with
  | _ f =>
    choose g h using fun n => exists_nat_ge (f n)
    exact ⟨g, Germ.coe_le.mpr (Eventually.of_forall h)⟩

private lemma transfer {U V : Ultrafilter ℕ} (e : Hyper U ≃+* Hyper V) {I : Type}
    (hu : Dominating U I) : Dominating V I := by
  obtain ⟨d, hd⟩ := hu
  choose a ha using fun i => bigger (e (natValue U (d i)))
  refine ⟨a, fun g => ?_⟩
  obtain ⟨b, hb⟩ := bigger (e.symm (natValue V g))
  obtain ⟨i, hi⟩ := hd b
  have hbi : natValue U b ≤ natValue U (d i) :=
    Germ.coe_le.mpr (hi.mono fun n hn => Nat.cast_le.mpr hn)
  have h := (increasing e (hb.trans hbi)).trans (ha i)
  rw [e.apply_symm_apply] at h
  exact ⟨i, (Germ.coe_le.mp h).mono fun n hn => Nat.cast_le.mp hn⟩

theorem OMA.solution : type_of% @OMA.S_mo_368381_c2.main := by
  intro U V
  refine ⟨?_, fun e => ⟨increasing e, fun _ => ⟨transfer e, transfer e.symm⟩⟩⟩
  intro f hf
  constructor
  · rintro ⟨s, hs, hj⟩
    let F : Hyper U →+* Hyper V :=
      { toFun := fun x => x.compTendsto f hf
        map_one' := rfl
        map_zero' := rfl
        map_mul' := fun x y => Germ.inductionOn₂ x y fun _ _ => rfl
        map_add' := fun x y => Germ.inductionOn₂ x y fun _ _ => rfl }
    have sur : Function.Surjective F := by
      intro x
      induction x using Germ.inductionOn with
      | _ g =>
        refine ⟨(g ∘ Function.invFunOn f s : ℕ → ℝ), ?_⟩
        apply Germ.coe_eq.mpr
        exact (show ∀ᶠ i in (V : Filter ℕ), i ∈ s from hs).mono
          fun i hi => congrArg g (hj.leftInvOn_invFunOn hi)
    have inj : Function.Injective F := by
      intro x y h
      by_contra hne
      have hz : F (x - y) = 0 := by rw [map_sub, h, sub_self]
      have h₁ := congrArg F (mul_inv_cancel₀ (sub_ne_zero.mpr hne))
      rw [map_mul, hz, zero_mul, map_one] at h₁
      exact zero_ne_one h₁
    exact ⟨RingEquiv.ofBijective F ⟨inj, sur⟩, fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨e, _, he⟩
    obtain ⟨x,hx⟩ := e.surjective (natValue V id)
    induction x using Germ.inductionOn with
    | _ g =>
      rw [he] at hx
      have h : ∀ᶠ n in (V : Filter ℕ), g (f n) = (n : ℝ) := Germ.coe_eq.mp hx
      refine ⟨{n | g (f n) = (n : ℝ)}, h, ?_⟩
      intro i hi j hj hij
      exact Nat.cast_injective (R := ℝ) (hi.symm.trans ((congrArg g hij).trans hj))
