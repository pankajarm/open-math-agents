import OMAStatements.S_mo_473433
import Mathlib

namespace OMA.W3001

universe u

/-- Every element killed by 2 is divisible by 2. -/
def P2 (M : Type*) [AddCommGroup M] [Module (ZMod 4) M] : Prop :=
  ∀ m : M, (2 : ZMod 4) • m = 0 → ∃ y : M, m = (2 : ZMod 4) • y

lemma zmod4_half : ∀ a : ZMod 4, 2 * a = 0 → a = 2 * ((a.val / 2 : ℕ) : ZMod 4) := by
  decide

lemma p2_free (I : Type*) : P2 (I →₀ ZMod 4) := by
  intro m hm
  refine ⟨m.mapRange (fun a : ZMod 4 => ((a.val / 2 : ℕ) : ZMod 4)) (by decide), ?_⟩
  ext i
  have h := congrArg (fun f => f i) hm
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
  exact zmod4_half _ h

lemma p2_equiv {N M : Type*} [AddCommGroup N] [Module (ZMod 4) N] [AddCommGroup M]
    [Module (ZMod 4) M] (e : N ≃ₗ[ZMod 4] M) (h : P2 N) : P2 M := by
  intro m hm
  obtain ⟨y, hy⟩ := h (e.symm m) (by rw [← map_smul, hm, map_zero])
  exact ⟨e y, by rw [← map_smul, ← hy, LinearEquiv.apply_symm_apply]⟩

lemma p2_up {F M : Type*} [AddCommGroup F] [Module (ZMod 4) F] [AddCommGroup M]
    [Module (ZMod 4) M] (d : F →ₗ[ZMod 4] M) (hd : Function.Surjective d)
    (hF : P2 F) (hK : P2 (LinearMap.ker d)) : P2 M := by
  intro m hm
  obtain ⟨f, rfl⟩ := hd m
  have h2f : (2 : ZMod 4) • f ∈ LinearMap.ker d := by
    rw [LinearMap.mem_ker, map_smul, hm]
  obtain ⟨k, hk⟩ := hK ⟨_, h2f⟩ (by
    ext
    simp only [SetLike.val_smul, ZeroMemClass.coe_zero, smul_smul]
    have : (2 : ZMod 4) * 2 = 0 := by decide
    rw [this, zero_smul])
  have hk' : (2 : ZMod 4) • f = (2 : ZMod 4) • (k : F) := by
    have := congrArg Subtype.val hk
    simpa using this
  obtain ⟨g, hg⟩ := hF (f - k) (by rw [smul_sub, hk', sub_self])
  refine ⟨d g, ?_⟩
  have hdk : d k = 0 := k.2
  calc d f = d (f - k) := by rw [map_sub, hdk, sub_zero]
    _ = (2 : ZMod 4) • d g := by rw [hg, map_smul]

lemma p2_of_res : ∀ (n : ℕ) (M : ModuleCat.{u} (ZMod 4)),
    OMA.S_mo_473433.HasFreeResolution n M → P2 M := by
  intro n
  induction n with
  | zero =>
    intro M h
    obtain ⟨I, ⟨e⟩⟩ := h
    exact p2_equiv e (p2_free I)
  | succ n ih =>
    intro M h
    obtain ⟨I, d, hd, hK⟩ := h
    exact p2_up d hd (p2_free I) (ih _ hK)

/-- The ideal (2) of ZMod 4, which is ZMod 2 as a ZMod 4-module. -/
abbrev S2 : Submodule (ZMod 4) (ZMod 4) := Submodule.span (ZMod 4) {(2 : ZMod 4)}

lemma not_p2_S2 : ¬ P2 (ULift.{u} S2) := by
  intro h
  have h2 : (2 : ZMod 4) ∈ S2 := Submodule.mem_span_singleton_self _
  obtain ⟨y, hy⟩ := h (ULift.up ⟨2, h2⟩) (by
    apply ULift.ext
    apply Subtype.ext
    show (2 : ZMod 4) * 2 = 0
    decide)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.down.2
  have := congrArg (fun z => (z.down : ZMod 4)) hy
  simp only at this
  have e2 : ((((2 : ZMod 4) • y).down : S2) : ZMod 4) = 2 * (y.down : ZMod 4) := rfl
  rw [e2, ← hc, smul_eq_mul] at this
  revert this
  generalize c = c
  revert c
  decide

theorem aux : ¬ (∀ M : ModuleCat.{u} (ZMod 4), Finite M →
    ∃ n : ℕ, OMA.S_mo_473433.HasFreeResolution n M) := by
  intro h
  obtain ⟨n, hn⟩ := h (ModuleCat.of (ZMod 4) (ULift.{u} S2)) (by
    show Finite (ULift.{u} S2)
    infer_instance)
  exact not_p2_S2 (p2_of_res n _ hn)

end OMA.W3001

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473433.main) := OMA.W3001.aux

