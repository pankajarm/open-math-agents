import OMAStatements.S_mo_93177
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_93177

theorem dualF_lin {W M : Type} [CommRing W] [AddCommGroup M] [Module W M]
    {p : W} {σ σInv : W → W} {F V : M → M}
    (hσ : IsFrobeniusAuto p σ σInv) (hD : IsDieudonneModule p σ σInv F V)
    (φ : M → W) (hφ : IsWLinear W φ) : IsWLinear W (dualF σ V φ) := by
  obtain ⟨s1, s2, t1, t2, st, ts, sp⟩ := hσ
  obtain ⟨F1, F2, V1, V2, FV, VF, tf⟩ := hD
  refine ⟨fun x y => ?_, fun a x => ?_⟩
  · simp only [dualF, V1, hφ.1, s1]
  · simp only [dualF, V2, hφ.2, smul_eq_mul, s2, st]

theorem dualV_lin {W M : Type} [CommRing W] [AddCommGroup M] [Module W M]
    {p : W} {σ σInv : W → W} {F V : M → M}
    (hσ : IsFrobeniusAuto p σ σInv) (hD : IsDieudonneModule p σ σInv F V)
    (φ : M → W) (hφ : IsWLinear W φ) : IsWLinear W (dualV σInv F φ) := by
  obtain ⟨s1, s2, t1, t2, st, ts, sp⟩ := hσ
  obtain ⟨F1, F2, V1, V2, FV, VF, tf⟩ := hD
  refine ⟨fun x y => ?_, fun a x => ?_⟩
  · simp only [dualV, F1, hφ.1, t1]
  · simp only [dualV, F2, hφ.2, smul_eq_mul, t2, ts]

theorem F_inj {W M : Type} [CommRing W] [AddCommGroup M] [Module W M]
    {p : W} {σ σInv : W → W} {F V : M → M}
    (hD : IsDieudonneModule p σ σInv F V) (x y : M) (h : F x = F y) : x = y := by
  obtain ⟨F1, F2, V1, V2, FV, VF, tf⟩ := hD
  have h2 : p • x = p • y := by rw [← VF, ← VF, h]
  have : p • (x - y) = 0 := by rw [smul_sub, h2, sub_self]
  exact sub_eq_zero.mp (tf _ this)

theorem V_inj {W M : Type} [CommRing W] [AddCommGroup M] [Module W M]
    {p : W} {σ σInv : W → W} {F V : M → M}
    (hD : IsDieudonneModule p σ σInv F V) (x y : M) (h : V x = V y) : x = y := by
  obtain ⟨F1, F2, V1, V2, FV, VF, tf⟩ := hD
  have h2 : p • x = p • y := by rw [← FV, ← FV, h]
  have : p • (x - y) = 0 := by rw [smul_sub, h2, sub_self]
  exact sub_eq_zero.mp (tf _ this)

theorem F_sub {W M : Type} [CommRing W] [AddCommGroup M] [Module W M]
    {p : W} {σ σInv : W → W} {F V : M → M}
    (hD : IsDieudonneModule p σ σInv F V) (x y : M) : F (x - y) = F x - F y := by
  have h := hD.1 (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem eta_wd {W M : Type} [CommRing W] [AddCommGroup M] [Module W M]
    {p : W} {σ σInv : W → W} {F V : M → M} {L : M → Prop}
    (hσ : IsFrobeniusAuto p σ σInv) (hH : IsHondaSystem p σ σInv F V L)
    (ψ φ : M → W) (hψ : dualSubmodule W L ψ) (hφ : IsWLinear W φ)
    (hψφ : ∀ x : M, ψ x = dualF σ V φ x)
    (l y l' y' : M) (hl : L l) (hl' : L l') (h : l + F y = l' + F y') :
    σ (φ y) = σ (φ y') := by
  obtain ⟨hD, hL, hgen, hint⟩ := hH
  have hD' := hD
  obtain ⟨F1, F2, V1, V2, FV, VF, tf⟩ := hD'
  obtain ⟨s1, s2, t1, t2, st, ts, sp⟩ := hσ
  have hneg : ∀ z : M, L z → L (-z) := fun z hz => by
    have := hL.2.2 (-1) z hz; rwa [neg_one_smul] at this
  have hsub : L (l - l') := by rw [sub_eq_add_neg]; exact hL.2.1 _ _ hl (hneg _ hl')
  have heq : l - l' = F (y' - y) := by
    rw [F_sub hD]
    have : l - l' = F y' - F y := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm (F y'), ← h, add_comm]
    exact this
  obtain ⟨l'', hl'', hp⟩ := hint _ _ hsub heq
  have h2 : V (F (y' - y)) = V (p • l'') := by rw [← heq, hp]
  rw [VF, V2] at h2
  have hpi : σInv p = p := by have := ts p; rwa [sp] at this
  rw [hpi] at h2
  have h3 : y' - y = V l'' := by
    have : p • (y' - y - V l'') = 0 := by rw [smul_sub, h2, sub_self]
    exact sub_eq_zero.mp (tf _ this)
  have hφs : φ (y' - y) = φ y' - φ y := by
    have := hφ.1 (y' - y) y; rw [sub_add_cancel] at this; rw [this, add_sub_cancel_right]
  have h4 : σ (φ (y' - y)) = 0 := by
    rw [h3]; have := hψφ l''; rw [hψ.2 l'' hl''] at this; exact this.symm
  have h5 : σ (φ y') = σ (φ y) + σ (φ (y' - y)) := by rw [← s1, hφs, add_sub_cancel]
  rw [h5, h4, add_zero]

theorem part3b {W M : Type} [CommRing W] [AddCommGroup M] [Module W M]
    {p : W} {σ σInv : W → W} {F V : M → M} {L : M → Prop}
    (hσ : IsFrobeniusAuto p σ σInv) (hH : IsHondaSystem p σ σInv F V L)
    (ψ φ : M → W) (hψ : dualSubmodule W L ψ) (hφ : IsWLinear W φ)
    (hψφ : ∀ x : M, ψ x = dualF σ V φ x) :
    ∃ η : M → W, dualSubmodule W L η ∧ ∀ x : M, ψ x = p * η x := by
  have wd := eta_wd hσ hH ψ φ hψ hφ hψφ
  obtain ⟨hD, hL, hgen, hint⟩ := hH
  have hD' := hD
  obtain ⟨F1, F2, V1, V2, FV, VF, tf⟩ := hD'
  obtain ⟨s1, s2, t1, t2, st, ts, sp⟩ := hσ
  choose lx yx hlx hx using hgen
  have F0 : F 0 = 0 := by
    have := F1 0 0; rw [add_zero] at this
    have h2 : F 0 + F 0 = F 0 + 0 := by rw [← this, add_zero]
    exact add_left_cancel h2
  refine ⟨fun x => σ (φ (yx x)), ⟨⟨fun x y => ?_, fun a x => ?_⟩, fun l hl => ?_⟩, fun x => ?_⟩
  · show σ (φ (yx (x + y))) = σ (φ (yx x)) + σ (φ (yx y))
    have e : lx (x + y) + F (yx (x + y)) = (lx x + lx y) + F (yx x + yx y) := by
      rw [← hx (x + y), F1, add_add_add_comm, ← hx x, ← hx y]
    rw [wd _ _ _ _ (hlx _) (hL.2.1 _ _ (hlx x) (hlx y)) e, hφ.1, s1]
  · show σ (φ (yx (a • x))) = a * σ (φ (yx x))
    have e : lx (a • x) + F (yx (a • x)) = a • lx x + F (σInv a • yx x) := by
      rw [← hx, F2, st, ← smul_add, ← hx]
    rw [wd _ _ _ _ (hlx _) (hL.2.2 _ _ (hlx x)) e, hφ.2, smul_eq_mul, s2, st]
  · have e : lx l + F (yx l) = l + F 0 := by rw [← hx, F0, add_zero]
    show σ (φ (yx l)) = 0
    rw [wd _ _ _ _ (hlx _) hl e]
    have h0 := hφ.2 0 0; rw [zero_smul, zero_smul] at h0
    have h1 := s1 0 0; rw [add_zero] at h1
    rw [h0]
    have : σ 0 + σ 0 = σ 0 + 0 := by rw [← h1, add_zero]
    exact add_left_cancel this
  · show ψ x = p * σ (φ (yx x))
    rw [show ψ x = ψ (lx x + F (yx x)) by rw [← hx]]
    rw [hψ.1.1, hψ.2 _ (hlx x), zero_add, hψφ, dualF, VF, hφ.2, smul_eq_mul, s2, sp]

theorem part4 {W M : Type} [CommRing W] [AddCommGroup M] [Module W M]
    {p : W} {σ σInv : W → W} {F V : M → M} {L : M → Prop}
    (hσ : IsFrobeniusAuto p σ σInv) (hH : IsHondaSystem p σ σInv F V L)
    (π : M → M) (hπ : IsWLinear W π) (hπL : ∀ x : M, ∃ l : M, L l ∧ π x = V l)
    (hπV : ∀ l : M, L l → π (V l) = V l) (χ : M → W) (hχ : IsWLinear W χ) :
    ∃ α φ : M → W, dualSubmodule W L α ∧ IsWLinear W φ ∧
          ∀ x : M, χ x = α x + dualF σ V φ x := by
  have hσ' := hσ
  obtain ⟨hD, hL, hgen, hint⟩ := hH
  have hD' := hD
  obtain ⟨F1, F2, V1, V2, FV, VF, tf⟩ := hD'
  obtain ⟨s1, s2, t1, t2, st, ts, sp⟩ := hσ
  choose lx hlx hx using hπL
  have hφlin : IsWLinear W (fun x => σInv (χ (lx x))) := by
    refine ⟨fun x y => ?_, fun a x => ?_⟩
    · have : lx (x + y) = lx x + lx y :=
        V_inj hD _ _ (by rw [V1, ← hx, ← hx, ← hx, hπ.1])
      simp only [this, hχ.1, t1]
    · have : lx (a • x) = σ a • lx x :=
        V_inj hD _ _ (by rw [V2, ts, ← hx, ← hx, hπ.2])
      simp only [this, hχ.2, smul_eq_mul, t2, ts]
  have hFl := dualF_lin hσ' hD _ hφlin
  refine ⟨fun x => χ x - dualF σ V (fun x => σInv (χ (lx x))) x, fun x => σInv (χ (lx x)),
    ⟨⟨fun x y => ?_, fun a x => ?_⟩, fun l hl => ?_⟩, hφlin, fun x => ?_⟩
  · simp only [hχ.1, hFl.1]; abel
  · simp only [hχ.2, hFl.2, smul_eq_mul]; ring
  · have : lx (V l) = l := V_inj hD _ _ (by rw [← hx, hπV l hl])
    simp only [dualF, this, st, sub_self]
  · simp

end OMA.S_mo_93177

theorem OMA.solution : type_of% @OMA.S_mo_93177.main := by
  intro W M _ _ _ p σ σInv F V L hσ hH
  have hσ' := hσ
  have hH' := hH
  obtain ⟨hD, hL, hgen, hint⟩ := hH'
  have hD' := hD
  obtain ⟨F1, F2, V1, V2, FV, VF, tf⟩ := hD'
  obtain ⟨s1, s2, t1, t2, st, ts, sp⟩ := hσ'
  have hpi : σInv p = p := by have := ts p; rwa [sp] at this
  refine ⟨⟨fun φ hφ => ⟨OMA.S_mo_93177.dualF_lin hσ hD φ hφ, OMA.S_mo_93177.dualV_lin hσ hD φ hφ,
      fun a x => ?_, fun a x => ?_, fun x => ?_, fun x => ?_⟩, fun φ ψ x => ⟨?_, ?_⟩⟩,
    ⟨OMA.S_mo_93177.F_inj hD, OMA.S_mo_93177.V_inj hD, fun l m hl hm => ?_⟩,
    ⟨fun φ hφ => ⟨OMA.S_mo_93177.dualV σInv F φ, OMA.S_mo_93177.dualV_lin hσ hD φ hφ.1,
      fun x => ?_⟩, fun ψ φ hψ hφ hψφ => OMA.S_mo_93177.part3b hσ hH ψ φ hψ hφ hψφ⟩,
    fun π hπ h1 h2 χ hχ => OMA.S_mo_93177.part4 hσ hH π hπ h1 h2 χ hχ, ?_, ?_⟩
  · simp only [OMA.S_mo_93177.dualF, s2]
  · simp only [OMA.S_mo_93177.dualV, t2]
  · simp only [OMA.S_mo_93177.dualF, OMA.S_mo_93177.dualV, st, FV, hφ.2, smul_eq_mul]
  · simp only [OMA.S_mo_93177.dualF, OMA.S_mo_93177.dualV, ts, VF, hφ.2, smul_eq_mul]
  · simp only [OMA.S_mo_93177.dualF, s1]
  · simp only [OMA.S_mo_93177.dualV, t1]
  · have e : F (V l) = F (p • m) := by rw [hm]
    rw [FV, F2, sp] at e
    have e2 : l = F m := by
      have : p • (l - F m) = 0 := by rw [smul_sub, e, sub_self]
      exact sub_eq_zero.mp (tf _ this)
    obtain ⟨l', hl', hl'e⟩ := hint l m hl e2
    exact ⟨l', hl', by rw [hl'e, V2, hpi]⟩
  · simp only [OMA.S_mo_93177.dualF, OMA.S_mo_93177.dualV, st, FV, hφ.1.2, smul_eq_mul]
  · intro M₂ _ _ F₂ V₂ L₂ f hf
    refine ⟨fun φ hφ => ⟨⟨fun x y => ?_, fun a x => ?_⟩, fun x => ?_, fun x => ?_⟩,
      fun φ hφ => ⟨⟨fun x y => ?_, fun a x => ?_⟩, fun l hl => hφ.2 _ (hf.2.2.2 l hl)⟩⟩
    · simp only [OMA.S_mo_93177.dualMap, hf.1.1, hφ.1]
    · simp only [OMA.S_mo_93177.dualMap, hf.1.2, hφ.2]
    · simp only [OMA.S_mo_93177.dualMap, OMA.S_mo_93177.dualF, hf.2.2.1]
    · simp only [OMA.S_mo_93177.dualMap, OMA.S_mo_93177.dualV, hf.2.1]
    · simp only [OMA.S_mo_93177.dualMap, hf.1.1, hφ.1.1]
    · simp only [OMA.S_mo_93177.dualMap, hf.1.2, hφ.1.2]
  · refine ⟨fun x φ => ⟨?_, ?_⟩, fun l hl φ hφ => hφ.2 l hl⟩
    · simp only [OMA.S_mo_93177.evalMap, OMA.S_mo_93177.dualF, OMA.S_mo_93177.dualV, st]
    · simp only [OMA.S_mo_93177.evalMap, OMA.S_mo_93177.dualF, OMA.S_mo_93177.dualV, ts]
