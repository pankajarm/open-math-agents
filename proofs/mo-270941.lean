import OMAStatements.S_mo_270941
import Mathlib
-- Credit: @pankajarm

namespace OMA.X270941

open OMA.S_mo_270941

variable {G Γ A V : Type} [Group G] [Group Γ] [CommGroup A] [AddCommGroup V]

theorem norm_of_two (D : ReductiveGaloisData G Γ A V) (S : Subgroup G) (γ : Γ) (g1 g2 : G)
    (h1 : ∀ x : G, x ∈ S ↔ g1 * D.actG γ x * g1⁻¹ ∈ S)
    (h2 : ∀ x : G, x ∈ S ↔ g2 * D.actG γ x * g2⁻¹ ∈ S) :
    ∀ b : G, b ∈ S ↔ (g2 * g1⁻¹) * b * (g2 * g1⁻¹)⁻¹ ∈ S := by
  intro b
  have hy : D.actG γ ((D.actG γ).symm (g1⁻¹ * b * g1)) = g1⁻¹ * b * g1 :=
    MulEquiv.apply_symm_apply _ _
  set y := (D.actG γ).symm (g1⁻¹ * b * g1)
  have e1 : g1 * D.actG γ y * g1⁻¹ = b := by rw [hy]; group
  have e2 : g2 * D.actG γ y * g2⁻¹ = (g2 * g1⁻¹) * b * (g2 * g1⁻¹)⁻¹ := by rw [hy]; group
  calc b ∈ S ↔ g1 * D.actG γ y * g1⁻¹ ∈ S := by rw [e1]
    _ ↔ y ∈ S := (h1 y).symm
    _ ↔ g2 * D.actG γ y * g2⁻¹ ∈ S := h2 y
    _ ↔ _ := by rw [e2]

theorem conj_indep (D : ReductiveGaloisData G Γ A V) (γ : Γ) (g1 g2 : G)
    (hg1 : IsConjPair D γ g1) (hg2 : IsConjPair D γ g2) (t : G) (ht : t ∈ D.T) :
    g1 * D.actG γ t * g1⁻¹ = g2 * D.actG γ t * g2⁻¹ := by
  have hh : g2 * g1⁻¹ ∈ D.T := D.N_B_inter_N_T_eq_T _
    (norm_of_two D D.B γ g1 g2 hg1.1 hg2.1) (norm_of_two D D.T γ g1 g2 hg1.2 hg2.2)
  have hx : g1 * D.actG γ t * g1⁻¹ ∈ D.T := (hg1.2 t).mp ht
  have hc := congrArg Subtype.val (D.T_comm ⟨_, hh⟩ ⟨_, hx⟩)
  simp only [Subgroup.coe_mul] at hc
  calc g1 * D.actG γ t * g1⁻¹
      = (g2 * g1⁻¹) * (g1 * D.actG γ t * g1⁻¹) * (g2 * g1⁻¹)⁻¹ := by
        rw [hc]; group
    _ = g2 * D.actG γ t * g2⁻¹ := by group

noncomputable def cg (D : ReductiveGaloisData G Γ A V) (γ : Γ) : G :=
  (D.borel_torus_conj γ).choose

theorem cg_spec (D : ReductiveGaloisData G Γ A V) (γ : Γ) : IsConjPair D γ (cg D γ) :=
  (D.borel_torus_conj γ).choose_spec

noncomputable def cT (D : ReductiveGaloisData G Γ A V) (γ : Γ) : D.T →* D.T where
  toFun t := ⟨cg D γ * D.actG γ t.1 * (cg D γ)⁻¹, ((cg_spec D γ).2 t.1).mp t.2⟩
  map_one' := by ext; simp
  map_mul' x y := by
    ext
    simp only [Subgroup.coe_mul, map_mul]
    group

theorem cT_val (D : ReductiveGaloisData G Γ A V) (γ : Γ) (g : G) (hg : IsConjPair D γ g)
    (t : D.T) : (cT D γ t).1 = g * D.actG γ t.1 * g⁻¹ :=
  conj_indep D γ _ _ (cg_spec D γ) hg t.1 t.2

theorem conj_one (D : ReductiveGaloisData G Γ A V) : IsConjPair D 1 1 := by
  constructor <;> intro x <;> simp

theorem conj_mul (D : ReductiveGaloisData G Γ A V) (γ2 γ1 : Γ) (g2 g1 : G)
    (h2 : IsConjPair D γ2 g2) (h1 : IsConjPair D γ1 g1) :
    IsConjPair D (γ2 * γ1) (g2 * D.actG γ2 g1) := by
  have key : ∀ x : G, (g2 * D.actG γ2 g1) * D.actG (γ2 * γ1) x * (g2 * D.actG γ2 g1)⁻¹ =
      g2 * D.actG γ2 (g1 * D.actG γ1 x * g1⁻¹) * g2⁻¹ := by
    intro x
    simp only [map_mul, MulAut.mul_apply, map_inv]
    group
  constructor <;> intro x <;> rw [key]
  · exact (h1.1 x).trans (h2.1 _)
  · exact (h1.2 x).trans (h2.2 _)

theorem cT_one (D : ReductiveGaloisData G Γ A V) (t : D.T) : cT D 1 t = t := by
  ext
  rw [cT_val D 1 1 (conj_one D)]
  simp

theorem cT_mul (D : ReductiveGaloisData G Γ A V) (γ2 γ1 : Γ) (t : D.T) :
    cT D (γ2 * γ1) t = cT D γ2 (cT D γ1 t) := by
  ext
  rw [cT_val D _ _ (conj_mul D γ2 γ1 _ _ (cg_spec D γ2) (cg_spec D γ1)),
    cT_val D γ2 _ (cg_spec D γ2), cT_val D γ1 _ (cg_spec D γ1)]
  simp only [map_mul, MulAut.mul_apply, map_inv]
  group

theorem cT_surj (D : ReductiveGaloisData G Γ A V) (γ : Γ) (s : D.T) :
    cT D γ (cT D γ⁻¹ s) = s := by
  rw [← cT_mul, mul_inv_cancel, cT_one]

theorem actA_mul_inv (D : ReductiveGaloisData G Γ A V) (γ2 γ1 : Γ) (a : A) :
    (D.actA (γ2 * γ1))⁻¹ a = (D.actA γ1)⁻¹ ((D.actA γ2)⁻¹ a) := by
  rw [map_mul, mul_inv_rev, MulAut.mul_apply]

/-! Characters. -/

noncomputable def mfun (D : ReductiveGaloisData G Γ A V) (γ : Γ) (χ : CharGroup D) :
    CharGroup D :=
  ((D.actA γ)⁻¹ : MulAut A).toMonoidHom.comp (χ.comp (cT D γ))

theorem mfun_apply (D : ReductiveGaloisData G Γ A V) (γ : Γ) (χ : CharGroup D) (t : D.T) :
    mfun D γ χ t = (D.actA γ)⁻¹ (χ (cT D γ t)) := rfl

theorem mfun_one (D : ReductiveGaloisData G Γ A V) (χ : CharGroup D) : mfun D 1 χ = χ := by
  ext t
  rw [mfun_apply, cT_one, map_one, inv_one, MulAut.one_apply]

theorem mfun_mul (D : ReductiveGaloisData G Γ A V) (γ2 γ1 : Γ) (χ : CharGroup D) :
    mfun D (γ2 * γ1) χ = mfun D γ1 (mfun D γ2 χ) := by
  ext t
  rw [mfun_apply, mfun_apply, mfun_apply, cT_mul, actA_mul_inv]

theorem mfun_inv_left (D : ReductiveGaloisData G Γ A V) (γ : Γ) (χ : CharGroup D) :
    mfun D γ⁻¹ (mfun D γ χ) = χ := by
  rw [← mfun_mul, mul_inv_cancel, mfun_one]

theorem mfun_inv_right (D : ReductiveGaloisData G Γ A V) (γ : Γ) (χ : CharGroup D) :
    mfun D γ (mfun D γ⁻¹ χ) = χ := by
  rw [← mfun_mul, inv_mul_cancel, mfun_one]

noncomputable def mu (D : ReductiveGaloisData G Γ A V) (γ : Γ) : MulAut (CharGroup D) where
  toFun := mfun D γ
  invFun := mfun D γ⁻¹
  left_inv χ := mfun_inv_left D γ χ
  right_inv χ := mfun_inv_right D γ χ
  map_mul' χ1 χ2 := by
    ext t
    simp only [mfun_apply, MonoidHom.mul_apply, map_mul]

theorem mu_apply (D : ReductiveGaloisData G Γ A V) (γ : Γ) (χ : CharGroup D) :
    mu D γ χ = mfun D γ χ := rfl

noncomputable def nu (D : ReductiveGaloisData G Γ A V) : Γ →* MulAut (CharGroup D) where
  toFun γ := mu D γ⁻¹
  map_one' := by
    ext χ t
    rw [inv_one, mu_apply, mfun_one]
    rfl
  map_mul' γ1 γ2 := by
    ext χ t
    rw [mu_apply, MulAut.mul_apply, mu_apply, mu_apply, mul_inv_rev, mfun_mul]

/-! Cocharacters. -/

theorem cochar_ext (D : ReductiveGaloisData G Γ A V) (l1 l2 : CocharGroup D)
    (h : ∀ a, l1.toHom a = l2.toHom a) : l1 = l2 := by
  cases l1
  cases l2
  congr 1
  ext a
  rw [h a]

theorem cochar_mul_apply (D : ReductiveGaloisData G Γ A V) (l1 l2 : CocharGroup D) (a : A) :
    (l1 * l2).toHom a = l1.toHom a * l2.toHom a := rfl

noncomputable def vfun (D : ReductiveGaloisData G Γ A V) (γ : Γ) (l : CocharGroup D) :
    CocharGroup D :=
  ⟨(cT D γ).comp (l.toHom.comp ((D.actA γ)⁻¹ : MulAut A).toMonoidHom)⟩

theorem vfun_apply (D : ReductiveGaloisData G Γ A V) (γ : Γ) (l : CocharGroup D) (a : A) :
    (vfun D γ l).toHom a = cT D γ (l.toHom ((D.actA γ)⁻¹ a)) := rfl

theorem vfun_one (D : ReductiveGaloisData G Γ A V) (l : CocharGroup D) : vfun D 1 l = l := by
  apply cochar_ext
  intro a
  rw [vfun_apply, cT_one, map_one, inv_one, MulAut.one_apply]

theorem vfun_mul (D : ReductiveGaloisData G Γ A V) (γ2 γ1 : Γ) (l : CocharGroup D) :
    vfun D (γ2 * γ1) l = vfun D γ2 (vfun D γ1 l) := by
  apply cochar_ext
  intro a
  rw [vfun_apply, vfun_apply, vfun_apply, cT_mul, actA_mul_inv]

noncomputable def muvE (D : ReductiveGaloisData G Γ A V) (γ : Γ) : MulAut (CocharGroup D) where
  toFun := vfun D γ
  invFun := vfun D γ⁻¹
  left_inv l := by rw [← vfun_mul, inv_mul_cancel, vfun_one]
  right_inv l := by rw [← vfun_mul, mul_inv_cancel, vfun_one]
  map_mul' l1 l2 := by
    apply cochar_ext
    intro a
    simp only [vfun_apply, cochar_mul_apply, map_mul]

noncomputable def muv (D : ReductiveGaloisData G Γ A V) : Γ →* MulAut (CocharGroup D) where
  toFun γ := muvE D γ
  map_one' := by
    ext l
    exact vfun_one D l
  map_mul' γ1 γ2 := by
    ext l
    exact vfun_mul D γ1 γ2 l

theorem muv_apply (D : ReductiveGaloisData G Γ A V) (γ : Γ) (l : CocharGroup D) :
    muv D γ l = vfun D γ l := rfl

/-! Pairings. -/

theorem pair_mu (D : ReductiveGaloisData G Γ A V) (γ : Γ) (χ : CharGroup D)
    (l : CocharGroup D) (n : ℤ) :
    HasPairing D (mfun D γ χ) l n ↔ HasPairing D χ (vfun D γ l) n := by
  unfold HasPairing
  constructor
  · intro h a
    have := h ((D.actA γ)⁻¹ a)
    rw [mfun_apply] at this
    rw [vfun_apply]
    apply (MulEquiv.injective ((D.actA γ)⁻¹))
    rw [this, map_zpow]
  · intro h a
    have := h (D.actA γ a)
    rw [vfun_apply, MulAut.inv_apply_self] at this
    rw [mfun_apply, this, map_zpow, MulAut.inv_apply_self]

theorem pair_nu (D : ReductiveGaloisData G Γ A V) (γ : Γ) (χ : CharGroup D)
    (l : CocharGroup D) (n : ℤ) :
    HasPairing D (mfun D γ⁻¹ χ) (vfun D γ l) n ↔ HasPairing D χ l n := by
  rw [← pair_mu, mfun_inv_right]

/-! Weight vectors. -/

theorem key1 (D : ReductiveGaloisData G Γ A V) (γ : Γ) (t : D.T) (v : V) :
    D.ad (cg D γ) (D.actV γ (D.ad t.1 v)) =
      D.ad (cT D γ t).1 (D.ad (cg D γ) (D.actV γ v)) := by
  rw [cT_val D γ _ (cg_spec D γ), D.actV_ad, ← D.ad_mul, ← D.ad_mul]
  congr 2
  group

theorem key2 (D : ReductiveGaloisData G Γ A V) (γ : Γ) (c : A) (v : V) :
    D.ad (cg D γ) (D.actV γ (D.smulV c v)) =
      D.smulV (D.actA γ c) (D.ad (cg D γ) (D.actV γ v)) := by
  rw [D.actV_smul, D.ad_smul]

theorem key3 (D : ReductiveGaloisData G Γ A V) (γ : Γ) (α : CharGroup D) (t : D.T) :
    D.actA γ (mfun D γ α t) = α (cT D γ t) := by
  rw [mfun_apply, MulAut.apply_inv_self]

noncomputable def Phi (D : ReductiveGaloisData G Γ A V) (γ : Γ) : V ≃+ V :=
  (D.actV γ).trans (D.ad (cg D γ))

theorem Phi_apply (D : ReductiveGaloisData G Γ A V) (γ : Γ) (v : V) :
    Phi D γ v = D.ad (cg D γ) (D.actV γ v) := rfl

theorem weight_iff (D : ReductiveGaloisData G Γ A V) (γ : Γ) (α : CharGroup D) (v : V) :
    IsWeightVec D (mfun D γ α) v ↔ IsWeightVec D α (Phi D γ v) := by
  unfold IsWeightVec
  constructor
  · intro h s
    rw [← cT_surj D γ s, Phi_apply, ← key1, h, key2, key3]
  · intro h t
    apply (Phi D γ).injective
    rw [Phi_apply, Phi_apply, key1, ← Phi_apply, h, key2, key3, Phi_apply]

theorem root_iff (D : ReductiveGaloisData G Γ A V) (γ : Γ) (α : CharGroup D) :
    IsRoot D (mu D γ α) ↔ IsRoot D α := by
  unfold IsRoot
  rw [map_ne_one_iff (mu D γ) (mu D γ).injective, mu_apply]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v, hv, hw⟩
    refine ⟨Phi D γ v, ?_, (weight_iff D γ α v).1 hw⟩
    exact (AddEquiv.map_ne_zero_iff (Phi D γ)).2 hv
  · rintro ⟨w, hw, hww⟩
    refine ⟨(Phi D γ).symm w, ?_, ?_⟩
    · exact (AddEquiv.map_ne_zero_iff (Phi D γ).symm).2 hw
    · rw [weight_iff, AddEquiv.apply_symm_apply]
      exact hww

theorem VB_iff (D : ReductiveGaloisData G Γ A V) (γ : Γ) (v : V) :
    D.VB v ↔ D.VB (Phi D γ v) :=
  D.VB_preserved γ (cg D γ) (cg_spec D γ).1 v

theorem pos_iff (D : ReductiveGaloisData G Γ A V) (γ : Γ) (α : CharGroup D) :
    IsPosRoot D (mu D γ α) ↔ IsPosRoot D α := by
  unfold IsPosRoot
  rw [root_iff, mu_apply]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v, hv, hb, hw⟩
    refine ⟨Phi D γ v, (AddEquiv.map_ne_zero_iff (Phi D γ)).2 hv, (VB_iff D γ v).1 hb,
      (weight_iff D γ α v).1 hw⟩
  · rintro ⟨w, hw, hb, hww⟩
    refine ⟨(Phi D γ).symm w, (AddEquiv.map_ne_zero_iff (Phi D γ).symm).2 hw, ?_, ?_⟩
    · rw [VB_iff D γ, AddEquiv.apply_symm_apply]
      exact hb
    · rw [weight_iff, AddEquiv.apply_symm_apply]
      exact hww

theorem simple_of (D : ReductiveGaloisData G Γ A V) (f : MulAut (CharGroup D))
    (hf : ∀ α, IsPosRoot D (f α) ↔ IsPosRoot D α) (α : CharGroup D) :
    IsSimpleRoot D (f α) ↔ IsSimpleRoot D α := by
  unfold IsSimpleRoot
  rw [hf]
  apply and_congr_right
  intro _
  constructor
  · intro h β δ hβ hδ he
    apply h (f β) (f δ) ((hf β).2 hβ) ((hf δ).2 hδ)
    rw [he, map_mul]
  · intro h β δ hβ hδ he
    have hβ' : IsPosRoot D (f.symm β) := (hf (f.symm β)).1 (by rw [MulEquiv.apply_symm_apply]; exact hβ)
    have hδ' : IsPosRoot D (f.symm δ) := (hf (f.symm δ)).1 (by rw [MulEquiv.apply_symm_apply]; exact hδ)
    apply h _ _ hβ' hδ'
    apply f.injective
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, he]

theorem coroot_of (D : ReductiveGaloisData G Γ A V) (f : MulAut (CharGroup D))
    (hr : ∀ α, IsRoot D (f α) ↔ IsRoot D α) (l l' : CocharGroup D)
    (hp : ∀ β n, HasPairing D (f β) l' n ↔ HasPairing D β l n) (α : CharGroup D) :
    IsCorootOf D α l ↔ IsCorootOf D (f α) l' := by
  unfold IsCorootOf
  rw [hr α, hp α 2]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h β hβ n hpn
    have e : f (f.symm β) = β := MulEquiv.apply_symm_apply _ _
    have hβ' : IsRoot D (f.symm β) := (hr _).1 (by rw [e]; exact hβ)
    have hp' : HasPairing D (f.symm β) l n := (hp _ n).1 (by rw [e]; exact hpn)
    have := (hr _).2 (h _ hβ' n hp')
    rw [map_mul, map_zpow, e] at this
    exact this
  · intro h β hβ n hpn
    have := h (f β) ((hr β).2 hβ) n ((hp β n).2 hpn)
    rw [← map_zpow, ← map_mul, hr] at this
    exact this

theorem sol : type_of% @OMA.S_mo_270941.main := by
  intro G Γ A V _ _ _ _ D
  refine ⟨mu D, nu D, muv D, ⟨?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro γ g hg χ t
    rw [mu_apply, mfun_apply]
    congr 2
    exact Subtype.ext (cT_val D γ g hg t)
  · intro γ g hg χ t
    show mfun D γ⁻¹ χ t = _
    rw [mfun_apply, map_inv, inv_inv]
    congr 2
    exact Subtype.ext (cT_val D γ⁻¹ g hg t)
  · intro γ g hg l a
    rw [muv_apply, vfun_apply, cT_val D γ g hg]
  · intro μ' hμ'
    funext γ
    ext χ t
    rw [hμ' γ (cg D γ) (cg_spec D γ), mu_apply, mfun_apply]
    rfl
  · ext χ t
    rw [mu_apply, mfun_one]
    rfl
  · intro γ1 γ2
    ext χ t
    rw [mu_apply, MulAut.mul_apply, mu_apply, mu_apply, mfun_mul]
  · intro γ
    exact ⟨rfl, MulEquiv.ext fun χ => rfl⟩
  · intro γ χ l n
    exact pair_mu D γ χ l n
  · intro γ χ l n
    exact pair_nu D γ χ l n
  · intro γ
    have hrn : ∀ α, IsRoot D (nu D γ α) ↔ IsRoot D α := fun α => root_iff D γ⁻¹ α
    have hpn : ∀ α, IsPosRoot D (nu D γ α) ↔ IsPosRoot D α := fun α => pos_iff D γ⁻¹ α
    have hcn : ∀ (α : CharGroup D) (αv : CocharGroup D),
        IsCorootOf D α αv ↔ IsCorootOf D (nu D γ α) (muv D γ αv) := fun α αv =>
      coroot_of D (nu D γ) hrn αv (muv D γ αv) (fun β n => pair_nu D γ β αv n) α
    have hsn : ∀ α, IsSimpleRoot D (nu D γ α) ↔ IsSimpleRoot D α :=
      simple_of D (nu D γ) hpn
    refine ⟨root_iff D γ, hrn, pos_iff D γ, hpn, simple_of D (mu D γ) (pos_iff D γ), hsn,
      hcn, ?_, ?_⟩
    · intro α αv
      refine coroot_of D (mu D γ) (root_iff D γ) αv ((muv D γ)⁻¹ αv) (fun β n => ?_) α
      rw [mu_apply, pair_mu, ← muv_apply, MulAut.apply_inv_self]
    · intro αv
      unfold IsSimpleCoroot
      constructor
      · rintro ⟨α, hs, hc⟩
        have e : nu D γ ((nu D γ).symm α) = α := MulEquiv.apply_symm_apply _ _
        refine ⟨(nu D γ).symm α, ?_, ?_⟩
        · rw [← hsn, e]
          exact hs
        · rw [hcn, e]
          exact hc
      · rintro ⟨α, hs, hc⟩
        exact ⟨nu D γ α, (hsn α).2 hs, (hcn α αv).1 hc⟩

end OMA.X270941

theorem OMA.solution : type_of% @OMA.S_mo_270941.main := OMA.X270941.sol
