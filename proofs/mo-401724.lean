import OMAStatements.S_mo_401724
import Mathlib
open scoped Manifold ContDiff
namespace OMA_H_O
open OMA.S_mo_401724

noncomputable def D (E E' : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M M' : Type}
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E' M']
  (f : M → M') (x : M) : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x

theorem D_comp {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {M M' M'' : Type}
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E' M']
  [TopologicalSpace M''] [ChartedSpace E'' M'']
  (f : M' → M'') (g : M → M') (k : M → M'') (x : M) (y : M') (h : g x = y) (hk : ∀ z, f (g z) = k z)
  (hf : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E'') f y) (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') g x)
  (v : E) : D E' E'' f y (D E E' g x v) = D E E'' k x v := by
  subst h
  have : k = f ∘ g := funext fun z => (hk z).symm
  subst this
  exact (mfderiv_comp_apply x hf hg v).symm

section S
variable {E_G V : Type} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Type} [TopologicalSpace G] [ChartedSpace E_G G] [Group G]

theorem rmul (ρ : SmoothRep E_G G V) (a b : G) (v : V) :
    ρ.toFun (a * b) v = ρ.toFun a (ρ.toFun b v) := by rw [ρ.map_mul']; rfl
theorem rone (ρ : SmoothRep E_G G V) (v : V) : ρ.toFun 1 v = v := by rw [ρ.map_one']; rfl
theorem rinv (ρ : SmoothRep E_G G V) (a : G) (v : V) : ρ.toFun a⁻¹ (ρ.toFun a v) = v := by
  rw [← rmul, inv_mul_cancel, rone]

variable [LieGroup 𝓘(ℝ, E_G) ∞ G]
theorem dl (a x : G) : MDifferentiableAt 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => a * x) x :=
  (contMDiff_mul_left (I := 𝓘(ℝ, E_G)) (n := ∞) (a := a)).mdifferentiable (by simp) x
theorem dr (a x : G) : MDifferentiableAt 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => x * a) x :=
  (contMDiff_mul_right (I := 𝓘(ℝ, E_G)) (n := ∞) (a := a)).mdifferentiable (by simp) x
theorem di (x : G) : MDifferentiableAt 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => x⁻¹) x :=
  (contMDiff_inv 𝓘(ℝ, E_G) ∞).mdifferentiable (by simp) x
theorem dc (a x : G) : MDifferentiableAt 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => a * x * a⁻¹) x :=
  (dr (a⁻¹) (a * x)).comp x (dl a x)

theorem Ad_mul (a b c : G) (h : a * b = c) (X : E_G) :
    D E_G E_G (fun x : G => a * x * a⁻¹) 1 (D E_G E_G (fun x : G => b * x * b⁻¹) 1 X)
      = D E_G E_G (fun x : G => c * x * c⁻¹) 1 X := by
  subst h
  exact D_comp _ _ _ _ _ (by simp) (fun z => by group) (dc a 1) (dc b 1) X

theorem dinv_one (X : E_G) : D E_G E_G (fun x : G => x⁻¹) 1 X = -X := by
  have hm : MDifferentiableAt (𝓘(ℝ, E_G).prod 𝓘(ℝ, E_G)) 𝓘(ℝ, E_G) (fun x : G × G => x.1 * x.2)
      ((1 : G), (1 : G)⁻¹) :=
    (contMDiff_mul 𝓘(ℝ, E_G) ∞).mdifferentiable (by simp) _
  have hp : MDifferentiableAt 𝓘(ℝ, E_G) (𝓘(ℝ, E_G).prod 𝓘(ℝ, E_G)) (fun x : G => (x, x⁻¹)) 1 :=
    mdifferentiableAt_id.prodMk (di 1)
  have hid : MDifferentiableAt 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => x) 1 := mdifferentiableAt_id
  have h1 := mfderiv_comp_apply (1 : G) hm hp X
  have h0 : ((fun x : G × G => x.1 * x.2) ∘ fun x : G => (x, x⁻¹)) = fun _ => (1 : G) := by
    funext x; simp
  rw [h0, mfderiv_const, mfderiv_prod_eq_add_apply hm, mfderiv_prodMk hid (di 1)] at h1
  have h2 : (0 : E_G) = D E_G E_G (fun z : G => z * (1 : G)⁻¹) 1 (D E_G E_G (fun x : G => x) 1 X)
     + D E_G E_G (fun z : G => 1 * z) (1 : G)⁻¹ (D E_G E_G (fun x : G => x⁻¹) 1 X) := h1
  have e1 : (fun z : G => z * (1 : G)⁻¹) = id := by funext z; simp
  have e2 : (fun z : G => 1 * z) = id := by funext z; simp
  have e3 : ∀ (y : G) (Z : E_G), D E_G E_G (id : G → G) y Z = Z := fun y Z => by
    unfold D; rw [mfderiv_id]; rfl
  have e4 : (fun x : G => x) = id := rfl
  rw [e1, e2, e4, e3, e3, e3] at h2
  exact (neg_eq_of_add_eq_zero_right h2.symm).symm

theorem D_ev (ρ : SmoothRep E_G G V) (g : G) (v : V) (X : E_G) :
    D E_G V (fun x => ρ.toFun x v) g X = (D E_G (V →L[ℝ] V) ρ.toFun g X) v := by
  let L : (V →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V v
  have h := D_comp (E := E_G) (E' := V →L[ℝ] V) (E'' := V) (fun A => L A) ρ.toFun
    (fun x => ρ.toFun x v) g _ rfl
    (fun z => rfl) L.differentiableAt.mdifferentiableAt
    (ρ.contMDiff_toFun.mdifferentiable (by simp) g) X
  rw [← h]
  have : D (V →L[ℝ] V) V (fun A => L A) (ρ.toFun g) = L := by
    unfold D; exact L.mfderiv_eq
  rw [this]; rfl

theorem devd (ρ : SmoothRep E_G G V) (g : G) (v : V) :
    MDifferentiableAt 𝓘(ℝ, E_G) 𝓘(ℝ, V) (fun x => ρ.toFun x v) g :=
  ((ContinuousLinearMap.apply ℝ V v).differentiableAt.mdifferentiableAt).comp g
    (ρ.contMDiff_toFun.mdifferentiable (by simp) g)

theorem D_lin (A : V →L[ℝ] V) (y X : V) : D V V (fun x => A x) y X = A X := by
  have : D V V (fun x => A x) y = A := by unfold D; exact A.mfderiv_eq
  rw [this]

theorem rho1 (ρ : SmoothRep E_G G V) (g : G) (v : V) (w : E_G) :
    D E_G V (fun x => ρ.toFun x v) g w =
     (D E_G (V →L[ℝ] V) ρ.toFun 1 (D E_G E_G (fun x : G => x * g⁻¹) g w)) (ρ.toFun g v) := by
  rw [← D_ev]
  exact (D_comp _ _ _ _ _ (by simp) (fun z => by rw [← rmul]; simp) (devd ρ 1 _) (dr _ g) w).symm

theorem rho2 (ρ : SmoothRep E_G G V) (g : G) (v : V) (X : E_G) :
     (D E_G (V →L[ℝ] V) ρ.toFun 1 (D E_G E_G (fun x : G => g * x * g⁻¹) 1 X)) (ρ.toFun g v)
      = ρ.toFun g ((D E_G (V →L[ℝ] V) ρ.toFun 1 X) v) := by
  rw [← D_ev, ← D_ev]
  refine Eq.trans ?_ (D_lin (ρ.toFun g) (ρ.toFun 1 v) _)
  rw [D_comp _ _ (fun x => ρ.toFun (g * x) v) _ _ (by simp) (fun z => by rw [← rmul]; simp) (devd ρ 1 _) (dc g 1) X]
  exact (D_comp (fun x => ρ.toFun g x) (fun x => ρ.toFun x v) (fun x => ρ.toFun (g * x) v) _ _ rfl (fun z => by rw [← rmul])
    (ρ.toFun g).differentiableAt.mdifferentiableAt (devd ρ 1 v) X).symm
end S

section B
variable {E_P E_G E_H V : Type}
  [NormedAddCommGroup E_P] [NormedSpace ℝ E_P]
  [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
  [NormedAddCommGroup E_H] [NormedSpace ℝ E_H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M P G H : Type}
  [TopologicalSpace P] [ChartedSpace E_P P]
  [TopologicalSpace G] [ChartedSpace E_G G] [Group G]
  [TopologicalSpace H] [ChartedSpace E_H H] [Group H]
  (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V)

theorem inv_act (g : G) (j : JetBundle PB ιH) :
    invIso PB ιH (jetAct g j) = extAct (invIso PB ιH j) g⁻¹ := by
  induction j using Quotient.inductionOn with
  | h x =>
    change extMk PB ιH x.1 (g * x.2)⁻¹ = extMk PB ιH x.1 (x.2⁻¹ * g⁻¹)
    rw [mul_inv_rev]

theorem jact_mul (a b : G) (j : JetBundle PB ιH) : jetAct (a * b) j = jetAct a (jetAct b j) := by
  induction j using Quotient.inductionOn with
  | h x =>
    change jetMk PB ιH x.1 (a * b * x.2) = jetMk PB ιH x.1 (a * (b * x.2))
    rw [mul_assoc]

theorem jfree (a b : G) (j : JetBundle PB ιH) (h : jetAct a j = jetAct b j) : a = b := by
  induction j using Quotient.inductionOn with
  | h x =>
    obtain ⟨k, h1, h2⟩ := Quotient.exact h
    dsimp at h1 h2
    have : k = 1 := PB.act_free x.1 k 1 (by rw [← h1, PB.act_one])
    subst this
    simpa using h2.symm

theorem jtrans (j j' : JetBundle PB ιH) (h : jetProjM j = jetProjM j') : ∃ g : G, j' = jetAct g j := by
  induction j using Quotient.inductionOn with
  | h x =>
  induction j' using Quotient.inductionOn with
  | h y =>
    obtain ⟨k, hk⟩ := PB.act_trans x.1 y.1 h
    refine ⟨y.2 * (ιH k)⁻¹ * x.2⁻¹, ?_⟩
    apply Eq.symm
    apply Quotient.sound
    exact ⟨k, hk.symm, by simp⟩

theorem ftrans {m : M} (j j' : JetFiber PB ιH m) : ∃ g : G, j' = jetFiberAct g j := by
  obtain ⟨g, hg⟩ := jtrans PB ιH j.1 j'.1 (j.2.trans j'.2.symm)
  exact ⟨g, Subtype.ext hg⟩

theorem ev_inj {m : M} (j : JetFiber PB ιH m) (φ ψ : JetEquivFiber PB ιH ρ m)
    (h : φ.1 j = ψ.1 j) : φ = ψ := by
  apply Subtype.ext; funext k
  obtain ⟨g, rfl⟩ := ftrans PB ιH j k
  rw [φ.2 g j, ψ.2 g j, h]

theorem ev_surj {m : M} (j : JetFiber PB ιH m) (v : V) :
    ∃ φ : JetEquivFiber PB ιH ρ m, φ.1 j = v := by
  choose c hc using ftrans PB ιH j
  have key : ∀ g, c (jetFiberAct g j) = g := fun g =>
    (jfree PB ιH _ _ j.1 (congrArg Subtype.val (hc (jetFiberAct g j)))).symm
  refine ⟨⟨fun k => ρ.toFun (c k) v, ?_⟩, ?_⟩
  · intro g k
    have : c (jetFiberAct g k) = g * c k := by
      have e : jetFiberAct g k = jetFiberAct (g * c k) j := by
        apply Subtype.ext
        change jetAct g k.1 = jetAct (g * c k) j.1
        rw [jact_mul]
        exact congrArg (jetAct g) (congrArg Subtype.val (hc k))
      rw [e, key]
    change ρ.toFun (c (jetFiberAct g k)) v = _
    rw [this, rmul]
  · have e : j = jetFiberAct 1 j := by
      apply Subtype.ext
      rcases j with ⟨j, hj⟩
      induction j using Quotient.inductionOn with
      | h x =>
        change jetMk PB ιH x.1 x.2 = jetMk PB ιH x.1 (1 * x.2)
        rw [one_mul]
    have : c j = 1 := by
      have := key 1
      rwa [← e] at this
    change ρ.toFun (c j) v = v
    rw [this, rone]

theorem fib (m : M) : ∃ (eF : { t : TractorJet PB ιH ρ // tractorJetProj t = m } ≃
                    JetEquivFiber PB ιH ρ m),
              (∀ p g v (hm : PB.proj p = m),
                (eF ⟨tractorJetMk PB ιH ρ (jetMk PB ιH p g) v, hm⟩).1
                  ⟨jetMk PB ιH p g, hm⟩ = v) ∧
              (∀ j₀ : JetFiber PB ιH m,
                ∃ eV : JetEquivFiber PB ιH ρ m ≃ₗ[ℝ] V,
                  ∀ φ, eV φ = φ.1 j₀) := by
  obtain ⟨p0, hp0⟩ := PB.proj_surj m
  let j0 : JetFiber PB ιH m := ⟨jetMk PB ιH p0 1, hp0⟩
  let F : JetEquivFiber PB ιH ρ m → { t : TractorJet PB ιH ρ // tractorJetProj t = m } :=
    fun φ => ⟨tractorJetMk PB ιH ρ j0.1 (φ.1 j0), j0.2⟩
  have key : ∀ (φ : JetEquivFiber PB ιH ρ m) (j : JetFiber PB ιH m),
      (F φ).1 = tractorJetMk PB ιH ρ j.1 (φ.1 j) := by
    intro φ j
    obtain ⟨g, rfl⟩ := ftrans PB ιH j0 j
    exact Quotient.sound ⟨g, rfl, φ.2 g j0⟩
  have hF : Function.Bijective F := by
    constructor
    · intro φ ψ h
      obtain ⟨g, h1, h2⟩ := Quotient.exact (congrArg Subtype.val h)
      dsimp at h1 h2
      have hg : g = 1 := by
        apply jfree PB ιH g 1 (jetMk PB ιH p0 1)
        refine h1.symm.trans ?_
        change jetMk PB ιH p0 1 = jetMk PB ιH p0 (1 * 1)
        rw [one_mul]
      subst hg
      rw [rone] at h2
      exact ev_inj PB ιH ρ j0 _ _ h2.symm
    · rintro ⟨t, ht⟩
      induction t using Quotient.inductionOn with
      | h x =>
        obtain ⟨φ, hφ⟩ := ev_surj PB ιH ρ (⟨x.1, ht⟩ : JetFiber PB ιH m) x.2
        refine ⟨φ, Subtype.ext ?_⟩
        rw [key φ ⟨x.1, ht⟩, hφ]; rfl
  refine ⟨(Equiv.ofBijective F hF).symm, ?_, ?_⟩
  · intro p g v hm
    obtain ⟨φ, hφ⟩ := ev_surj PB ιH ρ (⟨jetMk PB ιH p g, hm⟩ : JetFiber PB ιH m) v
    have : (Equiv.ofBijective F hF).symm ⟨tractorJetMk PB ιH ρ (jetMk PB ιH p g) v, hm⟩ = φ := by
      rw [Equiv.symm_apply_eq]
      apply Subtype.ext
      change _ = (F φ).1
      rw [key φ ⟨jetMk PB ιH p g, hm⟩, hφ]
    rw [this, hφ]
  · intro j
    let L : JetEquivFiber PB ιH ρ m →ₗ[ℝ] V :=
      { toFun := fun φ => φ.1 j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact ⟨LinearEquiv.ofBijective L ⟨fun a b h => ev_inj PB ιH ρ j a b h,
      fun v => ev_surj PB ιH ρ j v⟩, fun φ => rfl⟩

theorem exJQ : ∃ eJQ : TractorJet PB ιH ρ ≃ TractorQG PB ιH ρ,
    ∀ j v, eJQ (tractorJetMk PB ιH ρ j v) = tractorQGMk PB ιH ρ (invIso PB ιH j) v := by
  refine ⟨Quotient.congr (Equiv.prodCongr (invIso PB ιH) (Equiv.refl V)) ?_, fun j v => rfl⟩
  rintro ⟨j, v⟩ ⟨j', v'⟩
  constructor
  · rintro ⟨g, h1, h2⟩
    dsimp at h1 h2
    refine ⟨g⁻¹, ?_, ?_⟩
    · change invIso PB ιH j' = extAct (invIso PB ιH j) g⁻¹
      rw [h1, inv_act]
    · change v' = ρ.toFun g⁻¹⁻¹ v
      rw [inv_inv, h2]
  · rintro ⟨g, h1, h2⟩
    refine ⟨g⁻¹, ?_, h2⟩
    apply (invIso PB ιH).injective
    change invIso PB ιH j' = invIso PB ιH (jetAct g⁻¹ j)
    rw [inv_act, inv_inv]; exact h1

theorem exQP : ∃ eQP : TractorQG PB ιH ρ ≃ TractorPH PB ιH ρ,
    ∀ p g v, eQP (tractorQGMk PB ιH ρ (extMk PB ιH p g) v) =
            tractorPHMk PB ιH ρ p (ρ.toFun g v) := by
  let F : TractorPH PB ιH ρ → TractorQG PB ιH ρ := fun t =>
    Quotient.liftOn t (fun x => tractorQGMk PB ιH ρ (extMk PB ιH x.1 1) x.2) (by
      rintro ⟨p, v⟩ ⟨p', v'⟩ ⟨h, h1, h2⟩
      dsimp at h1 h2
      refine Quotient.sound ⟨ιH h, ?_, h2⟩
      apply Eq.symm
      exact Quotient.sound ⟨h, h1, by simp⟩)
  have key : ∀ p g v, F (tractorPHMk PB ιH ρ p (ρ.toFun g v)) =
      tractorQGMk PB ιH ρ (extMk PB ιH p g) v := by
    intro p g v
    apply Eq.symm
    refine Quotient.sound ⟨g⁻¹, ?_, ?_⟩
    · change extMk PB ιH p 1 = extMk PB ιH p (g * g⁻¹)
      rw [mul_inv_cancel]
    · change ρ.toFun g v = ρ.toFun g⁻¹⁻¹ v
      rw [inv_inv]
  have hF : Function.Bijective F := by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn with
      | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        obtain ⟨g, h1, h2⟩ := Quotient.exact hab
        obtain ⟨h, h3, h4⟩ := Quotient.exact h1.symm
        dsimp at h2 h3 h4
        have : g = ιH h := by
          rw [one_mul] at h4
          exact (inv_mul_eq_one.mp h4.symm).symm
        subst this
        exact Quotient.sound ⟨h, h3, h2⟩
    · intro t
      induction t using Quotient.inductionOn with
      | h x =>
        obtain ⟨q, v⟩ := x
        induction q using Quotient.inductionOn with
        | h y => exact ⟨_, key y.1 y.2 v⟩
  refine ⟨(Equiv.ofBijective F hF).symm, fun p g v => ?_⟩
  rw [Equiv.symm_apply_eq]
  exact (key p g v).symm

theorem exSec : ∃ eSec : HEquivSec PB ιH ρ ≃ₗ[ℝ] GEquivJetSec PB ιH ρ,
          (∀ f p g, (eSec f).1 (jetMk PB ιH p g) = ρ.toFun g (f.1 p)) ∧
          (∀ F p, (eSec.symm F).1 p = F.1 (jetMk PB ιH p 1)) := by
  have act1 : ∀ (F : GEquivJetSec PB ιH ρ) p g, F.1 (jetMk PB ιH p g) =
      ρ.toFun g (F.1 (jetMk PB ιH p 1)) := by
    intro F p g
    rw [← F.2 g]
    change _ = F.1 (jetMk PB ιH p (g * 1))
    rw [mul_one]
  refine ⟨{ toFun := fun f => ⟨fun j => Quotient.liftOn j (fun x => ρ.toFun x.2 (f.1 x.1)) ?_, ?_⟩
            map_add' := ?_
            map_smul' := ?_
            invFun := fun F => ⟨fun p => F.1 (jetMk PB ιH p 1), ?_⟩
            left_inv := ?_
            right_inv := ?_ }, ?_, ?_⟩
  · rintro ⟨p, g⟩ ⟨p', g'⟩ ⟨h, h1, h2⟩
    dsimp at h1 h2 ⊢
    rw [h1, h2, f.2 p h, ← rmul, mul_inv_cancel_right]
  · intro g j
    induction j using Quotient.inductionOn with
    | h x => exact rmul ρ g x.2 (f.1 x.1)
  · intro a b
    apply Subtype.ext; funext j
    induction j using Quotient.inductionOn with
    | h x => exact map_add (ρ.toFun x.2) (a.1 x.1) (b.1 x.1)
  · intro c a
    apply Subtype.ext; funext j
    induction j using Quotient.inductionOn with
    | h x => exact map_smul (ρ.toFun x.2) c (a.1 x.1)
  · intro p h
    change F.1 (jetMk PB ιH (PB.act p h) 1) = ρ.toFun (ιH h)⁻¹ (F.1 (jetMk PB ιH p 1))
    rw [← act1]
    have e : jetMk PB ιH p (ιH h)⁻¹ = jetMk PB ιH (PB.act p h) 1 :=
      Quotient.sound ⟨h, rfl, by simp⟩
    rw [e]
  · intro f
    apply Subtype.ext; funext p
    exact rone ρ (f.1 p)
  · intro F
    apply Subtype.ext; funext j
    induction j using Quotient.inductionOn with
    | h x => exact (act1 F x.1 x.2).symm
  · intro f p g; rfl
  · intro F p; rfl

theorem exCos : (∃ eCoset : CosetEquivMaps ιH ρ ≃ₗ[ℝ] HInvariants ιH ρ,
            ∀ ψ, (eCoset ψ).1 = ψ.1 (QuotientGroup.mk (1 : G))) ∧
         (Function.Surjective (fun ψ : CosetEquivMaps ιH ρ => ψ.1 (QuotientGroup.mk (1 : G))) ↔
            ∀ (h : H) (v : V), ρ.toFun (ιH h) v = v) := by
  have act1 : ∀ (ψ : CosetEquivMaps ιH ρ) (g : G), ψ.1 (QuotientGroup.mk g) =
      ρ.toFun g (ψ.1 (QuotientGroup.mk (1 : G))) := by
    intro ψ g
    rw [← ψ.2 g]
    change _ = ψ.1 (QuotientGroup.mk (g * 1))
    rw [mul_one]
  have hinv : ∀ (ψ : CosetEquivMaps ιH ρ) (h : H),
      ρ.toFun (ιH h) (ψ.1 (QuotientGroup.mk (1 : G))) = ψ.1 (QuotientGroup.mk (1 : G)) := by
    intro ψ h
    rw [← act1]
    exact congrArg ψ.1 (QuotientGroup.eq.mpr (by simp))
  let L : CosetEquivMaps ιH ρ →ₗ[ℝ] HInvariants ιH ρ :=
    { toFun := fun ψ => ⟨ψ.1 (QuotientGroup.mk (1 : G)), hinv ψ⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hs : ∀ v : V, (∀ h, ρ.toFun (ιH h) v = v) →
      ∃ ψ : CosetEquivMaps ιH ρ, ψ.1 (QuotientGroup.mk (1 : G)) = v := by
    intro v hv
    refine ⟨⟨fun x => Quotient.liftOn' x (fun g => ρ.toFun g v) ?_, ?_⟩, rone ρ v⟩
    · intro a b hab
      obtain ⟨h, hh⟩ := QuotientGroup.leftRel_apply.mp hab
      have : b = a * ιH h := by rw [hh]; simp
      change ρ.toFun a v = ρ.toFun b v
      rw [this, rmul, hv]
    · intro g x
      induction x using QuotientGroup.induction_on with
      | H z => exact rmul ρ g z v
  have hL : Function.Bijective L := by
    constructor
    · intro a b hab
      have hab' : a.1 (QuotientGroup.mk (1 : G)) = b.1 (QuotientGroup.mk (1 : G)) :=
        congrArg Subtype.val hab
      apply Subtype.ext; funext x
      induction x using QuotientGroup.induction_on with
      | H z => rw [act1 a, act1 b, hab']
    · rintro ⟨v, hv⟩
      obtain ⟨ψ, h⟩ := hs v hv
      exact ⟨ψ, Subtype.ext h⟩
  refine ⟨⟨LinearEquiv.ofBijective L hL, fun ψ => rfl⟩, ?_, fun h v => hs v (fun k => h k v)⟩
  intro h k v
  obtain ⟨ψ, rfl⟩ := h v
  exact hinv ψ k
end B
end OMA_H_O

open OMA_H_O OMA.S_mo_401724 in
theorem OMA.solution : type_of% @OMA.S_mo_401724.main := by
  intro E_P E_G E_H V _ _ _ _ _ _ _ _ M P G H _ _ _ _ _ _ _ _ _ _ _ PB ιH hinj hsm conn ρ
  have hι : ∀ x, MDifferentiableAt 𝓘(ℝ, E_H) 𝓘(ℝ, E_G) ιH x := hsm.mdifferentiable (by simp)
  refine ⟨⟨?_, inv_act PB ιH⟩, ?_, exSec PB ιH ρ, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, exCos ιH ρ⟩
  · intro j
    induction j using Quotient.inductionOn with
    | h x => rfl
  · obtain ⟨e1, h1⟩ := exJQ PB ιH ρ
    obtain ⟨e2, h2⟩ := exQP PB ιH ρ
    refine ⟨e1, e2, h1, h2, ?_, ?_, fib PB ιH ρ⟩
    · intro t
      induction t using Quotient.inductionOn with
      | h x =>
        obtain ⟨j, v⟩ := x
        refine (congrArg tractorQGProj (h1 j v)).trans ?_
        induction j using Quotient.inductionOn with
        | h y => rfl
    · intro t
      induction t using Quotient.inductionOn with
      | h x =>
        obtain ⟨q, v⟩ := x
        induction q using Quotient.inductionOn with
        | h y => exact (congrArg tractorPHProj (h2 y.1 y.2 v)).trans rfl
  · intro p g u (w : E_G)
    let X : E_G := conn.form p u
    change D E_G E_G (fun x : G => g⁻¹⁻¹ * x * g⁻¹⁻¹⁻¹) 1 X
      + D E_G E_G (fun x : G => g⁻¹⁻¹ * x) g⁻¹ (D E_G E_G (fun x : G => x⁻¹) g w)
      = D E_G E_G (fun x : G => g * x * g⁻¹) 1 X - D E_G E_G (fun x : G => x * g⁻¹) g w
    rw [D_comp _ _ (fun x : G => g * x⁻¹) _ _ rfl (fun z => by simp) (dl _ _) (di g) w,
      ← D_comp (fun x : G => x⁻¹) (fun x : G => x * g⁻¹) (fun x : G => g * x⁻¹) g 1 (by simp)
        (fun z => by simp) (di 1) (dr _ g) w, dinv_one, inv_inv, sub_eq_add_neg]
  · intro p g (X : E_H)
    have h := conn.reproduces p X
    change D E_G E_G (fun x : G => g * x * g⁻¹) 1 (conn.form p _)
      - D E_G E_G (fun x : G => x * g⁻¹) g (D E_H E_G (fun h => g * ιH h) 1 X) = (0 : E_G)
    rw [h]
    change D E_G E_G (fun x : G => g * x * g⁻¹) 1 (D E_H E_G ιH 1 X)
      - D E_G E_G (fun x : G => x * g⁻¹) g (D E_H E_G (fun h => g * ιH h) 1 X) = (0 : E_G)
    rw [D_comp _ _ (fun h => g * ιH h * g⁻¹) _ _ (map_one ιH) (fun z => rfl) (dc g 1) (hι 1) X,
      D_comp _ (fun h => g * ιH h) (fun h => g * ιH h * g⁻¹) _ _ (by simp) (fun z => rfl) (dr _ g)
        (MDifferentiableAt.comp (1 : H) (dl g (ιH 1)) (hι 1)) X, sub_self]
  · intro p g h u (w : E_G)
    have e := conn.equivariant p h u
    let X : E_G := conn.form p u
    change D E_G E_G (fun x : G => (g * ιH h) * x * (g * ιH h)⁻¹) 1 (conn.form (PB.act p h) _)
      - D E_G E_G (fun x : G => x * (g * ιH h)⁻¹) (g * ιH h) (D E_G E_G (fun x : G => x * ιH h) g w)
      = D E_G E_G (fun x : G => g * x * g⁻¹) 1 X - D E_G E_G (fun x : G => x * g⁻¹) g w
    rw [e]
    change D E_G E_G (fun x : G => (g * ιH h) * x * (g * ιH h)⁻¹) 1
        (D E_G E_G (fun x : G => (ιH h)⁻¹ * x * (ιH h)⁻¹⁻¹) 1 X)
      - D E_G E_G (fun x : G => x * (g * ιH h)⁻¹) (g * ιH h) (D E_G E_G (fun x : G => x * ιH h) g w)
      = D E_G E_G (fun x : G => g * x * g⁻¹) 1 X - D E_G E_G (fun x : G => x * g⁻¹) g w
    rw [Ad_mul _ _ g (by simp), D_comp _ _ (fun x : G => x * g⁻¹) _ _ rfl (fun z => by group)
      (dr _ _) (dr _ g) w]
  · intro p g g' u (w : E_G)
    let X : E_G := conn.form p u
    change D E_G E_G (fun x : G => (g' * g) * x * (g' * g)⁻¹) 1 X
      - D E_G E_G (fun x : G => x * (g' * g)⁻¹) (g' * g) (D E_G E_G (fun x : G => g' * x) g w)
      = D E_G E_G (fun x : G => g' * x * g'⁻¹) 1
        (D E_G E_G (fun x : G => g * x * g⁻¹) 1 X - D E_G E_G (fun x : G => x * g⁻¹) g w)
    rw [map_sub, Ad_mul _ _ _ rfl,
      D_comp _ _ (fun x : G => g' * x * (g' * g)⁻¹) _ _ rfl (fun z => rfl) (dr _ _) (dl _ g) w,
      D_comp _ _ (fun x : G => g' * x * (g' * g)⁻¹) _ _ (by simp) (fun z => by group) (dc _ _) (dr _ g) w]
  · intro p g (Y : E_G)
    change D E_G E_G (fun x : G => g * x * g⁻¹) 1 (conn.form p 0)
      - D E_G E_G (fun x : G => x * g⁻¹) g (D E_G E_G (fun x : G => x * g) 1 Y) = -(Y : E_G)
    rw [map_zero, D_comp _ _ (id : G → G) _ _ (by simp) (fun z => by simp) (dr _ g) (dr _ 1) Y]
    have e3 : D E_G E_G (id : G → G) 1 Y = Y := by
      unfold D; rw [mfderiv_id]; rfl
    rw [e3]
    have e4 : D E_G E_G (fun x : G => g * x * g⁻¹) 1 (0 : E_G) = 0 := map_zero _
    exact (congrArg (fun z : E_G => z - Y) e4).trans (zero_sub _)
  · intro f hf p g (u : E_P) (w : E_G)
    let X : E_G := conn.form p u
    have hfd : MDifferentiableAt 𝓘(ℝ, E_P) 𝓘(ℝ, V) f p := hf.mdifferentiable (by simp) p
    have hF : MDifferentiableAt (𝓘(ℝ, E_P).prod 𝓘(ℝ, E_G)) 𝓘(ℝ, V)
        (fun x : P × G => ρ.toFun x.2 (f x.1)) (p, g) :=
      (((ρ.contMDiff_toFun.comp contMDiff_snd).clm_apply (hf.comp contMDiff_fst)).mdifferentiable
        (by simp)) (p, g)
    have h := mfderiv_prod_eq_add_apply (v := (u, w)) hF
    have h' : mfderiv (𝓘(ℝ, E_P).prod 𝓘(ℝ, E_G)) 𝓘(ℝ, V)
        (fun x : P × G => ρ.toFun x.2 (f x.1)) (p, g) (u, w) =
        (D E_P V (fun z => ρ.toFun g (f z)) p u + D E_G V (fun z => ρ.toFun z (f p)) g w : V) := h
    unfold tractorDeriv2
    rw [h']
    change (D E_P V (fun z => ρ.toFun g (f z)) p u + D E_G V (fun z => ρ.toFun z (f p)) g w : V)
      + (D E_G (V →L[ℝ] V) ρ.toFun 1 (D E_G E_G (fun x : G => g * x * g⁻¹) 1 X
          - D E_G E_G (fun x : G => x * g⁻¹) g w)) (ρ.toFun g (f p))
      = ρ.toFun g (D E_P V f p u + (D E_G (V →L[ℝ] V) ρ.toFun 1 X) (f p))
    rw [map_sub, ContinuousLinearMap.sub_apply, rho2, ← rho1, map_add,
      ← D_comp (fun x => ρ.toFun g x) f _ p _ rfl (fun z => rfl)
        (ρ.toFun g).differentiableAt.mdifferentiableAt hfd u, D_lin]
    abel
