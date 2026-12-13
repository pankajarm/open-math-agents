import OMAStatements.S_mo_451883
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_451883

section X451
variable {G A E R : Type} [Group G] [AddCommGroup A] [Group E] [Group R]
  {actA : G → A → A} {actE : G → E → E} {actR : G → R → R} {ι : A → E} {π : E → R}

theorem x451_ι_zero (hE : IsEquivExt actA actE actR ι π) : ι 0 = 1 := by
  have h := hE.2.2.2.1 0 0
  rw [add_zero] at h
  simpa using h

theorem x451_ι_neg (hE : IsEquivExt actA actE actR ι π) (a : A) : ι (-a) = (ι a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hE.2.2.2.1, neg_add_cancel, x451_ι_zero hE]

theorem x451_ι_add (hE : IsEquivExt actA actE actR ι π) (a b : A) : ι (a + b) = ι a * ι b :=
  hE.2.2.2.1 a b

theorem x451_ι_comm (hE : IsEquivExt actA actE actR ι π) (a b : A) :
    ι a * ι b = ι b * ι a := by
  rw [← x451_ι_add hE, ← x451_ι_add hE, add_comm]

theorem x451_ι_inj (hE : IsEquivExt actA actE actR ι π) {a b : A} (h : ι a = ι b) : a = b :=
  hE.2.2.2.2.1 a b h

theorem x451_π_mul (hE : IsEquivExt actA actE actR ι π) (x y : E) : π (x * y) = π x * π y :=
  hE.2.2.2.2.2.1 x y

theorem x451_π_one (hE : IsEquivExt actA actE actR ι π) : π 1 = 1 := by
  have h := x451_π_mul hE 1 1
  rw [one_mul] at h
  simpa using h

theorem x451_π_inv (hE : IsEquivExt actA actE actR ι π) (x : E) : π x⁻¹ = (π x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← x451_π_mul hE, inv_mul_cancel, x451_π_one hE]

theorem x451_π_ι (hE : IsEquivExt actA actE actR ι π) (a : A) : π (ι a) = 1 :=
  (hE.2.2.2.2.2.2.1 _).2 ⟨a, rfl⟩

theorem x451_pre (hE : IsEquivExt actA actE actR ι π) {x : E} (hx : π x = 1) :
    ι (Function.invFun ι x) = x :=
  Function.invFun_eq ((hE.2.2.2.2.2.2.1 x).1 hx)

theorem x451_actE_mul (hE : IsEquivExt actA actE actR ι π) (h : G) (x y : E) :
    actE h (x * y) = actE h x * actE h y := hE.2.1.2.2 h x y

theorem x451_actE_one (hE : IsEquivExt actA actE actR ι π) (h : G) : actE h 1 = 1 := by
  have h1 := x451_actE_mul hE h 1 1
  rw [one_mul] at h1
  simpa using h1

theorem x451_actE_inv (hE : IsEquivExt actA actE actR ι π) (h : G) (x : E) :
    actE h x⁻¹ = (actE h x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← x451_actE_mul hE, inv_mul_cancel, x451_actE_one hE]

theorem x451_actR_mul (hE : IsEquivExt actA actE actR ι π) (h : G) (x y : R) :
    actR h (x * y) = actR h x * actR h y := hE.2.2.1.2.2 h x y

theorem x451_s_one {s : R → E} (hs : IsSplitting π s) : s 1 = 1 := by
  have h1 := hs.1 1 1
  rw [one_mul] at h1
  simpa using h1

theorem x451_s_inv {s : R → E} (hs : IsSplitting π s) (r : R) : s r⁻¹ = (s r)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hs.1, inv_mul_cancel, x451_s_one hs]

theorem x451_part1 (s : R → E) (hE : IsEquivExt actA actE actR ι π) (hs : IsSplitting π s) :
      ∃ (rho : R → A → A) (c : G → R → A),
        (∀ r a, ι (rho r a) = s r * ι a * (s r)⁻¹) ∧
        (∀ h r, ι (c h r) = actE h (s r) * (s (actR h r))⁻¹) ∧
        IsAddGroupAct rho ∧
        (∀ h r₁ r₂, c h (r₁ * r₂) = c h r₁ + rho (actR h r₁) (c h r₂)) ∧
        (∀ h₁ h₂ r, c (h₁ * h₂) r = actA h₁ (c h₂ r) + c h₁ (actR h₂ r)) ∧
        ((∃ s' : R → E, IsEquivSplitting actE actR π s') ↔
          (∃ d : R → A, IsOneCocycle rho d ∧
            ∀ h r, c h r = d (actR h r) - actA h (d r))) := by
  have hrho : ∀ r a, ι (Function.invFun ι (s r * ι a * (s r)⁻¹)) = s r * ι a * (s r)⁻¹ := by
    intro r a
    apply x451_pre hE
    rw [x451_π_mul hE, x451_π_mul hE, x451_π_inv hE, x451_π_ι hE, hs.2]
    group
  have hc : ∀ h r, ι (Function.invFun ι (actE h (s r) * (s (actR h r))⁻¹)) =
      actE h (s r) * (s (actR h r))⁻¹ := by
    intro h r
    apply x451_pre hE
    rw [x451_π_mul hE, x451_π_inv hE, hE.2.2.2.2.2.2.2.2, hs.2, hs.2]
    group
  set rho : R → A → A := fun r a => Function.invFun ι (s r * ι a * (s r)⁻¹) with hrho_def
  set c : G → R → A := fun h r => Function.invFun ι (actE h (s r) * (s (actR h r))⁻¹)
    with hc_def
  have hrho' : ∀ r a, ι (rho r a) = s r * ι a * (s r)⁻¹ := hrho
  have hc' : ∀ h r, ι (c h r) = actE h (s r) * (s (actR h r))⁻¹ := hc
  clear_value rho c
  refine ⟨rho, c, hrho', hc', ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a
    apply x451_ι_inj hE
    rw [hrho', x451_s_one hs]
    group
  · intro r₁ r₂ a
    apply x451_ι_inj hE
    rw [hrho', hrho', hrho', hs.1]
    group
  · intro r a b
    apply x451_ι_inj hE
    rw [x451_ι_add hE, hrho', hrho', hrho', x451_ι_add hE]
    group
  · intro h r₁ r₂
    apply x451_ι_inj hE
    rw [x451_ι_add hE, hc', hrho', hc', hc', hs.1, x451_actE_mul hE, x451_actR_mul hE, hs.1]
    group
  · intro h₁ h₂ r
    apply x451_ι_inj hE
    rw [x451_ι_add hE, hc', hE.2.2.2.2.2.2.2.1, hc', hc', hE.2.1.2.1, hE.2.2.1.2.1,
      x451_actE_mul hE, x451_actE_inv hE]
    group
  · constructor
    · rintro ⟨s', hs', heq⟩
      have hd : ∀ r, ι (Function.invFun ι (s' r * (s r)⁻¹)) = s' r * (s r)⁻¹ := by
        intro r
        apply x451_pre hE
        rw [x451_π_mul hE, x451_π_inv hE, hs.2, hs'.2]
        group
      refine ⟨fun r => Function.invFun ι (s' r * (s r)⁻¹), ?_, ?_⟩
      · intro r₁ r₂
        apply x451_ι_inj hE
        simp only
        rw [x451_ι_add hE, hd, hd, hrho', hd, hs.1, hs'.1]
        group
      · intro h r
        apply x451_ι_inj hE
        simp only
        rw [sub_eq_neg_add, x451_ι_add hE, x451_ι_neg hE, hE.2.2.2.2.2.2.2.1, hd, hd, hc',
          heq, x451_actE_mul hE, x451_actE_inv hE]
        group
    · rintro ⟨d, hd, hcob⟩
      refine ⟨fun r => ι (d r) * s r, ⟨?_, ?_⟩, ?_⟩
      · intro r₁ r₂
        simp only
        rw [hd, x451_ι_add hE, hrho', hs.1]
        group
      · intro r
        simp only
        rw [x451_π_mul hE, x451_π_ι hE, hs.2, one_mul]
      · intro h r
        simp only
        have h1 : d (actR h r) = actA h (d r) + c h r := by
          rw [hcob]; abel
        have h2 : actE h (s r) = ι (c h r) * s (actR h r) := by
          rw [hc']; group
        rw [h1, x451_ι_add hE, x451_actE_mul hE, ← hE.2.2.2.2.2.2.2.1, h2]
        group

theorem x451_compat (s : R → E) (hE : IsEquivExt actA actE actR ι π)
    (rho : R → A → A) (c : G → R → A)
    (hrho : ∀ r a, ι (rho r a) = s r * ι a * (s r)⁻¹)
    (hc : ∀ h r, ι (c h r) = actE h (s r) * (s (actR h r))⁻¹) (h : G) (r : R) (a : A) :
    actA h (rho r a) = rho (actR h r) (actA h a) := by
  apply x451_ι_inj hE
  have h2 : actE h (s r) = ι (c h r) * s (actR h r) := by
    rw [hc]; group
  rw [hE.2.2.2.2.2.2.2.1, hrho, hrho, x451_actE_mul hE, x451_actE_mul hE, x451_actE_inv hE,
    ← hE.2.2.2.2.2.2.2.1, h2]
  have h3 : s (actR h r) * ι (actA h a) * (s (actR h r))⁻¹ = ι (rho (actR h r) (actA h a)) := by
    rw [hrho]
  calc ι (c h r) * s (actR h r) * ι (actA h a) * (ι (c h r) * s (actR h r))⁻¹
      = ι (c h r) * (s (actR h r) * ι (actA h a) * (s (actR h r))⁻¹) * (ι (c h r))⁻¹ := by
        group
    _ = s (actR h r) * ι (actA h a) * (s (actR h r))⁻¹ := by
        rw [h3, x451_ι_comm hE]; group

theorem x451_part2 [Fintype G] (s : R → E) (hE : IsEquivExt actA actE actR ι π)
    (hs : IsSplitting π s)
    (hdiv : ∃ divG : A → A,
        (∀ a : A, Fintype.card G • divG a = a) ∧
        (∀ a : A, divG (Fintype.card G • a) = a)) :
    ∃ s' : R → E, IsEquivSplitting actE actR π s' := by
  obtain ⟨rho, c, hrho, hc, hact, hc1, hc2, hiff⟩ := x451_part1 s hE hs
  obtain ⟨divG, hd1, hd2⟩ := hdiv
  set N := Fintype.card G
  have hcomm : ∀ f : A →+ A, ∀ a, f (divG a) = divG (f a) := by
    intro f a
    conv_rhs => rw [← hd1 a, map_nsmul, hd2]
  have hdadd : ∀ a b, divG (a + b) = divG a + divG b := by
    intro a b
    conv_lhs => rw [← hd1 a, ← hd1 b, ← smul_add, hd2]
  let fA : G → A →+ A := fun h => AddMonoidHom.mk' (actA h) (hE.1.2.2 h)
  let fR : R → A →+ A := fun r => AddMonoidHom.mk' (rho r) (hact.2.2 r)
  have hdneg : ∀ a, divG (-a) = -divG a := fun a => by
    have := hcomm (-AddMonoidHom.id A) a
    simpa using this.symm
  let D : R → A := fun r => ∑ h : G, actA h⁻¹ (c h r)
  have hD1 : ∀ g r, D (actR g r) = actA g (D r) - N • c g r := by
    intro g r
    simp only [D]
    have : ∀ h : G, actA h⁻¹ (c h (actR g r)) = actA g (actA (h * g)⁻¹ (c (h * g) r)) - c g r := by
      intro h
      rw [← hE.1.2.1, hc2, mul_inv_rev, mul_inv_cancel_left]
      have e1 : actA h⁻¹ (actA h (c g r) + c h (actR g r)) =
          actA h⁻¹ (actA h (c g r)) + actA h⁻¹ (c h (actR g r)) := hE.1.2.2 _ _ _
      rw [e1, ← hE.1.2.1, inv_mul_cancel, hE.1.1]
      abel
    rw [Finset.sum_congr rfl (fun h _ => this h), Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ]
    congr 1
    have e2 : actA g (∑ h : G, actA (h * g)⁻¹ (c (h * g) r)) =
        ∑ h : G, actA g (actA (h * g)⁻¹ (c (h * g) r)) := map_sum (fA g) _ _
    rw [← e2]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => rfl)
  have hD2 : ∀ r₁ r₂, D (r₁ * r₂) = D r₁ + rho r₁ (D r₂) := by
    intro r₁ r₂
    simp only [D]
    have e3 : rho r₁ (∑ h : G, actA h⁻¹ (c h r₂)) = ∑ h : G, rho r₁ (actA h⁻¹ (c h r₂)) :=
      map_sum (fR r₁) _ _
    rw [e3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [hc1, hE.1.2.2, x451_compat s hE rho c hrho hc, ← hE.2.2.1.2.1, inv_mul_cancel,
      hE.2.2.1.1]
  refine hiff.2 ⟨fun r => -divG (D r), ?_, ?_⟩
  · intro r₁ r₂
    simp only
    rw [hD2, hdadd, neg_add]
    congr 1
    have := hcomm (fR r₁) (D r₂)
    have e4 : rho r₁ (-divG (D r₂)) = -rho r₁ (divG (D r₂)) := map_neg (fR r₁) _
    rw [e4]
    exact congrArg Neg.neg this.symm
  · intro h r
    simp only
    rw [hD1, show actA h (D r) - N • c h r = actA h (D r) + -(N • c h r) from sub_eq_add_neg _ _,
      hdadd, ← smul_neg, hd2]
    have := hcomm (fA h) (D r)
    have e5 : actA h (-divG (D r)) = -actA h (divG (D r)) := map_neg (fA h) _
    rw [e5]
    simp only [fA, AddMonoidHom.mk'_apply] at this
    rw [this]
    abel

theorem x451_part3 :
    (∃ (G A E R : Type) (_ : Group G) (_ : AddCommGroup A) (_ : Group E) (_ : Group R)
      (actA : G → A → A) (actE : G → E → E) (actR : G → R → R)
      (ι : A → E) (π : E → R),
      IsEquivExt actA actE actR ι π ∧
      (∃ s : R → E, IsSplitting π s) ∧
      ¬ (∃ s' : R → E, IsEquivSplitting actE actR π s')) := by
  refine ⟨Multiplicative (ZMod 2), ZMod 2, Multiplicative (ZMod 2 × ZMod 2),
    Multiplicative (ZMod 2), inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ a => a,
    fun g x => Multiplicative.ofAdd ((x.toAdd.1 + g.toAdd * x.toAdd.2, x.toAdd.2)),
    fun _ r => r,
    fun a => Multiplicative.ofAdd (a, 0),
    fun x => Multiplicative.ofAdd x.toAdd.2, ?_, ?_, ?_⟩
  · refine ⟨⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ⟨?_, ?_, ?_⟩,
      ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; apply Multiplicative.toAdd.injective; simp
    · intro g₁ g₂ x; apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_ofAdd, Prod.mk.injEq, and_true]; ring
    · intro g x y; apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk,
        and_true, Prod.mk.injEq]; ring
    · intro a b; apply Multiplicative.toAdd.injective; simp
    · intro a b h
      have := congrArg (fun x => x.toAdd.1) h
      simpa using this
    · intro x y; rfl
    · intro x
      constructor
      · intro hx
        refine ⟨x.toAdd.1, ?_⟩
        apply Multiplicative.toAdd.injective
        have : x.toAdd.2 = 0 := congrArg Multiplicative.toAdd hx
        simp [← this]
      · rintro ⟨a, rfl⟩; rfl
    · intro h a; apply Multiplicative.toAdd.injective; simp
    · intro h x; rfl
  · refine ⟨fun r => Multiplicative.ofAdd (0, r.toAdd), fun r₁ r₂ => ?_, fun r => rfl⟩
    apply Multiplicative.toAdd.injective; simp
  · rintro ⟨s', hs', heq⟩
    have h1 := heq (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    have h2 := hs'.2 (Multiplicative.ofAdd 1)
    have h3 := congrArg (fun x => x.toAdd.1) h1
    have h4 : (s' (Multiplicative.ofAdd 1)).toAdd.2 = 1 := congrArg Multiplicative.toAdd h2
    simp only [toAdd_ofAdd, h4, mul_one] at h3
    have h5 := congrArg (fun z => z - (s' (Multiplicative.ofAdd 1)).toAdd.1) h3
    simp at h5

end X451

theorem x451_all : type_of% @OMA.S_mo_451883.main := by
  refine ⟨?_, ?_, x451_part3⟩
  · intro G A E R _ _ _ _ actA actE actR ι π s hE hs
    exact x451_part1 s hE hs
  · intro G A E R _ _ _ _ _ actA actE actR ι π s hE hs hdiv
    exact x451_part2 s hE hs hdiv

end OMA.S_mo_451883

theorem OMA.solution : type_of% @OMA.S_mo_451883.main := OMA.S_mo_451883.x451_all
