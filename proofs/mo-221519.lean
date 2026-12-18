import OMAStatements.S_mo_221519
import Mathlib.Tactic

open OMA.S_mo_221519

namespace OMA_mo_221519

private lemma part1 {A E G : Type*} [CommGroup A] [Group E] [Group G]
    (ι : A →* E) (π : E →* G) (hExt : IsCentralExt ι π)
    (g t : G) (hgt : g * t = t * g) :
    (∀ eg₁ eg₂ et₁ et₂ : E,
      π eg₁ = g → π eg₂ = g → π et₁ = t → π et₂ = t →
      eg₁ * et₁ * eg₁⁻¹ * et₁⁻¹ = eg₂ * et₂ * eg₂⁻¹ * et₂⁻¹) ∧
    (∀ eg et : E, π eg = g → π et = t → eg * et ≠ et * eg →
      ¬ ∃ s : G →* E, ∀ x : G, π (s x) = x) := by
  rcases hExt with ⟨_, _, hker, hcent⟩
  have hcomm_indep : ∀ eg₁ eg₂ et₁ et₂ : E,
      π eg₁ = g → π eg₂ = g → π et₁ = t → π et₂ = t →
      eg₁ * et₁ * eg₁⁻¹ * et₁⁻¹ = eg₂ * et₂ * eg₂⁻¹ * et₂⁻¹ := by
    intro eg₁ eg₂ et₁ et₂ hg₁ hg₂ ht₁ ht₂
    have hga : π (eg₂ * eg₁⁻¹) = 1 := by simp [hg₁, hg₂]
    have htb : π (et₂ * et₁⁻¹) = 1 := by simp [ht₁, ht₂]
    rcases (hker _).mp hga with ⟨a, ha⟩
    rcases (hker _).mp htb with ⟨b, hb⟩
    have heg₂ : eg₂ = ι a * eg₁ := by rw [ha]; group
    have het₂ : et₂ = ι b * et₁ := by rw [hb]; group
    rw [heg₂, het₂, mul_inv_rev, mul_inv_rev]
    have hca : ∀ x : E, ι a * x = x * ι a := hcent a
    have hcb : ∀ x : E, ι b * x = x * ι b := hcent b
    have hcai : ∀ x : E, (ι a)⁻¹ * x = x * (ι a)⁻¹ := by
      intro x; rw [← map_inv]; exact hcent a⁻¹ x
    have hcbi : ∀ x : E, (ι b)⁻¹ * x = x * (ι b)⁻¹ := by
      intro x; rw [← map_inv]; exact hcent b⁻¹ x
    symm
    calc ι a * eg₁ * (ι b * et₁) * (eg₁⁻¹ * (ι a)⁻¹) * (et₁⁻¹ * (ι b)⁻¹)
        = ι a * (eg₁ * ι b) * (et₁ * (eg₁⁻¹ * (ι a)⁻¹)) * (et₁⁻¹ * (ι b)⁻¹) := by
            simp only [mul_assoc]
      _ = ι a * (ι b * eg₁) * (et₁ * ((ι a)⁻¹ * eg₁⁻¹)) * ((ι b)⁻¹ * et₁⁻¹) := by
            rw [← hcb eg₁, ← hcai eg₁⁻¹, ← hcbi et₁⁻¹]
      _ = ι a * ι b * (eg₁ * (et₁ * (ι a)⁻¹)) * (eg₁⁻¹ * (ι b)⁻¹) * et₁⁻¹ := by
            simp only [mul_assoc]
      _ = ι a * ι b * (eg₁ * ((ι a)⁻¹ * et₁)) * ((ι b)⁻¹ * eg₁⁻¹) * et₁⁻¹ := by
            rw [← hcai et₁, ← hcbi eg₁⁻¹]
      _ = ι a * (ι b * (eg₁ * (ι a)⁻¹)) * (et₁ * (ι b)⁻¹) * eg₁⁻¹ * et₁⁻¹ := by
            simp only [mul_assoc]
      _ = ι a * (ι b * ((ι a)⁻¹ * eg₁)) * ((ι b)⁻¹ * et₁) * eg₁⁻¹ * et₁⁻¹ := by
            rw [← hcai eg₁, ← hcbi et₁]
      _ = ι a * (ι b * (ι a)⁻¹) * (eg₁ * (ι b)⁻¹) * et₁ * eg₁⁻¹ * et₁⁻¹ := by
            simp only [mul_assoc]
      _ = ι a * ((ι a)⁻¹ * ι b) * ((ι b)⁻¹ * eg₁) * et₁ * eg₁⁻¹ * et₁⁻¹ := by
            rw [← hcai (ι b), ← hcbi eg₁]
      _ = (ι a * (ι a)⁻¹) * (ι b * (ι b)⁻¹) * (eg₁ * et₁ * eg₁⁻¹ * et₁⁻¹) := by
            simp only [mul_assoc]
      _ = eg₁ * et₁ * eg₁⁻¹ * et₁⁻¹ := by group
  refine ⟨hcomm_indep, ?_⟩
  rintro eg et hg ht hne ⟨s, hs⟩
  have h1 := hcomm_indep eg (s g) et (s t) hg (hs g) ht (hs t)
  have hst : s g * s t * (s g)⁻¹ * (s t)⁻¹ = 1 := by
    rw [← map_mul, hgt, map_mul]; group
  rw [hst] at h1
  apply hne
  calc eg * et = eg * et * eg⁻¹ * et⁻¹ * (et * eg) := by group
    _ = 1 * (et * eg) := by rw [h1]
    _ = et * eg := one_mul _

private lemma part2 {A E G X : Type*} [CommGroup A] [Group E] [Group G]
    (ι : A →* E) (π : E →* G)
    (gAct : G → X → X) (eAct : E → X × A → X × A)
    (hExt : IsCentralExt ι π)
    (hAct : IsLineBundleAction ι π gAct eAct)
    (x₀ : X) (g t : G) (et : E) (χ₀ χ₁ : A)
    (hgt : g * t = t * g) (htx₀ : gAct t x₀ = x₀) (hπet : π et = t)
    (hχ₀ : (eAct et (x₀, 1)).2 = χ₀) (hχ₁ : (eAct et (gAct g x₀, 1)).2 = χ₁)
    (hχne : χ₀ ≠ χ₁) :
    (∀ eg et' : E, π eg = g → π et' = t →
      eg * et' * eg⁻¹ * et'⁻¹ = ι (χ₀ * χ₁⁻¹)) ∧
    ¬ ∃ s : G →* E, ∀ x : G, π (s x) = x := by
  rcases hExt with ⟨hinj, hsurj, hker, hcent⟩
  rcases hAct with ⟨_, _, _, heMul, heFst, heSnd, heScal⟩
  have hcomm_et : ∀ eg : E, π eg = g → eg * et * eg⁻¹ * et⁻¹ = ι (χ₀ * χ₁⁻¹) := by
    intro eg hπeg
    have hπcomm : π (eg * et * eg⁻¹ * et⁻¹) = 1 := by
      simp [hπeg, hπet, hgt]
    rcases (hker _).mp hπcomm with ⟨a, ha⟩
    have heq_e : eg * et = ι a * (et * eg) := by
      calc eg * et = (eg * et * eg⁻¹ * et⁻¹) * (et * eg) := by group
        _ = ι a * (et * eg) := by rw [← ha]
    have h1 := congrArg (fun e => (eAct e (x₀, 1)).2) heq_e
    have hLHS : (eAct (eg * et) (x₀, 1)).2 = (eAct eg (x₀, 1)).2 * χ₀ := by
      rw [heMul]
      have het0 : eAct et (x₀, 1) = (x₀, χ₀) := by
        apply Prod.ext
        · rw [heFst, hπet, htx₀]
        · exact hχ₀
      rw [het0]
      have := heSnd eg x₀ 1 χ₀
      rwa [one_mul] at this
    have hRHS : (eAct (ι a * (et * eg)) (x₀, 1)).2 = a * (χ₁ * (eAct eg (x₀, 1)).2) := by
      rw [heMul, heMul]
      have heg0 : eAct eg (x₀, 1) = (gAct g x₀, (eAct eg (x₀, 1)).2) := by
        apply Prod.ext
        · rw [heFst, hπeg]
        · rfl
      rw [heg0]
      have het1 : eAct et (gAct g x₀, (eAct eg (x₀, 1)).2) =
          (gAct t (gAct g x₀), χ₁ * (eAct eg (x₀, 1)).2) := by
        apply Prod.ext
        · rw [heFst, hπet]
        · have := heSnd et (gAct g x₀) 1 (eAct eg (x₀, 1)).2
          rwa [one_mul, hχ₁] at this
      rw [het1, heScal]
    rw [hLHS, hRHS] at h1
    have ha_eq : a = χ₀ * χ₁⁻¹ := by
      have h2 : (eAct eg (x₀, 1)).2 * χ₀ = (eAct eg (x₀, 1)).2 * (a * χ₁) := by
        rw [h1]; ac_rfl
      have h3 := mul_left_cancel h2
      calc a = a * χ₁ * χ₁⁻¹ := by group
        _ = χ₀ * χ₁⁻¹ := by rw [← h3]
    rw [← ha, ha_eq]
  have hp1 := part1 ι π ⟨hinj, hsurj, hker, hcent⟩ g t hgt
  refine ⟨fun eg et' hπeg hπet' => ?_, ?_⟩
  · rw [hp1.1 eg eg et' et hπeg hπeg hπet' hπet]
    exact hcomm_et eg hπeg
  · rcases hsurj g with ⟨eg, hπeg⟩
    apply hp1.2 eg et hπeg hπet
    intro hcomm
    have h1 := hcomm_et eg hπeg
    have h2 : eg * et * eg⁻¹ * et⁻¹ = 1 := by rw [hcomm]; group
    rw [h2] at h1
    have h3 : χ₀ * χ₁⁻¹ = 1 := hinj (by rw [map_one, ← h1])
    exact hχne (eq_of_mul_inv_eq_one h3)

universe u

private structure BaseG : Type u where
  m : ℤ
  k : ℤ

private instance : Group (BaseG.{u}) where
  mul x y := ⟨x.m + y.m, x.k + y.k⟩
  one := ⟨0, 0⟩
  inv x := ⟨-x.m, -x.k⟩
  mul_assoc x y z := by
    cases x with | mk m₁ k₁ =>
    cases y with | mk m₂ k₂ =>
    cases z with | mk m₃ k₃ =>
    change (⟨(m₁ + m₂) + m₃, (k₁ + k₂) + k₃⟩ : BaseG) = ⟨m₁ + (m₂ + m₃), k₁ + (k₂ + k₃)⟩
    simp [add_assoc]
  one_mul x := by
    cases x with | mk m k =>
    change (⟨0 + m, 0 + k⟩ : BaseG) = ⟨m, k⟩
    simp
  mul_one x := by
    cases x with | mk m k =>
    change (⟨m + 0, k + 0⟩ : BaseG) = ⟨m, k⟩
    simp
  inv_mul_cancel x := by
    cases x with | mk m k =>
    change (⟨-m + m, -k + k⟩ : BaseG) = ⟨0, 0⟩
    simp

private structure HeisE (A : Type u) (c : A) : Type u where
  a : A
  m : ℤ
  k : ℤ

private instance {A : Type u} [CommGroup A] (c : A) : Group (HeisE A c) where
  mul x y := ⟨x.a * y.a * c ^ (-2 * x.k * y.m), x.m + y.m, x.k + y.k⟩
  one := ⟨1, 0, 0⟩
  inv x := ⟨x.a⁻¹ * c ^ (-2 * x.k * x.m), -x.m, -x.k⟩
  mul_assoc x y z := by
    cases x with | mk a₁ m₁ k₁ =>
    cases y with | mk a₂ m₂ k₂ =>
    cases z with | mk a₃ m₃ k₃ =>
    change (⟨a₁ * a₂ * c ^ (-2 * k₁ * m₂) * a₃ * c ^ (-2 * (k₁ + k₂) * m₃),
        (m₁ + m₂) + m₃, (k₁ + k₂) + k₃⟩ : HeisE A c) =
      ⟨a₁ * (a₂ * a₃ * c ^ (-2 * k₂ * m₃)) * c ^ (-2 * k₁ * (m₂ + m₃)),
        m₁ + (m₂ + m₃), k₁ + (k₂ + k₃)⟩
    simp only [HeisE.mk.injEq]
    refine ⟨?_, add_assoc _ _ _, add_assoc _ _ _⟩
    have hexp : -2 * k₁ * m₂ + -2 * (k₁ + k₂) * m₃ = -2 * k₂ * m₃ + -2 * k₁ * (m₂ + m₃) := by ring
    calc a₁ * a₂ * c ^ (-2 * k₁ * m₂) * a₃ * c ^ (-2 * (k₁ + k₂) * m₃)
        = a₁ * a₂ * a₃ * (c ^ (-2 * k₁ * m₂) * c ^ (-2 * (k₁ + k₂) * m₃)) := by ac_rfl
      _ = a₁ * a₂ * a₃ * c ^ (-2 * k₁ * m₂ + -2 * (k₁ + k₂) * m₃) := by rw [← zpow_add]
      _ = a₁ * a₂ * a₃ * c ^ (-2 * k₂ * m₃ + -2 * k₁ * (m₂ + m₃)) := by rw [hexp]
      _ = a₁ * a₂ * a₃ * (c ^ (-2 * k₂ * m₃) * c ^ (-2 * k₁ * (m₂ + m₃))) := by rw [zpow_add]
      _ = a₁ * (a₂ * a₃ * c ^ (-2 * k₂ * m₃)) * c ^ (-2 * k₁ * (m₂ + m₃)) := by ac_rfl
  one_mul x := by
    cases x with | mk a m k =>
    change (⟨1 * a * c ^ (-2 * 0 * m), 0 + m, 0 + k⟩ : HeisE A c) = ⟨a, m, k⟩
    simp
  mul_one x := by
    cases x with | mk a m k =>
    change (⟨a * 1 * c ^ (-2 * k * 0), m + 0, k + 0⟩ : HeisE A c) = ⟨a, m, k⟩
    simp
  inv_mul_cancel x := by
    cases x with | mk a m k =>
    change (⟨a⁻¹ * c ^ (-2 * k * m) * a * c ^ (-2 * (-k) * m), -m + m, -k + k⟩ : HeisE A c) = ⟨1, 0, 0⟩
    simp only [HeisE.mk.injEq, neg_add_cancel, and_true]
    have hexp : -2 * k * m + -2 * (-k) * m = 0 := by ring
    calc a⁻¹ * c ^ (-2 * k * m) * a * c ^ (-2 * (-k) * m)
        = (a⁻¹ * a) * (c ^ (-2 * k * m) * c ^ (-2 * (-k) * m)) := by ac_rfl
      _ = 1 * c ^ (-2 * k * m + -2 * (-k) * m) := by rw [inv_mul_cancel, ← zpow_add]
      _ = 1 := by rw [hexp, zpow_zero, one_mul]

private lemma part3 {A : Type u} [CommGroup A] (c : A) (hc : c * c ≠ 1) :
    ∃ (G E : Type u) (_ : Group G) (_ : Group E)
      (ι : A →* E) (π : E →* G)
      (gAct : G → ℤ → ℤ) (eAct : E → ℤ × A → ℤ × A)
      (g_loop t_const : G),
      IsCentralExt ι π ∧
      IsLineBundleAction ι π gAct eAct ∧
      g_loop * t_const = t_const * g_loop ∧
      (∀ n : ℤ, gAct g_loop n = n + 1) ∧
      (∀ n : ℤ, gAct t_const n = n) ∧
      (∃ et : E, π et = t_const ∧ ∀ n : ℤ, (eAct et (n, 1)).2 = c ^ (-2 * n)) ∧
      ¬ ∃ s : G →* E, ∀ x : G, π (s x) = x := by
  let ι : A →* HeisE A c :=
    { toFun := fun a => ⟨a, 0, 0⟩
      map_one' := rfl
      map_mul' := fun a b => by
        change (⟨a * b, 0, 0⟩ : HeisE A c) = ⟨a * b * c ^ (-2 * 0 * 0), 0 + 0, 0 + 0⟩
        simp }
  let π : HeisE A c →* BaseG.{u} :=
    { toFun := fun e => ⟨e.m, e.k⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let gAct : BaseG.{u} → ℤ → ℤ := fun g n => n + g.m
  let eAct : HeisE A c → ℤ × A → ℤ × A :=
    fun e p => (p.1 + e.m, e.a * c ^ (-2 * e.k * p.1) * p.2)
  let g_loop : BaseG.{u} := ⟨1, 0⟩
  let t_const : BaseG.{u} := ⟨0, 1⟩
  let et : HeisE A c := ⟨1, 0, 1⟩
  have hExt : IsCentralExt ι π := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b h; exact congrArg HeisE.a h
    · intro g; exact ⟨⟨1, g.m, g.k⟩, rfl⟩
    · intro e
      constructor
      · intro h
        have hm : e.m = 0 := congrArg BaseG.m h
        have hk : e.k = 0 := congrArg BaseG.k h
        exact ⟨e.a, by
          cases e with | mk a' m' k' =>
          change (⟨a', 0, 0⟩ : HeisE A c) = ⟨a', m', k'⟩
          have hm' : m' = 0 := hm
          have hk' : k' = 0 := hk
          rw [hm', hk']⟩
      · rintro ⟨a, rfl⟩; rfl
    · intro a e
      cases e with | mk a' m' k' =>
      change (⟨a * a' * c ^ (-2 * 0 * m'), 0 + m', 0 + k'⟩ : HeisE A c) =
        ⟨a' * a * c ^ (-2 * k' * 0), m' + 0, k' + 0⟩
      simp [mul_comm]
  have hAct : IsLineBundleAction ι π gAct eAct := by
    refine ⟨fun x => by change x + 0 = x; omega,
            fun g₁ g₂ x => by change x + (g₁.m + g₂.m) = x + g₂.m + g₁.m; omega,
            fun p => by change (p.1 + 0, 1 * c ^ (-2 * 0 * p.1) * p.2) = p; simp,
            fun e₁ e₂ p => ?_,
            fun e x a => rfl,
            fun e x a₁ a₂ => by simp [eAct, mul_assoc],
            fun c' x a => by simp [eAct, ι]⟩
    cases e₁ with | mk a₁ m₁ k₁ =>
    cases e₂ with | mk a₂ m₂ k₂ =>
    cases p with | mk n b =>
    change (n + (m₁ + m₂), a₁ * a₂ * c ^ (-2 * k₁ * m₂) * c ^ (-2 * (k₁ + k₂) * n) * b) =
      (n + m₂ + m₁, a₁ * c ^ (-2 * k₁ * (n + m₂)) * (a₂ * c ^ (-2 * k₂ * n) * b))
    simp only [Prod.mk.injEq]
    refine ⟨by omega, ?_⟩
    have hexp : -2 * k₁ * m₂ + -2 * (k₁ + k₂) * n = -2 * k₁ * (n + m₂) + -2 * k₂ * n := by ring
    calc a₁ * a₂ * c ^ (-2 * k₁ * m₂) * c ^ (-2 * (k₁ + k₂) * n) * b
        = a₁ * a₂ * (c ^ (-2 * k₁ * m₂) * c ^ (-2 * (k₁ + k₂) * n)) * b := by ac_rfl
      _ = a₁ * a₂ * c ^ (-2 * k₁ * m₂ + -2 * (k₁ + k₂) * n) * b := by rw [← zpow_add]
      _ = a₁ * a₂ * c ^ (-2 * k₁ * (n + m₂) + -2 * k₂ * n) * b := by rw [hexp]
      _ = a₁ * a₂ * (c ^ (-2 * k₁ * (n + m₂)) * c ^ (-2 * k₂ * n)) * b := by rw [zpow_add]
      _ = a₁ * c ^ (-2 * k₁ * (n + m₂)) * (a₂ * c ^ (-2 * k₂ * n) * b) := by ac_rfl
  have hgt : g_loop * t_const = t_const * g_loop := rfl
  have hχne : (1 : A) ≠ c ^ (-2 : ℤ) := by
    intro h
    apply hc
    have h1 : c ^ (2 : ℤ) = 1 := by
      have := congrArg (fun x => x * c ^ (2 : ℤ)) h
      simpa [← zpow_add] using this
    simpa [zpow_two, sq] using h1
  have hns : ¬ ∃ s : BaseG.{u} →* HeisE A c, ∀ x, π (s x) = x :=
    (part2 ι π gAct eAct hExt hAct 0 g_loop t_const et 1 (c ^ (-2 : ℤ))
      hgt (by simp [gAct, t_const]) rfl
      (by simp [eAct, et]) (by simp [eAct, gAct, g_loop, et]) hχne).2
  exact ⟨BaseG.{u}, HeisE A c, inferInstance, inferInstance, ι, π, gAct, eAct,
    g_loop, t_const, hExt, hAct, hgt, fun n => rfl, fun n => by simp [gAct, t_const],
    ⟨et, rfl, fun n => by simp [eAct, et]⟩, hns⟩

end OMA_mo_221519

theorem OMA.solution : type_of% @OMA.S_mo_221519.main :=
  ⟨OMA_mo_221519.part1, OMA_mo_221519.part2, OMA_mo_221519.part3⟩
