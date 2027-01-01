import OMAStatements.S_mo_11161_c2
open OMA.S_mo_11161_c2

private def pre {H : Type} [Ring H] (T : Type) [AddCommGroup T] [Module H T]
    {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module H V] [Module H W]
    (f : V →ₗ[H] W) : (W →ₗ[H] T) →ₗ[Module.End H T] (V →ₗ[H] T) where
  toFun g := g.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma recover {H T V W : Type} [Ring H] [AddCommGroup T] [Module H T]
    [AddCommGroup V] [AddCommGroup W] [Module H V] [Module H W]
    (h : Summand H V T) (L : (V →ₗ[H] T) →ₗ[Module.End H T] (W →ₗ[H] T)) :
    ∃ f : W →ₗ[H] V, ∀ g, L g = g.comp f := by
  obtain ⟨i,p,hpi⟩ := h
  refine ⟨p.comp (L i), fun g => ?_⟩
  let a : Module.End H T := g.comp p
  have ha : a • i = g := by
    change (g.comp p).comp i = g
    rw [LinearMap.comp_assoc, hpi, LinearMap.comp_id]
  exact (congrArg L ha.symm).trans (L.map_smul a i)

theorem OMA.solution : type_of% @OMA.S_mo_11161_c2.main := by
  classical
  intro H T A _ _ _ _ _ _ ι _ M _ _ hA hM
  obtain ⟨e,p,hpe⟩ := hA
  constructor
  · apply Module.Projective.of_split (M := Module.End H T) (pre T p) (pre T e)
    ext g x
    change g ((p.comp e) x) = g x
    rw [hpe]
    rfl
  let N := fun i => M i →ₗ[H] T
  let S := Module.End H T
  let inj (i : ι) : N i →ₗ[S] (∀ j, N j) := LinearMap.single S N i
  let pr (i : ι) : (∀ j, N j) →ₗ[S] N i := LinearMap.proj i
  constructor
  · rintro ⟨u,v,hvu⟩
    choose g hg using fun i => recover (V := A) (T := T) ⟨e,p,hpe⟩ ((pr i).comp u)
    choose f hf using fun i => recover (hM i) (v.comp (inj i))
    have total : (∑ i, (g i).comp (f i) : Module.End H A) = 1 := by
      ext x
      apply_fun e using (show Function.Injective e from
        Function.LeftInverse.injective (g := p) fun a => LinearMap.congr_fun hpe a)
      rw [LinearMap.sum_apply, map_sum]
      have term (i : ι) : e (((g i).comp (f i)) x) = v (inj i (u e i)) x := by
        have hh := hf i (u e i)
        have gg := hg i e
        change u e i = e.comp (g i) at gg
        change v (inj i (u e i)) = _ at hh
        rw [hh, gg]
        rfl
      simp_rw [term]
      rw [← LinearMap.sum_apply, ← map_sum]
      have parts : (∑ i, inj i (u e i)) = u e := by
        ext i
        simp [inj]
      rw [parts, ← LinearMap.comp_apply, hvu]
      rfl
    obtain ⟨i,_,hi⟩ := IsLocalRing.exists_of_isUnit_sum (show IsUnit
      (∑ i, (g i).comp (f i) : Module.End H A) from total.symm ▸ isUnit_one)
    exact ⟨i, f i, g i, hi⟩
  · rintro ⟨i,f,g,w,hw⟩
    let h : M i →ₗ[H] A := (↑w⁻¹ : Module.End H A).comp g
    have left : h.comp f = LinearMap.id := by
      change (↑w⁻¹ : Module.End H A) * (g.comp f) = 1
      rw [← hw, Units.inv_mul]
    refine ⟨(inj i).comp (pre T h), (pre T f).comp (pr i), ?_⟩
    have hinv : (pr i).comp (inj i) = LinearMap.id := LinearMap.proj_comp_single_same _ _ _
    change (pre T f).comp (((pr i).comp (inj i)).comp (pre T h)) = LinearMap.id
    rw [hinv, LinearMap.id_comp]
    ext u x
    change u ((h.comp f) x) = u x
    rw [left]
    rfl
