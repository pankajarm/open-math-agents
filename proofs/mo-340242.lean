import OMAStatements.S_mo_340242
import Mathlib
-- Credit: @pankajarm

namespace OMA.X340242

open OMA.S_mo_340242

section tors
variable {E : EtSiteData} {G : AbelianSchemeData E}

theorem toGen_inj' (T : EtaleGTorsor G) (V : E.Obj) (s₁ s₂ : T.Sect V)
    (h : T.toGen s₁ = T.toGen s₂) : s₁ = s₂ := by
  obtain ⟨a, rfl⟩ := T.act_surj s₁ s₂
  rw [T.toGen_act] at h
  have h2 : T.genAct (T.toGen s₁) (G.toGen a) = T.genAct (T.toGen s₁) G.genOne := by
    rw [T.genAct_one]; exact h.symm
  have h3 := T.genAct_inj _ h2
  rw [← G.toGen_one] at h3
  have h4 := G.toGen_inj h3
  rw [h4, T.act_one]

theorem lift_of (T : EtaleGTorsor G) {V : E.Obj} (z : T.Sect V) (g : T.GenSect V) :
    ∃ s : T.Sect V, T.toGen s = g := by
  obtain ⟨b, hb⟩ := T.genAct_surj (T.toGen z) g
  obtain ⟨c, hc⟩ := G.weil_ext b
  exact ⟨T.act z c, by rw [T.toGen_act, hc, hb]⟩

theorem cover (T : EtaleGTorsor G) (V : E.Obj) :
    ∃ (P : E.Obj) (p : E.Hom P V), E.isEtaleCover p ∧ Nonempty (T.Sect P) := by
  obtain ⟨U, u, hu, ⟨x⟩⟩ := T.etale_nonempty
  obtain ⟨P, p1, p2, _, hp2⟩ := E.etale_pullback u (E.toBase V) hu
  exact ⟨P, p2, hp2, ⟨T.res p1 x⟩⟩

theorem ext_gen (T : EtaleGTorsor G) (V : E.Obj) (sη : T.GenSect V) :
    ∃ s : T.Sect V, T.toGen s = sη := by
  obtain ⟨P, p, hp, ⟨z⟩⟩ := cover T V
  obtain ⟨s, hs⟩ := lift_of T z (T.genRes p sη)
  obtain ⟨t, -⟩ := T.sheaf_glue p s hp (by
    intro W p1 p2 h12
    apply toGen_inj'
    rw [← T.toGen_nat, ← T.toGen_nat, hs, T.genRes_comp, T.genRes_comp, h12])
  exact lift_of T t sη

end tors

theorem part123 (E : EtSiteData) (G : AbelianSchemeData E) (T : EtaleGTorsor G) :
      (∀ (V : E.Obj) (s₁ s₂ : T.Sect V), T.toGen s₁ = T.toGen s₂ → s₁ = s₂) ∧
      (∀ (V : E.Obj) (sη : T.GenSect V), ∃ s : T.Sect V,
        T.toGen s = sη ∧ ∀ s' : T.Sect V, T.toGen s' = sη → s' = s) ∧
      (Nonempty (T.Sect E.base) ↔ Nonempty (T.GenSect E.base)) := by
  refine ⟨toGen_inj' T, ?_, ?_⟩
  · intro V sη
    obtain ⟨s, hs⟩ := ext_gen T V sη
    exact ⟨s, hs, fun s' hs' => toGen_inj' T V _ _ (hs'.trans hs.symm)⟩
  · constructor
    · rintro ⟨s⟩; exact ⟨T.toGen s⟩
    · rintro ⟨g⟩
      obtain ⟨s, -⟩ := ext_gen T E.base g
      exact ⟨s⟩

theorem phi_inj {E : EtSiteData} {G : AbelianSchemeData E} {T₁ T₂ : EtaleGTorsor G}
    (φ : GenericTorsorMor T₁ T₂) {V : E.Obj} (u v : T₁.GenSect V)
    (h : φ.map u = φ.map v) : u = v := by
  obtain ⟨b, rfl⟩ := T₁.genAct_surj u v
  rw [φ.map_act] at h
  have h2 : T₂.genAct (φ.map u) b = T₂.genAct (φ.map u) G.genOne := by
    rw [T₂.genAct_one]; exact h.symm
  rw [T₂.genAct_inj _ h2, T₁.genAct_one]

theorem part4 (E : EtSiteData) (G : AbelianSchemeData E) (T₁ T₂ : EtaleGTorsor G)
      (φ : GenericTorsorMor T₁ T₂) :
      (∀ (V : E.Obj) (x : T₁.Sect V), ∃ y : T₂.Sect V,
        T₂.toGen y = φ.map (T₁.toGen x) ∧
        ∀ y' : T₂.Sect V, T₂.toGen y' = φ.map (T₁.toGen x) → y' = y) ∧
      (∀ (V : E.Obj) (y : T₂.Sect V), ∃ x : T₁.Sect V,
        T₂.toGen y = φ.map (T₁.toGen x) ∧
        ∀ x' : T₁.Sect V, T₂.toGen y = φ.map (T₁.toGen x') → x' = x) ∧
      (∀ (U V : E.Obj) (f : E.Hom U V) (x : T₁.Sect V) (y : T₂.Sect V),
        T₂.toGen y = φ.map (T₁.toGen x) →
        T₂.toGen (T₂.res f y) = φ.map (T₁.toGen (T₁.res f x))) ∧
      (∀ (V : E.Obj) (x : T₁.Sect V) (y : T₂.Sect V) (a : G.Sect V),
        T₂.toGen y = φ.map (T₁.toGen x) →
        T₂.toGen (T₂.act y a) = φ.map (T₁.toGen (T₁.act x a))) := by
  -- surjectivity-type lift on T₁ given one section
  have lift1 : ∀ {V : E.Obj} (z : T₁.Sect V) (g : T₂.GenSect V),
      ∃ x : T₁.Sect V, φ.map (T₁.toGen x) = g := by
    intro V z g
    obtain ⟨b, hb⟩ := T₂.genAct_surj (φ.map (T₁.toGen z)) g
    obtain ⟨c, hc⟩ := G.weil_ext b
    exact ⟨T₁.act z c, by rw [T₁.toGen_act, φ.map_act, hc, hb]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V x
    exact (part123 E G T₂).2.1 V _
  · intro V y
    obtain ⟨P, p, hp, ⟨z⟩⟩ := cover T₁ V
    obtain ⟨s, hs⟩ := lift1 z (T₂.genRes p (T₂.toGen y))
    obtain ⟨t, -⟩ := T₁.sheaf_glue p s hp (by
      intro W p1 p2 h12
      apply toGen_inj'
      apply phi_inj φ
      rw [← T₁.toGen_nat, ← T₁.toGen_nat, φ.map_nat, φ.map_nat, hs, T₂.genRes_comp,
        T₂.genRes_comp, h12])
    obtain ⟨x, hx⟩ := lift1 t (T₂.toGen y)
    refine ⟨x, hx.symm, fun x' hx' => ?_⟩
    exact toGen_inj' T₁ V _ _ (phi_inj φ _ _ (hx'.symm.trans hx.symm))
  · intro U V f x y h
    rw [← T₂.toGen_nat, h, ← φ.map_nat, T₁.toGen_nat]
  · intro V x y a h
    rw [T₂.toGen_act, h, ← φ.map_act, T₁.toGen_act]

theorem part5 (A : GroupData) (a : A.Carrier) (ha : a ≠ A.one) :
    nodalGenericSection A ∧ ¬ nodalGlobalSection A a := by
  refine ⟨⟨fun _ => A.one⟩, ?_⟩
  rintro ⟨f, hc, hf⟩
  apply ha
  rw [hc true false] at hf
  have := congrArg (A.mul (A.inv (f false))) hf
  rw [← A.mul_assoc, A.inv_mul, A.one_mul] at this
  exact this.symm

theorem solution' : type_of% @OMA.S_mo_340242.main :=
  ⟨part123, part4, part5⟩

end OMA.X340242

theorem OMA.solution : type_of% @OMA.S_mo_340242.main := OMA.X340242.solution'
