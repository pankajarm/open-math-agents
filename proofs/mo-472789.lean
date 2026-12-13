import OMAStatements.S_mo_472789
import Mathlib
-- Credit: @pankajarm
namespace OMA.X210w8K

open OMA.S_mo_472789

variable {S : SiteData} {G : GroupSheaf S} {T : S.Obj}

lemma pres_res_congr (P : Presheaf S T) {U V : S.Obj} {f : S.Hom U T} {g : S.Hom V T}
    {h h' : S.Hom U V} (e : h = h') (p : S.comp h g = f) (p' : S.comp h' g = f) (x : P.Sect g) :
    P.res h p x = P.res h' p' x := by
  subst e; rfl

lemma pres_res_res (P : Presheaf S T) {U V W : S.Obj} {f : S.Hom U T} {g : S.Hom V T}
    {k : S.Hom W T} (h1 : S.Hom U V) (h2 : S.Hom V W) (h3 : S.Hom U W) (e : S.comp h1 h2 = h3)
    (p1 : S.comp h1 g = f) (p2 : S.comp h2 k = g) (p3 : S.comp h3 k = f) (x : P.Sect k) :
    P.res h1 p1 (P.res h2 p2 x) = P.res h3 p3 x := by
  rw [P.res_comp]; exact pres_res_congr P e _ _ x

noncomputable def coef (E : GTorsor G T) {U : S.Obj} {f : S.Hom U T}
    (x y : E.presheaf.Sect f) : G.Sect U :=
  Classical.choose (E.act_surj x y)

lemma coef_spec (E : GTorsor G T) {U : S.Obj} {f : S.Hom U T} (x y : E.presheaf.Sect f) :
    E.act x (coef E x y) = y :=
  Classical.choose_spec (E.act_surj x y)

lemma coef_eq (E : GTorsor G T) {U : S.Obj} {f : S.Hom U T} {x y : E.presheaf.Sect f}
    {a : G.Sect U} (h : E.act x a = y) : coef E x y = a :=
  E.act_inj x (by rw [coef_spec, h])

lemma coef_res (E : GTorsor G T) {U V : S.Obj} {f : S.Hom U T} {g : S.Hom V T}
    (m : S.Hom U V) (p : S.comp m g = f) (x y : E.presheaf.Sect g) :
    coef E (E.presheaf.res m p x) (E.presheaf.res m p y) = G.res m (coef E x y) :=
  coef_eq E (by rw [← E.act_nat, coef_spec])

lemma ltm_ext {E₁ E₂ : GTorsor G T} {U : S.Obj} {f : S.Hom U T}
    (φ ψ : LocalTorsorMor E₁ E₂ f)
    (h : ∀ {W : S.Obj} (k : S.Hom W U) {kf : S.Hom W T} (hkf : S.comp k f = kf)
      (x : E₁.presheaf.Sect kf), φ.map k hkf x = ψ.map k hkf x) : φ = ψ := by
  cases φ with
  | mk m1 n1 a1 =>
    cases ψ with
    | mk m2 n2 a2 =>
      congr 1
      funext W k kf hkf x
      exact h k hkf x

lemma map_congr {E₁ E₂ : GTorsor G T} {U : S.Obj} {f : S.Hom U T}
    (φ : LocalTorsorMor E₁ E₂ f) {W : S.Obj} {k k' : S.Hom W U} (e : k = k') {kf : S.Hom W T}
    (h1 : S.comp k f = kf) (h2 : S.comp k' f = kf) (x : E₁.presheaf.Sect kf) :
    φ.map k h1 x = φ.map k' h2 x := by
  subst e; rfl

lemma map_res {E₁ E₂ : GTorsor G T} {U : S.Obj} {f : S.Hom U T}
    (φ : LocalTorsorMor E₁ E₂ f) {W₁ W₂ : S.Obj} {k₁ : S.Hom W₁ U} {k₂ : S.Hom W₂ U}
    {kf₁ : S.Hom W₁ T} {kf₂ : S.Hom W₂ T}
    (m : S.Hom W₁ W₂) (hmk : S.comp m k₂ = k₁)
    (hkf₁ : S.comp k₁ f = kf₁) (hkf₂ : S.comp k₂ f = kf₂) (p : S.comp m kf₂ = kf₁)
    (x : E₁.presheaf.Sect kf₂) :
    φ.map k₁ hkf₁ (E₁.presheaf.res m p x) = E₂.presheaf.res m p (φ.map k₂ hkf₂ x) :=
  φ.map_nat m hmk hkf₁ hkf₂ x

lemma lm_nat {U W₁ W₂ : S.Obj} (a : G.Sect U) (k₁ : S.Hom W₁ U) (k₂ : S.Hom W₂ U)
    (m : S.Hom W₁ W₂) (hmk : S.comp m k₂ = k₁) (x : G.Sect W₂) :
    G.mul (G.res k₁ a) (G.res m x) = G.res m (G.mul (G.res k₂ a) x) := by
  rw [G.res_mul, G.res_comp, hmk]

lemma lm_act {W : S.Obj} (c x b : G.Sect W) : G.mul c (G.mul x b) = G.mul (G.mul c x) b := by
  rw [G.mul_assoc]

/-- Left multiplication local morphism of trivial torsors. -/
def leftMul {U : S.Obj} (f : S.Hom U T) (a : G.Sect U) :
    LocalTorsorMor (trivialTorsor G T) (trivialTorsor G T) f where
  map := fun {_} k {_} _ x => G.mul (G.res k a) x
  map_nat := by
    intro W₁ W₂ k₁ k₂ kf₁ kf₂ m hmk hkf₁ hkf₂ x
    exact lm_nat a k₁ k₂ m hmk x
  map_act := by
    intro W k kf hkf x b
    exact lm_act (G.res k a) x b

noncomputable def isoTriv (T : S.Obj) :
    PresheafIso (isomPresheaf (trivialTorsor G T) (trivialTorsor G T)) (groupPresheaf G T) where
  toFun := fun {U} f φ => φ.map (S.id U) (S.id_comp f) (G.one : G.Sect U)
  invFun := fun f a => leftMul f a
  toFun_nat := by
    intro U V f g h hgf φ
    show (φ.map (S.comp (S.id U) h) _ (G.one : G.Sect U)) = G.res h (φ.map (S.id V) _ G.one)
    refine (map_congr φ (S.id_comp h) _ (by rw [hgf]) _).trans ?_
    have := map_res φ h (S.comp_id h) (by rw [hgf]) (S.id_comp g) hgf (G.one : G.Sect V)
    have e1 : (trivialTorsor G T).presheaf.res h hgf (G.one : G.Sect V) = G.one := G.res_one h
    rw [e1] at this
    exact this
  invFun_nat := by
    intro U V f g h hgf a
    apply ltm_ext
    intro W k kf hkf x
    exact congrArg (fun z => G.mul z x) (G.res_comp k h a)
  left_inv := by
    intro U f φ
    apply ltm_ext
    intro W k kf hkf x
    show G.mul (G.res k (φ.map (S.id U) (S.id_comp f) G.one)) x = φ.map k hkf x
    have h1 := map_res φ k (S.comp_id k) hkf (S.id_comp f) hkf (G.one : G.Sect U)
    have e1 : (trivialTorsor G T).presheaf.res k hkf (G.one : G.Sect U) = G.one := G.res_one k
    rw [e1] at h1
    have h2 := φ.map_act k hkf (G.one : G.Sect W) x
    have e2 : (trivialTorsor G T).act (G.one : G.Sect W) x = x := G.one_mul x
    rw [e2] at h2
    rw [h2, h1]
    rfl
  right_inv := by
    intro U f a
    exact (congrArg (fun z => G.mul z G.one) (G.res_id (U := U) a)).trans (G.mul_one (U := U) a)

end OMA.X210w8K
namespace OMA.X210w8K

open OMA.S_mo_472789

variable {S : SiteData} {G : GroupSheaf S} {T : S.Obj}

noncomputable def mkMor {E₁ E₂ : GTorsor G T} {V : S.Obj} {f : S.Hom V T}
    (e₁ : E₁.presheaf.Sect f) (e₂ : E₂.presheaf.Sect f) (a : G.Sect V) :
    LocalTorsorMor E₁ E₂ f where
  map := fun {_} k {_} hkf x => E₂.act (E₂.presheaf.res k hkf e₂)
    (G.mul (G.res k a) (coef E₁ (E₁.presheaf.res k hkf e₁) x))
  map_nat := by
    intro W₁ W₂ k₁ k₂ kf₁ kf₂ m hmk hkf₁ hkf₂ x
    have e : G.res (S.comp m k₂) a = G.res k₁ a := by rw [hmk]
    rw [E₂.act_nat, pres_res_res E₂.presheaf m k₂ k₁ hmk _ hkf₂ hkf₁ e₂, G.res_mul, G.res_comp,
      e, ← coef_res, pres_res_res E₁.presheaf m k₂ k₁ hmk _ hkf₂ hkf₁ e₁]
  map_act := by
    intro W k kf hkf x b
    rw [E₂.act_mul, G.mul_assoc]
    congr 2
    apply coef_eq
    rw [← E₁.act_mul, coef_spec]

lemma coef_self (E : GTorsor G T) {U : S.Obj} {f : S.Hom U T} (x : E.presheaf.Sect f) :
    coef E x x = G.one := coef_eq E (E.act_one x)

noncomputable def iso2 (E₁ E₂ : GTorsor G T) {W₀ : S.Obj} (u : S.Hom W₀ T)
    (e₁ : E₁.presheaf.Sect u) (e₂ : E₂.presheaf.Sect u) :
    PresheafIso (pullbackPresheaf (isomPresheaf E₁ E₂) u) (groupPresheaf G W₀) where
  toFun := fun {V} f φ => coef E₂ (E₂.presheaf.res f rfl e₂)
    ((φ : LocalTorsorMor E₁ E₂ (S.comp f u)).map (S.id V) (S.id_comp _)
      (E₁.presheaf.res f rfl e₁))
  invFun := fun f a => mkMor (E₁.presheaf.res f rfl e₁) (E₂.presheaf.res f rfl e₂) a
  toFun_nat := by
    intro V' V f g h hgf φ
    have P : S.comp h (S.comp g u) = S.comp f u := by rw [← S.comp_assoc, hgf]
    have A1 : E₁.presheaf.res f rfl e₁ = E₁.presheaf.res h P (E₁.presheaf.res g rfl e₁) :=
      (pres_res_res E₁.presheaf h g f hgf P rfl rfl e₁).symm
    have A2 : E₂.presheaf.res f rfl e₂ = E₂.presheaf.res h P (E₂.presheaf.res g rfl e₂) :=
      (pres_res_res E₂.presheaf h g f hgf P rfl rfl e₂).symm
    show coef E₂ (E₂.presheaf.res f rfl e₂)
      ((φ : LocalTorsorMor E₁ E₂ (S.comp g u)).map (S.comp (S.id V') h) _
        (E₁.presheaf.res f rfl e₁)) = G.res h _
    rw [map_congr φ (S.id_comp h) _ P, A1, A2,
      map_res φ h (S.comp_id h) P (S.id_comp _) P, coef_res]
  invFun_nat := by
    intro V' V f g h hgf a
    apply ltm_ext
    intro W k kf hkf x
    have hk : S.comp (S.comp k h) (S.comp g u) = kf := by
      rw [S.comp_assoc, ← S.comp_assoc h, hgf]; exact hkf
    have hkf' : S.comp (S.comp k f) u = kf := by rw [S.comp_assoc]; exact hkf
    have hkh : S.comp (S.comp k h) g = S.comp k f := by rw [S.comp_assoc, hgf]
    show E₂.act (E₂.presheaf.res k hkf (E₂.presheaf.res f rfl e₂))
        (G.mul (G.res k (G.res h a)) (coef E₁ (E₁.presheaf.res k hkf (E₁.presheaf.res f rfl e₁)) x))
      = E₂.act (E₂.presheaf.res (S.comp k h) hk (E₂.presheaf.res g rfl e₂))
        (G.mul (G.res (S.comp k h) a)
          (coef E₁ (E₁.presheaf.res (S.comp k h) hk (E₁.presheaf.res g rfl e₁)) x))
    rw [pres_res_res E₂.presheaf k f (S.comp k f) rfl hkf rfl hkf' e₂,
      pres_res_res E₂.presheaf (S.comp k h) g (S.comp k f) hkh hk rfl hkf' e₂,
      pres_res_res E₁.presheaf k f (S.comp k f) rfl hkf rfl hkf' e₁,
      pres_res_res E₁.presheaf (S.comp k h) g (S.comp k f) hkh hk rfl hkf' e₁,
      show G.res k (G.res h a) = G.res (S.comp k h) a from G.res_comp k h a]
  left_inv := by
    intro V f φ
    apply ltm_ext
    intro W k kf hkf x
    set y := E₁.presheaf.res k hkf (E₁.presheaf.res f rfl e₁) with hy
    set c := coef E₂ (E₂.presheaf.res f rfl e₂)
      ((φ : LocalTorsorMor E₁ E₂ (S.comp f u)).map (S.id V) (S.id_comp _)
        (E₁.presheaf.res f rfl e₁)) with hc
    show E₂.act (E₂.presheaf.res k hkf (E₂.presheaf.res f rfl e₂)) (G.mul (G.res k c) (coef E₁ y x))
      = (φ : LocalTorsorMor E₁ E₂ (S.comp f u)).map k hkf x
    calc E₂.act (E₂.presheaf.res k hkf (E₂.presheaf.res f rfl e₂)) (G.mul (G.res k c) (coef E₁ y x))
        = E₂.act (E₂.act (E₂.presheaf.res k hkf (E₂.presheaf.res f rfl e₂)) (G.res k c))
            (coef E₁ y x) := by rw [E₂.act_mul]
      _ = E₂.act (E₂.presheaf.res k hkf (E₂.act (E₂.presheaf.res f rfl e₂) c)) (coef E₁ y x) := by
            rw [E₂.act_nat]
      _ = E₂.act (E₂.presheaf.res k hkf ((φ : LocalTorsorMor E₁ E₂ (S.comp f u)).map (S.id V)
            (S.id_comp _) (E₁.presheaf.res f rfl e₁))) (coef E₁ y x) := by
            rw [hc, coef_spec]
      _ = E₂.act ((φ : LocalTorsorMor E₁ E₂ (S.comp f u)).map k hkf y) (coef E₁ y x) := by
            rw [hy, map_res φ k (S.comp_id k) hkf (S.id_comp _) hkf]
      _ = (φ : LocalTorsorMor E₁ E₂ (S.comp f u)).map k hkf (E₁.act y (coef E₁ y x)) :=
            (φ.map_act k hkf y _).symm
      _ = (φ : LocalTorsorMor E₁ E₂ (S.comp f u)).map k hkf x := by rw [coef_spec]
  right_inv := by
    intro V f a
    apply coef_eq
    show E₂.act (E₂.presheaf.res f rfl e₂) a = E₂.act (E₂.presheaf.res (S.id V) _ (E₂.presheaf.res f rfl e₂))
      (G.mul (G.res (S.id V) a) (coef E₁ (E₁.presheaf.res (S.id V) _ (E₁.presheaf.res f rfl e₁))
        (E₁.presheaf.res f rfl e₁)))
    rw [E₂.presheaf.res_id, E₁.presheaf.res_id, coef_self,
      show G.mul (G.res (S.id V) a) G.one = a from (G.mul_one _).trans (G.res_id (U := V) a)]

end OMA.X210w8K
namespace OMA.X210w8K

open OMA.S_mo_472789

variable {S : SiteData} {G : GroupSheaf S} {T : S.Obj}

lemma coef_indep (hG : isCommutativeGroupSheaf G) {E₁ E₂ : GTorsor G T} {U : S.Obj}
    {f : S.Hom U T} (φ ψ : LocalTorsorMor E₁ E₂ f) {W : S.Obj} (k : S.Hom W U) {kf : S.Hom W T}
    (hkf : S.comp k f = kf) (y y' : E₁.presheaf.Sect kf) :
    coef E₂ (φ.map k hkf y) (ψ.map k hkf y) = coef E₂ (φ.map k hkf y') (ψ.map k hkf y') := by
  symm
  apply coef_eq
  have hy' : y' = E₁.act y (coef E₁ y y') := (coef_spec E₁ y y').symm
  calc E₂.act (φ.map k hkf y') (coef E₂ (φ.map k hkf y) (ψ.map k hkf y))
      = E₂.act (φ.map k hkf (E₁.act y (coef E₁ y y'))) (coef E₂ (φ.map k hkf y) (ψ.map k hkf y)) := by
        rw [← hy']
    _ = E₂.act (φ.map k hkf y) (G.mul (coef E₁ y y') (coef E₂ (φ.map k hkf y) (ψ.map k hkf y))) := by
        rw [φ.map_act, E₂.act_mul]
    _ = E₂.act (φ.map k hkf y) (G.mul (coef E₂ (φ.map k hkf y) (ψ.map k hkf y)) (coef E₁ y y')) := by
        rw [hG]
    _ = E₂.act (ψ.map k hkf y) (coef E₁ y y') := by rw [← E₂.act_mul, coef_spec]
    _ = ψ.map k hkf (E₁.act y (coef E₁ y y')) := (ψ.map_act k hkf y _).symm
    _ = ψ.map k hkf y' := by rw [← hy']

def postMul (hG : isCommutativeGroupSheaf G) {E₁ E₂ : GTorsor G T} {U : S.Obj} {f : S.Hom U T}
    (φ : LocalTorsorMor E₁ E₂ f) (a : G.Sect U) : LocalTorsorMor E₁ E₂ f where
  map := fun {_} k {_} hkf x => E₂.act (φ.map k hkf x) (G.res k a)
  map_nat := by
    intro W₁ W₂ k₁ k₂ kf₁ kf₂ m hmk hkf₁ hkf₂ x
    have e : G.res m (G.res k₂ a) = G.res k₁ a := by rw [G.res_comp, hmk]
    rw [E₂.act_nat, φ.map_nat m hmk hkf₁ hkf₂ x, e]
  map_act := by
    intro W k kf hkf x b
    rw [φ.map_act, E₂.act_mul, E₂.act_mul, hG]

lemma cover_point (E : GTorsor G T) {U : S.Obj} (f : S.Hom U T) :
    ∃ (W : S.Obj) (p : S.Hom W U), S.isFppfCover p ∧ Nonempty (E.presheaf.Sect (S.comp p f)) := by
  obtain ⟨T₁, u₁, hu₁, ⟨s⟩⟩ := E.fppf_nonempty
  obtain ⟨W, p₁, p₂, hp, hp₂⟩ := S.fppf_pullback u₁ f hu₁
  exact ⟨W, p₂, hp₂, ⟨E.presheaf.res p₁ hp s⟩⟩

noncomputable def isoTorsor (hG : isCommutativeGroupSheaf G) (E₁ E₂ : GTorsor G T)
    (hne : ∃ (T' : S.Obj) (u : S.Hom T' T), S.isFppfCover u ∧
      Nonempty ((isomPresheaf E₁ E₂).Sect u)) : GTorsor G T where
  presheaf := isomPresheaf E₁ E₂
  act := fun φ a => postMul hG φ a
  act_one := by
    intro U f φ
    apply ltm_ext
    intro W k kf hkf x
    show E₂.act (φ.map k hkf x) (G.res k G.one) = φ.map k hkf x
    rw [G.res_one, E₂.act_one]
  act_mul := by
    intro U f φ g₁ g₂
    apply ltm_ext
    intro W k kf hkf x
    show E₂.act (E₂.act (φ.map k hkf x) (G.res k g₁)) (G.res k g₂) =
      E₂.act (φ.map k hkf x) (G.res k (G.mul g₁ g₂))
    rw [E₂.act_mul, G.res_mul]
  act_nat := by
    intro U V f g h hgf φ a
    apply ltm_ext
    intro W k kf hkf x
    show E₂.act (φ.map (S.comp k h) _ x) (G.res (S.comp k h) a) =
      E₂.act (φ.map (S.comp k h) _ x) (G.res k (G.res h a))
    rw [G.res_comp]
  act_inj := by
    intro U f φ a b hab
    obtain ⟨W, p, hp, ⟨x⟩⟩ := cover_point E₁ f
    have h1 := congrArg (fun ψ : LocalTorsorMor E₁ E₂ f => ψ.map p rfl x) hab
    have h2 : E₂.act (φ.map p rfl x) (G.res p a) = E₂.act (φ.map p rfl x) (G.res p b) := h1
    exact G.sheaf_sep p a b hp (E₂.act_inj _ h2)
  act_surj := by
    intro U f φ ψ
    obtain ⟨W, p, hp, ⟨x⟩⟩ := cover_point E₁ f
    set aW := coef E₂ (φ.map p rfl x) (ψ.map p rfl x) with haW
    -- restriction of aW
    have resA : ∀ {W' : S.Obj} (q : S.Hom W' W) {kf : S.Hom W' T}
        (P : S.comp q (S.comp p f) = kf) (H : S.comp (S.comp q p) f = kf),
        G.res q aW = coef E₂ (φ.map (S.comp q p) H (E₁.presheaf.res q P x))
          (ψ.map (S.comp q p) H (E₁.presheaf.res q P x)) := by
      intro W' q kf P H
      rw [haW, ← coef_res E₂ q P, map_res φ q rfl H rfl P x, map_res ψ q rfl H rfl P x]
    obtain ⟨a, ha⟩ := G.sheaf_glue p aW hp (by
      intro W' q₁ q₂ hq
      have P1 : S.comp q₁ (S.comp p f) = S.comp (S.comp q₁ p) f := (S.comp_assoc _ _ _).symm
      have P2 : S.comp q₂ (S.comp p f) = S.comp (S.comp q₁ p) f := by
        rw [← S.comp_assoc, hq]
      have H2 : S.comp (S.comp q₂ p) f = S.comp (S.comp q₁ p) f := by rw [hq]
      rw [resA q₁ P1 rfl, resA q₂ P2 H2, map_congr φ hq.symm H2 rfl, map_congr ψ hq.symm H2 rfl]
      exact coef_indep hG φ ψ _ rfl _ _)
    refine ⟨a, ?_⟩
    apply ltm_ext
    intro V k kf hkf y
    show E₂.act (φ.map k hkf y) (G.res k a) = ψ.map k hkf y
    suffices hs : G.res k a = coef E₂ (φ.map k hkf y) (ψ.map k hkf y) by
      rw [hs, coef_spec]
    obtain ⟨W₃, q₁, q₂, hq, hq₂⟩ := S.fppf_pullback p k hp
    apply G.sheaf_sep q₂ _ _ hq₂
    have P1 : S.comp q₁ (S.comp p f) = S.comp q₂ kf := by
      rw [← S.comp_assoc, hq, S.comp_assoc, hkf]
    have H1 : S.comp (S.comp q₁ p) f = S.comp q₂ kf := by rw [hq, S.comp_assoc, hkf]
    have H2 : S.comp (S.comp q₂ k) f = S.comp q₂ kf := by rw [S.comp_assoc, hkf]
    rw [G.res_comp, ← hq, ← G.res_comp, ha, resA q₁ P1 H1, ← coef_res E₂ q₂ rfl,
      ← map_res φ q₂ rfl H2 hkf rfl y, ← map_res ψ q₂ rfl H2 hkf rfl y,
      map_congr φ hq H1 H2, map_congr ψ hq H1 H2]
    exact coef_indep hG φ ψ _ _ _ _
  fppf_nonempty := hne

end OMA.X210w8K
namespace OMA.X210w8K

open OMA.S_mo_472789

variable {S : SiteData} {G : GroupSheaf S} {T : S.Obj}

def isoSymm {F₁ F₂ : Presheaf S T} (i : PresheafIso F₁ F₂) : PresheafIso F₂ F₁ where
  toFun := i.invFun
  invFun := i.toFun
  toFun_nat := i.invFun_nat
  invFun_nat := i.toFun_nat
  left_inv := i.right_inv
  right_inv := i.left_inv

def isoTrans {F₁ F₂ F₃ : Presheaf S T} (i : PresheafIso F₁ F₂) (j : PresheafIso F₂ F₃) :
    PresheafIso F₁ F₃ where
  toFun := fun f x => j.toFun f (i.toFun f x)
  invFun := fun f x => i.invFun f (j.invFun f x)
  toFun_nat := by
    intro U V f g h hgf x
    rw [i.toFun_nat, j.toFun_nat]
  invFun_nat := by
    intro U V f g h hgf x
    rw [j.invFun_nat, i.invFun_nat]
  left_inv := by
    intro U f x
    rw [j.left_inv, i.left_inv]
  right_inv := by
    intro U f x
    rw [i.right_inv, j.right_inv]

def isoGpb (G : GroupSheaf S) (T : S.Obj) :
    PresheafIso (groupPresheaf G T) (pullbackPresheaf (groupPresheaf G S.base) (S.toBase T)) where
  toFun := fun _ x => x
  invFun := fun _ x => x
  toFun_nat := fun _ _ _ => rfl
  invFun_nat := fun _ _ _ => rfl
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

lemma common_cover (E₁ E₂ : GTorsor G T) :
    ∃ (W : S.Obj) (u : S.Hom W T), S.isFppfCover u ∧
      Nonempty (E₁.presheaf.Sect u) ∧ Nonempty (E₂.presheaf.Sect u) := by
  obtain ⟨T₁, u₁, hu₁, ⟨s₁⟩⟩ := E₁.fppf_nonempty
  obtain ⟨T₂, u₂, hu₂, ⟨s₂⟩⟩ := E₂.fppf_nonempty
  obtain ⟨W, p₁, p₂, hp, hp₂⟩ := S.fppf_pullback u₁ u₂ hu₁
  exact ⟨W, S.comp p₂ u₂, S.fppf_comp hp₂ hu₂, ⟨E₁.presheaf.res p₁ hp s₁⟩,
    ⟨E₂.presheaf.res p₂ rfl s₂⟩⟩

theorem solution' : type_of% @OMA.S_mo_472789.main := by
  intro S P G
  have part2 : ∀ (T : S.Obj) (E₁ E₂ : GTorsor G T),
      ∃ (T' : S.Obj) (u : S.Hom T' T), S.isFppfCover u ∧
        Nonempty (PresheafIso (pullbackPresheaf (isomPresheaf E₁ E₂) u) (groupPresheaf G T')) := by
    intro T E₁ E₂
    obtain ⟨W, u, hu, ⟨e₁⟩, ⟨e₂⟩⟩ := common_cover E₁ E₂
    exact ⟨W, u, hu, ⟨iso2 E₁ E₂ u e₁ e₂⟩⟩
  have part3 : isCommutativeGroupSheaf G →
      ∀ (T : S.Obj) (E₁ E₂ : GTorsor G T), ∃ (I : GTorsor G T), I.presheaf = isomPresheaf E₁ E₂ := by
    intro hG T E₁ E₂
    obtain ⟨W, u, hu, ⟨e₁⟩, ⟨e₂⟩⟩ := common_cover E₁ E₂
    exact ⟨isoTorsor hG E₁ E₂ ⟨W, u, hu, ⟨mkMor e₁ e₂ G.one⟩⟩, rfl⟩
  have sep_iff : isSeparatedBG P G ↔ P.isProper S.base (groupPresheaf G S.base) := by
    constructor
    · intro h
      exact P.proper_of_iso (isoSymm (isoTriv S.base))
        (h S.base (trivialTorsor G S.base) (trivialTorsor G S.base))
    · intro hp T E₁ E₂
      obtain ⟨T', u, hu, ⟨i⟩⟩ := part2 T E₁ E₂
      apply P.proper_fppf_local u _ hu
      exact P.proper_of_iso (isoTrans i (isoGpb G T'))
        (P.proper_base_change (S.toBase T') _ hp)
  exact ⟨fun T => ⟨isoTriv T⟩, part2, part3, sep_iff,
    fun hA => ⟨sep_iff.2 hA.2, fun T E₁ E₂ => ⟨sep_iff.2 hA.2 T E₁ E₂, part3 hA.1 T E₁ E₂⟩⟩⟩

end OMA.X210w8K

theorem OMA.solution : type_of% @OMA.S_mo_472789.main := OMA.X210w8K.solution'
