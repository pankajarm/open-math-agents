import OMAStatements.S_mo_473393

open OMA.S_mo_473393

namespace OMA.P_mo_473393

/-! ### Part 2 & Part 3 helpers (Gödel–Rosser undecidability & compatibility) -/

lemma stepEval_det (E : StepEval) {e x : Nat} {b₁ b₂ : Bool}
    (h₁ : E.HaltsWith e x b₁) (h₂ : E.HaltsWith e x b₂) : b₁ = b₂ := by
  rcases h₁ with ⟨t₁, ht₁⟩
  rcases h₂ with ⟨t₂, ht₂⟩
  have h1' := E.mono e x t₁ (max t₁ t₂) b₁ (Nat.le_max_left _ _) ht₁
  have h2' := E.mono e x t₂ (max t₁ t₂) b₂ (Nat.le_max_right _ _) ht₂
  rw [h1'] at h2'
  cases h2'
  rfl

theorem part2_rosser (E : StepEval) (T : RosserSystem E) (e : Nat) :
    ¬ DecidesIn E e T.Provable (fun φ => T.Provable (T.neg φ)) := by
  intro hdec
  rcases T.rosser_diag e with ⟨φ, htrue, hfalse⟩
  rcases hdec.1 φ with ⟨b, hb⟩
  cases b with
  | true =>
    have hneg : T.Provable (T.neg φ) := htrue hb
    have hf : E.HaltsWith e φ false := hdec.2.2 φ hneg
    have := stepEval_det E hb hf
    cases this
  | false =>
    have hpos : T.Provable φ := hfalse hb
    have ht : E.HaltsWith e φ true := hdec.2.1 φ hpos
    have := stepEval_det E hb ht
    cases this

def canonicalRosser (E : StepEval) : RosserSystem E where
  proofCheck t φ :=
    if φ % 2 = 0 then
      match E.eval (φ / 2) φ t with
      | some false => true
      | _ => false
    else
      match E.eval (φ / 2) (φ - 1) t with
      | some true => true
      | _ => false
  neg φ := if φ % 2 = 0 then φ + 1 else φ - 1
  consistent φ := by
    rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    by_cases hpar : φ % 2 = 0
    · have hpar1 : (φ + 1) % 2 ≠ 0 := by omega
      have hdiv : (φ + 1) / 2 = φ / 2 := by omega
      have hsub : φ + 1 - 1 = φ := by omega
      simp only [hpar, ↓reduceIte, hpar1, hdiv, hsub] at hp hq
      cases hEp : E.eval (φ / 2) φ p with
      | none => simp [hEp] at hp
      | some bp =>
        cases bp with
        | true => simp [hEp] at hp
        | false =>
          cases hEq : E.eval (φ / 2) φ q with
          | none => simp [hEq] at hq
          | some bq =>
            cases bq with
            | false => simp [hEq] at hq
            | true =>
              have := stepEval_det E ⟨p, hEp⟩ ⟨q, hEq⟩
              cases this
    · have hpar1 : (φ - 1) % 2 = 0 := by omega
      have hdiv : (φ - 1) / 2 = φ / 2 := by omega
      simp only [hpar, ↓reduceIte, hpar1, hdiv] at hp hq
      cases hEp : E.eval (φ / 2) (φ - 1) p with
      | none => simp [hEp] at hp
      | some bp =>
        cases bp with
        | false => simp [hEp] at hp
        | true =>
          cases hEq : E.eval (φ / 2) (φ - 1) q with
          | none => simp [hEq] at hq
          | some bq =>
            cases bq with
            | true => simp [hEq] at hq
            | false =>
              have := stepEval_det E ⟨p, hEp⟩ ⟨q, hEq⟩
              cases this
  rosser_diag e := by
    refine ⟨2 * e, ?_, ?_⟩
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hpar : (2 * e) % 2 = 0 := by omega
      have hdiv : (2 * e + 1) / 2 = e := by omega
      have hsub : 2 * e + 1 - 1 = 2 * e := by omega
      simp [hpar, hdiv, hsub, ht]
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hpar : (2 * e) % 2 = 0 := by omega
      have hdiv : (2 * e) / 2 = e := by omega
      simp [hpar, hdiv, ht]

/-! ### Part 1: Hofmann–Streicher Groupoid Model (with `UTy = B(ℤ/2ℤ)`) -/

/-- A small groupoid. -/
structure Grpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  inv : ∀ {x y}, Hom x y → Hom y x
  id_comp : ∀ {x y} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id y) = f
  comp_assoc : ∀ {w x y z} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)
  inv_comp : ∀ {x y} (f : Hom x y), comp (inv f) f = id y
  comp_inv : ∀ {x y} (f : Hom x y), comp f (inv f) = id x

/-- A functor between small groupoids. -/
structure GrpdFun (Γ Δ : Grpd) where
  obj : Γ.Obj → Δ.Obj
  map : ∀ {x y}, Γ.Hom x y → Δ.Hom (obj x) (obj y)
  map_id : ∀ x, map (Γ.id x) = Δ.id (obj x)
  map_comp : ∀ {x y z} (f : Γ.Hom x y) (g : Γ.Hom y z),
    map (Γ.comp f g) = Δ.comp (map f) (map g)

lemma GrpdFun.ext {Γ Δ : Grpd} {F G : GrpdFun Γ Δ}
    (ho : ∀ x, F.obj x = G.obj x)
    (hm : ∀ {x y} (f : Γ.Hom x y), HEq (F.map f) (G.map f)) : F = G := by
  cases F with | mk obj₁ map₁ _ _ =>
  cases G with | mk obj₂ map₂ _ _ =>
  have hobj : obj₁ = obj₂ := funext ho
  subst hobj
  have hmap : @map₁ = @map₂ := by
    funext x y f
    exact eq_of_heq (hm f)
  subst hmap
  rfl

def GrpdFun.id (Γ : Grpd) : GrpdFun Γ Γ where
  obj x := x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def GrpdFun.comp {Γ Δ Θ : Grpd} (σ : GrpdFun Γ Δ) (τ : GrpdFun Δ Θ) : GrpdFun Γ Θ where
  obj x := τ.obj (σ.obj x)
  map f := τ.map (σ.map f)
  map_id x := by rw [σ.map_id, τ.map_id]
  map_comp f g := by rw [σ.map_comp, τ.map_comp]

lemma GrpdFun.map_inv {Γ Δ : Grpd} (F : GrpdFun Γ Δ) {x y : Γ.Obj} (f : Γ.Hom x y) :
    F.map (Γ.inv f) = Δ.inv (F.map f) := by
  have h1 : Δ.comp (F.map (Γ.inv f)) (F.map f) = Δ.id (F.obj y) := by
    rw [← F.map_comp, Γ.inv_comp, F.map_id]
  calc F.map (Γ.inv f)
      = Δ.comp (F.map (Γ.inv f)) (Δ.id (F.obj x)) := (Δ.comp_id _).symm
    _ = Δ.comp (F.map (Γ.inv f)) (Δ.comp (F.map f) (Δ.inv (F.map f))) := by rw [Δ.comp_inv]
    _ = Δ.comp (Δ.comp (F.map (Γ.inv f)) (F.map f)) (Δ.inv (F.map f)) := (Δ.comp_assoc _ _ _).symm
    _ = Δ.comp (Δ.id (F.obj y)) (Δ.inv (F.map f)) := by rw [h1]
    _ = Δ.inv (F.map f) := Δ.id_comp _

/-- Discrete groupoid on a type `α`. -/
def discreteGrpd (α : Type) : Grpd where
  Obj := α
  Hom x y := PLift (x = y)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  inv f := ⟨f.down.symm⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- Terminal groupoid `1`. -/
def unitGrpd : Grpd := discreteGrpd Unit

/-- The groupoid `B(ℤ/2ℤ)` with one object `()` and two automorphisms (`Bool`, `xor`). -/
def bZ2Grpd : Grpd where
  Obj := Unit
  Hom _ _ := Bool
  id _ := false
  comp a b := xor a b
  inv a := a
  id_comp a := by cases a <;> rfl
  comp_id a := by cases a <;> rfl
  comp_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  inv_comp a := by cases a <;> rfl
  comp_inv a := by cases a <;> rfl

/-- A family of groupoids over `Γ` (strict functor `Γ → Grpd`). -/
structure GrpdFam (Γ : Grpd) where
  obj : Γ.Obj → Grpd
  map : ∀ {x y}, Γ.Hom x y → GrpdFun (obj x) (obj y)
  map_id : ∀ x, map (Γ.id x) = GrpdFun.id (obj x)
  map_comp : ∀ {x y z} (f : Γ.Hom x y) (g : Γ.Hom y z),
    map (Γ.comp f g) = GrpdFun.comp (map f) (map g)

lemma GrpdFam.map_id_obj {Γ : Grpd} (A : GrpdFam Γ) (x : Γ.Obj) (a : (A.obj x).Obj) :
    (A.map (Γ.id x)).obj a = a := by
  rw [A.map_id]; rfl

lemma GrpdFam.map_comp_obj {Γ : Grpd} (A : GrpdFam Γ) {x y z : Γ.Obj}
    (f : Γ.Hom x y) (g : Γ.Hom y z) (a : (A.obj x).Obj) :
    (A.map (Γ.comp f g)).obj a = (A.map g).obj ((A.map f).obj a) := by
  rw [A.map_comp]; rfl

def GrpdFam.const (Γ : Grpd) (X : Grpd) : GrpdFam Γ where
  obj _ := X
  map _ := GrpdFun.id X
  map_id _ := rfl
  map_comp _ _ := rfl

def GrpdFam.sub {Γ Δ : Grpd} (A : GrpdFam Δ) (σ : GrpdFun Γ Δ) : GrpdFam Γ where
  obj x := A.obj (σ.obj x)
  map f := A.map (σ.map f)
  map_id x := by rw [σ.map_id, A.map_id]
  map_comp f g := by rw [σ.map_comp, A.map_comp]

/-- Direct section of `A : GrpdFam Γ` (strictly functorial under substitution!). -/
structure GrpdSect (Γ : Grpd) (A : GrpdFam Γ) where
  obj : (x : Γ.Obj) → (A.obj x).Obj
  map : ∀ {x y} (f : Γ.Hom x y), (A.obj y).Hom ((A.map f).obj (obj x)) (obj y)
  map_id : ∀ x, HEq (map (Γ.id x)) ((A.obj x).id (obj x))
  map_comp : ∀ {x y z} (f : Γ.Hom x y) (g : Γ.Hom y z),
    HEq (map (Γ.comp f g)) ((A.obj z).comp ((A.map g).map (map f)) (map g))

lemma GrpdSect.ext {Γ : Grpd} {A : GrpdFam Γ} {s t : GrpdSect Γ A}
    (ho : ∀ x, s.obj x = t.obj x)
    (hm : ∀ {x y} (f : Γ.Hom x y), HEq (s.map f) (t.map f)) : s = t := by
  cases s with | mk obj₁ map₁ _ _ =>
  cases t with | mk obj₂ map₂ _ _ =>
  have hobj : obj₁ = obj₂ := funext ho
  subst hobj
  have hmap : @map₁ = @map₂ := by
    funext x y f
    exact eq_of_heq (hm f)
  subst hmap
  rfl

lemma GrpdSect.map_heq_of_eq {Γ : Grpd} {A : GrpdFam Γ} (t : GrpdSect Γ A) {x y : Γ.Obj}
    {f g : Γ.Hom x y} (h : f = g) : HEq (t.map f) (t.map g) := by
  subst h; rfl

def GrpdSect.sub {Γ Δ : Grpd} {A : GrpdFam Δ} (t : GrpdSect Δ A) (σ : GrpdFun Γ Δ) :
    GrpdSect Γ (A.sub σ) where
  obj x := t.obj (σ.obj x)
  map f := t.map (σ.map f)
  map_id x := HEq.trans (t.map_heq_of_eq (σ.map_id x)) (t.map_id (σ.obj x))
  map_comp f g := HEq.trans (t.map_heq_of_eq (σ.map_comp f g)) (t.map_comp (σ.map f) (σ.map g))

lemma GrpdFun.map_heq_of_eq {Γ Δ : Grpd} {F G : GrpdFun Γ Δ} (h : F = G) {x y : Γ.Obj}
    (f : Γ.Hom x y) : HEq (F.map f) (G.map f) := by
  subst h; rfl

lemma GrpdFun.map_heq {X Y : Grpd} (F : GrpdFun X Y) {a₁ a₂ b : X.Obj}
    {f : X.Hom a₁ b} {g : X.Hom a₂ b} (ha : a₁ = a₂) (h : HEq f g) :
    HEq (F.map f) (F.map g) := by
  subst ha; rw [eq_of_heq h]

lemma Grpd.comp_heq {X : Grpd} {a₁ a₂ b₁ b₂ c : X.Obj}
    {f₁ : X.Hom a₁ b₁} {g₁ : X.Hom b₁ c} {f₂ : X.Hom a₂ b₂} {g₂ : X.Hom b₂ c}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) :
    HEq (X.comp f₁ g₁) (X.comp f₂ g₂) := by
  subst ha; subst hb; rw [eq_of_heq hf, eq_of_heq hg]

/-- Grothendieck construction `∫ A` (context extension). -/
def grpdExt (Γ : Grpd) (A : GrpdFam Γ) : Grpd where
  Obj := Σ x : Γ.Obj, (A.obj x).Obj
  Hom p q := Σ f : Γ.Hom p.1 q.1, (A.obj q.1).Hom ((A.map f).obj p.2) q.2
  id p := ⟨Γ.id p.1, cast (congrArg (fun u => (A.obj p.1).Hom u p.2) (A.map_id_obj p.1 p.2).symm) ((A.obj p.1).id p.2)⟩
  comp {p q r} u v :=
    ⟨Γ.comp u.1 v.1,
      cast (congrArg (fun w => (A.obj r.1).Hom w r.2) (A.map_comp_obj u.1 v.1 p.2).symm)
        ((A.obj r.1).comp ((A.map v.1).map u.2) v.2)⟩
  inv {p q} u :=
    ⟨Γ.inv u.1,
      (A.obj p.1).comp
        ((A.map (Γ.inv u.1)).map ((A.obj q.1).inv u.2))
        (cast (congrArg (fun w => (A.obj p.1).Hom w p.2)
          (by rw [← A.map_comp_obj, Γ.comp_inv, A.map_id_obj]))
          ((A.obj p.1).id p.2))⟩
  id_comp {p q} u := by
    rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; rcases u with ⟨f, g⟩
    refine Sigma.ext (Γ.id_comp f) ?_
    have h2 : HEq (cast (congrArg (fun w => (A.obj y).Hom w b) (A.map_comp_obj (Γ.id x) f a).symm)
        ((A.obj y).comp ((A.map f).map (cast (congrArg (fun w => (A.obj x).Hom w a) (A.map_id_obj x a).symm)
          ((A.obj x).id a))) g))
        ((A.obj y).comp ((A.map f).map ((A.obj x).id a)) g) :=
      HEq.trans (cast_heq _ _)
        (Grpd.comp_heq (congrArg (A.map f).obj (A.map_id_obj x a)) rfl
          (GrpdFun.map_heq (A.map f) (A.map_id_obj x a) (cast_heq _ _)) HEq.rfl)
    have h3 : (A.obj y).comp ((A.map f).map ((A.obj x).id a)) g = g := by
      rw [(A.map f).map_id, (A.obj y).id_comp]
    exact HEq.trans h2 (heq_of_eq h3)
  comp_id {p q} u := by
    rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; rcases u with ⟨f, g⟩
    refine Sigma.ext (Γ.comp_id f) ?_
    refine HEq.trans (cast_heq _ _) ?_
    have h1 : HEq ((A.obj y).comp ((A.map (Γ.id y)).map g)
        (cast (congrArg (fun w => (A.obj y).Hom w b) (A.map_id_obj y b).symm) ((A.obj y).id b)))
        ((A.obj y).comp g ((A.obj y).id b)) :=
      Grpd.comp_heq (A.map_id_obj y _) (A.map_id_obj y _)
        (GrpdFun.map_heq_of_eq (A.map_id y) g) (cast_heq _ _)
    exact HEq.trans h1 (heq_of_eq ((A.obj y).comp_id g))
  comp_assoc {p q r s} u v w := by
    rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; rcases r with ⟨z, c⟩; rcases s with ⟨t, d⟩
    rcases u with ⟨f, u'⟩; rcases v with ⟨g, v'⟩; rcases w with ⟨h, w'⟩
    refine Sigma.ext (Γ.comp_assoc f g h) ?_
    refine HEq.trans (cast_heq _ _) ?_
    refine HEq.symm (HEq.trans (cast_heq _ _) ?_)
    have hcast : HEq ((A.obj t).comp ((A.map (Γ.comp g h)).map u')
        (cast (congrArg (fun w0 => (A.obj t).Hom w0 d) (A.map_comp_obj g h b).symm)
          ((A.obj t).comp ((A.map h).map v') w')))
        ((A.obj t).comp ((A.map h).map ((A.map g).map u')) ((A.obj t).comp ((A.map h).map v') w')) :=
      Grpd.comp_heq (A.map_comp_obj g h _) (A.map_comp_obj g h _)
        (GrpdFun.map_heq_of_eq (A.map_comp g h) u') (cast_heq _ _)
    have hcast2 : HEq ((A.obj t).comp ((A.map h).map
        (cast (congrArg (fun w0 => (A.obj z).Hom w0 c) (A.map_comp_obj f g a).symm)
          ((A.obj z).comp ((A.map g).map u') v'))) w')
        ((A.obj t).comp ((A.map h).map ((A.obj z).comp ((A.map g).map u') v')) w') :=
      Grpd.comp_heq (congrArg (A.map h).obj (A.map_comp_obj f g a)) rfl
        (GrpdFun.map_heq (A.map h) (A.map_comp_obj f g a) (cast_heq _ _)) HEq.rfl
    refine HEq.trans hcast (HEq.symm (HEq.trans hcast2 ?_))
    rw [(A.map h).map_comp, (A.obj t).comp_assoc]
  inv_comp {p q} u := by
    rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; rcases u with ⟨f, g⟩
    refine Sigma.ext (Γ.inv_comp f) ?_
    refine HEq.trans (cast_heq _ _) ?_
    refine HEq.symm (HEq.trans (cast_heq _ _) ?_)
    have h1 : (A.map f).map ((A.obj x).comp ((A.map (Γ.inv f)).map ((A.obj y).inv g))
        (cast (congrArg (fun w => (A.obj x).Hom w a) (by rw [← A.map_comp_obj, Γ.comp_inv, A.map_id_obj]))
          ((A.obj x).id a))) =
        (A.obj y).comp ((A.map f).map ((A.map (Γ.inv f)).map ((A.obj y).inv g)))
          ((A.map f).map (cast (congrArg (fun w => (A.obj x).Hom w a)
            (by rw [← A.map_comp_obj, Γ.comp_inv, A.map_id_obj])) ((A.obj x).id a))) := (A.map f).map_comp _ _
    rw [h1, (A.obj y).comp_assoc]
    have heq_a : (A.map (Γ.inv f)).obj ((A.map f).obj a) = a := by
      rw [← A.map_comp_obj, Γ.comp_inv, A.map_id_obj]
    have h2 : HEq ((A.map f).map (cast (congrArg (fun w => (A.obj x).Hom w a) heq_a.symm) ((A.obj x).id a)))
        ((A.obj y).id ((A.map f).obj a)) :=
      HEq.trans (GrpdFun.map_heq (A.map f) heq_a (cast_heq _ _)) (heq_of_eq ((A.map f).map_id a))
    have hinv : GrpdFun.comp (A.map (Γ.inv f)) (A.map f) = GrpdFun.id (A.obj y) := by
      rw [← A.map_comp, Γ.inv_comp, A.map_id]
    have hheq : HEq ((A.map f).map ((A.map (Γ.inv f)).map ((A.obj y).inv g))) ((A.obj y).inv g) := by
      change HEq ((GrpdFun.comp (A.map (Γ.inv f)) (A.map f)).map ((A.obj y).inv g)) ((A.obj y).inv g)
      rw [hinv]; rfl
    have hq1 : (A.map f).obj ((A.map (Γ.inv f)).obj ((A.map f).obj a)) = (A.map f).obj a :=
      congrArg (A.map f).obj heq_a
    have hq2 : (A.map f).obj ((A.map (Γ.inv f)).obj b) = b := by
      change (GrpdFun.comp (A.map (Γ.inv f)) (A.map f)).obj b = b
      rw [hinv]; rfl
    have h3 : HEq ((A.obj y).comp ((A.map f).map ((A.map (Γ.inv f)).map ((A.obj y).inv g)))
        ((A.obj y).comp ((A.map f).map (cast (congrArg (fun w => (A.obj x).Hom w a) heq_a.symm) ((A.obj x).id a))) g))
        ((A.obj y).comp ((A.obj y).inv g) ((A.obj y).comp ((A.obj y).id ((A.map f).obj a)) g)) :=
      Grpd.comp_heq hq2 hq1 hheq (Grpd.comp_heq hq1 rfl h2 HEq.rfl)
    refine HEq.symm (HEq.trans h3 ?_)
    rw [(A.obj y).id_comp, (A.obj y).inv_comp]
  comp_inv {p q} u := by
    rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; rcases u with ⟨f, g⟩
    refine Sigma.ext (Γ.comp_inv f) ?_
    refine HEq.trans (cast_heq _ _) ?_
    refine HEq.symm (HEq.trans (cast_heq _ _) ?_)
    rw [← (A.obj x).comp_assoc, ← (A.map (Γ.inv f)).map_comp, (A.obj y).comp_inv,
      (A.map (Γ.inv f)).map_id, (A.obj x).id_comp]
    exact HEq.symm (cast_heq _ _)

def grpdProj {Γ : Grpd} (A : GrpdFam Γ) : GrpdFun (grpdExt Γ A) Γ where
  obj p := p.1
  map u := u.1
  map_id _ := rfl
  map_comp _ _ := rfl

def grpdVar {Γ : Grpd} (A : GrpdFam Γ) : GrpdSect (grpdExt Γ A) (A.sub (grpdProj A)) where
  obj p := p.2
  map u := u.2
  map_id _ := cast_heq _ _
  map_comp _ _ := cast_heq _ _

def grpdPairSub {Γ Δ : Grpd} {A : GrpdFam Δ} (σ : GrpdFun Γ Δ) (t : GrpdSect Γ (A.sub σ)) :
    GrpdFun Γ (grpdExt Δ A) where
  obj x := ⟨σ.obj x, t.obj x⟩
  map f := ⟨σ.map f, t.map f⟩
  map_id x := Sigma.ext (σ.map_id x) (HEq.trans (t.map_id x) (HEq.symm (cast_heq _ _)))
  map_comp f g := Sigma.ext (σ.map_comp f g) (HEq.trans (t.map_comp f g) (HEq.symm (cast_heq _ _)))


/-! #### Single-component family (for Π and Σ) -/

lemma plift_eq_heq {α : Type} {a b c : α} (h : a = b) (p : PLift (a = c)) (q : PLift (b = c)) :
    HEq p q := by
  subst h; cases p; cases q; rfl

lemma plift_eq_heq2 {α : Type} {a b c d : α} (h1 : a = b) (h2 : c = d)
    (p : PLift (a = c)) (q : PLift (b = d)) : HEq p q := by
  subst h1; subst h2; cases p; cases q; rfl

open Classical in
lemma cast_discrete_id_comp {P Q R : Prop} {X : Type} (h1 : P = Q) (h2 : Q = R) (h3 : P = R) :
    cast (congrArg (fun p => GrpdFun (discreteGrpd (if P then X else Unit))
      (discreteGrpd (if p then X else Unit))) h3)
      (GrpdFun.id (discreteGrpd (if P then X else Unit))) =
    GrpdFun.comp
      (cast (congrArg (fun p => GrpdFun (discreteGrpd (if P then X else Unit))
        (discreteGrpd (if p then X else Unit))) h1)
        (GrpdFun.id (discreteGrpd (if P then X else Unit))))
      (cast (congrArg (fun p => GrpdFun (discreteGrpd (if Q then X else Unit))
        (discreteGrpd (if p then X else Unit))) h2)
        (GrpdFun.id (discreteGrpd (if Q then X else Unit)))) := by
  subst h1; subst h2; rfl

open Classical in
lemma cast_discrete_id_obj {P Q : Prop} {X : Type} (h : P = Q)
    (a : (discreteGrpd (if P then X else Unit)).Obj) :
    HEq ((cast (congrArg (fun p => GrpdFun (discreteGrpd (if P then X else Unit))
      (discreteGrpd (if p then X else Unit))) h)
      (GrpdFun.id (discreteGrpd (if P then X else Unit)))).obj a) a := by
  subst h; rfl

open Classical in
noncomputable def singleCompFam (Γ : Grpd) (x₀ : Γ.Obj) (X : Type) : GrpdFam Γ where
  obj x := discreteGrpd (if Nonempty (Γ.Hom x₀ x) then X else Unit)
  map {x y} f :=
    have hiff : Nonempty (Γ.Hom x₀ x) ↔ Nonempty (Γ.Hom x₀ y) :=
      ⟨fun ⟨g⟩ => ⟨Γ.comp g f⟩, fun ⟨g⟩ => ⟨Γ.comp g (Γ.inv f)⟩⟩
    cast (congrArg (fun p => GrpdFun (discreteGrpd (if Nonempty (Γ.Hom x₀ x) then X else Unit))
      (discreteGrpd (if p then X else Unit))) (propext hiff))
      (GrpdFun.id (discreteGrpd (if Nonempty (Γ.Hom x₀ x) then X else Unit)))
  map_id x := by simp
  map_comp {x y z} f g :=
    cast_discrete_id_comp
      (propext ⟨fun ⟨h⟩ => ⟨Γ.comp h f⟩, fun ⟨h⟩ => ⟨Γ.comp h (Γ.inv f)⟩⟩)
      (propext ⟨fun ⟨h⟩ => ⟨Γ.comp h g⟩, fun ⟨h⟩ => ⟨Γ.comp h (Γ.inv g)⟩⟩)
      (propext ⟨fun ⟨h⟩ => ⟨Γ.comp h (Γ.comp f g)⟩, fun ⟨h⟩ => ⟨Γ.comp h (Γ.inv (Γ.comp f g))⟩⟩)

lemma singleCompFam_map_obj_heq {Γ : Grpd} (x₀ : Γ.Obj) (X : Type) {x y : Γ.Obj} (f : Γ.Hom x y)
    (a : ((singleCompFam Γ x₀ X).obj x).Obj) :
    HEq (((singleCompFam Γ x₀ X).map f).obj a) a :=
  cast_discrete_id_obj (propext ⟨fun ⟨g⟩ => ⟨Γ.comp g f⟩, fun ⟨g⟩ => ⟨Γ.comp g (Γ.inv f)⟩⟩) a

open Classical in
noncomputable def singleComp_val {Γ : Grpd} (x₀ : Γ.Obj) {X : Type} (v : X) (x : Γ.Obj) :
    ((singleCompFam Γ x₀ X).obj x).Obj :=
  if h : Nonempty (Γ.Hom x₀ x) then cast (if_pos h).symm v else cast (if_neg h).symm ()

open Classical in
noncomputable def singleComp_ofVal {Γ : Grpd} (x₀ : Γ.Obj) {X : Type} (v : X) :
    GrpdSect Γ (singleCompFam Γ x₀ X) where
  obj x := singleComp_val x₀ v x
  map {x y} f := ⟨by
    have hm := singleCompFam_map_obj_heq x₀ X f (singleComp_val x₀ v x)
    by_cases hx : Nonempty (Γ.Hom x₀ x)
    · have hy : Nonempty (Γ.Hom x₀ y) := ⟨Γ.comp (Classical.choice hx) f⟩
      have h1 : HEq (singleComp_val x₀ v x) v := by
        unfold singleComp_val; rw [dif_pos hx]; exact cast_heq _ _
      have h2 : HEq (singleComp_val x₀ v y) v := by
        unfold singleComp_val; rw [dif_pos hy]; exact cast_heq _ _
      exact eq_of_heq (HEq.trans hm (HEq.trans h1 (HEq.symm h2)))
    · have hy : ¬ Nonempty (Γ.Hom x₀ y) := fun ⟨g⟩ => hx ⟨Γ.comp g (Γ.inv f)⟩
      have h1 : HEq (singleComp_val x₀ v x) () := by
        unfold singleComp_val; rw [dif_neg hx]; exact cast_heq _ _
      have h2 : HEq (singleComp_val x₀ v y) () := by
        unfold singleComp_val; rw [dif_neg hy]; exact cast_heq _ _
      exact eq_of_heq (HEq.trans hm (HEq.trans h1 (HEq.symm h2)))⟩
  map_id x := plift_eq_heq ((singleCompFam Γ x₀ X).map_id_obj x (singleComp_val x₀ v x)) _ _
  map_comp {x y z} f g := plift_eq_heq ((singleCompFam Γ x₀ X).map_comp_obj f g (singleComp_val x₀ v x)) _ _

open Classical in
noncomputable def singleComp_toVal {Γ : Grpd} (x₀ : Γ.Obj) {X : Type}
    (s : GrpdSect Γ (singleCompFam Γ x₀ X)) : X :=
  cast (if_pos ⟨Γ.id x₀⟩) (s.obj x₀)

open Classical in
lemma singleComp_toVal_ofVal {Γ : Grpd} (x₀ : Γ.Obj) {X : Type} (v : X) :
    singleComp_toVal x₀ (singleComp_ofVal x₀ v) = v := by
  unfold singleComp_toVal singleComp_ofVal singleComp_val
  simp only [show Nonempty (Γ.Hom x₀ x₀) from ⟨Γ.id x₀⟩, ↓reduceDIte]
  exact eq_of_heq (HEq.trans (cast_heq _ _) (cast_heq _ _))

open Classical in
lemma singleComp_ofVal_toVal {Γ : Grpd} (x₀ : Γ.Obj) {X : Type}
    (s : GrpdSect Γ (singleCompFam Γ x₀ X)) :
    singleComp_ofVal x₀ (singleComp_toVal x₀ s) = s := by
  have hobj : ∀ x, (singleComp_ofVal x₀ (singleComp_toVal x₀ s)).obj x = s.obj x := by
    intro x
    by_cases hx : Nonempty (Γ.Hom x₀ x)
    · rcases hx with ⟨g⟩
      have h1 : HEq ((singleComp_ofVal x₀ (singleComp_toVal x₀ s)).obj x) (s.obj x₀) := by
        unfold singleComp_ofVal singleComp_val singleComp_toVal
        dsimp only
        rw [dif_pos (show Nonempty (Γ.Hom x₀ x) from ⟨g⟩)]
        exact HEq.trans (cast_heq _ _) (cast_heq _ _)
      have h2 : HEq (((singleCompFam Γ x₀ X).map g).obj (s.obj x₀)) (s.obj x₀) :=
        singleCompFam_map_obj_heq x₀ X g (s.obj x₀)
      have h3 : ((singleCompFam Γ x₀ X).map g).obj (s.obj x₀) = s.obj x := (s.map g).down
      exact eq_of_heq (HEq.trans h1 (HEq.trans (HEq.symm h2) (heq_of_eq h3)))
    · have h1 : HEq ((singleComp_ofVal x₀ (singleComp_toVal x₀ s)).obj x) () := by
        unfold singleComp_ofVal singleComp_val; dsimp only; rw [dif_neg hx]; exact cast_heq _ _
      have h2 : HEq (s.obj x) () := by
        have hu : (if Nonempty (Γ.Hom x₀ x) then X else Unit) = Unit := if_neg hx
        have hcast : cast hu (s.obj x) = () := rfl
        exact HEq.trans (HEq.symm (cast_heq hu (s.obj x))) (heq_of_eq hcast)
      exact eq_of_heq (HEq.trans h1 (HEq.symm h2))
  exact GrpdSect.ext hobj (fun {x y} f => plift_eq_heq2 (congrArg ((singleCompFam Γ x₀ X).map f).obj (hobj x)) (hobj y) _ _)

/-! #### Identity types and Paulin-Mohring J in the Groupoid Model -/

lemma Grpd.inv_id (Γ : Grpd) (x : Γ.Obj) : Γ.inv (Γ.id x) = Γ.id x := by
  calc Γ.inv (Γ.id x) = Γ.comp (Γ.inv (Γ.id x)) (Γ.id x) := (Γ.comp_id _).symm
    _ = Γ.id x := Γ.inv_comp (Γ.id x)

lemma Grpd.inv_comp_eq (Γ : Grpd) {x y z : Γ.Obj} (f : Γ.Hom x y) (g : Γ.Hom y z) :
    Γ.inv (Γ.comp f g) = Γ.comp (Γ.inv g) (Γ.inv f) := by
  have h1 : Γ.comp (Γ.comp (Γ.inv g) (Γ.inv f)) (Γ.comp f g) = Γ.id z := by
    rw [Γ.comp_assoc, ← Γ.comp_assoc (Γ.inv f), Γ.inv_comp, Γ.id_comp, Γ.inv_comp]
  calc Γ.inv (Γ.comp f g)
      = Γ.comp (Γ.id z) (Γ.inv (Γ.comp f g)) := (Γ.id_comp _).symm
    _ = Γ.comp (Γ.comp (Γ.comp (Γ.inv g) (Γ.inv f)) (Γ.comp f g)) (Γ.inv (Γ.comp f g)) := by rw [h1]
    _ = Γ.comp (Γ.comp (Γ.inv g) (Γ.inv f)) (Γ.comp (Γ.comp f g) (Γ.inv (Γ.comp f g))) := Γ.comp_assoc _ _ _
    _ = Γ.comp (Γ.comp (Γ.inv g) (Γ.inv f)) (Γ.id x) := by rw [Γ.comp_inv]
    _ = Γ.comp (Γ.inv g) (Γ.inv f) := Γ.comp_id _

lemma Grpd.inv_heq {X : Grpd} {a₁ a₂ b : X.Obj} {f : X.Hom a₁ b} {g : X.Hom a₂ b}
    (ha : a₁ = a₂) (h : HEq f g) : HEq (X.inv f) (X.inv g) := by
  subst ha; rw [eq_of_heq h]

lemma Grpd.comp_heq3 {X : Grpd} {a₁ a₂ b₁ b₂ c₁ c₂ : X.Obj}
    {f₁ : X.Hom a₁ b₁} {g₁ : X.Hom b₁ c₁} {f₂ : X.Hom a₂ b₂} {g₂ : X.Hom b₂ c₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) :
    HEq (X.comp f₁ g₁) (X.comp f₂ g₂) := by
  subst ha; subst hb; subst hc; rw [eq_of_heq hf, eq_of_heq hg]

lemma GrpdFam.map_obj_heq {Γ : Grpd} (F : GrpdFam Γ) {x₁ x₂ y₁ y₂ : Γ.Obj}
    {u₁ : Γ.Hom x₁ y₁} {u₂ : Γ.Hom x₂ y₂} {a₁ : (F.obj x₁).Obj} {a₂ : (F.obj x₂).Obj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hu : HEq u₁ u₂) (ha : HEq a₁ a₂) :
    HEq ((F.map u₁).obj a₁) ((F.map u₂).obj a₂) := by
  subst hx; subst hy; rw [eq_of_heq hu, eq_of_heq ha]

def grpdId {Γ : Grpd} (A : GrpdFam Γ) (a b : GrpdSect Γ A) : GrpdFam Γ where
  obj x := discreteGrpd ((A.obj x).Hom (a.obj x) (b.obj x))
  map {x y} f := {
    obj := fun p => (A.obj y).comp ((A.obj y).inv (a.map f)) ((A.obj y).comp ((A.map f).map p) (b.map f))
    map := fun h => ⟨by rw [h.down]⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  map_id x := by
    have hobj : ∀ p : (A.obj x).Hom (a.obj x) (b.obj x),
        (A.obj x).comp ((A.obj x).inv (a.map (Γ.id x))) ((A.obj x).comp ((A.map (Γ.id x)).map p) (b.map (Γ.id x))) = p := by
      intro p
      have ha := Grpd.inv_heq (A.map_id_obj x (a.obj x)) (a.map_id x)
      have hm := GrpdFun.map_heq_of_eq (A.map_id x) p
      have hcomp1 := Grpd.comp_heq (A.map_id_obj x (a.obj x)) (A.map_id_obj x (b.obj x)) hm (b.map_id x)
      have hcomp2 := Grpd.comp_heq rfl (A.map_id_obj x (a.obj x)) ha hcomp1
      rw [eq_of_heq hcomp2, (A.obj x).inv_id, (A.obj x).id_comp]
      exact (A.obj x).comp_id p
    refine GrpdFun.ext hobj (fun {p q} h => ?_)
    cases h
    exact plift_eq_heq2 (hobj p) (hobj q) _ _
  map_comp {x y z} f g := by
    have hobj : ∀ p : (A.obj x).Hom (a.obj x) (b.obj x),
        (A.obj z).comp ((A.obj z).inv (a.map (Γ.comp f g))) ((A.obj z).comp ((A.map (Γ.comp f g)).map p) (b.map (Γ.comp f g))) =
        (A.obj z).comp ((A.obj z).inv (a.map g)) ((A.obj z).comp ((A.map g).map ((A.obj y).comp ((A.obj y).inv (a.map f))
          ((A.obj y).comp ((A.map f).map p) (b.map f)))) (b.map g)) := by
      intro p
      have ha := Grpd.inv_heq (A.map_comp_obj f g (a.obj x)) (a.map_comp f g)
      have hm := GrpdFun.map_heq_of_eq (A.map_comp f g) p
      have hcomp1 := Grpd.comp_heq (A.map_comp_obj f g (a.obj x)) (A.map_comp_obj f g (b.obj x)) hm (b.map_comp f g)
      have hcomp2 := Grpd.comp_heq rfl (A.map_comp_obj f g (a.obj x)) ha hcomp1
      rw [eq_of_heq hcomp2, (A.obj z).inv_comp_eq, (A.map g).map_comp, (A.map g).map_comp, ← (A.map g).map_inv]
      dsimp only [GrpdFun.comp]
      rw [(A.obj z).comp_assoc, (A.obj z).comp_assoc, (A.obj z).comp_assoc]
    refine GrpdFun.ext hobj (fun {p q} h => ?_)
    cases h
    exact plift_eq_heq2 (hobj p) (hobj q) _ _

def grpdId_refl {Γ : Grpd} {A : GrpdFam Γ} (a : GrpdSect Γ A) : GrpdSect Γ (grpdId A a a) where
  obj x := (A.obj x).id (a.obj x)
  map {x y} f := ⟨by
    change (A.obj y).comp ((A.obj y).inv (a.map f)) ((A.obj y).comp ((A.map f).map ((A.obj x).id (a.obj x))) (a.map f)) = (A.obj y).id (a.obj y)
    rw [(A.map f).map_id, (A.obj y).id_comp, (A.obj y).inv_comp]⟩
  map_id x := plift_eq_heq ((grpdId A a a).map_id_obj x ((A.obj x).id (a.obj x))) _ _
  map_comp {x y z} f g := plift_eq_heq ((grpdId A a a).map_comp_obj f g ((A.obj x).id (a.obj x))) _ _

lemma GrpdSect.obj_heq_of_heq {Γ : Grpd} {A B : GrpdFam Γ} {s : GrpdSect Γ A} {t : GrpdSect Γ B}
    (hF : A = B) (h : HEq s t) (x : Γ.Obj) : HEq (s.obj x) (t.obj x) := by
  subst hF; rw [eq_of_heq h]

lemma grpdId_sub_pairSub {Γ : Grpd} {A : GrpdFam Γ} (a b : GrpdSect Γ A) :
    (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A)).sub
      (grpdPairSub (GrpdFun.id Γ) b) = grpdId A a b := rfl

/-- Helper for `J_elim`: canonical morphism in `grpdExt (grpdExt Γ A) IdF` from `σ_refl.obj x` to `σ_p.obj x`. -/
def grpdJ_mor {Γ : Grpd} {A : GrpdFam Γ} (a b : GrpdSect Γ A) (p : GrpdSect Γ (grpdId A a b))
    (σ_refl σ_p : GrpdFun Γ (grpdExt (grpdExt Γ A)
      (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A))))
    (h_refl : GrpdFun.comp σ_refl (grpdProj _) = grpdPairSub (GrpdFun.id Γ) a)
    (h_refl_var : HEq (GrpdSect.sub (grpdVar _) σ_refl) (grpdId_refl a))
    (h_p : GrpdFun.comp σ_p (grpdProj _) = grpdPairSub (GrpdFun.id Γ) b)
    (h_p_var : HEq (GrpdSect.sub (grpdVar _) σ_p) p)
    (x : Γ.Obj) :
    (grpdExt (grpdExt Γ A) (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A))).Hom
      (σ_refl.obj x) (σ_p.obj x) := by
  have hr1 : (σ_refl.obj x).1 = ⟨x, a.obj x⟩ := congrArg (fun F => F.obj x) h_refl
  have hp1 : (σ_p.obj x).1 = ⟨x, b.obj x⟩ := congrArg (fun F => F.obj x) h_p
  have hFr : ((grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A)).sub (grpdProj _)).sub σ_refl =
      grpdId A a a := by
    change (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A)).sub (GrpdFun.comp σ_refl (grpdProj _)) = _
    rw [h_refl]; rfl
  have hFp : ((grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A)).sub (grpdProj _)).sub σ_p =
      grpdId A a b := by
    change (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A)).sub (GrpdFun.comp σ_p (grpdProj _)) = _
    rw [h_p]; rfl
  have hr2 : HEq (σ_refl.obj x).2 ((A.obj x).id (a.obj x)) :=
    GrpdSect.obj_heq_of_heq hFr h_refl_var x
  have hp2 : HEq (σ_p.obj x).2 (p.obj x) :=
    GrpdSect.obj_heq_of_heq hFp h_p_var x
  let u₁ : (grpdExt Γ A).Hom ⟨x, a.obj x⟩ ⟨x, b.obj x⟩ :=
    ⟨Γ.id x, cast (congrArg (fun w => (A.obj x).Hom w (b.obj x)) (A.map_id_obj x (a.obj x)).symm) (p.obj x)⟩
  let u : (grpdExt Γ A).Hom (σ_refl.obj x).1 (σ_p.obj x).1 :=
    cast (by rw [hr1, hp1]) u₁
  refine ⟨u, ⟨?_⟩⟩
  have hu : HEq u u₁ := cast_heq _ _
  have h1 : HEq (((grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A)).map u).obj (σ_refl.obj x).2)
      (((grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A)).map u₁).obj ((A.obj x).id (a.obj x))) :=
    GrpdFam.map_obj_heq (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A)) hr1 hp1 hu hr2
  have h2 : ((grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A)).map u₁).obj ((A.obj x).id (a.obj x)) = p.obj x := by
    change (A.obj x).comp ((A.obj x).inv (a.map (Γ.id x)))
      ((A.obj x).comp ((A.map (Γ.id x)).map ((A.obj x).id (a.obj x))) u₁.2) = p.obj x
    rw [(A.map (Γ.id x)).map_id, (A.obj x).id_comp]
    have hinv_a : HEq ((A.obj x).inv (a.map (Γ.id x))) ((A.obj x).inv ((A.obj x).id (a.obj x))) :=
      Grpd.inv_heq (A.map_id_obj x (a.obj x)) (a.map_id x)
    have hcomp : HEq ((A.obj x).comp ((A.obj x).inv (a.map (Γ.id x))) u₁.2)
        ((A.obj x).comp ((A.obj x).inv ((A.obj x).id (a.obj x))) (p.obj x)) :=
      Grpd.comp_heq rfl (A.map_id_obj x (a.obj x)) hinv_a (cast_heq _ _)
    rw [eq_of_heq hcomp, (A.obj x).inv_id]
    exact (A.obj x).id_comp (p.obj x)
  exact eq_of_heq (HEq.trans h1 (HEq.trans (heq_of_eq h2) (HEq.symm hp2)))

lemma grpdJ_mor_nat {Γ : Grpd} {A : GrpdFam Γ} (a b : GrpdSect Γ A) (p : GrpdSect Γ (grpdId A a b))
    (σ_refl σ_p : GrpdFun Γ (grpdExt (grpdExt Γ A)
      (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A))))
    (h_refl : GrpdFun.comp σ_refl (grpdProj _) = grpdPairSub (GrpdFun.id Γ) a)
    (h_refl_var : HEq (GrpdSect.sub (grpdVar _) σ_refl) (grpdId_refl a))
    (h_p : GrpdFun.comp σ_p (grpdProj _) = grpdPairSub (GrpdFun.id Γ) b)
    (h_p_var : HEq (GrpdSect.sub (grpdVar _) σ_p) p)
    {x y : Γ.Obj} (f : Γ.Hom x y) :
    (grpdExt (grpdExt Γ A) (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A))).comp
      (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var x) (σ_p.map f) =
    (grpdExt (grpdExt Γ A) (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A))).comp
      (σ_refl.map f) (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y) := by
  have h1 : ((grpdExt (grpdExt Γ A) (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A))).comp
      (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var x) (σ_p.map f)).1 =
      ((grpdExt (grpdExt Γ A) (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A))).comp
      (σ_refl.map f) (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y)).1 := by
    have hrx : (σ_refl.obj x).1 = ⟨x, a.obj x⟩ := congrArg (fun F => F.obj x) h_refl
    have hry : (σ_refl.obj y).1 = ⟨y, a.obj y⟩ := congrArg (fun F => F.obj y) h_refl
    have hpx : (σ_p.obj x).1 = ⟨x, b.obj x⟩ := congrArg (fun F => F.obj x) h_p
    have hpy : (σ_p.obj y).1 = ⟨y, b.obj y⟩ := congrArg (fun F => F.obj y) h_p
    have hrm : HEq (σ_refl.map f).1 (⟨f, a.map f⟩ : (grpdExt Γ A).Hom ⟨x, a.obj x⟩ ⟨y, a.obj y⟩) :=
      GrpdFun.map_heq_of_eq h_refl f
    have hpm : HEq (σ_p.map f).1 (⟨f, b.map f⟩ : (grpdExt Γ A).Hom ⟨x, b.obj x⟩ ⟨y, b.obj y⟩) :=
      GrpdFun.map_heq_of_eq h_p f
    have hux : HEq (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var x).1
        (⟨Γ.id x, cast (congrArg (fun w => (A.obj x).Hom w (b.obj x)) (A.map_id_obj x (a.obj x)).symm) (p.obj x)⟩ :
          (grpdExt Γ A).Hom ⟨x, a.obj x⟩ ⟨x, b.obj x⟩) := cast_heq _ _
    have huy : HEq (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y).1
        (⟨Γ.id y, cast (congrArg (fun w => (A.obj y).Hom w (b.obj y)) (A.map_id_obj y (a.obj y)).symm) (p.obj y)⟩ :
          (grpdExt Γ A).Hom ⟨y, a.obj y⟩ ⟨y, b.obj y⟩) := cast_heq _ _
    have hL : HEq ((grpdExt Γ A).comp (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var x).1 (σ_p.map f).1)
        ((grpdExt Γ A).comp
          (⟨Γ.id x, cast (congrArg (fun w => (A.obj x).Hom w (b.obj x)) (A.map_id_obj x (a.obj x)).symm) (p.obj x)⟩ :
            (grpdExt Γ A).Hom ⟨x, a.obj x⟩ ⟨x, b.obj x⟩)
          (⟨f, b.map f⟩ : (grpdExt Γ A).Hom ⟨x, b.obj x⟩ ⟨y, b.obj y⟩)) :=
      Grpd.comp_heq3 (X := grpdExt Γ A) hrx hpx hpy hux hpm
    have hR : HEq ((grpdExt Γ A).comp (σ_refl.map f).1 (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y).1)
        ((grpdExt Γ A).comp
          (⟨f, a.map f⟩ : (grpdExt Γ A).Hom ⟨x, a.obj x⟩ ⟨y, a.obj y⟩)
          (⟨Γ.id y, cast (congrArg (fun w => (A.obj y).Hom w (b.obj y)) (A.map_id_obj y (a.obj y)).symm) (p.obj y)⟩ :
            (grpdExt Γ A).Hom ⟨y, a.obj y⟩ ⟨y, b.obj y⟩)) :=
      Grpd.comp_heq3 (X := grpdExt Γ A) hrx hry hpy hrm huy
    have hLR : (grpdExt Γ A).comp
          (⟨Γ.id x, cast (congrArg (fun w => (A.obj x).Hom w (b.obj x)) (A.map_id_obj x (a.obj x)).symm) (p.obj x)⟩ :
            (grpdExt Γ A).Hom ⟨x, a.obj x⟩ ⟨x, b.obj x⟩)
          (⟨f, b.map f⟩ : (grpdExt Γ A).Hom ⟨x, b.obj x⟩ ⟨y, b.obj y⟩) =
        (grpdExt Γ A).comp
          (⟨f, a.map f⟩ : (grpdExt Γ A).Hom ⟨x, a.obj x⟩ ⟨y, a.obj y⟩)
          (⟨Γ.id y, cast (congrArg (fun w => (A.obj y).Hom w (b.obj y)) (A.map_id_obj y (a.obj y)).symm) (p.obj y)⟩ :
            (grpdExt Γ A).Hom ⟨y, a.obj y⟩ ⟨y, b.obj y⟩) := by
      refine Sigma.ext (by change Γ.comp (Γ.id x) f = Γ.comp f (Γ.id y); rw [Γ.id_comp, Γ.comp_id]) ?_
      refine HEq.trans (cast_heq _ _) (HEq.symm (HEq.trans (cast_heq _ _) ?_))
      have h2 : HEq ((A.obj y).comp ((A.map (Γ.id y)).map (a.map f))
          (cast (congrArg (fun w => (A.obj y).Hom w (b.obj y)) (A.map_id_obj y (a.obj y)).symm) (p.obj y)))
          ((A.obj y).comp (a.map f) (p.obj y)) :=
        Grpd.comp_heq (A.map_id_obj y _) (A.map_id_obj y _) (GrpdFun.map_heq_of_eq (A.map_id y) (a.map f)) (cast_heq _ _)
      have h3 : HEq ((A.obj y).comp ((A.map f).map (cast (congrArg (fun w => (A.obj x).Hom w (b.obj x)) (A.map_id_obj x (a.obj x)).symm) (p.obj x))) (b.map f))
          ((A.obj y).comp ((A.map f).map (p.obj x)) (b.map f)) :=
        Grpd.comp_heq (congrArg (A.map f).obj (A.map_id_obj x _)) rfl (GrpdFun.map_heq (A.map f) (A.map_id_obj x _) (cast_heq _ _)) HEq.rfl
      refine HEq.trans h2 (HEq.symm (HEq.trans h3 ?_))
      have hpmap : (A.obj y).comp ((A.obj y).inv (a.map f)) ((A.obj y).comp ((A.map f).map (p.obj x)) (b.map f)) = p.obj y :=
        (p.map f).down
      have heq : (A.obj y).comp ((A.map f).map (p.obj x)) (b.map f) = (A.obj y).comp (a.map f) (p.obj y) := by
        rw [← hpmap, ← (A.obj y).comp_assoc, (A.obj y).comp_inv, (A.obj y).id_comp]
      exact heq_of_eq heq
    exact eq_of_heq (HEq.trans hL (HEq.trans (heq_of_eq hLR) (HEq.symm hR)))
  exact Sigma.ext h1 (plift_eq_heq (congrArg (fun u => ((grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A)).map u).obj (σ_refl.obj x).2) h1) _ _)

lemma grpdJ_mor_refl {Γ : Grpd} {A : GrpdFam Γ} (a : GrpdSect Γ A)
    (σ_refl : GrpdFun Γ (grpdExt (grpdExt Γ A)
      (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A))))
    (h_refl : GrpdFun.comp σ_refl (grpdProj _) = grpdPairSub (GrpdFun.id Γ) a)
    (h_refl_var : HEq (GrpdSect.sub (grpdVar _) σ_refl) (grpdId_refl a))
    (x : Γ.Obj) :
    grpdJ_mor a a (grpdId_refl a) σ_refl σ_refl h_refl h_refl_var h_refl h_refl_var x =
    (grpdExt (grpdExt Γ A) (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A))).id (σ_refl.obj x) := by
  have h1 : (grpdJ_mor a a (grpdId_refl a) σ_refl σ_refl h_refl h_refl_var h_refl h_refl_var x).1 =
      ((grpdExt (grpdExt Γ A) (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A))).id (σ_refl.obj x)).1 := by
    have hr1 : (σ_refl.obj x).1 = ⟨x, a.obj x⟩ := congrArg (fun F => F.obj x) h_refl
    have hu : HEq (grpdJ_mor a a (grpdId_refl a) σ_refl σ_refl h_refl h_refl_var h_refl h_refl_var x).1
        ((grpdExt Γ A).id ⟨x, a.obj x⟩) := cast_heq _ _
    have hid : HEq ((grpdExt Γ A).id ⟨x, a.obj x⟩) ((grpdExt Γ A).id (σ_refl.obj x).1) := by
      rw [hr1]
    exact eq_of_heq (HEq.trans hu hid)
  exact Sigma.ext h1 (plift_eq_heq (congrArg (fun u => ((grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A)).map u).obj (σ_refl.obj x).2) h1) _ _)

def grpdId_J {Γ : Grpd} {A : GrpdFam Γ} (a : GrpdSect Γ A)
    (C : GrpdFam (grpdExt (grpdExt Γ A)
      (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A))))
    (σ_refl : GrpdFun Γ (grpdExt (grpdExt Γ A)
      (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A))))
    (h_refl : GrpdFun.comp σ_refl (grpdProj _) = grpdPairSub (GrpdFun.id Γ) a)
    (h_refl_var : HEq (GrpdSect.sub (grpdVar _) σ_refl) (grpdId_refl a))
    (d : GrpdSect Γ (C.sub σ_refl))
    (b : GrpdSect Γ A)
    (σ_p : GrpdFun Γ (grpdExt (grpdExt Γ A)
      (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A))))
    (h_p : GrpdFun.comp σ_p (grpdProj _) = grpdPairSub (GrpdFun.id Γ) b)
    (p : GrpdSect Γ (grpdId A a b))
    (h_p_var : HEq (GrpdSect.sub (grpdVar _) σ_p) p) :
    GrpdSect Γ (C.sub σ_p) where
  obj x := (C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var x)).obj (d.obj x)
  map {x y} f :=
    cast (congrArg (fun w => (C.obj (σ_p.obj y)).Hom w
        ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y)).obj (d.obj y)))
      (by
        let dx : (C.obj (σ_refl.obj x)).Obj := d.obj x
        change (C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y)).obj ((C.map (σ_refl.map f)).obj dx) =
          (C.map (σ_p.map f)).obj ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var x)).obj dx)
        rw [← C.map_comp_obj, ← grpdJ_mor_nat, C.map_comp_obj]))
      ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y)).map (d.map f))
  map_id x :=
    HEq.trans (cast_heq _ _)
      (HEq.trans (GrpdFun.map_heq (C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var x))
        ((C.sub σ_refl).map_id_obj x (d.obj x)) (d.map_id x))
        (heq_of_eq ((C.map _).map_id _)))
  map_comp {x y z} f g := by
    refine HEq.trans (cast_heq _ _) ?_
    have hstep1 := HEq.trans
      (GrpdFun.map_heq (C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var z))
        ((C.sub σ_refl).map_comp_obj f g (d.obj x)) (d.map_comp f g))
      (heq_of_eq ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var z)).map_comp _ _))
    refine HEq.trans hstep1 ?_
    have hnat : GrpdFun.comp (C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y)) ((C.sub σ_p).map g) =
        GrpdFun.comp ((C.sub σ_refl).map g) (C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var z)) := by
      change GrpdFun.comp (C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y)) (C.map (σ_p.map g)) =
        GrpdFun.comp (C.map (σ_refl.map g)) (C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var z))
      rw [← C.map_comp, ← C.map_comp, grpdJ_mor_nat]
    have hstep2 : HEq ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var z)).map (((C.sub σ_refl).map g).map (d.map f)))
        (((C.sub σ_p).map g).map ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y)).map (d.map f))) := by
      change HEq ((GrpdFun.comp ((C.sub σ_refl).map g) (C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var z))).map (d.map f)) _
      rw [← hnat]; rfl
    have hq_f : (C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y)).obj (((C.sub σ_refl).map f).obj (d.obj x)) =
        ((C.sub σ_p).map f).obj ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var x)).obj (d.obj x)) := by
      let dx : (C.obj (σ_refl.obj x)).Obj := d.obj x
      change (C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y)).obj ((C.map (σ_refl.map f)).obj dx) =
        (C.map (σ_p.map f)).obj ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var x)).obj dx)
      rw [← C.map_comp_obj, ← grpdJ_mor_nat, C.map_comp_obj]
    have hstep3 : HEq (((C.sub σ_p).map g).map (cast
        (congrArg (fun w => (C.obj (σ_p.obj y)).Hom w ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y)).obj (d.obj y))) hq_f)
        ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y)).map (d.map f))))
        (((C.sub σ_p).map g).map ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y)).map (d.map f))) := by
      generalize hz : ((C.sub σ_p).map f).obj ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var x)).obj (d.obj x)) = z0 at hq_f ⊢
      subst hq_f; rfl
    have hq_g : (C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var z)).obj (((C.sub σ_refl).map g).obj (d.obj y)) =
        ((C.sub σ_p).map g).obj ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y)).obj (d.obj y)) := by
      let dy : (C.obj (σ_refl.obj y)).Obj := d.obj y
      change (C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var z)).obj ((C.map (σ_refl.map g)).obj dy) =
        (C.map (σ_p.map g)).obj ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var y)).obj dy)
      rw [← C.map_comp_obj, ← grpdJ_mor_nat, C.map_comp_obj]
    have hstep4 : HEq ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var z)).map (d.map g))
        (cast (congrArg (fun w => (C.obj (σ_p.obj z)).Hom w ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var z)).obj (d.obj z))) hq_g)
        ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var z)).map (d.map g))) := HEq.symm (cast_heq _ _)
    have hq2 : (C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var z)).obj (((C.sub σ_refl).map g).obj (((C.sub σ_refl).map f).obj (d.obj x))) =
        ((C.sub σ_p).map g).obj (((C.sub σ_p).map f).obj ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var x)).obj (d.obj x))) := by
      let dx : (C.obj (σ_refl.obj x)).Obj := d.obj x
      change (C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var z)).obj ((C.map (σ_refl.map g)).obj ((C.map (σ_refl.map f)).obj dx)) =
        (C.map (σ_p.map g)).obj ((C.map (σ_p.map f)).obj ((C.map (grpdJ_mor a b p σ_refl σ_p h_refl h_refl_var h_p h_p_var x)).obj dx))
      rw [← C.map_comp_obj, ← grpdJ_mor_nat, C.map_comp_obj]
      exact congrArg (C.map (σ_p.map g)).obj hq_f
    have hq3 := hq_g
    exact Grpd.comp_heq hq2 hq3 (HEq.trans hstep2 (HEq.symm hstep3)) hstep4

lemma grpdId_J_beta {Γ : Grpd} {A : GrpdFam Γ} (a : GrpdSect Γ A)
    (C : GrpdFam (grpdExt (grpdExt Γ A)
      (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A))))
    (σ_refl : GrpdFun Γ (grpdExt (grpdExt Γ A)
      (grpdId (A.sub (grpdProj A)) (a.sub (grpdProj A)) (grpdVar A))))
    (h_refl : GrpdFun.comp σ_refl (grpdProj _) = grpdPairSub (GrpdFun.id Γ) a)
    (h_refl_var : HEq (GrpdSect.sub (grpdVar _) σ_refl) (grpdId_refl a))
    (d : GrpdSect Γ (C.sub σ_refl)) :
    grpdId_J a C σ_refl h_refl h_refl_var d a σ_refl h_refl (grpdId_refl a) h_refl_var = d := by
  refine GrpdSect.ext (fun x => ?_) (fun {x y} f => ?_)
  · change (C.map (grpdJ_mor a a (grpdId_refl a) σ_refl σ_refl h_refl h_refl_var h_refl h_refl_var x)).obj (d.obj x) = d.obj x
    rw [grpdJ_mor_refl]
    exact C.map_id_obj (σ_refl.obj x) (d.obj x)
  · refine HEq.trans (cast_heq _ _) ?_
    rw [grpdJ_mor_refl, C.map_id]; rfl

/-! #### Natural numbers, Booleans, Univalent Universe, and `ComputableHoTTModel` -/

lemma GrpdSect.subsingleton_of_empty {Γ : Grpd} (hΓ : Γ.Obj → False) (A : GrpdFam Γ)
    (s t : GrpdSect Γ A) : s = t :=
  GrpdSect.ext (fun x => (hΓ x).elim) (fun {x _} _ => (hΓ x).elim)

def GrpdSect.empty {Γ : Grpd} (hΓ : Γ.Obj → False) (A : GrpdFam Γ) : GrpdSect Γ A where
  obj x := (hΓ x).elim
  map {x _} _ := (hΓ x).elim
  map_id x := (hΓ x).elim
  map_comp {x _ _} _ _ := (hΓ x).elim

open Classical in
noncomputable def findFirst (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k + 1 => if P (findFirst P k) then findFirst P k else k + 1

lemma findFirst_spec (P : Nat → Prop) (k : Nat) (hk : ∃ m, m ≤ k ∧ P m) :
    P (findFirst P k) ∧ ∀ m, m < findFirst P k → ¬ P m := by
  induction k with
  | zero =>
    rcases hk with ⟨m, hm, hPm⟩
    have : m = 0 := by omega
    subst this
    exact ⟨hPm, fun j hj => by simp [findFirst] at hj⟩
  | succ k ih =>
    unfold findFirst
    by_cases hex : ∃ m, m ≤ k ∧ P m
    · have hih := ih hex
      rw [if_pos hih.1]
      exact hih
    · have hnot : ¬ P (findFirst P k) := by
        intro hP
        have hle : findFirst P k ≤ k := by
          clear ih hex hP hk
          induction k with
          | zero => exact Nat.le_refl 0
          | succ j ihj =>
            unfold findFirst
            by_cases hj : P (findFirst P j)
            · rw [if_pos hj]; omega
            · rw [if_neg hj]; omega
        exact hex ⟨findFirst P k, hle, hP⟩
      rw [if_neg hnot]
      rcases hk with ⟨m, hm, hPm⟩
      have hm_eq : m = k + 1 :=
        Classical.byContradiction fun hne => hex ⟨m, by omega, hPm⟩
      subst hm_eq
      exact ⟨hPm, fun j hj hPj => hex ⟨j, by omega, hPj⟩⟩

open Classical in
noncomputable def minNatVal {Γ : Grpd} (hΓ : Nonempty Γ.Obj) (n : GrpdSect Γ (GrpdFam.const Γ (discreteGrpd Nat))) : Nat :=
  findFirst (fun k => ∃ x : Γ.Obj, n.obj x = k) (n.obj (Classical.choice hΓ))

lemma minNatVal_zero {Γ : Grpd} (hΓ : Nonempty Γ.Obj) :
    minNatVal hΓ ⟨fun _ => (0 : Nat), fun _ => ⟨rfl⟩, fun _ => HEq.rfl, fun _ _ => HEq.rfl⟩ = 0 := by
  rfl

lemma minNatVal_succ {Γ : Grpd} (hΓ : Nonempty Γ.Obj)
    (n : GrpdSect Γ (GrpdFam.const Γ (discreteGrpd Nat))) :
    minNatVal hΓ ⟨fun x => Nat.succ (n.obj x), fun f => ⟨congrArg Nat.succ (n.map f).down⟩,
      fun _ => HEq.rfl, fun _ _ => HEq.rfl⟩ = minNatVal hΓ n + 1 := by
  unfold minNatVal
  have h1 := findFirst_spec (fun k => ∃ x : Γ.Obj, n.obj x = k) (n.obj (Classical.choice hΓ))
    ⟨n.obj (Classical.choice hΓ), Nat.le_refl _, Classical.choice hΓ, rfl⟩
  have h2 := findFirst_spec (fun k => ∃ x : Γ.Obj, Nat.succ (n.obj x) = k) (Nat.succ (n.obj (Classical.choice hΓ)))
    ⟨Nat.succ (n.obj (Classical.choice hΓ)), Nat.le_refl _, Classical.choice hΓ, rfl⟩
  rcases h1.1 with ⟨x, hx⟩
  rcases h2.1 with ⟨y, hy⟩
  have hle1 : findFirst (fun k => ∃ x : Γ.Obj, Nat.succ (n.obj x) = k) (Nat.succ (n.obj (Classical.choice hΓ))) ≤
      findFirst (fun k => ∃ x : Γ.Obj, n.obj x = k) (n.obj (Classical.choice hΓ)) + 1 :=
    Classical.byContradiction fun hlt =>
      h2.2 (findFirst (fun k => ∃ x : Γ.Obj, n.obj x = k) (n.obj (Classical.choice hΓ)) + 1) (by omega)
        ⟨x, congrArg Nat.succ hx⟩
  have hle2 : findFirst (fun k => ∃ x : Γ.Obj, n.obj x = k) (n.obj (Classical.choice hΓ)) + 1 ≤
      findFirst (fun k => ∃ x : Γ.Obj, Nat.succ (n.obj x) = k) (Nat.succ (n.obj (Classical.choice hΓ))) :=
    Classical.byContradiction fun hlt => h1.2 (n.obj y) (by omega) ⟨y, rfl⟩
  dsimp only
  exact Nat.le_antisymm hle1 hle2

lemma GrpdSect.heq_of_empty {Γ : Grpd} (hΓ : Γ.Obj → False) {A B : GrpdFam Γ}
    (hAB : A = B) (s : GrpdSect Γ A) (t : GrpdSect Γ B) : HEq s t := by
  subst hAB; exact heq_of_eq (GrpdSect.subsingleton_of_empty hΓ A s t)

lemma GrpdSect.ext_discrete {Γ : Grpd} {α : Type}
    {s t : GrpdSect Γ (GrpdFam.const Γ (discreteGrpd α))}
    (ho : ∀ x, s.obj x = t.obj x) : s = t :=
  GrpdSect.ext ho (fun {x y} _ => plift_eq_heq2 (ho x) (ho y) _ _)

lemma GrpdSect.ext_grpdId {Γ : Grpd} {A : GrpdFam Γ} {a b : GrpdSect Γ A}
    {s t : GrpdSect Γ (grpdId A a b)}
    (ho : ∀ x, s.obj x = t.obj x) : s = t :=
  GrpdSect.ext ho (fun {x y} f => plift_eq_heq2 (congrArg ((grpdId A a b).map f).obj (ho x)) (ho y) _ _)

lemma cast_cast_eq {α β : Type} (h : α = β) (x : α) : cast h.symm (cast h x) = x := by
  subst h; rfl

lemma cast_cast_eq' {α β : Type} (h : α = β) (x : β) : cast h (cast h.symm x) = x := by
  subst h; rfl

def mkIdU {a b : GrpdSect unitGrpd (GrpdFam.const unitGrpd bZ2Grpd)} (v : Bool) :
    GrpdSect unitGrpd (grpdId (GrpdFam.const unitGrpd bZ2Grpd) a b) where
  obj _ := v
  map {u v0} f := ⟨by
    cases u; cases v0; cases f
    have ha := a.map_id ()
    have hb := b.map_id ()
    change xor (a.map (unitGrpd.id ())) (xor v (b.map (unitGrpd.id ()))) = v
    rw [eq_of_heq ha, eq_of_heq hb]
    cases v <;> rfl⟩
  map_id x := plift_eq_heq ((grpdId (GrpdFam.const unitGrpd bZ2Grpd) a b).map_id_obj x v) _ _
  map_comp {x y z} f g := plift_eq_heq ((grpdId (GrpdFam.const unitGrpd bZ2Grpd) a b).map_comp_obj f g v) _ _

lemma sigma_snd_heq {α : Type} {β : α → Type} {p : Σ a, β a} {a : α} {b : β a}
    (h : p = ⟨a, b⟩) : HEq p.2 b := by
  subst h; rfl

open Classical in
noncomputable def grpdComputableModel : ComputableHoTTModel where
  Con := Grpd
  Sub := GrpdFun
  idSub := GrpdFun.id
  compSub := GrpdFun.comp
  id_compSub σ := GrpdFun.ext (fun _ => rfl) (fun _ => HEq.rfl)
  compSub_id σ := GrpdFun.ext (fun _ => rfl) (fun _ => HEq.rfl)
  compSub_assoc _ _ _ := GrpdFun.ext (fun _ => rfl) (fun _ => HEq.rfl)
  emptyCon := unitGrpd
  toEmpty Γ := ⟨fun _ => (), fun _ => ⟨rfl⟩, fun _ => rfl, fun _ _ => rfl⟩
  toEmpty_uniq σ := GrpdFun.ext (fun _ => rfl) (fun _ => HEq.rfl)
  Ty := GrpdFam
  Tm := GrpdSect
  subTy := GrpdFam.sub
  subTm := GrpdSect.sub
  subTy_id _ := rfl
  subTy_comp _ _ _ := rfl
  subTm_id _ := HEq.rfl
  subTm_comp _ _ _ := HEq.rfl
  ext := grpdExt
  proj := grpdProj
  var := grpdVar
  pairSub := grpdPairSub
  proj_pairSub _ _ := GrpdFun.ext (fun _ => rfl) (fun _ => HEq.rfl)
  var_pairSub _ _ := HEq.rfl
  pairSub_eta _ := GrpdFun.ext (fun _ => rfl) (fun _ => HEq.rfl)
  pairSub_comp _ _ _ := GrpdFun.ext (fun _ => rfl) (fun _ => HEq.rfl)
  -- Π-types via singleCompFam
  Pi {Γ} A B :=
    if h : Nonempty Γ.Obj then singleCompFam Γ (Classical.choice h) (GrpdSect (grpdExt Γ A) B)
    else GrpdFam.const Γ unitGrpd
  lam {Γ A B} b :=
    if h : Nonempty Γ.Obj then
      cast (congrArg (GrpdSect Γ) (dif_pos h).symm) (singleComp_ofVal (Classical.choice h) b)
    else
      cast (congrArg (GrpdSect Γ) (dif_neg h).symm) (GrpdSect.empty (fun x => h ⟨x⟩) _)
  unlam {Γ A B} f :=
    if h : Nonempty Γ.Obj then
      singleComp_toVal (Classical.choice h) (cast (congrArg (GrpdSect Γ) (dif_pos h)) f)
    else
      GrpdSect.empty (fun (p : (grpdExt Γ A).Obj) => h ⟨p.1⟩) B
  Pi_beta {Γ A B} b := by
    by_cases h : Nonempty Γ.Obj
    · simp only [h, ↓reduceDIte]
      rw [cast_cast_eq', singleComp_toVal_ofVal]
    · simp only [h, ↓reduceDIte]
      exact GrpdSect.subsingleton_of_empty (fun (p : (grpdExt Γ A).Obj) => h ⟨p.1⟩) B _ _
  Pi_eta {Γ A B} f := by
    by_cases h : Nonempty Γ.Obj
    · simp only [h, ↓reduceDIte]
      rw [singleComp_ofVal_toVal, cast_cast_eq]
    · simp only [h]
      exact GrpdSect.subsingleton_of_empty (fun x => h ⟨x⟩) _ _ _
  -- Σ-types via singleCompFam
  Sigma {Γ} A B :=
    if h : Nonempty Γ.Obj then
      singleCompFam Γ (Classical.choice h) (Σ a : GrpdSect Γ A, GrpdSect Γ (B.sub (grpdPairSub (GrpdFun.id Γ) a)))
    else GrpdFam.const Γ unitGrpd
  mkPair {Γ A B} a b :=
    if h : Nonempty Γ.Obj then
      cast (congrArg (GrpdSect Γ) (dif_pos h).symm) (singleComp_ofVal (Classical.choice h) ⟨a, b⟩)
    else
      cast (congrArg (GrpdSect Γ) (dif_neg h).symm) (GrpdSect.empty (fun x => h ⟨x⟩) _)
  fst {Γ A B} p :=
    if h : Nonempty Γ.Obj then
      (singleComp_toVal (Classical.choice h) (cast (congrArg (GrpdSect Γ) (dif_pos h)) p)).1
    else
      GrpdSect.empty (fun x => h ⟨x⟩) A
  snd {Γ A B} p :=
    if h : Nonempty Γ.Obj then
      cast (by simp only [h, ↓reduceDIte]; rfl)
        (singleComp_toVal (Classical.choice h) (cast (congrArg (GrpdSect Γ) (dif_pos h)) p)).2
    else
      GrpdSect.empty (fun x => h ⟨x⟩) _
  Sigma_beta1 {Γ A B} a b := by
    by_cases h : Nonempty Γ.Obj
    · simp only [h, ↓reduceDIte]
      rw [cast_cast_eq', singleComp_toVal_ofVal]
    · simp only [h, ↓reduceDIte]
      exact GrpdSect.subsingleton_of_empty (fun x => h ⟨x⟩) A _ _
  Sigma_beta2 {Γ A B} a b := by
    by_cases h : Nonempty Γ.Obj
    · simp only [h, ↓reduceDIte]
      refine HEq.trans (cast_heq _ _) (sigma_snd_heq ?_)
      simp only [h, ↓reduceDIte]
      rw [cast_cast_eq', singleComp_toVal_ofVal]; rfl
    · simp only [dif_neg h]
      exact GrpdSect.heq_of_empty (fun x => h ⟨x⟩)
        (by congr 2; exact GrpdSect.subsingleton_of_empty (fun x => h ⟨x⟩) _ _ _) _ _
  Sigma_eta {Γ A B} p := by
    by_cases h : Nonempty Γ.Obj
    · simp only [dif_pos h]
      have hpair : (⟨if h' : Nonempty Γ.Obj then
            (singleComp_toVal (Classical.choice h') (cast (congrArg (GrpdSect Γ) (dif_pos h')) p)).1
            else GrpdSect.empty (fun x => h' ⟨x⟩) A,
          cast (by simp only [h, ↓reduceDIte])
            (singleComp_toVal (Classical.choice h) (cast (congrArg (GrpdSect Γ) (dif_pos h)) p)).2⟩ :
          Σ a' : GrpdSect Γ A, GrpdSect Γ (B.sub (grpdPairSub (GrpdFun.id Γ) a'))) =
          singleComp_toVal (Classical.choice h) (cast (congrArg (GrpdSect Γ) (dif_pos h)) p) :=
        Sigma.ext (dif_pos h) (cast_heq _ _)
      rw [hpair, singleComp_ofVal_toVal, cast_cast_eq]
    · simp only [h]
      exact GrpdSect.subsingleton_of_empty (fun x => h ⟨x⟩) _ _ _
  -- Identity types
  IdTy := grpdId
  reflTm := grpdId_refl
  J_elim := grpdId_J
  J_beta := grpdId_J_beta
  -- Natural numbers
  NatTy Γ := GrpdFam.const Γ (discreteGrpd Nat)
  zeroTm Γ := ⟨fun _ => (0 : Nat), fun _ => ⟨rfl⟩, fun _ => HEq.rfl, fun _ _ => HEq.rfl⟩
  succTm n := ⟨fun x => Nat.succ (n.obj x), fun f => ⟨congrArg Nat.succ (n.map f).down⟩, fun _ => HEq.rfl, fun _ _ => HEq.rfl⟩
  natRec {Γ} C z s n :=
    if h : Nonempty Γ.Obj then Nat.rec z (fun _ acc => s acc) (minNatVal h n)
    else z
  natRec_zero {Γ} C z s := by
    by_cases h : Nonempty Γ.Obj
    · rw [dif_pos h, minNatVal_zero]; rfl
    · rw [dif_neg h]
  natRec_succ {Γ} C z s n := by
    by_cases h : Nonempty Γ.Obj
    · rw [dif_pos h, dif_pos h, minNatVal_succ]
    · rw [dif_neg h, dif_neg h]
      exact GrpdSect.subsingleton_of_empty (fun x => h ⟨x⟩) C _ _
  -- Booleans
  BoolTy Γ := GrpdFam.const Γ (discreteGrpd Bool)
  trueTm Γ := ⟨fun _ => true, fun _ => ⟨rfl⟩, fun _ => HEq.rfl, fun _ _ => HEq.rfl⟩
  falseTm Γ := ⟨fun _ => false, fun _ => ⟨rfl⟩, fun _ => HEq.rfl, fun _ _ => HEq.rfl⟩
  true_ne_false h := by
    have := congrArg (fun s => s.obj ()) h
    cases this
  -- Univalent universe U = B(ℤ/2ℤ), El _ = BoolTy
  UTy Γ := GrpdFam.const Γ bZ2Grpd
  ElTy {Γ} _ := GrpdFam.const Γ (discreteGrpd Bool)
  codeBool Γ := ⟨fun _ => (), fun _ => false, fun _ => HEq.rfl, fun _ _ => HEq.rfl⟩
  El_codeBool := {
    toFun := fun x => x
    invFun := fun x => x
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  univalence a b := {
    toFun := fun p =>
      match (p.obj () : Bool) with
      | true => {
        toFun := fun x => ⟨fun u => !(x.obj u), fun f => ⟨congrArg Bool.not (x.map f).down⟩, fun _ => HEq.rfl, fun _ _ => HEq.rfl⟩
        invFun := fun x => ⟨fun u => !(x.obj u), fun f => ⟨congrArg Bool.not (x.map f).down⟩, fun _ => HEq.rfl, fun _ _ => HEq.rfl⟩
        left_inv := fun x => GrpdSect.ext_discrete (fun u => Bool.not_not _)
        right_inv := fun x => GrpdSect.ext_discrete (fun u => Bool.not_not _)
      }
      | false => {
        toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    invFun := fun e =>
      let t : GrpdSect unitGrpd (GrpdFam.const unitGrpd (discreteGrpd Bool)) :=
        ⟨fun _ => true, fun _ => ⟨rfl⟩, fun _ => HEq.rfl, fun _ _ => HEq.rfl⟩
      match ((e.toFun t).obj () : Bool) with
      | true => mkIdU false
      | false => mkIdU true
    left_inv := fun p => by
      refine GrpdSect.ext_grpdId (fun u => ?_)
      cases u
      dsimp only
      cases hp : (p.obj () : Bool) <;> rfl
    right_inv := fun e => by
      let t : GrpdSect unitGrpd (GrpdFam.const unitGrpd (discreteGrpd Bool)) :=
        ⟨fun _ => true, fun _ => ⟨rfl⟩, fun _ => HEq.rfl, fun _ _ => HEq.rfl⟩
      let f : GrpdSect unitGrpd (GrpdFam.const unitGrpd (discreteGrpd Bool)) :=
        ⟨fun _ => false, fun _ => ⟨rfl⟩, fun _ => HEq.rfl, fun _ _ => HEq.rfl⟩
      have htf : ∀ x : GrpdSect unitGrpd (GrpdFam.const unitGrpd (discreteGrpd Bool)), x = t ∨ x = f := by
        intro x
        cases hx : x.obj () with
        | true => left; exact GrpdSect.ext_discrete (fun u => by cases u; exact hx)
        | false => right; exact GrpdSect.ext_discrete (fun u => by cases u; exact hx)
      have hne : t ≠ f := fun h => by have := congrArg (fun s => s.obj ()) h; cases this
      cases het : ((e.toFun t).obj () : Bool) with
      | true =>
        have het_eq : e.toFun t = t := GrpdSect.ext_discrete (fun u => by cases u; exact het)
        have hef_eq : e.toFun f = f := by
          rcases htf (e.toFun f) with h1 | h1
          · exfalso; apply hne
            have := congrArg e.invFun (het_eq.trans h1.symm)
            rw [e.left_inv, e.left_inv] at this; exact this
          · exact h1
        have hin_t : e.invFun t = t := (congrArg e.invFun het_eq).symm.trans (e.left_inv t)
        have hin_f : e.invFun f = f := (congrArg e.invFun hef_eq).symm.trans (e.left_inv f)
        dsimp only
        rw [het]
        dsimp only [mkIdU]
        cases e with | mk toF invF li ri =>
          congr 1
          · funext x; rcases htf x with rfl | rfl
            · exact het_eq.symm
            · exact hef_eq.symm
          · funext x; rcases htf x with rfl | rfl
            · exact hin_t.symm
            · exact hin_f.symm
      | false =>
        have het_eq : e.toFun t = f := GrpdSect.ext_discrete (fun u => by cases u; exact het)
        have hef_eq : e.toFun f = t := by
          rcases htf (e.toFun f) with h1 | h1
          · exact h1
          · exfalso; apply hne
            have := congrArg e.invFun (het_eq.trans h1.symm)
            rw [e.left_inv, e.left_inv] at this; exact this
        have hin_f : e.invFun f = t := (congrArg e.invFun het_eq).symm.trans (e.left_inv t)
        have hin_t : e.invFun t = f := (congrArg e.invFun hef_eq).symm.trans (e.left_inv f)
        dsimp only
        rw [het]
        dsimp only [mkIdU]
        cases e with | mk toF invF li ri =>
          congr 1
          · funext x; rcases htf x with rfl | rfl
            · exact GrpdSect.ext_discrete (fun u => by cases u; exact (congrArg (fun s => s.obj ()) het_eq).symm)
            · exact GrpdSect.ext_discrete (fun u => by cases u; exact (congrArg (fun s => s.obj ()) hef_eq).symm)
          · funext x; rcases htf x with rfl | rfl
            · exact GrpdSect.ext_discrete (fun u => by cases u; exact (congrArg (fun s => s.obj ()) hin_t).symm)
            · exact GrpdSect.ext_discrete (fun u => by cases u; exact (congrArg (fun s => s.obj ()) hin_f).symm)
  }
  not_uip := by
    refine ⟨mkIdU false, mkIdU true, ?_⟩
    intro h
    have := congrArg (fun s => s.obj ()) h
    cases this
  decNat := fun x y =>
    if h : x.obj () = y.obj () then
      isTrue (GrpdSect.ext_discrete (fun u => by cases u; exact h))
    else
      isFalse (fun heq => h (congrArg (fun s => s.obj ()) heq))
  decBool := fun x y =>
    if h : x.obj () = y.obj () then
      isTrue (GrpdSect.ext_discrete (fun u => by cases u; exact h))
    else
      isFalse (fun heq => h (congrArg (fun s => s.obj ()) heq))
  decU := fun x y =>
    isTrue (GrpdSect.ext (fun u => by cases u; rfl) (fun {u v} f => by
      cases u; cases v; cases f
      exact HEq.trans (x.map_id ()) (HEq.symm (y.map_id ()))))
  decIdU := fun _ _ p q =>
    if h : p.obj () = q.obj () then
      isTrue (GrpdSect.ext_grpdId (fun u => by cases u; exact h))
    else
      isFalse (fun heq => h (congrArg (fun s => s.obj ()) heq))
  encU := fun _ => 0
  encU_inj := fun a b _ =>
    GrpdSect.ext (fun u => by cases u; rfl) (fun {u v} f => by
      cases u; cases v; cases f
      exact HEq.trans (a.map_id ()) (HEq.symm (b.map_id ())))
  encIdU := fun p => match (p.obj () : Bool) with | true => 1 | false => 0
  encIdU_inj := fun p q h => by
    have hobj : (p.obj () : Bool) = (q.obj () : Bool) := by
      cases hp : (p.obj () : Bool) <;> cases hq : (q.obj () : Bool) <;>
        simp [hp, hq] at h <;> rfl
    exact GrpdSect.ext_grpdId (fun u => by cases u; exact hobj)

lemma grpdComputableModel_numeral_obj (n : Nat) :
    GrpdSect.obj (grpdComputableModel.numeral n) () = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

lemma grpdComputableModel_numeral_inj {m n : Nat}
    (h : grpdComputableModel.numeral m = grpdComputableModel.numeral n) : m = n := by
  have := congrArg (fun s => GrpdSect.obj s ()) h
  rwa [grpdComputableModel_numeral_obj, grpdComputableModel_numeral_obj] at this

end OMA.P_mo_473393

theorem OMA.solution : type_of% @OMA.S_mo_473393.main := by
  refine ⟨⟨OMA.P_mo_473393.grpdComputableModel⟩, OMA.P_mo_473393.part2_rosser, ?_⟩
  intro E
  let T := OMA.P_mo_473393.canonicalRosser E
  let Holds : OMA.P_mo_473393.grpdComputableModel.Tm OMA.P_mo_473393.grpdComputableModel.emptyCon
      (OMA.P_mo_473393.grpdComputableModel.NatTy OMA.P_mo_473393.grpdComputableModel.emptyCon) → Prop :=
    fun x => ∃ φ, OMA.P_mo_473393.grpdComputableModel.numeral φ = x ∧ T.Provable φ
  refine ⟨OMA.P_mo_473393.grpdComputableModel, Holds, T, ?_, ?_, ?_⟩
  · intro φ h
    rcases h with ⟨⟨φ₁, h1, hp1⟩, ⟨φ₂, h2, hp2⟩⟩
    have e1 := OMA.P_mo_473393.grpdComputableModel_numeral_inj h1
    have e2 := OMA.P_mo_473393.grpdComputableModel_numeral_inj h2
    subst e1; subst e2
    exact T.consistent φ₁ ⟨hp1, hp2⟩
  · intro φ hφ
    exact ⟨φ, rfl, hφ⟩
  · intro e
    exact OMA.P_mo_473393.part2_rosser E T e
