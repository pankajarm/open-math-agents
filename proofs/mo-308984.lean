import OMAStatements.S_mo_308984
import Mathlib

namespace W223
open OMA.S_mo_308984 OMA.S_mo_308984.FactorSystem
open scoped commutatorElement

universe u v w

section
variable {G : Type u} {A : Type v} [Group G] [CommGroup A]

def mk (D : FactorSystem G A) (g : G) (a : A) : D.Total := ((g, a) : G × A)
def c1 (D : FactorSystem G A) (x : D.Total) : G := Prod.fst (α := G) (β := A) x
def c2 (D : FactorSystem G A) (x : D.Total) : A := Prod.snd (α := G) (β := A) x

@[simp] lemma c1_mk (D : FactorSystem G A) (g : G) (a : A) : c1 D (mk D g a) = g := rfl
@[simp] lemma c2_mk (D : FactorSystem G A) (g : G) (a : A) : c2 D (mk D g a) = a := rfl
@[simp] lemma mk_c (D : FactorSystem G A) (x : D.Total) : mk D (c1 D x) (c2 D x) = x := rfl
lemma ext' (D : FactorSystem G A) {x y : D.Total} (h1 : c1 D x = c1 D y) (h2 : c2 D x = c2 D y) :
    x = y := Prod.ext h1 h2
lemma mk_mul (D : FactorSystem G A) (g h : G) (a b : A) :
    mk D g a * mk D h b = mk D (g * D.act a h * D.factor a b) (a * b) := rfl
lemma mk_one (D : FactorSystem G A) : (1 : D.Total) = mk D 1 1 := rfl
lemma mul_c1 (D : FactorSystem G A) (x y : D.Total) :
    c1 D (x * y) = c1 D x * D.act (c2 D x) (c1 D y) * D.factor (c2 D x) (c2 D y) := rfl
lemma mul_c2 (D : FactorSystem G A) (x y : D.Total) : c2 D (x * y) = c2 D x * c2 D y := rfl
@[simp] lemma act_one' (D : FactorSystem G A) (x : G) : D.act 1 x = x := by
  rw [D.act_one]; rfl

def iota (D : FactorSystem G A) : G →* D.Total where
  toFun g := mk D g 1
  map_one' := rfl
  map_mul' g h := by rw [mk_mul]; simp [D.factor_one_left]

def proj (D : FactorSystem G A) : D.Total →* A where
  toFun x := c2 D x
  map_one' := rfl
  map_mul' _ _ := rfl

lemma iota_apply (D : FactorSystem G A) (g : G) : iota D g = mk D g 1 := rfl

lemma iota_inj (D : FactorSystem G A) : Function.Injective (iota D) := by
  intro g h e; have := congrArg (c1 D) e; simpa [iota_apply] using this

lemma mk_split (D : FactorSystem G A) (g : G) (a : A) : mk D g a = iota D g * mk D 1 a := by
  rw [iota_apply, mk_mul]; simp [D.factor_one_left]

lemma mul_inv_of_c2 (D : FactorSystem G A) (Z W : D.Total) (h : c2 D Z = c2 D W) :
    Z * W⁻¹ = iota D (c1 D Z * (c1 D W)⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul]
  rw [← mk_c D W, iota_apply, mk_mul]
  apply ext' D
  · simp [D.factor_one_left]
  · simp [h]

lemma comm_eq (D : FactorSystem G A) (X Y : D.Total) :
    ⁅X, Y⁆ = iota D (c1 D (X * Y) * (c1 D (Y * X))⁻¹) := by
  rw [commutatorElement_def, ← mul_inv_of_c2 D (X * Y) (Y * X)]
  · group
  · rw [mul_c2, mul_c2, mul_comm]

lemma commutator_eq (D : FactorSystem G A) :
    commutator D.Total = (Subgroup.closure D.commutatorValues).map (iota D) := by
  rw [commutator_eq_closure, MonoidHom.map_closure]
  congr 1
  ext X
  constructor
  · rintro ⟨Y, Z, rfl⟩
    refine ⟨_, ⟨c1 D Y, c1 D Z, c2 D Y, c2 D Z, rfl⟩, ?_⟩
    rw [comm_eq]; rfl
  · rintro ⟨v, ⟨g, h, a, b, rfl⟩, rfl⟩
    exact ⟨mk D g a, mk D h b, by rw [comm_eq]; rfl⟩

lemma commutator_eq_range (D : FactorSystem G A) (hD : D.Generates) :
    commutator D.Total = (iota D).range := by
  rw [commutator_eq, hD, ← MonoidHom.range_eq_map]

lemma mem_comm_iff (D : FactorSystem G A) (hD : D.Generates) (X : D.Total) :
    X ∈ commutator D.Total ↔ c2 D X = 1 := by
  rw [commutator_eq_range D hD]
  constructor
  · rintro ⟨g, rfl⟩; rfl
  · intro h; exact ⟨c1 D X, by rw [iota_apply, ← h]; rfl⟩

lemma map_comm_of_surj {P Q : Type*} [Group P] [Group Q] (f : P →* Q)
    (hf : Function.Surjective f) : (commutator P).map f = commutator Q := by
  rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf]; rfl

lemma mem_comm_map {P Q : Type*} [Group P] [Group Q] (f : P ≃* Q) {x : P}
    (hx : x ∈ commutator P) : f x ∈ commutator Q := by
  rw [← map_comm_of_surj f.toMonoidHom f.surjective]
  exact ⟨x, hx, rfl⟩


lemma part3 (D : FactorSystem G A) : Finite D.Total ↔ Finite G ∧ Finite A := by
  show Finite (G × A) ↔ _
  constructor
  · intro h
    exact ⟨Finite.of_surjective (Prod.fst : G × A → G) (fun g => ⟨(g, 1), rfl⟩),
      Finite.of_surjective (Prod.snd : G × A → A) (fun a => ⟨(1, a), rfl⟩)⟩
  · rintro ⟨_, _⟩; infer_instance

lemma part1_back {H : Type*} [Group H] (D : FactorSystem G A) (hD : D.Generates)
    (Ψ : D.Total ≃* H) : Nonempty (G ≃* commutator H) := by
  have hinj : Function.Injective (Ψ.toMonoidHom.comp (iota D)) :=
    Ψ.injective.comp (iota_inj D)
  have heq : (Ψ.toMonoidHom.comp (iota D)).range = commutator H := by
    rw [← map_comm_of_surj Ψ.toMonoidHom Ψ.surjective, commutator_eq_range D hD,
      MonoidHom.range_comp]
  exact ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr heq)⟩

section two
variable {B : Type w} [CommGroup B]

lemma part2_back (D : FactorSystem G A) (E : FactorSystem G B) (hR : D.Related E) :
    Nonempty (D.Total ≃* E.Total) := by
  obtain ⟨f, q, t, ht1, htw, hfac⟩ := hR
  let Φ : D.Total →* E.Total :=
    { toFun := fun X => mk E (f (c1 D X) * t (c2 D X)) (q (c2 D X))
      map_one' := by
        rw [mk_one]; simp only [c1_mk, c2_mk, map_one, ht1, mul_one]; rfl
      map_mul' := by
        intro X Y
        rw [mk_mul]
        apply ext' E
        · simp only [c1_mk, mul_c1, mul_c2]
          calc f (c1 D X * D.act (c2 D X) (c1 D Y) * D.factor (c2 D X) (c2 D Y)) *
                t (c2 D X * c2 D Y)
              = f (c1 D X) * f (D.act (c2 D X) (c1 D Y)) *
                (f (D.factor (c2 D X) (c2 D Y)) * t (c2 D X * c2 D Y)) := by
                simp only [map_mul, mul_assoc]
            _ = f (c1 D X) * f (D.act (c2 D X) (c1 D Y)) *
                (t (c2 D X) * E.act (q (c2 D X)) (t (c2 D Y)) *
                  E.factor (q (c2 D X)) (q (c2 D Y))) := by rw [hfac]
            _ = f (c1 D X) * (f (D.act (c2 D X) (c1 D Y)) * t (c2 D X)) *
                E.act (q (c2 D X)) (t (c2 D Y)) * E.factor (q (c2 D X)) (q (c2 D Y)) := by
                simp only [mul_assoc]
            _ = f (c1 D X) * (t (c2 D X) * E.act (q (c2 D X)) (f (c1 D Y))) *
                E.act (q (c2 D X)) (t (c2 D Y)) * E.factor (q (c2 D X)) (q (c2 D Y)) := by
                rw [htw]
            _ = _ := by simp only [map_mul, mul_assoc]
        · simp only [c2_mk, mul_c2, map_mul] }
  have hinj : Function.Injective Φ := by
    intro X Y h
    have h2 : q (c2 D X) = q (c2 D Y) := congrArg (c2 E) h
    have h2' : c2 D X = c2 D Y := q.injective h2
    have h1 : f (c1 D X) * t (c2 D X) = f (c1 D Y) * t (c2 D Y) := congrArg (c1 E) h
    rw [h2', mul_left_inj] at h1
    exact ext' D (f.injective h1) h2'
  have hsurj : Function.Surjective Φ := by
    intro Y
    refine ⟨mk D (f.symm (c1 E Y * (t (q.symm (c2 E Y)))⁻¹)) (q.symm (c2 E Y)), ?_⟩
    apply ext' E
    · show f (f.symm _) * _ = _
      simp
    · show q (q.symm _) = _
      simp
  exact ⟨MulEquiv.ofBijective Φ ⟨hinj, hsurj⟩⟩

lemma part2_fwd (D : FactorSystem G A) (E : FactorSystem G B) (hD : D.Generates)
    (hE : E.Generates) (Ψ : D.Total ≃* E.Total) : D.Related E := by
  have hc : ∀ X, c2 D X = 1 → c2 E (Ψ X) = 1 := fun X hX =>
    (mem_comm_iff E hE _).1 (mem_comm_map Ψ ((mem_comm_iff D hD X).2 hX))
  have hc' : ∀ Y, c2 E Y = 1 → c2 D (Ψ.symm Y) = 1 := fun Y hY =>
    (mem_comm_iff D hD _).1 (mem_comm_map Ψ.symm ((mem_comm_iff E hE Y).2 hY))
  have key : ∀ g, Ψ (iota D g) = iota E (c1 E (Ψ (iota D g))) := fun g =>
    ext' E rfl (hc _ rfl)
  let fH : G →* G :=
    { toFun := fun g => c1 E (Ψ (iota D g))
      map_one' := by simp only [map_one]; rfl
      map_mul' := by
        intro g h
        simp only [map_mul]
        rw [key g, key h, ← map_mul]; rfl }
  have fH_apply : ∀ g, fH g = c1 E (Ψ (iota D g)) := fun _ => rfl
  have hfinj : Function.Injective fH := by
    intro g h e
    apply iota_inj D
    apply Ψ.injective
    rw [key g, key h]
    exact congrArg (iota E) e
  have hfsurj : Function.Surjective fH := by
    intro y
    have h2 := hc' (iota E y) rfl
    refine ⟨c1 D (Ψ.symm (iota E y)), ?_⟩
    have : iota D (c1 D (Ψ.symm (iota E y))) = Ψ.symm (iota E y) := ext' D rfl h2.symm
    rw [fH_apply, this, MulEquiv.apply_symm_apply]; rfl
  let f : G ≃* G := MulEquiv.ofBijective fH ⟨hfinj, hfsurj⟩
  have f_apply : ∀ g, f g = c1 E (Ψ (iota D g)) := fun _ => rfl
  have hq : ∀ X, c2 E (Ψ X) = c2 E (Ψ (mk D 1 (c2 D X))) := by
    intro X
    conv_lhs => rw [← mk_c D X, mk_split, map_mul, mul_c2, hc _ rfl, one_mul]
  let qH : A →* B :=
    { toFun := fun a => c2 E (Ψ (mk D 1 a))
      map_one' := by rw [← mk_one, map_one]; rfl
      map_mul' := by
        intro a b
        show c2 E (Ψ (mk D 1 (a * b))) = c2 E (Ψ (mk D 1 a)) * c2 E (Ψ (mk D 1 b))
        rw [← mul_c2, ← map_mul, hq (mk D 1 a * mk D 1 b)]; rfl }
  have qH_apply : ∀ a, qH a = c2 E (Ψ (mk D 1 a)) := fun _ => rfl
  have hqinj : Function.Injective qH := by
    intro a b e
    have h1 : c2 E (Ψ (mk D 1 a * (mk D 1 b)⁻¹)) = 1 := by
      have : proj E (Ψ (mk D 1 a * (mk D 1 b)⁻¹)) = qH a * (qH b)⁻¹ := by
        rw [map_mul, map_inv, map_mul, map_inv]; rfl
      rw [e, mul_inv_cancel] at this
      exact this
    have h2 := hc' _ h1
    rw [MulEquiv.symm_apply_apply] at h2
    have h3 : proj D (mk D 1 a * (mk D 1 b)⁻¹) = 1 := h2
    rw [map_mul, map_inv, mul_inv_eq_one] at h3
    exact h3
  have hqsurj : Function.Surjective qH := by
    intro b
    refine ⟨c2 D (Ψ.symm (mk E 1 b)), ?_⟩
    rw [qH_apply, ← hq, MulEquiv.apply_symm_apply]; rfl
  let q : A ≃* B := MulEquiv.ofBijective qH ⟨hqinj, hqsurj⟩
  have q_apply : ∀ a, q a = c2 E (Ψ (mk D 1 a)) := fun _ => rfl
  let t : A → G := fun a => c1 E (Ψ (mk D 1 a))
  have hPsi : ∀ a, Ψ (mk D 1 a) = mk E (t a) (q a) := fun a => rfl
  have hk : ∀ g, Ψ (iota D g) = mk E (f g) 1 := fun g => key g
  refine ⟨f, q, t, ?_, ?_, ?_⟩
  · show c1 E (Ψ (mk D 1 1)) = 1
    rw [← mk_one, map_one]; rfl
  · intro a x
    have e1 : mk D 1 a * iota D x = iota D (D.act a x) * mk D 1 a := by
      rw [iota_apply, iota_apply, mk_mul, mk_mul]
      apply ext' D
      · simp [D.factor_one_left, D.factor_one_right]
      · simp
    have e2 := congrArg (fun X => c1 E (Ψ X)) e1
    simp only [map_mul] at e2
    rw [hPsi, hk, hk, mk_mul, mk_mul] at e2
    simp only [c1_mk, E.factor_one_left, E.factor_one_right, act_one', mul_one, one_mul] at e2
    exact e2.symm
  · intro a b
    have e1 : mk D 1 a * mk D 1 b = iota D (D.factor a b) * mk D 1 (a * b) := by
      rw [iota_apply, mk_mul, mk_mul]
      apply ext' D
      · simp [D.factor_one_left]
      · simp
    have e2 := congrArg (fun X => c1 E (Ψ X)) e1
    simp only [map_mul] at e2
    rw [hPsi, hPsi, hPsi, hk, mk_mul, mk_mul] at e2
    simp only [c1_mk, E.factor_one_left, act_one', mul_one] at e2
    exact e2.symm

end two


lemma part1_fwd {H : Type v} [Group H] (e : G ≃* commutator H) :
    ∃ (A : Type v) (aGroup : CommGroup A), letI := aGroup
      ∃ D : FactorSystem G A, D.Generates ∧ Nonempty (D.Total ≃* H) := by
  classical
  let π : H →* Abelianization H := Abelianization.of
  have hπ : Function.Surjective π := fun a =>
    QuotientGroup.induction_on a (fun h => ⟨h, rfl⟩)
  have hm : ∀ h, π h = 1 → h ∈ commutator H := by
    intro h hh
    rw [← Abelianization.ker_of]; exact hh
  have hm' : ∀ h, h ∈ commutator H → π h = 1 := by
    intro h hh
    rw [← Abelianization.ker_of] at hh; exact hh
  let s : Abelianization H → H := fun a => if a = 1 then 1 else Function.surjInv hπ a
  have hs : ∀ a, π (s a) = a := by
    intro a
    by_cases ha : a = 1
    · simp only [s, ha, if_true, map_one]
    · simp only [s, ha, if_false]; exact Function.surjInv_eq hπ a
  have hs1 : s 1 = 1 := by simp [s]
  have hfm : ∀ a b, s a * s b * (s (a * b))⁻¹ ∈ commutator H := fun a b =>
    hm _ (by simp only [map_mul, map_inv, hs, mul_inv_cancel])
  let act : Abelianization H → MulAut G := fun a =>
    e.trans ((MulAut.conjNormal (s a)).trans e.symm)
  have act_apply : ∀ a x, (e (act a x) : H) = s a * e x * (s a)⁻¹ := by
    intro a x
    simp [act, MulAut.conjNormal_apply]
  let fac : Abelianization H → Abelianization H → G := fun a b => e.symm ⟨_, hfm a b⟩
  have fac_apply : ∀ a b, (e (fac a b) : H) = s a * s b * (s (a * b))⁻¹ := by
    intro a b; simp [fac]
  have inj : ∀ x y : G, (e x : H) = e y → x = y := fun x y h =>
    e.injective (Subtype.ext h)
  let D : FactorSystem G (Abelianization H) :=
    { act := act
      factor := fac
      act_one := by
        ext x
        apply inj
        rw [act_apply, hs1]; simp
      factor_one_left := by
        intro a; apply inj; rw [fac_apply, hs1]; simp
      factor_one_right := by
        intro a; apply inj; rw [fac_apply, hs1]; simp
      twist := by
        intro a b x
        apply inj
        simp only [MulMemClass.coe_mul, map_mul, act_apply, fac_apply]
        group
      cocycle := by
        intro a b c
        apply inj
        simp only [MulMemClass.coe_mul, map_mul, act_apply, fac_apply]
        rw [mul_assoc a b c]
        group }
  let Φ : D.Total →* H :=
    { toFun := fun X => (e (c1 D X) : H) * s (c2 D X)
      map_one' := by
        show (e 1 : H) * s 1 = 1
        rw [map_one, hs1]; simp
      map_mul' := by
        intro X Y
        rw [mul_c1, mul_c2]
        show (e (c1 D X * act (c2 D X) (c1 D Y) * fac (c2 D X) (c2 D Y)) : H) *
          s (c2 D X * c2 D Y) = _
        simp only [MulMemClass.coe_mul, map_mul, act_apply, fac_apply]
        group }
  have Φ_apply : ∀ X, Φ X = (e (c1 D X) : H) * s (c2 D X) := fun _ => rfl
  have hΦinj : Function.Injective Φ := by
    intro X Y h
    rw [Φ_apply, Φ_apply] at h
    have h2 : c2 D X = c2 D Y := by
      have := congrArg π h
      simp only [map_mul, hs, hm' _ (e _).2, one_mul] at this
      exact this
    rw [h2, mul_left_inj] at h
    exact ext' D (inj _ _ h) h2
  have hΦsurj : Function.Surjective Φ := by
    intro h
    have hmem : h * (s (π h))⁻¹ ∈ commutator H :=
      hm _ (by simp only [map_mul, map_inv, hs, mul_inv_cancel])
    refine ⟨mk D (e.symm ⟨_, hmem⟩) (π h), ?_⟩
    rw [Φ_apply]
    simp
  let Ψ : D.Total ≃* H := MulEquiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩
  refine ⟨Abelianization H, inferInstance, D, ?_, ⟨Ψ⟩⟩
  -- Generates
  have hcomp : Φ.comp (iota D) = (commutator H).subtype.comp e.toMonoidHom := by
    ext g
    show (e (c1 D (iota D g)) : H) * s (c2 D (iota D g)) = (e g : H)
    rw [iota_apply, c1_mk, c2_mk, hs1, mul_one]
  have h1 : (Subgroup.closure D.commutatorValues).map (Φ.comp (iota D)) = commutator H := by
    rw [← Subgroup.map_map, ← commutator_eq, map_comm_of_surj Φ hΦsurj]
  have h2 : (⊤ : Subgroup G).map (Φ.comp (iota D)) = commutator H := by
    rw [hcomp]
    ext x
    constructor
    · rintro ⟨g, -, rfl⟩; exact (e g).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, trivial, by simp⟩
  have hinj : Function.Injective (Φ.comp (iota D)) := hΦinj.comp (iota_inj D)
  exact Subgroup.map_injective hinj (h1.trans h2.symm)

end
end W223

theorem OMA.solution : type_of% @OMA.S_mo_308984.main := by
  intro G _
  refine ⟨fun H _ => ⟨fun ⟨e⟩ => W223.part1_fwd e, ?_⟩, fun A B _ _ D E hD hE =>
    ⟨fun ⟨Ψ⟩ => W223.part2_fwd D E hD hE Ψ, W223.part2_back D E⟩, fun A _ D => W223.part3 D⟩
  rintro ⟨A, aG, hrest⟩
  obtain ⟨D, hD, ⟨Ψ⟩⟩ := hrest
  exact W223.part1_back D hD Ψ
