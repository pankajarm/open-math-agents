import OMAStatements.S_mo_244709
import Mathlib

namespace W21mo244709

open OMA.S_mo_244709

section basics
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

def toRH (f : CRingHom A B) : A →+* B where
  toFun := f.toFun
  map_one' := f.map_one
  map_mul' := f.map_mul
  map_zero' := by
    have h := f.map_add 0 0
    rw [add_zero] at h
    linear_combination -h
  map_add' := f.map_add

lemma toFun_eq (f : CRingHom A B) (x : A) : f.toFun x = toRH f x := rfl

@[simp] lemma toRH_two (f : CRingHom A B) : toRH f 2 = 2 := by
  rw [show (2:A) = 1 + 1 from one_add_one_eq_two.symm, map_add, map_one]; norm_num

lemma witt2_ext {R : Type} {x y : Witt2 R} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) : x = y := by
  cases x; cases y; simp only at h0 h1; subst h0; subst h1; rfl

lemma crh_ext {f g : CRingHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  obtain ⟨f1, _, _, _⟩ := f
  obtain ⟨g1, _, _, _⟩ := g
  have : f1 = g1 := funext h
  subst this; rfl

lemma algHom_ext {sB : CRingHom A B} {sC : CRingHom A C} {f g : OMA.S_mo_244709.AlgHom sB sC}
    (h : ∀ x, f.hom.toFun x = g.hom.toFun x) : f = g := by
  obtain ⟨f1, _⟩ := f
  obtain ⟨g1, _⟩ := g
  have : f1 = g1 := crh_ext h
  subst this; rfl

lemma w2hom_ext {f g : Witt2Hom A C} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  obtain ⟨f1, _, _, _⟩ := f
  obtain ⟨g1, _, _, _⟩ := g
  have : f1 = g1 := funext h
  subst this; rfl

lemma w2alg_ext {sB : CRingHom A B} {α : Witt2Hom A C} {f g : Witt2AlgHom sB α}
    (h : ∀ x, f.hom.toFun x = g.hom.toFun x) : f = g := by
  obtain ⟨f1, _⟩ := f
  obtain ⟨g1, _⟩ := g
  have : f1 = g1 := w2hom_ext h
  subst this; rfl

lemma w2hom_zero (β : Witt2Hom A C) : β.toFun (witt2Zero A) = 0 := by
  have h := β.map_add (witt2Zero A) (witt2Zero A)
  have e : witt2Add (witt2Zero A) (witt2Zero A) = witt2Zero A := by
    apply witt2_ext <;> simp [witt2Add, witt2Zero]
  rw [e] at h
  linear_combination -h

lemma wmap_add (f : CRingHom A B) (x y : Witt2 A) :
    witt2Map f (witt2Add x y) = witt2Add (witt2Map f x) (witt2Map f y) := by
  apply witt2_ext <;> simp [witt2Map, witt2Add, toFun_eq]

lemma wmap_mul (f : CRingHom A B) (x y : Witt2 A) :
    witt2Map f (witt2Mul x y) = witt2Mul (witt2Map f x) (witt2Map f y) := by
  apply witt2_ext <;> simp [witt2Map, witt2Mul, toFun_eq]

lemma wmap_one (f : CRingHom A B) : witt2Map f (witt2One A) = witt2One B := by
  apply witt2_ext <;> simp [witt2Map, witt2One, toFun_eq]

lemma ghost_add (x y : Witt2 A) :
    witt2Ghost1 (witt2Add x y) = witt2Ghost1 x + witt2Ghost1 y := by
  simp only [witt2Ghost1, witt2Add]; ring

lemma ghost_mul (x y : Witt2 A) :
    witt2Ghost1 (witt2Mul x y) = witt2Ghost1 x * witt2Ghost1 y := by
  simp only [witt2Ghost1, witt2Mul]; ring

lemma ghost_map (f : CRingHom A B) (x : Witt2 A) :
    witt2Ghost1 (witt2Map f x) = f.toFun (witt2Ghost1 x) := by
  simp [witt2Ghost1, witt2Map, toFun_eq]

end basics

section halves
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

lemma diag_one (u : A) : witt2Diag u 1 = witt2One A := by
  apply witt2_ext <;> simp [witt2Diag, witt2One]

lemma diag_add (u : A) (h : 2 * u = 1) (a b : A) :
    witt2Diag u (a + b) = witt2Add (witt2Diag u a) (witt2Diag u b) := by
  apply witt2_ext
  · simp [witt2Diag, witt2Add]
  · simp only [witt2Diag, witt2Add]; linear_combination (-(a*b)) * h

lemma diag_mul (u : A) (h : 2 * u = 1) (a b : A) :
    witt2Diag u (a * b) = witt2Mul (witt2Diag u a) (witt2Diag u b) := by
  apply witt2_ext
  · simp [witt2Diag, witt2Mul]
  · simp only [witt2Diag, witt2Mul]
    linear_combination (-(u*(a - a*a)*(b - b*b))) * h

lemma idem_sum (u : A) : witt2Add (witt2Idem0 u) (witt2Idem1 u) = witt2One A := by
  apply witt2_ext <;> simp [witt2Add, witt2Idem0, witt2Idem1, witt2One]

lemma idem0_sq (u : A) (h : 2 * u = 1) : witt2Mul (witt2Idem0 u) (witt2Idem0 u) = witt2Idem0 u := by
  apply witt2_ext
  · simp [witt2Mul, witt2Idem0]
  · simp only [witt2Mul, witt2Idem0]; linear_combination u * h

lemma idem1_sq (u : A) (h : 2 * u = 1) : witt2Mul (witt2Idem1 u) (witt2Idem1 u) = witt2Idem1 u := by
  apply witt2_ext
  · simp [witt2Mul, witt2Idem1]
  · simp only [witt2Mul, witt2Idem1]; linear_combination u * h

lemma idem01 (u : A) (h : 2 * u = 1) : witt2Mul (witt2Idem0 u) (witt2Idem1 u) = witt2Zero A := by
  apply witt2_ext
  · simp [witt2Mul, witt2Idem0, witt2Idem1, witt2Zero]
  · simp only [witt2Mul, witt2Idem0, witt2Idem1, witt2Zero]; linear_combination (-u) * h

lemma recon (u : A) (h : 2 * u = 1) (x : Witt2 A) :
    witt2Add (witt2Mul (witt2Idem0 u) (witt2Diag u x.c0))
      (witt2Mul (witt2Idem1 u) (witt2Diag u (witt2Ghost1 x))) = x := by
  apply witt2_ext
  · simp [witt2Add, witt2Mul, witt2Idem0, witt2Idem1, witt2Diag]
  · simp only [witt2Add, witt2Mul, witt2Idem0, witt2Idem1, witt2Diag, witt2Ghost1]
    linear_combination (x.c1 + u*(((x.c0*x.c0 + 2*x.c1) - (x.c0*x.c0 + 2*x.c1)*(x.c0*x.c0 + 2*x.c1))
      - (x.c0 - x.c0*x.c0))) * h

lemma ghost_diag (u : A) (h : 2 * u = 1) (b : A) : witt2Ghost1 (witt2Diag u b) = b := by
  simp only [witt2Ghost1, witt2Diag]; linear_combination (b - b*b) * h

lemma map_diag (f : CRingHom A B) (u a : A) :
    witt2Map f (witt2Diag u a) = witt2Diag (f.toFun u) (f.toFun a) := by
  apply witt2_ext <;> simp [witt2Map, witt2Diag, toFun_eq]

lemma map_idem0 (f : CRingHom A B) (u : A) : witt2Map f (witt2Idem0 u) = witt2Idem0 (f.toFun u) := by
  apply witt2_ext <;> simp [witt2Map, witt2Idem0, toFun_eq]

lemma map_idem1 (f : CRingHom A B) (u : A) : witt2Map f (witt2Idem1 u) = witt2Idem1 (f.toFun u) := by
  apply witt2_ext <;> simp [witt2Map, witt2Idem1, toFun_eq]

def diagHom (β : Witt2Hom A C) (v : A) (hv : 2 * v = 1) : CRingHom A C where
  toFun a := β.toFun (witt2Diag v a)
  map_one := by rw [diag_one]; exact β.map_one
  map_add a b := by rw [diag_add v hv, β.map_add]
  map_mul a b := by rw [diag_mul v hv, β.map_mul]

end halves

section prod2
variable {A C : Type} [CommRing A] [CommRing C]

def fstC (A : Type) [CommRing A] : CRingHom (Prod2 A) A :=
  ⟨fun p => p.fst, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def sndC (A : Type) [CommRing A] : CRingHom (Prod2 A) A :=
  ⟨fun p => p.snd, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma prod2_ext {x y : Prod2 A} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

@[simp] lemma p_add_fst (x y : Prod2 A) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma p_mul_fst (x y : Prod2 A) : (x * y).fst = x.fst * y.fst := rfl
@[simp] lemma p_sub_fst (x y : Prod2 A) : (x - y).fst = x.fst - y.fst := map_sub (toRH (fstC A)) x y
@[simp] lemma p_one_fst : (1 : Prod2 A).fst = 1 := rfl
@[simp] lemma p_zero_fst : (0 : Prod2 A).fst = 0 := rfl
@[simp] lemma p_two_fst : (2 : Prod2 A).fst = 2 := map_ofNat (toRH (fstC A)) 2
@[simp] lemma p_add_snd (x y : Prod2 A) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma p_mul_snd (x y : Prod2 A) : (x * y).snd = x.snd * y.snd := rfl
@[simp] lemma p_sub_snd (x y : Prod2 A) : (x - y).snd = x.snd - y.snd := map_sub (toRH (sndC A)) x y
@[simp] lemma p_one_snd : (1 : Prod2 A).snd = 1 := rfl
@[simp] lemma p_zero_snd : (0 : Prod2 A).snd = 0 := rfl
@[simp] lemma p_two_snd : (2 : Prod2 A).snd = 2 := map_ofNat (toRH (sndC A)) 2

def EE (A : Type) [CommRing A] : Witt2 (Prod2 A) := ⟨⟨1, 0⟩, ⟨0, 0⟩⟩
def EE' (A : Type) [CommRing A] : Witt2 (Prod2 A) := ⟨⟨0, 1⟩, ⟨0, 0⟩⟩

lemma EE_idem : witt2Mul (EE A) (EE A) = EE A := by
  apply witt2_ext <;> apply prod2_ext <;> simp [witt2Mul, EE]

lemma EE'_idem : witt2Mul (EE' A) (EE' A) = EE' A := by
  apply witt2_ext <;> apply prod2_ext <;> simp [witt2Mul, EE']

lemma decomp (w : Witt2 (Prod2 A)) :
    witt2Add (witt2Mul (EE A) (witt2Map (prod2Diag A) (witt2Map (fstC A) w)))
      (witt2Mul (EE' A) (witt2Map (prod2Diag A) (witt2Map (sndC A) w))) = w := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩ := w
  apply witt2_ext <;> apply prod2_ext <;>
    simp [witt2Add, witt2Mul, witt2Map, EE, EE', prod2Diag, fstC, sndC] <;> ring

lemma fst_diag (x : Witt2 A) : witt2Map (fstC A) (witt2Map (prod2Diag A) x) = x := by
  cases x; rfl

lemma snd_diag (x : Witt2 A) : witt2Map (sndC A) (witt2Map (prod2Diag A) x) = x := by
  cases x; rfl

lemma idem_unique {Cbar : Type} [CommRing Cbar] (q : CRingHom C Cbar)
    (sq : ∀ c d : C, q.toFun c = 0 → q.toFun d = 0 → c * d = 0)
    {f1 f2 : C} (h1 : f1 * f1 = f1) (h2 : f2 * f2 = f2) (hq : q.toFun f1 = q.toFun f2) :
    f1 = f2 := by
  have hd : q.toFun (f1 - f2) = 0 := by
    rw [toFun_eq, map_sub, ← toFun_eq, ← toFun_eq, hq, sub_self]
  have hd2 : (f1 - f2) * (f1 - f2) = 0 := sq _ _ hd hd
  linear_combination (f1 - f2) * hd2 - (f1 + 1 - 3*f2) * h1 - (3*f1 - f2 - 1) * h2

lemma mix_mul (ε X Y X' Y' : C) (h : ε * ε = ε) :
    ε * (X * X') + (1 - ε) * (Y * Y') = (ε * X + (1 - ε) * Y) * (ε * X' + (1 - ε) * Y') := by
  linear_combination (-(X*X' - X*Y' - Y*X' + Y*Y')) * h

lemma part2i (A : Type) [CommRing A] : IsWitt2FormallyEtale (prod2Diag A) := by
  intro C Cbar _ _ α sCbar red ψ
  have hcomm : ∀ a, toRH ψ.hom (toRH (prod2Diag A) a) = toRH sCbar a := ψ.commutes
  set e : Cbar := ψ.hom.toFun ⟨1, 0⟩ with he_def
  have he : e * e = e := by
    rw [he_def, ← ψ.hom.map_mul]
    congr 1
    apply prod2_ext <;> simp
  obtain ⟨c, hc⟩ := red.q_surj e
  have hd : red.q.toFun (c * c - c) = 0 := by
    rw [toFun_eq, map_sub, map_mul, ← toFun_eq, hc, he, sub_self]
  have hd2 := red.sq_zero _ _ hd hd
  set ε : C := 3 * c * c - 2 * c * c * c with hε_def
  have hεε : ε * ε = ε := by
    rw [hε_def]; linear_combination (-(3 - 2*c)*(2*c+1)) * hd2
  have hqε : red.q.toFun ε = e := by
    rw [hε_def, toFun_eq]
    simp only [map_sub, map_mul, map_ofNat]
    rw [← toFun_eq, hc]
    linear_combination (1 - 2*e) * he
  have hψ : ∀ p : Prod2 A,
      ψ.hom.toFun p = sCbar.toFun p.fst * e + sCbar.toFun p.snd * (1 - e) := by
    intro p
    have hp : p = (prod2Diag A).toFun p.fst * ⟨1, 0⟩ + (prod2Diag A).toFun p.snd * (1 - ⟨1, 0⟩) := by
      apply prod2_ext <;> simp [prod2Diag]
    conv_lhs => rw [hp]
    rw [he_def]
    simp only [toFun_eq, map_add, map_mul, map_sub, map_one, hcomm]
  let Φ : Witt2Hom (Prod2 A) C :=
    { toFun := fun w => ε * α.toFun (witt2Map (fstC A) w) + (1 - ε) * α.toFun (witt2Map (sndC A) w)
      map_one := by
        show ε * α.toFun (witt2Map (fstC A) (witt2One (Prod2 A))) +
          (1 - ε) * α.toFun (witt2Map (sndC A) (witt2One (Prod2 A))) = 1
        rw [wmap_one, wmap_one, α.map_one]; ring
      map_add := fun x y => by
        show ε * α.toFun (witt2Map (fstC A) (witt2Add x y)) +
          (1 - ε) * α.toFun (witt2Map (sndC A) (witt2Add x y)) =
          (ε * α.toFun (witt2Map (fstC A) x) + (1 - ε) * α.toFun (witt2Map (sndC A) x)) +
          (ε * α.toFun (witt2Map (fstC A) y) + (1 - ε) * α.toFun (witt2Map (sndC A) y))
        rw [wmap_add, wmap_add, α.map_add, α.map_add]; ring
      map_mul := fun x y => by
        show ε * α.toFun (witt2Map (fstC A) (witt2Mul x y)) +
          (1 - ε) * α.toFun (witt2Map (sndC A) (witt2Mul x y)) =
          (ε * α.toFun (witt2Map (fstC A) x) + (1 - ε) * α.toFun (witt2Map (sndC A) x)) *
          (ε * α.toFun (witt2Map (fstC A) y) + (1 - ε) * α.toFun (witt2Map (sndC A) y))
        rw [wmap_mul, wmap_mul, α.map_mul, α.map_mul]
        exact mix_mul _ _ _ _ _ hεε }
  let φ : Witt2AlgHom (prod2Diag A) α :=
    { hom := Φ
      commutes := fun x => by
        show ε * α.toFun (witt2Map (fstC A) (witt2Map (prod2Diag A) x)) +
          (1 - ε) * α.toFun (witt2Map (sndC A) (witt2Map (prod2Diag A) x)) = α.toFun x
        rw [fst_diag, snd_diag]; ring }
  refine ⟨⟨φ, fun x => ?_⟩, ?_⟩
  · show red.q.toFun (ε * α.toFun (witt2Map (fstC A) x) +
      (1 - ε) * α.toFun (witt2Map (sndC A) x)) = ψ.hom.toFun x.c0
    rw [hψ]
    have h1 := red.q_compat (witt2Map (fstC A) x)
    have h2 := red.q_compat (witt2Map (sndC A) x)
    simp only [toFun_eq] at h1 h2 hqε ⊢
    simp only [map_add, map_mul, map_sub, map_one, h1, h2, hqε]
    show e * toRH sCbar x.c0.fst + (1 - e) * toRH sCbar x.c0.snd =
      toRH sCbar x.c0.fst * e + toRH sCbar x.c0.snd * (1 - e)
    ring
  · intro φ₁ φ₂ h₁ h₂
    have key : ∀ φ' : Witt2AlgHom (prod2Diag A) α,
        (∀ x, red.q.toFun (φ'.hom.toFun x) = ψ.hom.toFun (witt2Trunc x)) →
        (φ'.hom.toFun (EE A) * φ'.hom.toFun (EE A) = φ'.hom.toFun (EE A) ∧
          red.q.toFun (φ'.hom.toFun (EE A)) = ψ.hom.toFun ⟨1, 0⟩) ∧
        (φ'.hom.toFun (EE' A) * φ'.hom.toFun (EE' A) = φ'.hom.toFun (EE' A) ∧
          red.q.toFun (φ'.hom.toFun (EE' A)) = ψ.hom.toFun ⟨0, 1⟩) := by
      intro φ' hφ'
      refine ⟨⟨?_, hφ' (EE A)⟩, ⟨?_, hφ' (EE' A)⟩⟩
      · rw [← φ'.hom.map_mul, EE_idem]
      · rw [← φ'.hom.map_mul, EE'_idem]
    obtain ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ := key φ₁ h₁
    obtain ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ := key φ₂ h₂
    have k1 := idem_unique red.q red.sq_zero a1 a2 (by rw [b1, b2])
    have k2 := idem_unique red.q red.sq_zero c1 c2 (by rw [d1, d2])
    apply w2alg_ext
    intro w
    rw [← decomp w]
    rw [φ₁.hom.map_add, φ₁.hom.map_mul, φ₁.hom.map_mul, φ₂.hom.map_add, φ₂.hom.map_mul,
      φ₂.hom.map_mul, φ₁.commutes, φ₁.commutes, φ₂.commutes, φ₂.commutes, k1, k2]

end prod2

end W21mo244709

open OMA.S_mo_244709 W21mo244709 in
theorem OMA.solution : type_of% @OMA.S_mo_244709.main := by
  refine ⟨fun A _ => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> apply witt2_ext <;>
      simp only [witt2Add, witt2Mul, witt2Zero, witt2One, witt2Neg] <;> ring
  · intro B _ f
    exact ⟨wmap_one f, wmap_add f, wmap_mul f⟩
  · intro x y
    exact ⟨rfl, rfl, ghost_add x y, ghost_mul x y⟩
  · intro x
    exact ⟨fun h => ⟨x.c1, witt2_ext h.symm rfl⟩, fun ⟨a, ha⟩ => by subst ha; rfl⟩
  · intro h2 a b
    apply witt2_ext
    · simp [witt2Mul, witt2Versch, witt2Zero]
    · simp only [witt2Mul, witt2Versch, witt2Zero]
      linear_combination (a*b) * h2
  · intro A _ _
    refine ⟨part2i A, ?_⟩
    intro B C Cbar _ _ _ sB α sCbar red hFE hV
    have hsplit : ∀ x : Witt2 B, x = witt2Add ⟨x.c0, 0⟩ (witt2Versch x.c1) := by
      intro x; apply witt2_ext <;> simp [witt2Add, witt2Versch]
    let toR : Witt2AlgHom sB α → OMA.S_mo_244709.AlgHom sB sCbar := fun φ =>
      { hom :=
          { toFun := fun b => red.q.toFun (φ.hom.toFun ⟨b, 0⟩)
            map_one := by
              show red.q.toFun (φ.hom.toFun (witt2One B)) = 1
              rw [φ.hom.map_one, red.q.map_one]
            map_add := fun b b' => by
              show red.q.toFun (φ.hom.toFun ⟨b + b', 0⟩) =
                red.q.toFun (φ.hom.toFun ⟨b, 0⟩) + red.q.toFun (φ.hom.toFun ⟨b', 0⟩)
              have k := φ.hom.map_add ⟨b, 0⟩ ⟨b', 0⟩
              have e1 : witt2Add (⟨b, 0⟩ : Witt2 B) ⟨b', 0⟩ =
                  witt2Add ⟨b + b', 0⟩ (witt2Versch (-(b * b'))) := by
                apply witt2_ext <;> simp [witt2Add, witt2Versch]
              rw [e1, φ.hom.map_add] at k
              have hv := hV φ (-(b * b'))
              rw [← red.q.map_add, ← k, red.q.map_add, hv, add_zero]
            map_mul := fun b b' => by
              show red.q.toFun (φ.hom.toFun ⟨b * b', 0⟩) =
                red.q.toFun (φ.hom.toFun ⟨b, 0⟩) * red.q.toFun (φ.hom.toFun ⟨b', 0⟩)
              rw [← red.q.map_mul, ← φ.hom.map_mul]
              congr 2
              apply witt2_ext <;> simp [witt2Mul] }
        commutes := fun a => by
          show red.q.toFun (φ.hom.toFun ⟨sB.toFun a, 0⟩) = sCbar.toFun a
          have e : (⟨sB.toFun a, 0⟩ : Witt2 B) = witt2Map sB ⟨a, 0⟩ := by
            apply witt2_ext
            · rfl
            · simp [witt2Map, toFun_eq]
          rw [e, φ.commutes, red.q_compat]
          rfl }
    have hlift : ∀ φ : Witt2AlgHom sB α, ∀ x : Witt2 B,
        red.q.toFun (φ.hom.toFun x) = (toR φ).hom.toFun (witt2Trunc x) := by
      intro φ x
      show red.q.toFun (φ.hom.toFun x) = red.q.toFun (φ.hom.toFun ⟨x.c0, 0⟩)
      conv_lhs => rw [hsplit x]
      rw [φ.hom.map_add, red.q.map_add, hV φ x.c1, add_zero]
    refine ⟨toR, fun φ b => rfl, ?_, ?_⟩
    · intro ψ
      obtain ⟨⟨φ, hφ⟩, _⟩ := hFE C Cbar α sCbar red ψ
      refine ⟨φ, algHom_ext fun b => ?_⟩
      exact hφ ⟨b, 0⟩
    · intro φ₁ φ₂ heq
      apply (hFE C Cbar α sCbar red (toR φ₁)).2 φ₁ φ₂
      · exact hlift φ₁
      · intro x; rw [hlift φ₂ x, heq]
  · intro A _ u h
    refine ⟨?_, ?_, ?_⟩
    · intro x
      apply witt2_ext
      · rfl
      · simp only [witt2GhostInv, witt2Trunc, witt2Ghost1]
        linear_combination x.c1 * h
    · intro x y
      refine ⟨rfl, ?_⟩
      simp only [witt2GhostInv, witt2Ghost1]
      linear_combination (y - x*x) * h
    · intro B C _ _ sB α
      have hB : 2 * sB.toFun u = 1 := by
        have := congrArg (toRH sB) h
        simp only [map_mul, map_ofNat, map_one] at this
        exact this
      let Δs : CRingHom A C := diagHom α u h
      let E0 := α.toFun (witt2Idem0 u)
      let E1 := α.toFun (witt2Idem1 u)
      have hsum : E0 + E1 = 1 := by
        show α.toFun (witt2Idem0 u) + α.toFun (witt2Idem1 u) = 1
        rw [← α.map_add, idem_sum, α.map_one]
      have h00 : E0 * E0 = E0 := by
        show α.toFun (witt2Idem0 u) * α.toFun (witt2Idem0 u) = α.toFun (witt2Idem0 u)
        rw [← α.map_mul, idem0_sq u h]
      have h11 : E1 * E1 = E1 := by
        show α.toFun (witt2Idem1 u) * α.toFun (witt2Idem1 u) = α.toFun (witt2Idem1 u)
        rw [← α.map_mul, idem1_sq u h]
      have h01 : E0 * E1 = 0 := by
        show α.toFun (witt2Idem0 u) * α.toFun (witt2Idem1 u) = 0
        rw [← α.map_mul, idem01 u h, w2hom_zero]
      let adjTo : Witt2AlgHom sB α → OMA.S_mo_244709.AlgHom sB Δs := fun φ =>
        { hom := diagHom φ.hom (sB.toFun u) hB
          commutes := fun a => by
            show φ.hom.toFun (witt2Diag (sB.toFun u) (sB.toFun a)) = α.toFun (witt2Diag u a)
            rw [← map_diag sB u a, φ.commutes] }
      let adjFrom : OMA.S_mo_244709.AlgHom sB Δs → Witt2AlgHom sB α := fun ψ =>
        { hom :=
            { toFun := fun x => E0 * ψ.hom.toFun (witt2Trunc x) + E1 * ψ.hom.toFun (witt2Ghost1 x)
              map_one := by
                show E0 * ψ.hom.toFun 1 + E1 * ψ.hom.toFun (witt2Ghost1 (witt2One B)) = 1
                have : witt2Ghost1 (witt2One B) = 1 := by simp [witt2Ghost1, witt2One]
                rw [this, ψ.hom.map_one, mul_one, mul_one, hsum]
              map_add := fun x y => by
                show E0 * ψ.hom.toFun (x.c0 + y.c0) + E1 * ψ.hom.toFun (witt2Ghost1 (witt2Add x y)) =
                  (E0 * ψ.hom.toFun x.c0 + E1 * ψ.hom.toFun (witt2Ghost1 x)) +
                  (E0 * ψ.hom.toFun y.c0 + E1 * ψ.hom.toFun (witt2Ghost1 y))
                rw [ghost_add, ψ.hom.map_add, ψ.hom.map_add]; ring
              map_mul := fun x y => by
                show E0 * ψ.hom.toFun (x.c0 * y.c0) + E1 * ψ.hom.toFun (witt2Ghost1 (witt2Mul x y)) =
                  (E0 * ψ.hom.toFun x.c0 + E1 * ψ.hom.toFun (witt2Ghost1 x)) *
                  (E0 * ψ.hom.toFun y.c0 + E1 * ψ.hom.toFun (witt2Ghost1 y))
                rw [ghost_mul, ψ.hom.map_mul, ψ.hom.map_mul]
                linear_combination (-(ψ.hom.toFun x.c0 * ψ.hom.toFun y.c0)) * h00 +
                  (-(ψ.hom.toFun (witt2Ghost1 x) * ψ.hom.toFun (witt2Ghost1 y))) * h11 +
                  (-(ψ.hom.toFun x.c0 * ψ.hom.toFun (witt2Ghost1 y) +
                    ψ.hom.toFun (witt2Ghost1 x) * ψ.hom.toFun y.c0)) * h01 }
          commutes := fun x => by
            show E0 * ψ.hom.toFun (sB.toFun x.c0) + E1 * ψ.hom.toFun (witt2Ghost1 (witt2Map sB x)) =
              α.toFun x
            rw [ghost_map, ψ.commutes, ψ.commutes]
            show α.toFun (witt2Idem0 u) * α.toFun (witt2Diag u x.c0) +
              α.toFun (witt2Idem1 u) * α.toFun (witt2Diag u (witt2Ghost1 x)) = α.toFun x
            rw [← α.map_mul, ← α.map_mul, ← α.map_add, recon u h x] }
      refine ⟨Δs, adjTo, adjFrom, fun a => rfl, fun φ b => rfl, fun ψ x => rfl, ?_, ?_⟩
      · intro φ
        apply w2alg_ext
        intro x
        show α.toFun (witt2Idem0 u) * φ.hom.toFun (witt2Diag (sB.toFun u) x.c0) +
          α.toFun (witt2Idem1 u) * φ.hom.toFun (witt2Diag (sB.toFun u) (witt2Ghost1 x)) =
          φ.hom.toFun x
        rw [← φ.commutes (witt2Idem0 u), ← φ.commutes (witt2Idem1 u), map_idem0, map_idem1,
          ← φ.hom.map_mul, ← φ.hom.map_mul, ← φ.hom.map_add, recon (sB.toFun u) hB x]
      · intro ψ
        apply algHom_ext
        intro b
        show E0 * ψ.hom.toFun (witt2Diag (sB.toFun u) b).c0 +
          E1 * ψ.hom.toFun (witt2Ghost1 (witt2Diag (sB.toFun u) b)) = ψ.hom.toFun b
        rw [ghost_diag (sB.toFun u) hB b]
        show E0 * ψ.hom.toFun b + E1 * ψ.hom.toFun b = ψ.hom.toFun b
        rw [← add_mul, hsum, one_mul]
