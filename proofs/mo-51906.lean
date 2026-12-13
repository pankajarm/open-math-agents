import OMAStatements.S_mo_51906
import Mathlib
-- Credit: @pankajarm

namespace OMA.X224w8D

open OMA.S_mo_51906

section gen

variable {R : Type} [CommRing R]

theorem m_add_left_cancel (M : RMod R) (a b c : M.carrier) (h : M.add a b = M.add a c) :
    b = c := by
  have h2 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg a), M.add_neg_cancel, M.zero_add,
    M.zero_add] at h2
  exact h2

theorem m_eq_zero_of (M : RMod R) (x : M.carrier) (h : x = M.add x x) : x = M.zero := by
  have : M.add x M.zero = M.add x x := by rw [M.add_zero]; exact h
  exact (m_add_left_cancel M _ _ _ this).symm

theorem hom_zero (M N : RMod R) (g : M.carrier → N.carrier)
    (hg : ∀ a b, g (M.add a b) = N.add (g a) (g b)) : g M.zero = N.zero := by
  apply m_eq_zero_of
  rw [← hg, M.add_zero]

theorem m_smul_zero (M : RMod R) (r : R) : M.smul r M.zero = M.zero :=
  hom_zero M M (M.smul r) (M.smul_add r)

theorem m_neg_unique (M : RMod R) (x y : M.carrier) (h : M.add x y = M.zero) : y = M.neg x := by
  apply m_add_left_cancel M x
  rw [h, M.add_neg_cancel]

theorem hom_neg (M N : RMod R) (g : M.carrier → N.carrier)
    (hg : ∀ a b, g (M.add a b) = N.add (g a) (g b)) (x : M.carrier) :
    g (M.neg x) = N.neg (g x) := by
  apply m_neg_unique
  rw [← hg, M.add_neg_cancel, hom_zero M N g hg]

theorem rearr (M : RMod R) (a b c d : M.carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, M.add_assoc, ← M.add_assoc b, M.add_comm b c, M.add_assoc]

theorem modSum_append (M : RMod R) (l1 l2 : List M.carrier) :
    modSum M (l1 ++ l2) = M.add (modSum M l1) (modSum M l2) := by
  induction l1 with
  | nil => simp [modSum, M.zero_add]
  | cons x t ih => simp only [List.cons_append, modSum, ih, M.add_assoc]

theorem part1 (B : BigradedAlg R) (C : RMod R)
    (π : B.alg.toMod.carrier → C.carrier) (hπ : IsCoreProj B C π) :
      (∀ x y, Decomp11 B x → Decomp11 B y → Decomp11 B (B.alg.toMod.add x y)) ∧
      (∀ r x, Decomp11 B x → Decomp11 B (B.alg.toMod.smul r x)) ∧
      (∀ s1 s2, IsCoreSection B C π s1 → IsCoreSection B C π s2 →
        ∀ c, B.H 1 1 (B.alg.toMod.add (s2 c) (B.alg.toMod.neg (s1 c))) ∧
             Decomp11 B (B.alg.toMod.add (s2 c) (B.alg.toMod.neg (s1 c)))) ∧
      (∀ s d, IsCoreSection B C π s → IsRLinear C B.alg.toMod d →
        (∀ c, B.H 1 1 (d c) ∧ Decomp11 B (d c)) →
        IsCoreSection B C π (fun c => B.alg.toMod.add (s c) (d c))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x y ⟨l1, h1, rfl⟩ ⟨l2, h2, rfl⟩
    refine ⟨l1 ++ l2, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact h1 p h
      · exact h2 p h
    · rw [List.map_append, modSum_append]
  · rintro r x ⟨l, hl, rfl⟩
    refine ⟨l.map (fun p => (B.alg.toMod.smul r p.1, p.2)), ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨B.H_smul _ _ r _ (hl q hq).1, (hl q hq).2⟩
    · clear hl
      induction l with
      | nil => exact m_smul_zero B.alg.toMod r
      | cons p t ih =>
        simp only [List.map_cons, modSum]
        rw [B.alg.toMod.smul_add, ih, B.alg.smul_mul_assoc]
  · intro s1 s2 h1 h2 c
    have hH : B.H 1 1 (B.alg.toMod.add (s2 c) (B.alg.toMod.neg (s1 c))) :=
      B.H_add _ _ _ _ (h2.2.1 c) (B.H_neg _ _ _ (h1.2.1 c))
    refine ⟨hH, (hπ.2 _ hH).mp ?_⟩
    rw [hπ.1.1, hom_neg B.alg.toMod C π hπ.1.1, h1.2.2, h2.2.2, C.add_neg_cancel]
  · intro s d hs hd hdc
    refine ⟨⟨fun a b => ?_, fun r a => ?_⟩, fun c => B.H_add _ _ _ _ (hs.2.1 c) (hdc c).1,
      fun c => ?_⟩
    · simp only
      rw [hs.1.1, hd.1, rearr]
    · simp only
      rw [hs.1.2, hd.2, B.alg.toMod.smul_add]
    · simp only
      rw [hπ.1.1, hs.2.2, (hπ.2 _ (hdc c).1).mpr (hdc c).2, C.add_zero]

theorem part2 (A B C : RMod R) :
      (∀ x y z w, x.1 = y.1 → z.1 = w.1 → x.2.1 = z.2.1 → y.2.1 = w.2.1 →
        hAdd A B C (vAdd A B C x y) (vAdd A B C z w) =
          vAdd A B C (hAdd A B C x z) (hAdd A B C y w)) ∧
      (∀ t s x, biScale A B C t s x = hSmul A B C t (vSmul A B C s x) ∧
                biScale A B C t s x = vSmul A B C s (hSmul A B C t x)) := by
  refine ⟨fun x y z w _ _ _ _ => ?_, fun t s x => ⟨?_, ?_⟩⟩
  · simp only [hAdd, vAdd, rearr]
  · simp only [biScale, hSmul, vSmul, C.mul_smul]
  · simp only [biScale, hSmul, vSmul, ← C.mul_smul, mul_comm]

end gen


section gen2

variable {R : Type} [CommRing R]

theorem part3 (A1 B1 C1 A2 B2 C2 : RMod R)
    (fA : A1.carrier → A2.carrier) (fB : B1.carrier → B2.carrier)
    (F : A1.carrier × B1.carrier × C1.carrier → A2.carrier × B2.carrier × C2.carrier) :
    IsDVBMorph A1 B1 C1 A2 B2 C2 fA fB F ↔
      ∃ d : DVBMorphData A1 B1 C1 A2 B2 C2,
        d.fA = fA ∧ d.fB = fB ∧ (∀ x, F x = evalDVBMorph d x) := by
  constructor
  · rintro ⟨h1, h2, hvz, hva, hvs, hhz, hha, hhs⟩
    let fC : C1.carrier → C2.carrier := fun c => (F (A1.zero, B1.zero, c)).2.2
    let tw : A1.carrier → B1.carrier → C2.carrier := fun a b => (F (a, b, C1.zero)).2.2
    have fA_lin : IsRLinear A1 A2 fA := by
      refine ⟨fun a1 a2 => ?_, fun r a => ?_⟩
      · have := congrArg Prod.fst (hha (a1, B1.zero, C1.zero) (a2, B1.zero, C1.zero) rfl)
        simp only [hAdd, h1] at this
        exact this
      · have := congrArg Prod.fst (hhs r (a, B1.zero, C1.zero))
        simp only [hSmul, h1] at this
        exact this
    have fB_lin : IsRLinear B1 B2 fB := by
      refine ⟨fun b1 b2 => ?_, fun r b => ?_⟩
      · have := congrArg (fun z => z.2.1) (hva (A1.zero, b1, C1.zero) (A1.zero, b2, C1.zero) rfl)
        simp only [vAdd, h2] at this
        exact this
      · have := congrArg (fun z => z.2.1) (hvs r (A1.zero, b, C1.zero))
        simp only [vSmul, h2] at this
        exact this
    have fC_lin : IsRLinear C1 C2 fC := by
      refine ⟨fun c1 c2 => ?_, fun r c => ?_⟩
      · have := congrArg (fun z => z.2.2) (hva (A1.zero, B1.zero, c1) (A1.zero, B1.zero, c2) rfl)
        simp only [vAdd, B1.zero_add] at this
        exact this
      · have := congrArg (fun z => z.2.2) (hvs r (A1.zero, B1.zero, c))
        simp only [vSmul, m_smul_zero] at this
        exact this
    have tw_bilin : IsRBilinear A1 B1 C2 tw := by
      refine ⟨fun a1 a2 b => ?_, fun r a b => ?_, fun a b1 b2 => ?_, fun r a b => ?_⟩
      · have := congrArg (fun z => z.2.2) (hha (a1, b, C1.zero) (a2, b, C1.zero) rfl)
        simp only [hAdd, C1.zero_add] at this
        exact this
      · have := congrArg (fun z => z.2.2) (hhs r (a, b, C1.zero))
        simp only [hSmul, m_smul_zero] at this
        exact this
      · have := congrArg (fun z => z.2.2) (hva (a, b1, C1.zero) (a, b2, C1.zero) rfl)
        simp only [vAdd, C1.zero_add] at this
        exact this
      · have := congrArg (fun z => z.2.2) (hvs r (a, b, C1.zero))
        simp only [vSmul, m_smul_zero] at this
        exact this
    refine ⟨⟨fA, fB, fC, tw, fA_lin, fB_lin, fC_lin, tw_bilin⟩, rfl, rfl, fun x => ?_⟩
    obtain ⟨x1, x2, x3⟩ := x
    have e1 : ((x1, x2, x3) : A1.carrier × B1.carrier × C1.carrier) =
        vAdd A1 B1 C1 (x1, x2, C1.zero) (x1, B1.zero, x3) := by
      simp only [vAdd, B1.add_zero, C1.zero_add]
    have e2 : ((x1, B1.zero, x3) : A1.carrier × B1.carrier × C1.carrier) =
        hAdd A1 B1 C1 (x1, B1.zero, C1.zero) (A1.zero, B1.zero, x3) := by
      simp only [hAdd, A1.add_zero, C1.zero_add]
    have e3 := hvz x1
    simp only [vZero] at e3
    have hx3 : (F (x1, x2, x3)).2.2 = C2.add (fC x3) (tw x1 x2) := by
      rw [e1, hva (x1, x2, C1.zero) (x1, B1.zero, x3) rfl]
      simp only [vAdd]
      rw [e2, hha (x1, B1.zero, C1.zero) (A1.zero, B1.zero, x3) rfl]
      simp only [hAdd, e3, C2.zero_add]
      exact C2.add_comm _ _
    refine Prod.ext (h1 _) (Prod.ext (h2 _) hx3)
  · rintro ⟨d, rfl, rfl, hF⟩
    have hFe : F = evalDVBMorph d := funext hF
    subst hFe
    have fA0 := hom_zero _ _ d.fA d.fA_lin.1
    have fB0 := hom_zero _ _ d.fB d.fB_lin.1
    have fC0 := hom_zero _ _ d.fC d.fC_lin.1
    have tw0 : ∀ a, d.twist a B1.zero = C2.zero := fun a =>
      hom_zero _ _ (d.twist a) (d.twist_bilin.2.2.1 a)
    have tw0' : ∀ b, d.twist A1.zero b = C2.zero := fun b =>
      hom_zero _ _ (fun a => d.twist a b) (fun a1 a2 => d.twist_bilin.1 a1 a2 b)
    refine ⟨fun x => rfl, fun x => rfl, fun a => ?_, fun x y hxy => ?_, fun r x => ?_,
      fun b => ?_, fun x y hxy => ?_, fun r x => ?_⟩
    · simp only [evalDVBMorph, vZero, fB0, fC0, tw0, C2.add_zero]
    · obtain ⟨x1, x2, x3⟩ := x
      obtain ⟨y1, y2, y3⟩ := y
      simp only at hxy
      subst hxy
      simp only [evalDVBMorph, vAdd, d.fB_lin.1, d.fC_lin.1, d.twist_bilin.2.2.1, rearr]
    · simp only [evalDVBMorph, vSmul, d.fB_lin.2, d.fC_lin.2, d.twist_bilin.2.2.2, C2.smul_add]
    · simp only [evalDVBMorph, hZero, fA0, fC0, tw0', C2.add_zero]
    · obtain ⟨x1, x2, x3⟩ := x
      obtain ⟨y1, y2, y3⟩ := y
      simp only at hxy
      subst hxy
      simp only [evalDVBMorph, hAdd, d.fA_lin.1, d.fC_lin.1, d.twist_bilin.1, rearr]
    · simp only [evalDVBMorph, hSmul, d.fA_lin.2, d.fC_lin.2, d.twist_bilin.2.1, C2.smul_add]

theorem part4 (A1 B1 C1 A2 B2 C2 A3 B3 C3 : RMod R)
    (f : DVBMorphData A1 B1 C1 A2 B2 C2) (g : DVBMorphData A2 B2 C2 A3 B3 C3) x :
    evalDVBMorph (compDVBMorph g f) x = evalDVBMorph g (evalDVBMorph f x) := by
  simp only [evalDVBMorph, compDVBMorph, g.fC_lin.1, C3.add_assoc]

theorem part6 (MA MB MC : RMod R)
    (PA : MA.carrier → MA.carrier) (PB : MB.carrier → MB.carrier) (PC : MC.carrier → MC.carrier)
    (_hA : IsRLinear MA MA PA) (_hB : IsRLinear MB MB PB) (hC : IsRLinear MC MC PC)
    (_ : ∀ a, PA (PA a) = PA a) (_ : ∀ b, PB (PB b) = PB b) (_ : ∀ c, PC (PC c) = PC c)
    (d : DVBMorphData MA MB MC MA MB MC)
    (h1 : ∀ a, PA (d.fA a) = d.fA (PA a))
    (h2 : ∀ b, PB (d.fB b) = d.fB (PB b))
    (h3 : ∀ c, PC (d.fC c) = d.fC (PC c))
    (h4 : ∀ a b, PC (d.twist a b) = d.twist (PA a) (PB b))
    (x : MA.carrier × MB.carrier × MC.carrier) (hx1 : PA x.1 = x.1) (hx2 : PB x.2.1 = x.2.1)
    (hx3 : PC x.2.2 = x.2.2) :
      PA (evalDVBMorph d x).1 = (evalDVBMorph d x).1 ∧
      PB (evalDVBMorph d x).2.1 = (evalDVBMorph d x).2.1 ∧
      PC (evalDVBMorph d x).2.2 = (evalDVBMorph d x).2.2 := by
  simp only [evalDVBMorph]
  refine ⟨by rw [h1, hx1], by rw [h2, hx2], ?_⟩
  rw [hC.1, h3, h4, hx1, hx2, hx3]

end gen2

structure V5 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

theorem V5.ext' {u v : V5} (h1 : u.a = v.a) (h2 : u.b = v.b) (h3 : u.c = v.c) (h4 : u.d = v.d)
    (h5 : u.e = v.e) : u = v := by
  cases u; cases v; simp_all

def vmod : RMod ℤ where
  carrier := V5
  zero := ⟨0, 0, 0, 0, 0⟩
  add u v := ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d, u.e + v.e⟩
  neg u := ⟨-u.a, -u.b, -u.c, -u.d, -u.e⟩
  smul r u := ⟨r * u.a, r * u.b, r * u.c, r * u.d, r * u.e⟩
  add_assoc _ _ _ := V5.ext' (by ring) (by ring) (by ring) (by ring) (by ring)
  add_comm _ _ := V5.ext' (by ring) (by ring) (by ring) (by ring) (by ring)
  zero_add _ := V5.ext' (by ring) (by ring) (by ring) (by ring) (by ring)
  add_zero _ := V5.ext' (by ring) (by ring) (by ring) (by ring) (by ring)
  add_neg_cancel _ := V5.ext' (by ring) (by ring) (by ring) (by ring) (by ring)
  smul_add _ _ _ := V5.ext' (by ring) (by ring) (by ring) (by ring) (by ring)
  add_smul _ _ _ := V5.ext' (by ring) (by ring) (by ring) (by ring) (by ring)
  mul_smul _ _ _ := V5.ext' (by ring) (by ring) (by ring) (by ring) (by ring)
  one_smul _ := V5.ext' (by ring) (by ring) (by ring) (by ring) (by ring)

def vmul (u v : V5) : V5 :=
  ⟨u.a * v.a, u.a * v.b + u.b * v.a, u.a * v.c + u.c * v.a, u.a * v.d + u.d * v.a,
    u.a * v.e + u.e * v.a + u.b * v.c + u.c * v.b⟩

def valg : CAlg ℤ where
  toMod := vmod
  one := (⟨1, 0, 0, 0, 0⟩ : V5)
  mul := vmul
  mul_assoc _ _ _ := V5.ext' (by simp only [vmul]; ring) (by simp only [vmul]; ring)
    (by simp only [vmul]; ring) (by simp only [vmul]; ring) (by simp only [vmul]; ring)
  mul_comm _ _ := V5.ext' (by simp only [vmul]; ring) (by simp only [vmul]; ring)
    (by simp only [vmul]; ring) (by simp only [vmul]; ring) (by simp only [vmul]; ring)
  one_mul _ := V5.ext' (by simp only [vmul]; ring) (by simp only [vmul]; ring)
    (by simp only [vmul]; ring) (by simp only [vmul]; ring) (by simp only [vmul]; ring)
  left_distrib _ _ _ := V5.ext' (by simp only [vmul, vmod]; ring) (by simp only [vmul, vmod]; ring)
    (by simp only [vmul, vmod]; ring) (by simp only [vmul, vmod]; ring)
    (by simp only [vmul, vmod]; ring)
  smul_mul_assoc _ _ _ := V5.ext' (by simp only [vmul, vmod]; ring)
    (by simp only [vmul, vmod]; ring) (by simp only [vmul, vmod]; ring)
    (by simp only [vmul, vmod]; ring) (by simp only [vmul, vmod]; ring)

def vE1 (u : V5) : V5 := ⟨0, u.b, 0, u.d, u.e⟩
def vE2 (u : V5) : V5 := ⟨0, 0, u.c, u.d, u.e⟩

theorem vE1_der : IsAlgDer valg vE1 :=
  ⟨⟨fun _ _ => V5.ext' (by simp [vE1, valg, vmod]) (by simp [vE1, valg, vmod])
      (by simp [vE1, valg, vmod]) (by simp [vE1, valg, vmod]) (by simp [vE1, valg, vmod]),
    fun _ _ => V5.ext' (by simp [vE1, valg, vmod]) (by simp [vE1, valg, vmod])
      (by simp [vE1, valg, vmod]) (by simp [vE1, valg, vmod]) (by simp [vE1, valg, vmod])⟩,
   fun _ _ => V5.ext' (by simp [vE1, valg, vmod, vmul]) (by simp [vE1, valg, vmod, vmul]; ring)
      (by simp [vE1, valg, vmod, vmul]) (by simp [vE1, valg, vmod, vmul]; ring)
      (by simp [vE1, valg, vmod, vmul]; ring)⟩

theorem vE2_der : IsAlgDer valg vE2 :=
  ⟨⟨fun _ _ => V5.ext' (by simp [vE2, valg, vmod]) (by simp [vE2, valg, vmod])
      (by simp [vE2, valg, vmod]) (by simp [vE2, valg, vmod]) (by simp [vE2, valg, vmod]),
    fun _ _ => V5.ext' (by simp [vE2, valg, vmod]) (by simp [vE2, valg, vmod])
      (by simp [vE2, valg, vmod]) (by simp [vE2, valg, vmod]) (by simp [vE2, valg, vmod])⟩,
   fun _ _ => V5.ext' (by simp [vE2, valg, vmod, vmul]) (by simp [vE2, valg, vmod, vmul])
      (by simp [vE2, valg, vmod, vmul]; ring) (by simp [vE2, valg, vmod, vmul]; ring)
      (by simp [vE2, valg, vmod, vmul]; ring)⟩

def vH (p q : ℕ) (u : V5) : Prop := vE1 u = vmod.smul (p : ℤ) u ∧ vE2 u = vmod.smul (q : ℤ) u

theorem vH_mul (p1 q1 p2 q2 : ℕ) (x y : V5) (hx : vH p1 q1 x) (hy : vH p2 q2 y) :
    vH (p1 + p2) (q1 + q2) (vmul x y) := by
  constructor
  · have h := vE1_der.2 x y
    change vE1 (vmul x y) = vmod.add (vmul (vE1 x) y) (vmul x (vE1 y)) at h
    rw [h, hx.1, hy.1]
    apply V5.ext' <;> simp [vmod, vmul] <;> ring
  · have h := vE2_der.2 x y
    change vE2 (vmul x y) = vmod.add (vmul (vE2 x) y) (vmul x (vE2 y)) at h
    rw [h, hx.2, hy.2]
    apply V5.ext' <;> simp [vmod, vmul] <;> ring

def vB : BigradedAlg ℤ where
  alg := valg
  E1 := vE1
  E2 := vE2
  H := vH
  E1_der := vE1_der
  E2_der := vE2_der
  E1_E2_comm _ := rfl
  H_zero p q := ⟨V5.ext' (by simp [vE1, vmod, valg]) (by simp [vE1, vmod, valg])
      (by simp [vE1, vmod, valg]) (by simp [vE1, vmod, valg]) (by simp [vE1, vmod, valg]),
    V5.ext' (by simp [vE2, vmod, valg]) (by simp [vE2, vmod, valg]) (by simp [vE2, vmod, valg])
      (by simp [vE2, vmod, valg]) (by simp [vE2, vmod, valg])⟩
  H_add p q x y hx hy := by
    obtain ⟨h1, h1'⟩ := hx
    obtain ⟨h2, h2'⟩ := hy
    simp only [vH, vE1, vE2, vmod, valg, V5.mk.injEq] at *
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    first
    | linear_combination h1.1 + h2.1
    | linear_combination h1.2.1 + h2.2.1
    | linear_combination h1.2.2.1 + h2.2.2.1
    | linear_combination h1.2.2.2.1 + h2.2.2.2.1
    | linear_combination h1.2.2.2.2 + h2.2.2.2.2
    | linear_combination h1'.1 + h2'.1
    | linear_combination h1'.2.1 + h2'.2.1
    | linear_combination h1'.2.2.1 + h2'.2.2.1
    | linear_combination h1'.2.2.2.1 + h2'.2.2.2.1
    | linear_combination h1'.2.2.2.2 + h2'.2.2.2.2
  H_neg p q x hx := by
    obtain ⟨h1, h1'⟩ := hx
    simp only [vH, vE1, vE2, vmod, valg, V5.mk.injEq] at *
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    first
    | linear_combination -h1.1
    | linear_combination -h1.2.1
    | linear_combination -h1.2.2.1
    | linear_combination -h1.2.2.2.1
    | linear_combination -h1.2.2.2.2
    | linear_combination -h1'.1
    | linear_combination -h1'.2.1
    | linear_combination -h1'.2.2.1
    | linear_combination -h1'.2.2.2.1
    | linear_combination -h1'.2.2.2.2
  H_smul p q r x hx := by
    obtain ⟨h1, h1'⟩ := hx
    simp only [vH, vE1, vE2, vmod, valg, V5.mk.injEq] at *
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    first
    | linear_combination r * h1.1
    | linear_combination r * h1.2.1
    | linear_combination r * h1.2.2.1
    | linear_combination r * h1.2.2.2.1
    | linear_combination r * h1.2.2.2.2
    | linear_combination r * h1'.1
    | linear_combination r * h1'.2.1
    | linear_combination r * h1'.2.2.1
    | linear_combination r * h1'.2.2.2.1
    | linear_combination r * h1'.2.2.2.2
  H_one := ⟨V5.ext' (by simp [vE1, vmod, valg]) (by simp [vE1, vmod, valg])
      (by simp [vE1, vmod, valg]) (by simp [vE1, vmod, valg]) (by simp [vE1, vmod, valg]),
    V5.ext' (by simp [vE2, vmod, valg]) (by simp [vE2, vmod, valg]) (by simp [vE2, vmod, valg])
      (by simp [vE2, vmod, valg]) (by simp [vE2, vmod, valg])⟩
  H_mul := vH_mul
  H_E1 _ _ _ h := h.1
  H_E2 _ _ _ h := h.2

theorem h10_a (x : V5) (h : vH 1 0 x) : x.a = 0 := by
  have := congrArg V5.a h.1
  simp [vE1, vmod] at this
  linarith

theorem h01_a (x : V5) (h : vH 0 1 x) : x.a = 0 := by
  have := congrArg V5.a h.2
  simp [vE2, vmod] at this
  linarith

theorem decomp_d (l : List (V5 × V5)) (hl : ∀ p ∈ l, vB.H 1 0 p.1 ∧ vB.H 0 1 p.2) :
    (show V5 from modSum vB.alg.toMod (l.map (fun p => vB.alg.mul p.1 p.2))).d = 0 := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    have hp := hl p (List.mem_cons_self ..)
    have ht : ∀ q ∈ t, vB.H 1 0 q.1 ∧ vB.H 0 1 q.2 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have e1 := h10_a p.1 hp.1
    have e2 := h01_a p.2 hp.2
    have := ih ht
    simp only [List.map_cons, modSum]
    show (p.1.a * p.2.d + p.1.d * p.2.a) + _ = 0
    rw [e1, e2]
    simp only [zero_mul, mul_zero, add_zero, zero_add]
    exact this

theorem witness :
    ∃ (B : BigradedAlg Int) (π : B.alg.toMod.carrier → Int) (s0 s1 : Int → B.alg.toMod.carrier),
      IsCoreProj B intMod π ∧
      IsCoreSection B intMod π s0 ∧
      IsCoreSection B intMod π s1 ∧
      s1 1 ≠ s0 1 ∧
      Decomp11 B (B.alg.toMod.add (s1 1) (B.alg.toMod.neg (s0 1))) := by
  refine ⟨vB, fun u => V5.d u, fun n => (⟨0, 0, 0, n, 0⟩ : V5),
    fun n => (⟨0, 0, 0, n, n⟩ : V5), ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩,
    ⟨⟨fun a b => ?_, fun r a => ?_⟩, fun c => ?_, fun c => rfl⟩,
    ⟨⟨fun a b => ?_, fun r a => ?_⟩, fun c => ?_, fun c => rfl⟩, ?_, ?_⟩
  · intro x hx
    constructor
    · intro h0
      have ea := congrArg V5.a hx.1
      have ec := congrArg V5.c hx.1
      have eb := congrArg V5.b hx.2
      simp [vE1, vE2, vmod] at ea ec eb
      change x.d = 0 at h0
      refine ⟨[((⟨0, x.e, 0, 0, 0⟩ : V5), (⟨0, 0, 1, 0, 0⟩ : V5))], ?_, ?_⟩
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          apply V5.ext' <;> simp [vE1, vE2, vmod]
      · apply V5.ext' <;> simp [modSum, vB, valg, vmod, vmul] <;> linarith
    · rintro ⟨l, hl, rfl⟩
      exact decomp_d l hl
  · apply V5.ext' <;> simp [vB, valg, vmod, intMod]
  · apply V5.ext' <;> simp [vB, valg, vmod, intMod]
  · refine ⟨?_, ?_⟩ <;> apply V5.ext' <;> simp [vE1, vE2, vmod] <;> exact (Int.one_mul c).symm
  · apply V5.ext' <;> simp [vB, valg, vmod, intMod]
  · apply V5.ext' <;> simp [vB, valg, vmod, intMod]
  · refine ⟨?_, ?_⟩ <;> apply V5.ext' <;> simp [vE1, vE2, vmod] <;> exact (Int.one_mul c).symm
  · intro h
    have := congrArg V5.e h
    simp at this
  · refine ⟨[((⟨0, 1, 0, 0, 0⟩ : V5), (⟨0, 0, 1, 0, 0⟩ : V5))], ?_, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        apply V5.ext' <;> simp [vE1, vE2, vmod]
    · apply V5.ext' <;> simp [modSum, vB, valg, vmod, vmul]

end OMA.X224w8D

theorem OMA.solution : type_of% @OMA.S_mo_51906.main :=
  ⟨fun _ _ B C π hπ => OMA.X224w8D.part1 B C π hπ, fun _ _ A B C => OMA.X224w8D.part2 A B C,
    fun _ _ => OMA.X224w8D.part3, fun _ _ => OMA.X224w8D.part4, OMA.X224w8D.witness,
    fun _ _ => OMA.X224w8D.part6⟩
