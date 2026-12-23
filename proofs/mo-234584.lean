import OMAStatements.S_mo_234584
import Mathlib
namespace OMA_H_O
open scoped Manifold ContDiff Topology Topology.Homotopy
open OMA.S_mo_234584
noncomputable section

section gen
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

lemma ev_cont (x : M) : Continuous (fun f : Diff I M => f x) := by
  rw [continuous_def]
  intro U hU
  have hS : IsOpen[orderTop I M 0] {f : M → M | Set.MapsTo f {x} U} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨{x}, U, isCompact_singleton, hU, rfl⟩
  have h2 : IsOpen[⨅ k, orderTop I M k] {f : M → M | Set.MapsTo f {x} U} :=
    (iInf_le (fun k => orderTop I M k) 0) _ hS
  refine ⟨_, h2, ?_⟩
  ext f
  simp [Set.MapsTo]

def evC (x : M) : C(Diff I M, M) := ⟨fun f => f x, ev_cont I x⟩

def evL {n : ℕ} (x : M) (p : GenLoop (Fin (n+1)) (Diff I M) (base I M)) :
    GenLoop (Fin (n+1)) M x :=
  ⟨(evC I x).comp p.1, fun y hy => by
    change (p.1 y) x = x
    rw [p.2 y hy]; rfl⟩

def ph0 (n : ℕ) (x : M) : π_ (n+1) (Diff I M) (base I M) → π_ (n+1) M x :=
  Quotient.map (evL I x) (fun _ _ h => Nonempty.map (fun F => F.compContinuousMap (evC I x)) h)

lemma ph0_mul (n : ℕ) (x : M) (a b : π_ (n+1) (Diff I M) (base I M)) :
    ph0 I n x (a * b) = ph0 I n x a * ph0 I n x b := by
  induction a using Quotient.inductionOn with | _ p =>
  induction b using Quotient.inductionOn with | _ q =>
  have h1 := HomotopyGroup.mul_spec (i := (0 : Fin (n+1))) (p := p) (q := q)
  have h2 := HomotopyGroup.mul_spec (i := (0 : Fin (n+1))) (p := evL I x p) (q := evL I x q)
  refine (congrArg (ph0 I n x) h1).trans (Eq.trans ?_ h2.symm)
  change (Quotient.mk _ (evL I x (GenLoop.transAt 0 q p)) : HomotopyGroup _ _ _) = Quotient.mk _ _
  congr 1
  ext t
  change (if (t 0 : ℝ) ≤ 1/2 then _ else _ : Diff I M) x = if (t 0 : ℝ) ≤ 1/2 then _ else _
  split_ifs <;> rfl

lemma part1 (x : M) (n : ℕ) :
    ∃ φ : π_ (n+1) (Diff I M) (base I M) →* π_ (n+1) M x, Evaluates I x n φ :=
  ⟨MonoidHom.mk' (ph0 I n x) (ph0_mul I n x), fun p => ⟨evL I x p, fun _ => rfl, rfl⟩⟩
end gen

lemma param (k : ℕ) : ∀ {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (F : ℝ × M → M),
    ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ F →
    Continuous[inferInstance, orderTop I M k] (fun t : ℝ => fun y : M => F (t, y)) := by
  induction k with
  | zero =>
    intro E H _ _ _ I M _ _ _ F hF
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨K, U, hK, hU, rfl⟩
    exact (ContinuousMap.isOpen_setOf_mapsTo hK hU).preimage
      (ContinuousMap.curry ⟨F, hF.continuous⟩).continuous
  | succ k ih =>
    intro E H _ _ _ I M _ _ _ F hF
    refine continuous_induced_rng.2 ?_
    have hz : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ).tangent ∞
        (fun t : ℝ => (⟨t, 0⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) :=
      Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ,ℝ) : ℝ → Type)
    have hT : ContMDiff (𝓘(ℝ,ℝ).prod I).tangent I.tangent ∞
        (tangentMap (𝓘(ℝ,ℝ).prod I) I F) := hF.contMDiff_tangentMap (by simp)
    have hs : ContMDiff (𝓘(ℝ,ℝ).tangent.prod I.tangent) (𝓘(ℝ,ℝ).prod I).tangent ∞
        (equivTangentBundleProd 𝓘(ℝ,ℝ) ℝ I M).symm := contMDiff_equivTangentBundleProd_symm
    have hG := hT.comp (hs.comp ((hz.comp (contMDiff_fst (I := 𝓘(ℝ,ℝ)) (J := I.tangent)
      (M := ℝ) (N := TangentBundle I M))).prodMk contMDiff_snd))
    have := ih I.tangent _ hG
    convert this using 1
    funext t v
    have h1 : MDifferentiableAt I (𝓘(ℝ,ℝ).prod I) (fun y : M => (t, y)) v.proj :=
      ((contMDiff_const.prodMk contMDiff_id : ContMDiff I (𝓘(ℝ,ℝ).prod I) ∞
        (fun y : M => (t, y))).mdifferentiable (by simp)) _
    have h2 : MDifferentiableAt (𝓘(ℝ,ℝ).prod I) I F (t, v.proj) :=
      hF.mdifferentiable (by simp) _
    have h3 := tangentMap_comp_at (I' := 𝓘(ℝ,ℝ).prod I) (g := F) (f := fun y : M => (t, y)) v h2 h1
    refine h3.trans ?_
    rw [tangentMap_prod_right]
    rfl

def R : ℝ × Cyl → Cyl := fun z => (Circle.exp z.1 * z.2.1, z.2.2)

lemma R_smooth : ContMDiff (𝓘(ℝ,ℝ).prod model) model ∞ R :=
  ((contMDiff_circleExp.comp contMDiff_fst).mul (contMDiff_fst.comp contMDiff_snd)).prodMk
    (contMDiff_snd.comp contMDiff_snd)

lemma R_smooth1 (s : ℝ) : ContMDiff model model ∞ (fun z : Cyl => R (s, z)) :=
  R_smooth.comp (contMDiff_const.prodMk contMDiff_id)

def rot (s : ℝ) : Diff model Cyl where
  toFun z := R (s, z)
  invFun z := R (-s, z)
  left_inv z := by simp [R, Circle.exp_neg]
  right_inv z := by simp [R, Circle.exp_neg]
  contMDiff_toFun := R_smooth1 s
  contMDiff_invFun := R_smooth1 (-s)

lemma rot_cont : Continuous rot :=
  continuous_induced_rng.2 (continuous_iInf_rng.2 fun k => param k model R R_smooth)

lemma rot_eq (s : ℝ) (h : Circle.exp s = 1) : rot s = base model Cyl := by
  ext z : 1
  change R (s, z) = z
  simp [R, h]

def lp : GenLoop (Fin 1) (Diff model Cyl) (base model Cyl) :=
  ⟨⟨fun t => rot (2 * Real.pi * (t 0 : ℝ)), rot_cont.comp (by fun_prop)⟩, by
    rintro y ⟨i, hi⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    apply rot_eq
    rcases hi with hi | hi <;> simp [hi]⟩

lemma nontriv (q : GenLoop (Fin 1) Cyl pt) (hq : ∀ t, q t = lp t pt)
    (h : GenLoop.Homotopic q GenLoop.const) : False := by
  obtain ⟨F⟩ := h
  let g0 : C(unitInterval, Circle) := ⟨fun t => (q.1 (fun _ => t)).1, by fun_prop⟩
  let g1 : C(unitInterval, Circle) := ContinuousMap.const unitInterval 1
  have hb : ∀ t ∈ ({0, 1} : Set unitInterval), (fun _ : Fin 1 => t) ∈ Cube.boundary (Fin 1) := by
    rintro t ht
    exact ⟨0, by simpa using ht⟩
  have hh : g0.HomotopicRel g1 {0,1} := ⟨{
    toFun := fun z => (F (z.1, fun _ => z.2)).1
    continuous_toFun := by fun_prop
    map_zero_left := fun t => by
      change (F (0, fun _ => t)).1 = _
      rw [F.apply_zero]; rfl
    map_one_left := fun t => by
      change (F (1, fun _ => t)).1 = _
      rw [F.apply_one]; rfl
    prop' := fun s t ht => by
      change (F (s, fun _ => t)).1 = _
      rw [F.eq_fst s (hb t ht)]; rfl }⟩
  have hg : ∀ t : unitInterval, g0 t = Circle.exp (2 * Real.pi * (t : ℝ)) := by
    intro t
    have : g0 t = (lp (fun _ => t) pt).1 := congrArg Prod.fst (hq fun _ => t)
    rw [this]
    change Circle.exp (2 * Real.pi * (t : ℝ)) * 1 = _
    rw [mul_one]
  have h0 : g0 0 = Circle.exp 0 := by rw [hg]; simp
  have h1 : g1 0 = Circle.exp 0 := by simp [g1]
  have key := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel hh 0 h0 h1
  have e0 : (⟨fun t : unitInterval => 2 * Real.pi * (t : ℝ), by fun_prop⟩ : C(unitInterval, ℝ))
      = Circle.isCoveringMap_exp.liftPath g0 0 h0 :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' _).2 ⟨funext fun t => (hg t).symm, by simp⟩
  have e1 : ContinuousMap.const unitInterval (0:ℝ) = Circle.isCoveringMap_exp.liftPath g1 0 h1 :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' _).2 ⟨funext fun t => by simp [g1], rfl⟩
  rw [← e0, ← e1] at key
  have := Real.pi_pos
  simp at key

lemma part2 : ¬ CompactSpace Cyl ∧ Nontrivial (π_ 1 (Diff model Cyl) (base model Cyl)) ∧
      ∃ φ : π_ 1 (Diff model Cyl) (base model Cyl) →* π_ 1 Cyl pt,
        Evaluates model pt 0 φ ∧ ∃ a, φ a ≠ 1 := by
  obtain ⟨φ, hφ⟩ := part1 model pt 0
  have hne : φ (Quotient.mk _ lp) ≠ 1 := by
    intro h
    obtain ⟨q, hq, hq2⟩ := hφ lp
    exact nontriv q hq (Quotient.exact (hq2.symm.trans h))
  refine ⟨not_compactSpace_iff.2 inferInstance, ⟨⟨Quotient.mk _ lp, 1, ?_⟩⟩, φ, hφ, _, hne⟩
  intro h
  exact hne ((congrArg φ h).trans (map_one φ))
end
end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_234584.main := by
  refine ⟨?_, OMA_H_O.part2⟩
  intro E H _ _ _ I M _ _ _ x n
  exact OMA_H_O.part1 I x n
