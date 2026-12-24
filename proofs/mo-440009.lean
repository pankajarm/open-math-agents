import OMAStatements.S_mo_440009
import Mathlib

namespace OMA_H_O
open OMA.S_mo_440009 OMA.S_mo_440009.AffineMO

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] {n : ℕ}

theorem eng_step (g x : L) (h : ⁅g, x⁆ ∈ LieSubalgebra.engel ℂ g) :
    x ∈ LieSubalgebra.engel ℂ g := by
  rw [LieSubalgebra.mem_engel_iff] at h ⊢
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 1, ?_⟩
  rw [pow_succ]
  exact hk

theorem eng_iter (g x : L) (k : ℕ) (h : (fun t : L => ⁅g, t⁆)^[k] x = 0) :
    x ∈ LieSubalgebra.engel ℂ g := by
  rw [LieSubalgebra.mem_engel_iff]
  refine ⟨k, ?_⟩
  rw [Module.End.pow_apply]
  exact h

theorem iter_eng (g x : L) (h : x ∈ LieSubalgebra.engel ℂ g) :
    ∃ k : ℕ, (fun t : L => ⁅g, t⁆)^[k] x = 0 := by
  rw [LieSubalgebra.mem_engel_iff] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  rw [Module.End.pow_apply] at hk
  exact hk

theorem nilE (G : Affine L n) (i : Fin n) (x : L) : x ∈ LieSubalgebra.engel ℂ (G.e i) := by
  have hself : G.e i ∈ LieSubalgebra.engel ℂ (G.e i) := by
    apply eng_step; rw [lie_self]; exact zero_mem _
  have hH : ∀ j, G.h j ∈ LieSubalgebra.engel ℂ (G.e i) := by
    intro j
    apply eng_step
    rw [← lie_skew]
    apply neg_mem
    cases j with
    | none => rw [G.de]; exact hself
    | some j => rw [G.he]; exact (LieSubalgebra.engel ℂ (G.e i)).smul_mem _ hself
  refine G.generated (fun x => x ∈ LieSubalgebra.engel ℂ (G.e i)) (zero_mem _) hH ?_ ?_
    (fun x y => add_mem) (fun c x hx => (LieSubalgebra.engel ℂ (G.e i)).smul_mem c hx)
    (fun x y hx hy => (LieSubalgebra.engel ℂ (G.e i)).lie_mem hx hy) x
  · intro j
    by_cases hij : i = j
    · subst hij; exact hself
    · exact eng_iter _ _ _ (G.serreE i j hij)
  · intro j
    apply eng_step
    by_cases hij : i = j
    · subst hij; rw [G.ef]; exact hH _
    · rw [G.cross i j hij]; exact zero_mem _

theorem nilF (G : Affine L n) (i : Fin n) (x : L) : x ∈ LieSubalgebra.engel ℂ (G.f i) := by
  have hself : G.f i ∈ LieSubalgebra.engel ℂ (G.f i) := by
    apply eng_step; rw [lie_self]; exact zero_mem _
  have hH : ∀ j, G.h j ∈ LieSubalgebra.engel ℂ (G.f i) := by
    intro j
    apply eng_step
    rw [← lie_skew]
    apply neg_mem
    cases j with
    | none => rw [G.df]; exact neg_mem hself
    | some j => rw [G.hf]; exact (LieSubalgebra.engel ℂ (G.f i)).smul_mem _ hself
  refine G.generated (fun x => x ∈ LieSubalgebra.engel ℂ (G.f i)) (zero_mem _) hH ?_ ?_
    (fun x y => add_mem) (fun c x hx => (LieSubalgebra.engel ℂ (G.f i)).smul_mem c hx)
    (fun x y hx hy => (LieSubalgebra.engel ℂ (G.f i)).lie_mem hx hy) x
  · intro j
    apply eng_step
    rw [← lie_skew]
    apply neg_mem
    by_cases hij : j = i
    · subst hij; rw [G.ef]; exact hH _
    · rw [G.cross j i hij]; exact zero_mem _
  · intro j
    by_cases hij : i = j
    · subst hij; exact hself
    · exact eng_iter _ _ _ (G.serreF i j hij)

noncomputable def R0 (G : Affine L n) : Action L L where
  act := LinearMap.mk₂ ℂ (fun x v => ⁅x, v - G.degree v • G.h none⁆)
    (by intros; simp only [add_lie])
    (by intros; simp only [smul_lie])
    (by intro x v w; rw [← lie_add, map_add, add_smul]; congr 1; abel)
    (by intro c x v; rw [← lie_smul, map_smul, smul_sub, smul_eq_mul, mul_smul])
  jac := by
    intro x y v
    simp only [LinearMap.mk₂_apply, G.derived, zero_smul, sub_zero]
    exact lie_lie x y _

theorem R0_apply (G : Affine L n) (x v : L) :
    (R0 G).act x v = ⁅x, v - G.degree v • G.h none⁆ := rfl

theorem R0_deg (G : Affine L n) (x v : L) (h : G.degree v = 0) : (R0 G).act x v = ⁅x, v⁆ := by
  rw [R0_apply, h, zero_smul, sub_zero]

theorem R0_iter (G : Affine L n) (x v : L) (h : G.degree v = 0) (k : ℕ) :
    ((R0 G).act x)^[k] v = (fun t : L => ⁅x, t⁆)^[k] v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, R0_deg G x v h]
    exact ih _ (G.derived _ _)

theorem R0_nil (G : Affine L n) (x v : L) (h : ∀ y, y ∈ LieSubalgebra.engel ℂ x) :
    ∃ k : ℕ, ((R0 G).act x)^[k] v = 0 := by
  obtain ⟨k, hk⟩ := iter_eng x _ (h ((R0 G).act x v))
  refine ⟨k + 1, ?_⟩
  rw [Function.iterate_succ_apply, R0_iter G x _ (by rw [R0_apply]; exact G.derived _ _), hk]

theorem R0_wt (G : Affine L n) (μ : Option (Fin n) → ℂ) :
    wt G.h (R0 G) μ = wt G.h (adj L) μ := by
  have hd : ∀ i, ⁅G.h i, G.h none⁆ = 0 := by
    intro i
    exact G.hh i none
  ext v
  have : ∀ i, (R0 G).act (G.h i) v = (adj L).act (G.h i) v := by
    intro i
    rw [R0_apply, lie_sub, lie_smul, hd, smul_zero, sub_zero]
    rfl
  constructor
  · intro h i; rw [← this]; exact h i
  · intro h i; rw [this]; exact h i

theorem deg_h (G : Affine L n) (i : Fin n) : G.degree (G.h (some i)) = 0 := by
  rw [← G.ef]; exact G.derived _ _

theorem central (G : Affine L n) (y : L) (hy : ∀ x : L, ⁅x, y⁆ = 0) :
    G.degree y = 0 ∧ y ∈ Submodule.span ℂ (Set.range G.h) := by
  obtain ⟨a, b, hab⟩ := G.gradeZero y (hy _)
  have h1 : ∀ j, (a + ∑ i, b i * (G.A i j : ℂ)) = 0 := by
    intro j
    have h2 : ⁅y, G.e j⁆ = 0 := by rw [← lie_skew, hy, neg_zero]
    have h3 : (a + ∑ i, b i * (G.A i j : ℂ)) • G.e j = 0 := by
      rw [← h2, hab, add_lie, smul_lie, G.de, sum_lie, add_smul, Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_lie, G.he, mul_smul]
    rcases smul_eq_zero.1 h3 with h | h
    · exact h
    · exfalso
      have := G.ef j
      rw [h, zero_lie] at this
      exact G.basisH.ne_zero _ this.symm
  have h4 : ∑ j, (a + ∑ i, b i * (G.A i j : ℂ)) * (G.marks j : ℂ) = 0 := by
    simp [h1]
  have h5 : ∑ j, (∑ i, b i * (G.A i j : ℂ)) * (G.marks j : ℂ) = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∑ j, (G.A i j : ℂ) * (G.marks j : ℂ) = 0 := by exact_mod_cast G.null i
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, this, mul_zero]
  simp_rw [add_mul] at h4
  rw [Finset.sum_add_distrib, h5, add_zero, ← Finset.mul_sum] at h4
  have h6 : (∑ j, (G.marks j : ℂ)) ≠ 0 := by
    have := G.total.ne'
    exact_mod_cast this
  have ha : a = 0 := (mul_eq_zero.1 h4).resolve_right h6
  subst ha
  constructor
  · rw [hab]; simp [deg_h]
  · rw [hab]
    refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

def inv (R : Action L L) : Submodule ℂ L where
  carrier := {v | ∀ x, R.act x v = 0}
  zero_mem' := by intro x; simp
  add_mem' := by intro a b ha hb x; rw [map_add, ha x, hb x, add_zero]
  smul_mem' := by intro c a ha x; rw [map_smul, ha x, smul_zero]

theorem not_iso (G : Affine L n) : ¬ isoAdj (R0 G) := by
  rintro ⟨T, hT⟩
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range G.h)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hle : inv (adj L) ≤ inv (R0 G) := by
    intro y hy x
    rw [R0_deg G x y (central G y hy).1]; exact hy x
  have hmap : (inv (adj L)).map (T : L →ₗ[ℂ] L) = inv (R0 G) := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩ x
      have h0 : ⁅x, y⁆ = 0 := hy x
      have := hT x y
      rw [h0, map_zero] at this
      exact this.symm
    · intro hw
      refine ⟨T.symm w, fun x => ?_, T.apply_symm_apply w⟩
      have := hT x (T.symm w)
      rw [T.apply_symm_apply, hw x] at this
      exact (T.map_eq_zero_iff).1 this
  have hfa : FiniteDimensional ℂ (inv (adj L)) :=
    Submodule.finiteDimensional_of_le (fun y hy => (central G y hy).2)
  have hfb : FiniteDimensional ℂ (inv (R0 G)) := by rw [← hmap]; infer_instance
  have hr : Module.finrank ℂ (inv (adj L)) = Module.finrank ℂ (inv (R0 G)) := by
    rw [← hmap]; exact (LinearEquiv.finrank_map_eq T _).symm
  have heq := Submodule.eq_of_le_of_finrank_eq hle hr
  have hd : G.h none ∈ inv (R0 G) := by
    intro x
    rw [R0_apply, G.degreeD, one_smul, sub_self, lie_zero]
  rw [← heq] at hd
  have := (central G _ hd).1
  rw [G.degreeD] at this
  exact one_ne_zero this

section words
variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem words_mono {R : Action L W} {d : L} {v : W} {k : ℕ} {x : L} {w : W}
    (h : Words R d v k x w) : Words R d v (k+1) x w := by
  induction h with
  | gen k => exact .gen _
  | zero k => exact .zero _
  | add _ _ a b => exact .add a b
  | scale c _ a => exact .scale c a
  | step a _ b => exact .step a b

theorem words_T {R : Action L W} {d : L} {v : W} {k : ℕ} {x : L} {w : W}
    (h : Words R d v k x w) (T : L →ₗ[ℂ] W) (h1 : T d = v)
    (h2 : ∀ x y, T ⁅x,y⁆ = R.act x (T y)) : T x = w := by
  induction h with
  | gen k => exact h1
  | zero k => exact map_zero T
  | add _ _ a b => rw [map_add, a, b]
  | scale c _ a => rw [map_smul, a]
  | step a _ b => rw [h2, b]

theorem words_sub {R : Action L W} {d : L} {v : W} {k : ℕ} {x y : L} {w u : W}
    (h : Words R d v k x w) (h' : Words R d v k y u) : Words R d v k (x - y) (w - u) := by
  have := Words.add h (Words.scale (-1) h')
  simpa [sub_eq_add_neg] using this

def reach (R : Action L W) (d : L) (v : W) : Submodule ℂ L where
  carrier := {x | ∃ w, Words R d v 2 x w}
  zero_mem' := ⟨0, .zero _⟩
  add_mem' := by rintro a b ⟨u, hu⟩ ⟨w, hw⟩; exact ⟨_, .add hu hw⟩
  smul_mem' := by rintro c a ⟨u, hu⟩; exact ⟨_, .scale c hu⟩

theorem reach_all (G : Affine L n) (R : Action L W) (v : W) (x : L) :
    ∃ w, Words R (G.h none) v 2 x w := by
  have hs : ∀ i, G.h (some i) ∈ reach R (G.h none) v := by
    intro i
    have h1 : ⁅G.f i, G.h none⁆ = G.f i := by rw [← lie_skew, G.df, neg_neg]
    have := Words.step (R := R) (G.e i) (Words.step (G.f i) (Words.gen (R := R) (d := G.h none) (v := v) 0))
    rw [h1, G.ef] at this
    exact ⟨_, this⟩
  have hle : (⨆ μ, wt G.h (adj L) μ) ≤ reach R (G.h none) v := by
    refine iSup_le fun μ y hy => ?_
    have h0 : ⁅G.h none, y⁆ = μ none • y := hy none
    by_cases hm : μ none = 0
    · rw [hm, zero_smul] at h0
      obtain ⟨a, b, rfl⟩ := G.gradeZero y h0
      exact add_mem (Submodule.smul_mem _ _ ⟨_, .gen _⟩)
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hs i))
    · have h1 : ⁅y, G.h none⁆ ∈ reach R (G.h none) v := ⟨_, .step y (.gen 1)⟩
      rw [← lie_skew, h0] at h1
      have h2 := Submodule.smul_mem _ (-(μ none)⁻¹) h1
      rwa [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hm, one_smul] at h2
  rw [G.roots.1] at hle
  exact hle Submodule.mem_top

theorem exT (G : Affine L n) (R : Action L W) (v : W)
    (h : ∀ w, Words R (G.h none) v 3 0 w → w = 0) :
    ∃ T : L →ₗ[ℂ] W, (T (G.h none) = v ∧ ∀ x y, T ⁅x,y⁆ = R.act x (T y)) ∧
      ∀ x, Words R (G.h none) v 2 x (T x) := by
  choose t ht using reach_all G R v
  have un : ∀ x w, Words R (G.h none) v 3 x w → t x = w := by
    intro x w hw
    have := words_sub (words_mono (ht x)) hw
    rw [sub_self] at this
    exact sub_eq_zero.1 (h _ this)
  exact ⟨{ toFun := t
           map_add' := fun x y => un _ _ (words_mono (.add (ht x) (ht y)))
           map_smul' := fun c x => un _ _ (words_mono (.scale c (ht x))) },
    ⟨un _ _ (.gen _), fun x y => un _ _ (.step x (ht y))⟩, ht⟩

end words

theorem small (G : Affine L n) : smallPresentation (G.h none) := by
  intro W _ _ R
  refine ⟨fun v => ⟨fun h => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨T, hT, hw⟩ := exT G R v h
    refine ⟨T, hT, fun T' hT' => ?_⟩
    ext x
    exact words_T (hw x) T' hT'.1 hT'.2
  · rintro ⟨T, hT, _⟩ w hw
    rw [← words_T hw T hT.1 hT.2, map_zero]
  · rintro ⟨T, hT⟩
    have key : ∀ k x w, Words R (G.h none) (T (G.h none)) k x w → T x = w :=
      fun k x w h => words_T h (T : L →ₗ[ℂ] W) rfl hT
    refine ⟨T (G.h none), fun w => ?_, fun x w hw => ?_⟩
    · obtain ⟨w', hw'⟩ := reach_all G R (T (G.h none)) (T.symm w)
      have := key _ _ _ hw'
      rw [T.apply_symm_apply] at this
      subst this
      exact ⟨_, hw'⟩
    · rw [← key _ _ _ hw]; exact T.map_eq_zero_iff.symm
  · rintro ⟨v, h1, h2⟩
    obtain ⟨T, hT, hw⟩ := exT G R v (fun w hw => (h2 0 w hw).1 rfl)
    refine ⟨LinearEquiv.ofBijective T ⟨?_, ?_⟩, hT.2⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      exact (h2 _ _ (words_mono (hw x))).2 hx
    · intro w
      obtain ⟨x, hx⟩ := h1 w
      exact ⟨x, words_T hx T hT.1 hT.2⟩

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_440009.main := by
  intro L _ _ n G
  refine ⟨⟨OMA_H_O.R0 G, ⟨⟨?_, ?_⟩, ?_⟩, ?_, OMA_H_O.not_iso G⟩, OMA_H_O.small G⟩
  · simp_rw [OMA_H_O.R0_wt]; exact G.roots.1
  · intro μ; rw [OMA_H_O.R0_wt]; exact G.roots.2 μ
  · exact fun i v => ⟨OMA_H_O.R0_nil G _ v (OMA_H_O.nilE G i), OMA_H_O.R0_nil G _ v (OMA_H_O.nilF G i)⟩
  · intro μ; rw [OMA_H_O.R0_wt]
