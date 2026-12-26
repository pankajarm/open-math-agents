import OMAStatements.S_mo_62357
import Mathlib

namespace OMA_H_S
open OMA.S_mo_62357
open scoped Topology

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma L (g : V → ℝ) (i w : U → V) (y v : U) (hg : ContDiffAt ℝ 2 g (i y))
    (hi : DifferentiableAt ℝ i y) (hw : DifferentiableAt ℝ w y) :
    D (fun z => fderiv ℝ g (i z) (w z)) v y =
      fderiv ℝ (fderiv ℝ g) (i y) (D i v y) (w y) + fderiv ℝ g (i y) (D w v y) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ g) (i y) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 := (h1.hasFDerivAt.comp y hi.hasFDerivAt).clm_apply hw.hasFDerivAt
  unfold D
  rw [show (fun z => fderiv ℝ g (i z) (w z)) = fun z => (fderiv ℝ g ∘ i) z (w z) from rfl,
    h2.fderiv]
  simp [add_comm]

lemma M (g : V → ℝ) (q b e : V) (hg : ContDiffAt ℝ 2 g q) :
    D (D g e) b q = fderiv ℝ (fderiv ℝ g) q b e := by
  have := L g (fun z => z) (fun _ => e) q b hg differentiableAt_fun_id (differentiableAt_const e)
  refine this.trans ?_
  simp [D]

lemma C {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (A : V → G) (i : U → V) (x : U)
    (hA : DifferentiableAt ℝ A (i x)) (hi : DifferentiableAt ℝ i x) :
    HasFDerivAt (fun y => A (i y)) ((fderiv ℝ A (i x)).comp (fderiv ℝ i x)) x :=
  hA.hasFDerivAt.comp x hi.hasFDerivAt

end OMA_H_S

open OMA.S_mo_62357 OMA_H_S in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_62357.main := by
  intro U V _ _ _ _ d i n x u v hd hi hn p a b c
  have hd1 : ContDiffAt ℝ 2 (fderiv ℝ d) (i x) := hd.fderiv_right (m := 2) (by norm_num)
  have hC : ContDiffAt ℝ 2 (normalTerm d i n) x :=
    ((hd1.comp x hi).clm_apply hn).neg
  have ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 d (i y) ∧ ContDiffAt ℝ 2 i y ∧ ContDiffAt ℝ 2 n y :=
    (hi.continuousAt.eventually (hd.eventually (by simp))).and
      ((hi.eventually (by simp)).and (hn.eventually (by simp)))
  have diff : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : U → W) (y : U),
      ContDiffAt ℝ 2 f y → DifferentiableAt ℝ f y :=
    fun f y h => h.differentiableAt (by norm_num)
  have dD : ∀ (f : U → V), ContDiffAt ℝ 2 f x → ∀ w, DifferentiableAt ℝ (D f w) x := by
    intro f hf w
    exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const w)
  have first : ∀ w, D (d ∘ i) w =ᶠ[𝓝 x] fun y => fderiv ℝ d (i y) (D i w y) := by
    intro w
    filter_upwards [ev] with y hy
    unfold D
    rw [fderiv_comp y (hy.1.differentiableAt (by norm_num)) (diff i y hy.2.1)]
    rfl
  have nt : ∀ w, D (normalTerm d i n) w =ᶠ[𝓝 x] fun y =>
      -(fderiv ℝ (fderiv ℝ d) (i y) (D i w y) (n y) + fderiv ℝ d (i y) (D n w y)) := by
    intro w
    filter_upwards [ev] with y hy
    have e : normalTerm d i n = fun z => -(fderiv ℝ d (i z) (n z)) := rfl
    have := L d i n y w (hy.1.of_le (by norm_num)) (diff i y hy.2.1) (diff n y hy.2.2)
    rw [← this]
    unfold D
    rw [e, fderiv_fun_neg]
    rfl
  have d2 : ContDiffAt ℝ 2 d p := hd.of_le (by norm_num)
  refine ⟨hC, ?_, ?_, ?_, ?_⟩
  · exact (first v).self_of_nhds
  · have h := L d i (D i v) x u d2 (diff i x hi) (dD i hi v)
    have e : D (D (d ∘ i) v) u x = D (fun y => fderiv ℝ d (i y) (D i v y)) u x := by
      show fderiv ℝ _ x u = fderiv ℝ _ x u
      rw [(first v).fderiv_eq]
    rw [e, h, M d p a b d2]
    rfl
  · rw [(nt v).self_of_nhds, M d p b (n x) d2]
    rfl
  · have e : D (D (normalTerm d i n) v) u x = D (fun y =>
        -(fderiv ℝ (fderiv ℝ d) (i y) (D i v y) (n y) + fderiv ℝ d (i y) (D n v y))) u x := by
      show fderiv ℝ _ x u = fderiv ℝ _ x u
      rw [(nt v).fderiv_eq]
    have h3 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ d)) (i x) :=
      (hd1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have T0 := C (G := V →L[ℝ] V →L[ℝ] ℝ) (fderiv ℝ (fderiv ℝ d)) i x h3 (diff i x hi)
    have T1 := HasFDerivAt.clm_apply T0 (dD i hi v).hasFDerivAt
    have T := HasFDerivAt.clm_apply T1 (diff n x hn).hasFDerivAt
    have S := ((hd1.differentiableAt (by norm_num)).hasFDerivAt.comp x
      (diff i x hi).hasFDerivAt).clm_apply (dD n hn v).hasFDerivAt
    have TS := (T.fun_add S).fun_neg
    have key : D (D (D d (n x)) b) a p = fderiv ℝ (fderiv ℝ (fderiv ℝ d)) p a b (n x) := by
      have ev2 : D (D d (n x)) b =ᶠ[𝓝 p] fun q => fderiv ℝ (fderiv ℝ d) q b (n x) := by
        filter_upwards [hd.eventually (by simp)] with q hq
        exact M d q b (n x) (hq.of_le (by norm_num))
      have H := (h3.hasFDerivAt.clm_apply (hasFDerivAt_const b p)).clm_apply
        (hasFDerivAt_const (n x) p)
      show fderiv ℝ (D (D d (n x)) b) p a = _
      rw [ev2.fderiv_eq, H.fderiv]
      simp
      rfl
    rw [e, key, M d p c (n x) d2, M d p b (D n u x) d2, M d p a (D n v x) d2]
    show fderiv ℝ _ x u = _
    erw [TS.fderiv]
    simp [D, p, a, b, c]
    abel
