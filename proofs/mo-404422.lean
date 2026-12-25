import OMAStatements.S_mo_404422
import Mathlib

namespace OMA_H_O
open OMA.S_mo_404422 Topology

variable {X Z Y T E : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace T] [TopologicalSpace E]

lemma tube (K : Collapse X Z Y T) (z : Z) (U : Set X) (hU : IsOpen U) (hz : K.i z ∈ U) :
    ∃ V : Set Z, IsOpen V ∧ z ∈ V ∧ ∃ d : ℝ, 0 < d ∧ ∀ y t, K.r y ∈ V → K.h t < d → K.j (y, t) ∈ U := by
  have hc := K.closed _ hU.isClosed_compl
  have hm : (z, (0:ℝ)) ∈ ((fun x => (K.R x, K.rho x)) '' Uᶜ)ᶜ := by
    rintro ⟨x, hx, he⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨z', rfl⟩ := (K.rho_zero x).1 h2
    rw [K.R_i] at h1
    subst h1
    exact hx hz
  obtain ⟨V, W, hV, hW, hzV, h0, hs⟩ := isOpen_prod_iff.1 hc.isOpen_compl z 0 hm
  obtain ⟨d, hd, hb⟩ := Metric.isOpen_iff.1 hW 0 h0
  refine ⟨V, hV, hzV, d, hd, fun y t hy ht => ?_⟩
  by_contra hn
  have hw : K.h t ∈ W := by
    apply hb
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (K.h_pos t)]
    exact ht
  exact hs (Set.mk_mem_prod hy hw) ⟨K.j (y, t), hn, by simp only [K.R_j, K.rho_j]⟩

lemma fib (p : E → Y) (hp : IsLocalHomeomorph p) {S : Type} [TopologicalSpace S] [PreconnectedSpace S]
    (f : S → E) (hf : Continuous f) (y : Y) (h : ∀ s, p (f s) = y) (a b : S) : f a = f b := by
  have hl : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨e, he, hpe⟩ := hp (f x)
    refine ⟨f ⁻¹' e.source, e.open_source.preimage hf, he, fun x' hx' => ?_⟩
    apply e.injOn hx' he
    rw [← hpe, h, h]
  exact hl.apply_eq_of_preconnectedSpace a b

lemma eqY (K : Collapse X Z Y T) (p : E → Y) (z : Z) : Equivalence (EqvY K p z) where
  refl a := ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ _ => rfl⟩
  symm := by
    rintro a b ⟨W, h1, h2, h3⟩
    exact ⟨W, h1, h2, fun y ha hb hy => (h3 y hb ha hy).symm⟩
  trans := by
    rintro a b c ⟨W, h1, h2, h3⟩ ⟨W', h1', h2', h3'⟩
    exact ⟨W ∩ W' ∩ b.V, (h1.inter h1').inter b.open_V, ⟨⟨h2, h2'⟩, b.mem⟩,
      fun y ha hb hy => (h3 y ha hy.2 hy.1.1).trans (h3' y hy.2 hb hy.1.2)⟩

lemma eqX (K : Collapse X Z Y T) (p : E → Y) (z : Z) : Equivalence (EqvX K p z) where
  refl a := ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ _ => rfl⟩
  symm := by
    rintro a b ⟨W, h1, h2, h3⟩
    exact ⟨W, h1, h2, fun y ha hb hy => (h3 y hb ha hy).symm⟩
  trans := by
    rintro a b c ⟨W, h1, h2, h3⟩ ⟨W', h1', h2', h3'⟩
    exact ⟨W ∩ W' ∩ b.U, (h1.inter h1').inter b.open_U, ⟨⟨h2, h2'⟩, b.mem⟩,
      fun y ha hb hy => (h3 y ha hy.2 hy.1.1).trans (h3' y hy.2 hb hy.1.2)⟩

end OMA_H_O

open OMA.S_mo_404422 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_404422.main := by
  intro X Z Y T E _ _ _ _ _ K p hp z
  refine ⟨eqY K p z, eqX K p z, ?_, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ hab
    have hab' : EqvX K p z (pull K p z a) (pull K p z b) :=
      (eqX K p z).eqvGen_iff.1 (Quot.eqvGen_exact hab)
    obtain ⟨W, hW, hzW, h⟩ := hab'
    obtain ⟨V, hV, hzV, d, hd, ht⟩ := tube K z W hW hzW
    obtain ⟨t0, ht0⟩ := (K.h_conn d hd).nonempty
    apply Quot.sound
    refine ⟨V, hV, hzV, fun y ha hb hy => ?_⟩
    exact h (y, t0) (show K.R (K.j (y, t0)) ∈ a.V by rw [K.R_j]; exact ha)
      (show K.R (K.j (y, t0)) ∈ b.V by rw [K.R_j]; exact hb) (ht y t0 hy ht0)
  · intro b
    refine Quot.inductionOn b (fun b => ?_)
    obtain ⟨V, hV, hzV, d, hd, ht⟩ := tube K z b.U b.open_U b.mem
    obtain ⟨t0, ht0⟩ := (K.h_conn d hd).nonempty
    let a : PreGermY K p z :=
      { V := V
        open_V := hV
        mem := hzV
        s := fun y => b.s ⟨(y.1, t0), ht y.1 t0 y.2 ht0⟩
        cont := b.cont.comp (Continuous.subtype_mk (by fun_prop) _)
        sec := fun y => b.sec _ }
    refine ⟨Quot.mk _ a, Quot.sound ?_⟩
    refine ⟨K.R ⁻¹' V ∩ K.rho ⁻¹' Set.Iio d,
      (hV.preimage K.cont_R).inter (isOpen_Iio.preimage K.cont_rho), ⟨?_, ?_⟩, ?_⟩
    · rw [Set.mem_preimage, K.R_i]; exact hzV
    · rw [Set.mem_preimage, (K.rho_zero _).2 ⟨z, rfl⟩]; exact hd
    · rintro ⟨y, t⟩ ha hb ⟨h1, h2⟩
      rw [Set.mem_preimage, K.R_j] at h1
      rw [Set.mem_preimage, K.rho_j] at h2
      haveI : PreconnectedSpace {t | K.h t < d} :=
        Subtype.preconnectedSpace (K.h_conn d hd).isPreconnected
      exact fib p hp (fun s : {t | K.h t < d} => b.s ⟨(y, s.1), ht y s.1 h1 s.2⟩)
        (b.cont.comp (Continuous.subtype_mk (by fun_prop) _)) y (fun s => b.sec _) ⟨t0, ht0⟩ ⟨t, h2⟩
