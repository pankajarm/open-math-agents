import OMAStatements.S_mo_235581_c2
import Mathlib

namespace T6G235581

open OMA.S_mo_235581_c2 Topology.Homotopy

noncomputable def toS (p : GrPlus22) : S2 × S2 :=
  (⟨![p.1 0 + p.1 5, p.1 1 - p.1 4, p.1 2 + p.1 3], by
      change (p.1 0 + p.1 5) ^ 2 + (p.1 1 - p.1 4) ^ 2 + (p.1 2 + p.1 3) ^ 2 = 1
      linear_combination p.2.2 + 2 * p.2.1⟩,
   ⟨![p.1 0 - p.1 5, p.1 1 + p.1 4, p.1 2 - p.1 3], by
      change (p.1 0 - p.1 5) ^ 2 + (p.1 1 + p.1 4) ^ 2 + (p.1 2 - p.1 3) ^ 2 = 1
      linear_combination p.2.2 - 2 * p.2.1⟩)

noncomputable def fromS (q : S2 × S2) : GrPlus22 :=
  ⟨![(q.1.1 0 + q.2.1 0) / 2, (q.1.1 1 + q.2.1 1) / 2, (q.1.1 2 + q.2.1 2) / 2,
      (q.1.1 2 - q.2.1 2) / 2, (q.2.1 1 - q.1.1 1) / 2, (q.1.1 0 - q.2.1 0) / 2], by
    have ha := q.1.2
    have hb := q.2.2
    constructor
    · change (q.1.1 0 + q.2.1 0) / 2 * ((q.1.1 0 - q.2.1 0) / 2)
          - (q.1.1 1 + q.2.1 1) / 2 * ((q.2.1 1 - q.1.1 1) / 2)
          + (q.1.1 2 + q.2.1 2) / 2 * ((q.1.1 2 - q.2.1 2) / 2) = 0
      linear_combination (ha - hb) / 4
    · change ((q.1.1 0 + q.2.1 0) / 2) ^ 2 + ((q.1.1 1 + q.2.1 1) / 2) ^ 2
          + ((q.1.1 2 + q.2.1 2) / 2) ^ 2 + ((q.1.1 2 - q.2.1 2) / 2) ^ 2
          + ((q.2.1 1 - q.1.1 1) / 2) ^ 2 + ((q.1.1 0 - q.2.1 0) / 2) ^ 2 = 1
      linear_combination (ha + hb) / 2⟩

theorem cont_toS : Continuous toS := by
  have hv : ∀ k, Continuous (fun p : GrPlus22 => p.1 k) := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _) <;>
    refine continuous_pi fun i => ?_ <;> fin_cases i <;> simp <;>
    first | exact (hv _).add (hv _) | exact (hv _).sub (hv _)

theorem cont_fromS : Continuous fromS := by
  have ha : ∀ k, Continuous (fun q : S2 × S2 => q.1.1 k) := fun k =>
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)
  have hb : ∀ k, Continuous (fun q : S2 × S2 => q.2.1 k) := fun k =>
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

noncomputable def eHom : GrPlus22 ≃ₜ S2 × S2 where
  toFun := toS
  invFun := fromS
  left_inv p := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [toS, fromS]
  right_inv q := by
    rcases q with ⟨a, b⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> funext i <;> fin_cases i <;>
      simp [toS, fromS] <;> ring
  continuous_toFun := cont_toS
  continuous_invFun := cont_fromS

/-- Pull back a pair of loops along a homeomorphism to a product. -/
def pullLoop {N X A B : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
    (e : X ≃ₜ A × B) {x : X} (a : Ω^ N A (e x).1) (b : Ω^ N B (e x).2) : Ω^ N X x :=
  ⟨(e.symm : C(A × B, X)).comp (ContinuousMap.prodMk a.1 b.1), fun t ht => by
    have h1 : a.1 t = (e x).1 := a.2 t ht
    have h2 : b.1 t = (e x).2 := b.2 t ht
    simp [h1, h2]⟩

theorem hgroup {N X A B : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
    (e : X ≃ₜ A × B) (x : X) :
    ∃ φ : HomotopyGroup N X x ≃ HomotopyGroup N A (e x).1 × HomotopyGroup N B (e x).2,
      ∀ f : Ω^ N X x,
        φ (Quotient.mk _ f) =
          (Quotient.mk _ (pushLoop (ContinuousMap.fst.comp (e : C(X, A × B))) f),
           Quotient.mk _ (pushLoop (ContinuousMap.snd.comp (e : C(X, A × B))) f)) := by
  let g1 : C(X, A) := ContinuousMap.fst.comp (e : C(X, A × B))
  let g2 : C(X, B) := ContinuousMap.snd.comp (e : C(X, A × B))
  let F : HomotopyGroup N X x → HomotopyGroup N A (e x).1 × HomotopyGroup N B (e x).2 :=
    Quotient.lift
      (fun f => ((Quotient.mk _ (pushLoop g1 f) : HomotopyGroup N A (e x).1),
        (Quotient.mk _ (pushLoop g2 f) : HomotopyGroup N B (e x).2)))
      (fun f f' h => Prod.ext (Quotient.sound (ContinuousMap.HomotopicRel.comp_continuousMap h g1))
        (Quotient.sound (ContinuousMap.HomotopicRel.comp_continuousMap h g2)))
  let G : HomotopyGroup N A (e x).1 × HomotopyGroup N B (e x).2 → HomotopyGroup N X x :=
    fun q => Quotient.map₂ (fun a b => pullLoop e a b)
      (fun (a a' : Ω^ N A (e x).1) (ha : ContinuousMap.HomotopicRel a.1 a'.1 (Cube.boundary N))
          (b b' : Ω^ N B (e x).2) (hb : ContinuousMap.HomotopicRel b.1 b'.1 (Cube.boundary N)) =>
        ha.map2 (fun H K => (H.prod K).compContinuousMap (e.symm : C(A × B, X))) hb) q.1 q.2
  refine ⟨⟨F, G, ?_, ?_⟩, fun f => rfl⟩
  · intro q
    induction q using Quotient.ind with
    | _ f =>
      change Quotient.mk _ (pullLoop e (pushLoop g1 f) (pushLoop g2 f)) = Quotient.mk _ f
      congr 1
      apply Subtype.ext
      ext t
      simp [pullLoop, pushLoop, g1, g2]
  · rintro ⟨qa, qb⟩
    induction qa using Quotient.ind with
    | _ a =>
    induction qb using Quotient.ind with
    | _ b =>
      change ((Quotient.mk _ (pushLoop g1 (pullLoop e a b)) : HomotopyGroup N A (e x).1),
        (Quotient.mk _ (pushLoop g2 (pullLoop e a b)) : HomotopyGroup N B (e x).2)) =
        (Quotient.mk _ a, Quotient.mk _ b)
      have h1 : pushLoop g1 (pullLoop e a b) = a :=
        Subtype.ext (ContinuousMap.ext fun t => by simp [pullLoop, pushLoop, g1])
      have h2 : pushLoop g2 (pullLoop e a b) = b :=
        Subtype.ext (ContinuousMap.ext fun t => by simp [pullLoop, pushLoop, g2])
      rw [h1, h2]

end T6G235581

theorem OMA.solution : type_of% @OMA.S_mo_235581_c2.main := by
  refine ⟨?_, T6G235581.eHom, ?_, fun N p => T6G235581.hgroup T6G235581.eHom p⟩
  · intro u v hu hv huv
    simp only [OMA.S_mo_235581_c2.wedge, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · ring
    · linear_combination (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * hu + hv -
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) * huv
  · intro p
    exact ⟨rfl, rfl⟩
