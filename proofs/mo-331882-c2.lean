import OMAStatements.S_mo_331882_c2
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_331882_c2 Filter Topology

private lemma gaugeFormula {A : Type} [CommRing A] [Algebra ℂ A]
    (D : Fin 3 → Derivation ℂ A A) (b : Fin 3 → A) (c : A) (u : Aˣ) (f : A) :
    freeOp D b c f + perturb D b u f = (u : A) * freeOp D b c ((↑(u⁻¹) : A) * f) := by
  have hc : (u : A) * (c * ((↑(u⁻¹) : A) * f)) = c * f := by
    rw [mul_left_comm, ← mul_assoc (u : A), Units.mul_inv, one_mul]
  unfold freeOp perturb
  rw [mul_add, hc, Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
  apply congrArg (· + c * f)
  apply Finset.sum_congr rfl
  intro i _
  simp only [Derivation.leibniz, smul_eq_mul, map_add]
  calc
    _ = (u : A) * (↑(u⁻¹) : A) * (D i (D i f) + b i * D i f) +
        (2 * (u : A) * D i (↑(u⁻¹) : A) * D i f +
        (u : A) * (D i (D i (↑(u⁻¹) : A)) + b i * D i (↑(u⁻¹) : A)) * f) := by
      rw [Units.mul_inv, one_mul]
    _ = _ := by ring

private lemma sameSpectra {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) (G G₀ : Set (E × E)) (h : ∀ x y, (U x, U y) ∈ G ↔ (x, y) ∈ G₀) :
    pointSpec G = pointSpec G₀ ∧ contSpec G = contSpec G₀ := by
  have hp : pointSpec G = pointSpec G₀ := by
    ext z
    constructor
    · rintro ⟨x, hx, hg⟩
      obtain ⟨v, rfl⟩ := U.surjective x
      refine ⟨v, fun e => hx (by rw [e, map_zero]), (h v (z • v)).mp ?_⟩
      rw [map_smul]; exact hg
    · rintro ⟨v, hv, hg⟩
      refine ⟨U v, fun e => hv (U.injective (by rw [e, map_zero])), ?_⟩
      rw [← map_smul]
      exact (h v (z • v)).mpr hg
  refine ⟨hp, ?_⟩
  ext z
  have hs : shifted G z = U '' shifted G₀ z := by
    ext x
    constructor
    · rintro ⟨⟨a,b⟩, hab, rfl⟩
      obtain ⟨a, rfl⟩ := U.surjective a
      obtain ⟨b, rfl⟩ := U.surjective b
      exact ⟨b - z • a, ⟨(a,b), (h a b).mp hab, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨⟨a,b⟩, hab, rfl⟩, rfl⟩
      exact ⟨(U a,U b), (h a b).mpr hab, by simp⟩
  have hu (s : Set E) : U '' s = Set.univ ↔ s = Set.univ := by
    have hu' : U '' Set.univ = Set.univ := by rw [Set.image_univ, U.surjective.range_eq]
    exact ⟨fun e => U.injective.image_injective (e.trans hu'.symm), fun e => e ▸ hu'⟩
  have hc : closure (U '' shifted G₀ z) = U '' closure (shifted G₀ z) :=
    (U.toHomeomorph.image_closure _).symm
  simp only [contSpec, Set.mem_ofPred_eq, hp, hs, hc, hu, ne_eq]

theorem OMA.solution : type_of% @OMA.S_mo_331882_c2.main := by
  intro A E _ _ _ _ _ D b c u C j U F l hD hj hU hdec H₀ H G₀ G
  have hi (f : A) : H ((u : A) * f) = (u : A) * H₀ f := by
    dsimp only [H, H₀]
    rw [gaugeFormula, ← mul_assoc (↑(u⁻¹) : A), Units.inv_mul, one_mul]
  have hc (f : C) : H₀ f.val ∈ C := by
    apply C.add_mem _ (C.mul_mem_left c f.property)
    apply C.sum_mem
    intro i _
    exact C.add_mem (hD i _ (hD i _ f.property)) (C.mul_mem_left _ (hD i _ f.property))
  let P := U.toHomeomorph.prodCongr U.toHomeomorph
  have him (f : C) : P (j f.val, j (H₀ f.val)) =
      (j ((u : A) * f.val), j (H ((u : A) * f.val))) := by
    change (U (j f.val), U (j (H₀ f.val))) = _
    rw [hi, hU _ f.property, hU _ (hc f)]
  have hg : P '' G₀ = G := by
    unfold G₀ G closedGraph
    rw [P.image_closure]
    apply congrArg closure
    ext p
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
      exact ⟨⟨(u : A) * f.val, C.mul_mem_left _ f.property⟩, (him f).symm⟩
    · rintro ⟨f, rfl⟩
      let a : C := ⟨(↑(u⁻¹) : A) * f.val, C.mul_mem_left _ f.property⟩
      refine ⟨_, ⟨a, rfl⟩, ?_⟩
      change P (j a.val, j (H₀ a.val)) = (j f.val, j (H f.val))
      rw [him, show (u : A) * a.val = f.val by simp [a, ← mul_assoc]]
  have he (x y : E) : (U x, U y) ∈ G ↔ (x, y) ∈ G₀ := by
    rw [← hg]
    change P (x, y) ∈ P '' G₀ ↔ (x, y) ∈ G₀
    exact P.injective.mem_set_image
  obtain ⟨hp, hs⟩ := sameSpectra U G G₀ he
  refine ⟨hi, he, hp, hs, ?_⟩
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp hj x (ε / 3) (by linarith)
  filter_upwards [Metric.tendsto_nhds.mp (hdec f) (ε / 3) (by linarith)] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at ht
  rw [U.dist_map, ← (F t).dist_map, LinearIsometryEquiv.apply_symm_apply,
    ← U.dist_map, LinearIsometryEquiv.apply_symm_apply]
  apply lt_of_le_of_lt (dist_triangle4 _ (F t (j f.val)) (U (F t (j f.val))) _)
  rw [U.dist_map, (F t).dist_map, (F t).dist_map, dist_comm (j f.val)]
  linarith
