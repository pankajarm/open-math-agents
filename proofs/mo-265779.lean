import OMAStatements.S_mo_265779
import Mathlib

namespace OMA.W3009

open OMA.S_mo_265779

/-- The one-point space with its unique cherry structure. -/
def ptF : Cherry Unit → Unit := fun _ => ()

lemma ptF_sw : SWStructure ptF where
  trivial _ := rfl
  rootUnary _ := rfl
  identify _ _ _ := rfl
  cut _ _ _ := rfl
  continuous _ _ _ _ := continuous_const

/-- The map sending the point to `2` in the discrete multiplicative monoid `ℕ`. -/
def ptf : Unit → ℕ := fun _ => 2

lemma printed_exists : PrintedStructure ptF ptf (fun p => ptf (ptF (.inr p))) where
  continuous _ _ _ _ := continuous_const
  identify _ _ _ := rfl
  cut _ _ _ := rfl
  extendsMap _ := rfl

instance : ContinuousMul ℕ := ⟨continuous_of_discreteTopology⟩

theorem disproofAux : ¬ (type_of% @OMA.S_mo_265779.main) := by
  intro h
  obtain ⟨G, hG, hmul⟩ := h (X := Unit) (Y := ℕ) ptF ptF_sw ptf continuous_of_discreteTopology
    ⟨_, printed_exists⟩
  have e1 : G (graft (unary ()) (unary ())) = 4 := by
    rw [hmul, hG.extendsMap]
    rfl
  have e2 : G (Branch.vertex 0 (Branch.twig ()) [Branch.twig ()], []) =
      G (graft (unary ()) (unary ())) :=
    hG.identify _ _ (InContext.here (Identify.zero _ _))
  have e3 : G (Branch.vertex 1 (Branch.twig ()) [Branch.twig ()], []) =
      G (unary (ptF (.inr (Branch.twig (), [Branch.twig ()])))) :=
    hG.cut _ _ (InContext.here (Cut.one _ _))
  rw [hG.extendsMap] at e3
  have hchart : BranchChart (Z := I) (X := Unit)
      (fun z => Branch.vertex z (Branch.twig ()) [Branch.twig ()]) :=
    @BranchChart.vertex I Unit _ _ (fun z => z) (fun _ => Branch.twig ())
      (fun _ => [Branch.twig ()]) continuous_id (BranchChart.twig continuous_const)
      (ForestChart.cons (BranchChart.twig continuous_const) ForestChart.nil)
  have hc := hG.continuous (Z := I) (fun z => Branch.vertex z (Branch.twig ()) [Branch.twig ()])
    (fun _ => []) hchart ForestChart.nil
  have hconn : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have := PreconnectedSpace.constant hconn hc (x := 0) (y := 1)
  rw [e2, e1, e3] at this
  exact absurd this (by decide)

end OMA.W3009

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265779.main) := OMA.W3009.disproofAux
