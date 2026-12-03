import OMAStatements.S_mo_506793
import Mathlib

namespace OMA.W240

abbrev GG := Multiplicative (ZMod 4)

def kop (a b : GG) : GG :=
  Multiplicative.ofAdd (((Multiplicative.toAdd a).val ^^^ (Multiplicative.toAdd b).val : ℕ) : ZMod 4)

theorem kop_assoc : ∀ a b c : GG, kop (kop a b) c = kop a (kop b c) := by decide
theorem kop_one_mul : ∀ a : GG, kop 1 a = a := by decide
theorem kop_mul_one : ∀ a : GG, kop a 1 = a := by decide
theorem kop_inv : ∀ a : GG, kop a a = 1 := by decide

instance topGG : TopologicalSpace GG := ⊥
instance discGG : DiscreteTopology GG := ⟨rfl⟩

instance uniqE0 : Unique (EuclideanSpace ℝ (Fin 0)) :=
  ⟨⟨0⟩, fun x => by ext i; exact i.elim0⟩

instance csGG : ChartedSpace (EuclideanSpace ℝ (Fin 0)) GG := ChartedSpace.ofDiscreteTopology

instance mfGG : IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0))) ⊤ GG :=
  IsManifold.of_discreteTopology _

instance lieGG : LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0))) ⊤ GG where
  contMDiff_mul := contMDiff_of_discreteTopology
  contMDiff_inv := contMDiff_of_discreteTopology

end OMA.W240

open OMA.W240 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506793.main) := by
  intro h
  let law : OMA.S_mo_506793.ContinuousFamilyOfGroupLaws (EuclideanSpace ℝ (Fin 0)) GG :=
    { mul := fun _ a b => kop a b
      inv := fun _ a => a
      one := fun _ => 1
      continuous_mul := (continuous_of_discreteTopology (f := fun q : GG × GG => kop q.1 q.2)).comp continuous_snd
      continuous_inv := continuous_snd
      continuous_one := continuous_const
      mul_assoc := fun _ => kop_assoc
      one_mul := fun _ => kop_one_mul
      mul_one := fun _ => kop_mul_one
      mul_left_inv := fun _ => kop_inv }
  obtain ⟨-, hh, -, -, hiso⟩ := h 0 0 GG law
  obtain ⟨-, -, hm⟩ := hiso 0
  have key : ∀ a : GG, hh 0 a * hh 0 a = hh 0 1 := by
    intro a
    have := hm a a
    simp only [law, kop_inv] at this
    exact this.symm
  have h1 : hh 0 1 = 1 := by
    have := key 1
    have h2 : hh 0 1 * hh 0 1 = hh 0 1 * 1 := by rw [mul_one]; exact this
    exact mul_left_cancel h2
  obtain ⟨a, ha⟩ := (hh 0).surjective (Multiplicative.ofAdd 1)
  have := key a
  rw [ha, h1] at this
  revert this
  decide
