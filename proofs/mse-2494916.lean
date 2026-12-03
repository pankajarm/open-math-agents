import OMAStatements.S_mse_2494916
import Mathlib

namespace OMA.W247

abbrev P := Equiv.Perm (Fin 5)

def T : List (P × P) := [
    
((1:P), (1:P)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (1:Fin 5) 2 * Equiv.swap (1:Fin 5) 3)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2 * Equiv.swap (0:Fin 5) 3 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2 * Equiv.swap (0:Fin 5) 3 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (1:Fin 5) 2 * Equiv.swap (1:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2 * Equiv.swap (0:Fin 5) 3 * Equiv.swap (0:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2 * Equiv.swap (0:Fin 5) 3 * Equiv.swap (0:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (1:Fin 5) 2 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 3)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 3 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 3 * Equiv.swap (0:Fin 5) 4 * Equiv.swap (1:Fin 5) 2)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 4 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (1:Fin 5) 3)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (1:Fin 5) 3), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 2 * Equiv.swap (1:Fin 5) 3)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 3 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (1:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (1:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 3)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 2 * Equiv.swap (1:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 2 * Equiv.swap (1:Fin 5) 3)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 2 * Equiv.swap (1:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 2 * Equiv.swap (0:Fin 5) 3)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (1:Fin 5) 2)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (1:Fin 5) 2)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 3)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (1:Fin 5) 3), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (1:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (2:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (2:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 3 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (1:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2 * Equiv.swap (0:Fin 5) 3 * Equiv.swap (0:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 3 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (1:Fin 5) 3 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (1:Fin 5) 3 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 2 * Equiv.swap (0:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (2:Fin 5) 3)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (2:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (1:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2 * Equiv.swap (0:Fin 5) 4 * Equiv.swap (2:Fin 5) 3)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (2:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 4 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (1:Fin 5) 3)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2 * Equiv.swap (0:Fin 5) 3 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 3 * Equiv.swap (0:Fin 5) 4 * Equiv.swap (1:Fin 5) 2)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (1:Fin 5) 3 * Equiv.swap (1:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (1:Fin 5) 2 * Equiv.swap (1:Fin 5) 3 * Equiv.swap (1:Fin 5) 4)),
    ((Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 2 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (2:Fin 5) 3), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (2:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (2:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (2:Fin 5) 3)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (1:Fin 5) 3), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2 * Equiv.swap (0:Fin 5) 3 * Equiv.swap (2:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 2 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (0:Fin 5) 2 * Equiv.swap (2:Fin 5) 3 * Equiv.swap (3:Fin 5) 4)),
    ((Equiv.swap (1:Fin 5) 3 * Equiv.swap (3:Fin 5) 4), (Equiv.swap (0:Fin 5) 1 * Equiv.swap (3:Fin 5) 4))]

theorem key : ∀ g : P, Equiv.Perm.sign g = 1 →
    ∃ p ∈ T, Equiv.Perm.sign p.1 = 1 ∧ Equiv.Perm.sign p.2 = 1 ∧
      p.1*p.2*p.1⁻¹*p.2⁻¹ = g := by
  decide +kernel

end OMA.W247

theorem OMA.solution : type_of% @OMA.S_mse_2494916.main := by
  intro g hg
  obtain ⟨p, -, h1, h2, h3⟩ := OMA.W247.key g hg
  exact ⟨p.1, p.2, h1, h2, h3⟩
