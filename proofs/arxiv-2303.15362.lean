import OMAStatements.S_arxiv_2303_15362
import Mathlib

namespace OMA.W231c

def gxx : Fin 3 → Fin 3 → Bool := fun _ _ => false

def gxy : Fin 3 → Fin 3 → Bool := fun i j => decide (i = j) || (decide (i = 1) && decide (j = 2))

end OMA.W231c

open OMA.W231c in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2303_15362.main) := by
  intro h
  have hv : OMA.S_arxiv_2303_15362.validGraph gxx gxy = true := by decide +kernel
  have h1 := (h 3 gxx gxy (by norm_num) hv 2 (by norm_num)).2 2
  revert h1
  decide +kernel
