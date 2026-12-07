import OMAStatements.S_mo_439875
import Mathlib

namespace OMA.W200

open OMA.S_mo_439875 in
def PP : DiagramPair 4 := (![[1],[2],[3],[1,1,1]], ![[1],[2],[3],[2,1,1]])
open OMA.S_mo_439875 in
def VV : Fin 3 → DiagramPair 4 := ![
  (![[1],[2],[3],[3,1]], ![[1],[2],[3],[3,1]]),
  (![[1],[2],[3],[1,1]], ![[1],[2],[3],[2,2]]),
  (![[1],[2],[1,1],[1,1,1,1]], ![[1],[2],[2,1],[1,1,1,1]])]

open OMA.S_mo_439875 in
theorem notBin : ¬ BinaryDecomposition := by
  intro h
  have hP : Admissible PP := by unfold Admissible partitionRows PP; decide
  have hv : ∀ j, Admissible (VV j) := by unfold Admissible partitionRows VV; decide
  have hinj : Function.Injective VV := by unfold VV; decide
  have hne : ∀ j, VV j ≠ PP := by unfold VV PP; decide
  have hbal : OMA.S_mo_439875.Balanced PP VV (fun _ => 1) := by unfold OMA.S_mo_439875.Balanced rowCount PP VV; decide
  have hmin : OMA.S_mo_439875.Minimal PP VV := by
    intro b hb hB j
    have e1 := hB (false, 0)
    have e2 := hB (false, 2)
    have e3 := hB (true, 1)
    simp [rowCount, PP, VV, Fin.sum_univ_succ] at e1 e2 e3
    obtain ⟨i, hi⟩ := hb
    fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> omega
  have := h 4 (by norm_num) PP hP 3 (by norm_num) VV hinj hv hne (fun _ => 1) (fun _ => one_pos)
    (Nat.dvd_one.mp (Finset.gcd_dvd (Finset.mem_univ 0))) hbal hmin
  omega

end OMA.W200

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439875.main) := fun h => OMA.W200.notBin h.2
