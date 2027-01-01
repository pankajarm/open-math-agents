import OMAStatements.S_oeis_a037109_c2
import Mathlib.Init

open OMA.S_oeis_a037109_c2

private theorem closed (x : Nat) (h : x%23 ∈ residues) :
    step x % 23 ∈ residues := by
  unfold step
  split
  · rw [show (23*x+1)%23 = 1 by omega]
    decide
  · next hx =>
    have ht : ∀ i : Fin 46, i.val%2 = 0 → i.val%23 ∈ residues →
        i.val/2%23 ∈ residues := by decide +kernel
    have he : x%46/2%23 ∈ residues := ht ⟨x%46,by omega⟩ (by change x%46%2 = 0; omega)
      (by change x%46%23 ∈ residues; rw [show x%46%23 = x%23 by omega]; exact h)
    rw [show x/2%23 = x%46/2%23 by omega]
    exact he

private def samples : List Nat := [1,668,0,545,13,544,113,2,15,543,16]

set_option maxRecDepth 4096 in
private theorem seen : samples.map (fun n => run 3 n % 23) = residues := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a037109_c2.main := by
  refine ⟨?_,?_,?_⟩
  · intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n+1+4 = n+4+1 by omega]
      exact congrArg step ih
  · intro n
    induction n with
    | zero => decide
    | succ n ih => exact closed _ ih
  · intro r hr
    rw [← seen] at hr
    obtain ⟨n,hn,he⟩ := List.mem_map.mp hr
    have bound : ∀ n ∈ samples, n ≤ 668 := by decide
    exact ⟨n,bound n hn,he⟩
