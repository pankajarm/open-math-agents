import OMAStatements.S_mo_240468
import Mathlib

namespace OMA.W230b

def gg (f : Fin 3 → Fin 3 → Fin 3 → AddCircle (1 : ℝ)) : Fin 3 → Fin 3 → AddCircle (1 : ℝ) :=
  ![![(f 2 2 0), (f 1 1 1 + f 2 1 1 - f 2 1 2 + f 2 2 0 + f 2 2 1), ((5 : ℤ) • f 1 1 1 + (3 : ℤ) • f 1 2 2 - f 2 1 1 + (-2 : ℤ) • f 2 1 2 + f 2 2 0 + (2 : ℤ) • f 2 2 1)],
    ![((2 : ℤ) • f 2 2 0), (f 1 1 1 + f 1 2 2 - f 2 1 2 + f 2 2 0 + f 2 2 1), ((2 : ℤ) • f 1 1 1 + (2 : ℤ) • f 1 2 2 + (-2 : ℤ) • f 2 1 2 + (2 : ℤ) • f 2 2 1)],
    ![(0), (0), (0)]]

set_option maxHeartbeats 4000000 in
lemma key (f : Fin 3 → Fin 3 → Fin 3 → AddCircle (1 : ℝ))
    (hf : ∀ a b c d, OMA.S_mo_240468.differentialThree f a b c d = 0) (a b c : Fin 3) :
    f (-a) (-b) (-c) - f a b c = OMA.S_mo_240468.differentialTwo (gg f) a b c := by
  have h0 : f 0 0 0 - f 0 0 0 + f 0 0 0 - f 0 0 0 + f 0 0 0 = 0 := hf 0 0 0 0
  have h1 : f 0 0 1 - f 0 0 1 + f 0 0 1 - f 0 0 1 + f 0 0 0 = 0 := hf 0 0 0 1
  have h2 : f 0 0 2 - f 0 0 2 + f 0 0 2 - f 0 0 2 + f 0 0 0 = 0 := hf 0 0 0 2
  have h3 : f 0 1 0 - f 0 1 0 + f 0 1 0 - f 0 0 1 + f 0 0 1 = 0 := hf 0 0 1 0
  have h4 : f 0 1 1 - f 0 1 1 + f 0 1 1 - f 0 0 2 + f 0 0 1 = 0 := hf 0 0 1 1
  have h5 : f 0 1 2 - f 0 1 2 + f 0 1 2 - f 0 0 0 + f 0 0 1 = 0 := hf 0 0 1 2
  have h6 : f 0 2 0 - f 0 2 0 + f 0 2 0 - f 0 0 2 + f 0 0 2 = 0 := hf 0 0 2 0
  have h7 : f 0 2 1 - f 0 2 1 + f 0 2 1 - f 0 0 0 + f 0 0 2 = 0 := hf 0 0 2 1
  have h8 : f 0 2 2 - f 0 2 2 + f 0 2 2 - f 0 0 1 + f 0 0 2 = 0 := hf 0 0 2 2
  have h9 : f 1 0 0 - f 1 0 0 + f 0 1 0 - f 0 1 0 + f 0 1 0 = 0 := hf 0 1 0 0
  have h10 : f 1 0 1 - f 1 0 1 + f 0 1 1 - f 0 1 1 + f 0 1 0 = 0 := hf 0 1 0 1
  have h11 : f 1 0 2 - f 1 0 2 + f 0 1 2 - f 0 1 2 + f 0 1 0 = 0 := hf 0 1 0 2
  have h12 : f 1 1 0 - f 1 1 0 + f 0 2 0 - f 0 1 1 + f 0 1 1 = 0 := hf 0 1 1 0
  have h13 : f 1 1 1 - f 1 1 1 + f 0 2 1 - f 0 1 2 + f 0 1 1 = 0 := hf 0 1 1 1
  have h14 : f 1 1 2 - f 1 1 2 + f 0 2 2 - f 0 1 0 + f 0 1 1 = 0 := hf 0 1 1 2
  have h15 : f 1 2 0 - f 1 2 0 + f 0 0 0 - f 0 1 2 + f 0 1 2 = 0 := hf 0 1 2 0
  have h16 : f 1 2 1 - f 1 2 1 + f 0 0 1 - f 0 1 0 + f 0 1 2 = 0 := hf 0 1 2 1
  have h17 : f 1 2 2 - f 1 2 2 + f 0 0 2 - f 0 1 1 + f 0 1 2 = 0 := hf 0 1 2 2
  have h18 : f 2 0 0 - f 2 0 0 + f 0 2 0 - f 0 2 0 + f 0 2 0 = 0 := hf 0 2 0 0
  have h19 : f 2 0 1 - f 2 0 1 + f 0 2 1 - f 0 2 1 + f 0 2 0 = 0 := hf 0 2 0 1
  have h20 : f 2 0 2 - f 2 0 2 + f 0 2 2 - f 0 2 2 + f 0 2 0 = 0 := hf 0 2 0 2
  have h21 : f 2 1 0 - f 2 1 0 + f 0 0 0 - f 0 2 1 + f 0 2 1 = 0 := hf 0 2 1 0
  have h22 : f 2 1 1 - f 2 1 1 + f 0 0 1 - f 0 2 2 + f 0 2 1 = 0 := hf 0 2 1 1
  have h23 : f 2 1 2 - f 2 1 2 + f 0 0 2 - f 0 2 0 + f 0 2 1 = 0 := hf 0 2 1 2
  have h24 : f 2 2 0 - f 2 2 0 + f 0 1 0 - f 0 2 2 + f 0 2 2 = 0 := hf 0 2 2 0
  have h25 : f 2 2 1 - f 2 2 1 + f 0 1 1 - f 0 2 0 + f 0 2 2 = 0 := hf 0 2 2 1
  have h26 : f 2 2 2 - f 2 2 2 + f 0 1 2 - f 0 2 1 + f 0 2 2 = 0 := hf 0 2 2 2
  have h27 : f 0 0 0 - f 1 0 0 + f 1 0 0 - f 1 0 0 + f 1 0 0 = 0 := hf 1 0 0 0
  have h28 : f 0 0 1 - f 1 0 1 + f 1 0 1 - f 1 0 1 + f 1 0 0 = 0 := hf 1 0 0 1
  have h29 : f 0 0 2 - f 1 0 2 + f 1 0 2 - f 1 0 2 + f 1 0 0 = 0 := hf 1 0 0 2
  have h30 : f 0 1 0 - f 1 1 0 + f 1 1 0 - f 1 0 1 + f 1 0 1 = 0 := hf 1 0 1 0
  have h31 : f 0 1 1 - f 1 1 1 + f 1 1 1 - f 1 0 2 + f 1 0 1 = 0 := hf 1 0 1 1
  have h32 : f 0 1 2 - f 1 1 2 + f 1 1 2 - f 1 0 0 + f 1 0 1 = 0 := hf 1 0 1 2
  have h33 : f 0 2 0 - f 1 2 0 + f 1 2 0 - f 1 0 2 + f 1 0 2 = 0 := hf 1 0 2 0
  have h34 : f 0 2 1 - f 1 2 1 + f 1 2 1 - f 1 0 0 + f 1 0 2 = 0 := hf 1 0 2 1
  have h35 : f 0 2 2 - f 1 2 2 + f 1 2 2 - f 1 0 1 + f 1 0 2 = 0 := hf 1 0 2 2
  have h36 : f 1 0 0 - f 2 0 0 + f 1 1 0 - f 1 1 0 + f 1 1 0 = 0 := hf 1 1 0 0
  have h37 : f 1 0 1 - f 2 0 1 + f 1 1 1 - f 1 1 1 + f 1 1 0 = 0 := hf 1 1 0 1
  have h38 : f 1 0 2 - f 2 0 2 + f 1 1 2 - f 1 1 2 + f 1 1 0 = 0 := hf 1 1 0 2
  have h39 : f 1 1 0 - f 2 1 0 + f 1 2 0 - f 1 1 1 + f 1 1 1 = 0 := hf 1 1 1 0
  have h40 : f 1 1 1 - f 2 1 1 + f 1 2 1 - f 1 1 2 + f 1 1 1 = 0 := hf 1 1 1 1
  have h41 : f 1 1 2 - f 2 1 2 + f 1 2 2 - f 1 1 0 + f 1 1 1 = 0 := hf 1 1 1 2
  have h42 : f 1 2 0 - f 2 2 0 + f 1 0 0 - f 1 1 2 + f 1 1 2 = 0 := hf 1 1 2 0
  have h43 : f 1 2 1 - f 2 2 1 + f 1 0 1 - f 1 1 0 + f 1 1 2 = 0 := hf 1 1 2 1
  have h44 : f 1 2 2 - f 2 2 2 + f 1 0 2 - f 1 1 1 + f 1 1 2 = 0 := hf 1 1 2 2
  have h45 : f 2 0 0 - f 0 0 0 + f 1 2 0 - f 1 2 0 + f 1 2 0 = 0 := hf 1 2 0 0
  have h46 : f 2 0 1 - f 0 0 1 + f 1 2 1 - f 1 2 1 + f 1 2 0 = 0 := hf 1 2 0 1
  have h47 : f 2 0 2 - f 0 0 2 + f 1 2 2 - f 1 2 2 + f 1 2 0 = 0 := hf 1 2 0 2
  have h48 : f 2 1 0 - f 0 1 0 + f 1 0 0 - f 1 2 1 + f 1 2 1 = 0 := hf 1 2 1 0
  have h49 : f 2 1 1 - f 0 1 1 + f 1 0 1 - f 1 2 2 + f 1 2 1 = 0 := hf 1 2 1 1
  have h50 : f 2 1 2 - f 0 1 2 + f 1 0 2 - f 1 2 0 + f 1 2 1 = 0 := hf 1 2 1 2
  have h51 : f 2 2 0 - f 0 2 0 + f 1 1 0 - f 1 2 2 + f 1 2 2 = 0 := hf 1 2 2 0
  have h52 : f 2 2 1 - f 0 2 1 + f 1 1 1 - f 1 2 0 + f 1 2 2 = 0 := hf 1 2 2 1
  have h53 : f 2 2 2 - f 0 2 2 + f 1 1 2 - f 1 2 1 + f 1 2 2 = 0 := hf 1 2 2 2
  have h54 : f 0 0 0 - f 2 0 0 + f 2 0 0 - f 2 0 0 + f 2 0 0 = 0 := hf 2 0 0 0
  have h55 : f 0 0 1 - f 2 0 1 + f 2 0 1 - f 2 0 1 + f 2 0 0 = 0 := hf 2 0 0 1
  have h56 : f 0 0 2 - f 2 0 2 + f 2 0 2 - f 2 0 2 + f 2 0 0 = 0 := hf 2 0 0 2
  have h57 : f 0 1 0 - f 2 1 0 + f 2 1 0 - f 2 0 1 + f 2 0 1 = 0 := hf 2 0 1 0
  have h58 : f 0 1 1 - f 2 1 1 + f 2 1 1 - f 2 0 2 + f 2 0 1 = 0 := hf 2 0 1 1
  have h59 : f 0 1 2 - f 2 1 2 + f 2 1 2 - f 2 0 0 + f 2 0 1 = 0 := hf 2 0 1 2
  have h60 : f 0 2 0 - f 2 2 0 + f 2 2 0 - f 2 0 2 + f 2 0 2 = 0 := hf 2 0 2 0
  have h61 : f 0 2 1 - f 2 2 1 + f 2 2 1 - f 2 0 0 + f 2 0 2 = 0 := hf 2 0 2 1
  have h62 : f 0 2 2 - f 2 2 2 + f 2 2 2 - f 2 0 1 + f 2 0 2 = 0 := hf 2 0 2 2
  have h63 : f 1 0 0 - f 0 0 0 + f 2 1 0 - f 2 1 0 + f 2 1 0 = 0 := hf 2 1 0 0
  have h64 : f 1 0 1 - f 0 0 1 + f 2 1 1 - f 2 1 1 + f 2 1 0 = 0 := hf 2 1 0 1
  have h65 : f 1 0 2 - f 0 0 2 + f 2 1 2 - f 2 1 2 + f 2 1 0 = 0 := hf 2 1 0 2
  have h66 : f 1 1 0 - f 0 1 0 + f 2 2 0 - f 2 1 1 + f 2 1 1 = 0 := hf 2 1 1 0
  have h67 : f 1 1 1 - f 0 1 1 + f 2 2 1 - f 2 1 2 + f 2 1 1 = 0 := hf 2 1 1 1
  have h68 : f 1 1 2 - f 0 1 2 + f 2 2 2 - f 2 1 0 + f 2 1 1 = 0 := hf 2 1 1 2
  have h69 : f 1 2 0 - f 0 2 0 + f 2 0 0 - f 2 1 2 + f 2 1 2 = 0 := hf 2 1 2 0
  have h70 : f 1 2 1 - f 0 2 1 + f 2 0 1 - f 2 1 0 + f 2 1 2 = 0 := hf 2 1 2 1
  have h71 : f 1 2 2 - f 0 2 2 + f 2 0 2 - f 2 1 1 + f 2 1 2 = 0 := hf 2 1 2 2
  have h72 : f 2 0 0 - f 1 0 0 + f 2 2 0 - f 2 2 0 + f 2 2 0 = 0 := hf 2 2 0 0
  have h73 : f 2 0 1 - f 1 0 1 + f 2 2 1 - f 2 2 1 + f 2 2 0 = 0 := hf 2 2 0 1
  have h74 : f 2 0 2 - f 1 0 2 + f 2 2 2 - f 2 2 2 + f 2 2 0 = 0 := hf 2 2 0 2
  have h75 : f 2 1 0 - f 1 1 0 + f 2 0 0 - f 2 2 1 + f 2 2 1 = 0 := hf 2 2 1 0
  have h76 : f 2 1 1 - f 1 1 1 + f 2 0 1 - f 2 2 2 + f 2 2 1 = 0 := hf 2 2 1 1
  have h77 : f 2 1 2 - f 1 1 2 + f 2 0 2 - f 2 2 0 + f 2 2 1 = 0 := hf 2 2 1 2
  have h78 : f 2 2 0 - f 1 2 0 + f 2 1 0 - f 2 2 2 + f 2 2 2 = 0 := hf 2 2 2 0
  have h79 : f 2 2 1 - f 1 2 1 + f 2 1 1 - f 2 2 0 + f 2 2 2 = 0 := hf 2 2 2 1
  have h80 : f 2 2 2 - f 1 2 2 + f 2 1 2 - f 2 2 1 + f 2 2 2 = 0 := hf 2 2 2 2
  fin_cases a <;> fin_cases b <;> fin_cases c
  · show f 0 0 0 - f 0 0 0 = (f 2 2 0) - (f 2 2 0) + (f 2 2 0) - (f 2 2 0)
    module
  · show f 0 0 2 - f 0 0 1 = (f 1 1 1 + f 2 1 1 - f 2 1 2 + f 2 2 0 + f 2 2 1) - (f 1 1 1 + f 2 1 1 - f 2 1 2 + f 2 2 0 + f 2 2 1) + (f 1 1 1 + f 2 1 1 - f 2 1 2 + f 2 2 0 + f 2 2 1) - (f 2 2 0)
    linear_combination (norm := module) -h4 - h41 + h43 - h49
  · show f 0 0 1 - f 0 0 2 = ((5 : ℤ) • f 1 1 1 + (3 : ℤ) • f 1 2 2 - f 2 1 1 + (-2 : ℤ) • f 2 1 2 + f 2 2 0 + (2 : ℤ) • f 2 2 1) - ((5 : ℤ) • f 1 1 1 + (3 : ℤ) • f 1 2 2 - f 2 1 1 + (-2 : ℤ) • f 2 1 2 + f 2 2 0 + (2 : ℤ) • f 2 2 1) + ((5 : ℤ) • f 1 1 1 + (3 : ℤ) • f 1 2 2 - f 2 1 1 + (-2 : ℤ) • f 2 1 2 + f 2 2 0 + (2 : ℤ) • f 2 2 1) - (f 2 2 0)
    linear_combination (norm := module) (-2 : ℤ) • h0 - h5 + (2 : ℤ) • h28 - h29 - h36 - h40 + (-3 : ℤ) • h41 + (2 : ℤ) • h43 - h45 - h50
  · show f 0 2 0 - f 0 1 0 = ((2 : ℤ) • f 2 2 0) - ((2 : ℤ) • f 2 2 0) + (f 1 1 1 + f 2 1 1 - f 2 1 2 + f 2 2 0 + f 2 2 1) - (f 1 1 1 + f 2 1 1 - f 2 1 2 + f 2 2 0 + f 2 2 1)
    linear_combination (norm := module) -h3 + h6
  · show f 0 2 2 - f 0 1 1 = (f 1 1 1 + f 1 2 2 - f 2 1 2 + f 2 2 0 + f 2 2 1) - (f 1 1 1 + f 1 2 2 - f 2 1 2 + f 2 2 0 + f 2 2 1) + ((5 : ℤ) • f 1 1 1 + (3 : ℤ) • f 1 2 2 - f 2 1 1 + (-2 : ℤ) • f 2 1 2 + f 2 2 0 + (2 : ℤ) • f 2 2 1) - (f 1 1 1 + f 2 1 1 - f 2 1 2 + f 2 2 0 + f 2 2 1)
    linear_combination (norm := module) (-2 : ℤ) • h0 - h5 + h8 + (2 : ℤ) • h28 - h29 - h36 - h40 + (-2 : ℤ) • h41 + h43 - h45 + h49 - h50
  · show f 0 2 1 - f 0 1 2 = ((2 : ℤ) • f 1 1 1 + (2 : ℤ) • f 1 2 2 + (-2 : ℤ) • f 2 1 2 + (2 : ℤ) • f 2 2 1) - ((2 : ℤ) • f 1 1 1 + (2 : ℤ) • f 1 2 2 + (-2 : ℤ) • f 2 1 2 + (2 : ℤ) • f 2 2 1) + (f 2 2 0) - (f 1 1 1 + f 2 1 1 - f 2 1 2 + f 2 2 0 + f 2 2 1)
    linear_combination (norm := module) h4 - h5 + h7 + h41 - h43 + h49
  · show f 0 1 0 - f 0 2 0 = (0) - (0) + ((5 : ℤ) • f 1 1 1 + (3 : ℤ) • f 1 2 2 - f 2 1 1 + (-2 : ℤ) • f 2 1 2 + f 2 2 0 + (2 : ℤ) • f 2 2 1) - ((5 : ℤ) • f 1 1 1 + (3 : ℤ) • f 1 2 2 - f 2 1 1 + (-2 : ℤ) • f 2 1 2 + f 2 2 0 + (2 : ℤ) • f 2 2 1)
    linear_combination (norm := module) h3 - h6
  · show f 0 1 2 - f 0 2 1 = (0) - (0) + (f 2 2 0) - ((5 : ℤ) • f 1 1 1 + (3 : ℤ) • f 1 2 2 - f 2 1 1 + (-2 : ℤ) • f 2 1 2 + f 2 2 0 + (2 : ℤ) • f 2 2 1)
    linear_combination (norm := module) (2 : ℤ) • h0 + (2 : ℤ) • h5 - h7 + (-2 : ℤ) • h28 + h29 + h36 + h40 + (3 : ℤ) • h41 + (-2 : ℤ) • h43 + h45 + h50
  · show f 0 1 1 - f 0 2 2 = (0) - (0) + (f 1 1 1 + f 2 1 1 - f 2 1 2 + f 2 2 0 + f 2 2 1) - ((5 : ℤ) • f 1 1 1 + (3 : ℤ) • f 1 2 2 - f 2 1 1 + (-2 : ℤ) • f 2 1 2 + f 2 2 0 + (2 : ℤ) • f 2 2 1)
    linear_combination (norm := module) (2 : ℤ) • h0 + h5 - h8 + (-2 : ℤ) • h28 + h29 + h36 + h40 + (2 : ℤ) • h41 - h43 + h45 - h49 + h50
  · show f 2 0 0 - f 1 0 0 = (f 2 2 0) - ((2 : ℤ) • f 2 2 0) + ((2 : ℤ) • f 2 2 0) - ((2 : ℤ) • f 2 2 0)
    linear_combination (norm := module) h0 - h42 + h45
  · show f 2 0 2 - f 1 0 1 = (f 1 1 1 + f 2 1 1 - f 2 1 2 + f 2 2 0 + f 2 2 1) - (f 1 1 1 + f 1 2 2 - f 2 1 2 + f 2 2 0 + f 2 2 1) + (f 1 1 1 + f 1 2 2 - f 2 1 2 + f 2 2 0 + f 2 2 1) - ((2 : ℤ) • f 2 2 0)
    linear_combination (norm := module) h0 - h4 + h28 - h29 + h36 - h38 - h41 - h42 + h43 + h45 - h49
  · show f 2 0 1 - f 1 0 2 = ((5 : ℤ) • f 1 1 1 + (3 : ℤ) • f 1 2 2 - f 2 1 1 + (-2 : ℤ) • f 2 1 2 + f 2 2 0 + (2 : ℤ) • f 2 2 1) - ((2 : ℤ) • f 1 1 1 + (2 : ℤ) • f 1 2 2 + (-2 : ℤ) • f 2 1 2 + (2 : ℤ) • f 2 2 1) + ((2 : ℤ) • f 1 1 1 + (2 : ℤ) • f 1 2 2 + (-2 : ℤ) • f 2 1 2 + (2 : ℤ) • f 2 2 1) - ((2 : ℤ) • f 2 2 0)
    linear_combination (norm := module) -h0 - h5 + h28 - h37 - h40 + (-3 : ℤ) • h41 - h42 + (2 : ℤ) • h43 - h50
  · show f 2 2 0 - f 1 1 0 = ((2 : ℤ) • f 2 2 0) - (0) + (f 1 1 1 + f 1 2 2 - f 2 1 2 + f 2 2 0 + f 2 2 1) - (f 1 1 1 + f 1 2 2 - f 2 1 2 + f 2 2 0 + f 2 2 1)
    linear_combination (norm := module) -h0 - h36 + h42 - h45
  · show f 2 2 2 - f 1 1 1 = (f 1 1 1 + f 1 2 2 - f 2 1 2 + f 2 2 0 + f 2 2 1) - (0) + ((2 : ℤ) • f 1 1 1 + (2 : ℤ) • f 1 2 2 + (-2 : ℤ) • f 2 1 2 + (2 : ℤ) • f 2 2 1) - (f 1 1 1 + f 1 2 2 - f 2 1 2 + f 2 2 0 + f 2 2 1)
    linear_combination (norm := module) (-2 : ℤ) • h0 - h5 + h8 + (2 : ℤ) • h28 - h29 - h36 + (-3 : ℤ) • h41 + (2 : ℤ) • h43 - h45 - h50 + h53
  · show f 2 2 1 - f 1 1 2 = ((2 : ℤ) • f 1 1 1 + (2 : ℤ) • f 1 2 2 + (-2 : ℤ) • f 2 1 2 + (2 : ℤ) • f 2 2 1) - (0) + ((2 : ℤ) • f 2 2 0) - (f 1 1 1 + f 1 2 2 - f 2 1 2 + f 2 2 0 + f 2 2 1)
    linear_combination (norm := module) -h0 - h36 - h41 + h42 - h45
  · show f 2 1 0 - f 1 2 0 = (0) - (f 2 2 0) + ((2 : ℤ) • f 1 1 1 + (2 : ℤ) • f 1 2 2 + (-2 : ℤ) • f 2 1 2 + (2 : ℤ) • f 2 2 1) - ((2 : ℤ) • f 1 1 1 + (2 : ℤ) • f 1 2 2 + (-2 : ℤ) • f 2 1 2 + (2 : ℤ) • f 2 2 1)
    linear_combination (norm := module) h0 + h36 - h39 - h42 + h45
  · show f 2 1 2 - f 1 2 1 = (0) - (f 1 1 1 + f 2 1 1 - f 2 1 2 + f 2 2 0 + f 2 2 1) + ((2 : ℤ) • f 2 2 0) - ((2 : ℤ) • f 1 1 1 + (2 : ℤ) • f 1 2 2 + (-2 : ℤ) • f 2 1 2 + (2 : ℤ) • f 2 2 1)
    linear_combination (norm := module) h0 + h4 + h5 + (-2 : ℤ) • h28 + h29 + (3 : ℤ) • h41 + h42 + (-3 : ℤ) • h43 + h49 + h50
  · show f 2 1 1 - f 1 2 2 = (0) - ((5 : ℤ) • f 1 1 1 + (3 : ℤ) • f 1 2 2 - f 2 1 1 + (-2 : ℤ) • f 2 1 2 + f 2 2 0 + (2 : ℤ) • f 2 2 1) + (f 1 1 1 + f 1 2 2 - f 2 1 2 + f 2 2 0 + f 2 2 1) - ((2 : ℤ) • f 1 1 1 + (2 : ℤ) • f 1 2 2 + (-2 : ℤ) • f 2 1 2 + (2 : ℤ) • f 2 2 1)
    linear_combination (norm := module) (2 : ℤ) • h0 + h4 + h5 + (-2 : ℤ) • h28 + h29 + h36 + h40 + (4 : ℤ) • h41 + (-3 : ℤ) • h43 + h45 + h49 + h50
  · show f 1 0 0 - f 2 0 0 = (f 2 2 0) - (0) + (0) - (0)
    linear_combination (norm := module) -h0 + h42 - h45
  · show f 1 0 2 - f 2 0 1 = (f 1 1 1 + f 2 1 1 - f 2 1 2 + f 2 2 0 + f 2 2 1) - (0) + (0) - (0)
    linear_combination (norm := module) -h0 - h4 + h28 - h29 - h36 + h37 - h41 + h42 + h43 - h45 - h49
  · show f 1 0 1 - f 2 0 2 = ((5 : ℤ) • f 1 1 1 + (3 : ℤ) • f 1 2 2 - f 2 1 1 + (-2 : ℤ) • f 2 1 2 + f 2 2 0 + (2 : ℤ) • f 2 2 1) - (0) + (0) - (0)
    linear_combination (norm := module) (-3 : ℤ) • h0 - h5 + h28 + (-2 : ℤ) • h36 + h38 - h40 + (-3 : ℤ) • h41 + h42 + (2 : ℤ) • h43 + (-2 : ℤ) • h45 - h50
  · show f 1 2 0 - f 2 1 0 = ((2 : ℤ) • f 2 2 0) - (f 2 2 0) + (0) - (0)
    linear_combination (norm := module) -h0 - h36 + h39 + h42 - h45
  · show f 1 2 2 - f 2 1 1 = (f 1 1 1 + f 1 2 2 - f 2 1 2 + f 2 2 0 + f 2 2 1) - (f 1 1 1 + f 2 1 1 - f 2 1 2 + f 2 2 0 + f 2 2 1) + (0) - (0)
    module
  · show f 1 2 1 - f 2 1 2 = ((2 : ℤ) • f 1 1 1 + (2 : ℤ) • f 1 2 2 + (-2 : ℤ) • f 2 1 2 + (2 : ℤ) • f 2 2 1) - ((5 : ℤ) • f 1 1 1 + (3 : ℤ) • f 1 2 2 - f 2 1 1 + (-2 : ℤ) • f 2 1 2 + f 2 2 0 + (2 : ℤ) • f 2 2 1) + (0) - (0)
    linear_combination (norm := module) h0 + h36 + h40 + h41 - h42 + h45
  · show f 1 1 0 - f 2 2 0 = (0) - ((2 : ℤ) • f 2 2 0) + (0) - (0)
    linear_combination (norm := module) h0 + h36 - h42 + h45
  · show f 1 1 2 - f 2 2 1 = (0) - (f 1 1 1 + f 1 2 2 - f 2 1 2 + f 2 2 0 + f 2 2 1) + (0) - (0)
    linear_combination (norm := module) h0 + h36 + h41 - h42 + h45
  · show f 1 1 1 - f 2 2 2 = (0) - ((2 : ℤ) • f 1 1 1 + (2 : ℤ) • f 1 2 2 + (-2 : ℤ) • f 2 1 2 + (2 : ℤ) • f 2 2 1) + (0) - (0)
    linear_combination (norm := module) (2 : ℤ) • h0 + h5 - h8 + (-2 : ℤ) • h28 + h29 + h36 + (3 : ℤ) • h41 + (-2 : ℤ) • h43 + h45 + h50 - h53

end OMA.W230b

theorem OMA.solution : type_of% @OMA.S_mo_240468.main := by
  refine ⟨Fin 3, inferInstance, inferInstance, AddEquiv.neg (Fin 3), ?_, ?_⟩
  · rintro ⟨z, hz⟩
    have h1 := hz 1
    rw [add_sub_cancel_left, AddEquiv.neg_apply] at h1
    revert h1
    decide
  · intro f hf
    exact ⟨OMA.W230b.gg f, fun a b c => OMA.W230b.key f hf a b c⟩
