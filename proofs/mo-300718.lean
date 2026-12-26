import OMAStatements.S_mo_300718
import Mathlib

namespace OMA_H_S
open OMA.S_mo_300718

lemma one (r : Triple) (G : Coeff) (h : Skew G) :
    contraction r G = -obstruction r (twist G) := by
  have d : ∀ i j, G i j j = 0 := fun i j => by have := h i j j; linarith
  have h10 : ∀ i, G i 1 0 = -G i 0 1 := fun i => h i 1 0
  have h20 : ∀ i, G i 2 0 = -G i 0 2 := fun i => h i 2 0
  have h21 : ∀ i, G i 2 1 = -G i 1 2 := fun i => h i 2 1
  simp [contraction, cotton, off, sch, twist, obstruction, Fin.sum_univ_three, h10, h20, h21]
  ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_300718.main := by
  open OMA.S_mo_300718 in
  refine ⟨⟨OMA_H_S.one, ?_, ?_⟩, ?_⟩
  · intro r G hG h12 h01
    have e : contraction r G = -((r 0 - r 1)^2 * twist G 0) := by
      rw [OMA_H_S.one r G hG]; unfold obstruction; rw [← h12]; ring
    rw [e, neg_eq_zero, mul_eq_zero]
    have : (r 0 - r 1)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 h01)
    simp [this]
  · intro X _ _ r G W hr hW h
    have hd : Dense (regular r) := by
      unfold regular
      have ho : ∀ i j, IsOpen (frontier {p | r p i = r p j})ᶜ :=
        fun i j => isClosed_frontier.isOpen_compl
      have hdd : ∀ i j, Dense (frontier {p | r p i = r p j})ᶜ := fun i j =>
        interior_eq_empty_iff_dense_compl.1
          (interior_frontier (isClosed_eq (hr i) (hr j)))
      refine dense_iInter_of_isOpen (fun i => isOpen_iInter_of_finite (ho i)) (fun i => ?_)
      exact dense_iInter_of_isOpen (ho i) (hdd i)
    refine ⟨hd, ?_, ?_⟩
    · intro h0 p hp
      obtain ⟨hs, hw⟩ := h p hp
      rw [h0 p, eq_comm, abs_eq_zero, OMA_H_S.one _ _ hs, neg_eq_zero] at hw
      exact hw
    · intro h0 p
      have : W = fun _ => 0 := by
        refine Continuous.ext_on hd hW continuous_const (fun q hq => ?_)
        obtain ⟨hs, hw⟩ := h q hq
        rw [hw, OMA_H_S.one _ _ hs, h0 q hq]
        simp
      rw [this]
  · unfold ExampleMetric
    let F : ℝ → ℝ := fun c => (3-c)*(c-1)^2 + 2*(1+c)*(2-c)*(3-c) - c*(1+c)*(2-c)*(c-1)^2
    have hF : Continuous F := by unfold F; fun_prop
    have h0 : (0:ℝ) ∈ Set.Ioo (F (-2)) (F (-1)) := by
      constructor <;> norm_num [F]
    obtain ⟨c, ⟨h1, h2⟩, hc⟩ :=
      intermediate_value_Ioo (by norm_num : (-2:ℝ) ≤ -1) hF.continuousOn h0
    have hu : Real.sqrt (-c) ^ 2 = -c := Real.sq_sqrt (by linarith)
    have hv : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hu0 : 0 < Real.sqrt (-c) := Real.sqrt_pos.2 (by linarith)
    have hv0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    generalize Real.sqrt (-c) = u at hu hu0
    generalize Real.sqrt 2 = v at hv hv0
    have hune := hu0.ne'
    have hvne := hv0.ne'
    have hsk : Skew (koszul (bracket ![1, 2, c])) := by
      intro i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [koszul, bracket] <;> ring
    refine ⟨c, ![u*v, u, v], ![(c-1)*(3-c)/2, (3-c)*(1+c)/2, (1+c)*(c-1)/2],
      h1, h2, ?_, ?_, hsk, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact mul_pos hu0 hv0
      · exact hu0
      · exact hv0
    · intro i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [bracket] <;> field_simp <;>
        (try rw [hu]) <;> (try rw [hv]) <;> ring
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [ricci, koszul, bracket, Fin.sum_univ_three] <;> ring
    · change (c-1)*(3-c)/2 < (3-c)*(1+c)/2
      nlinarith
    · change (3-c)*(1+c)/2 < (1+c)*(c-1)/2
      nlinarith [mul_pos (show 0 < -(1+c) by linarith) (show 0 < 4 - 2*c by linarith)]
    · intro i
      have t0 : twist (koszul (bracket ![1, 2, c])) 0 = 1 := by
        simp [twist, koszul, bracket]; ring
      have t1 : twist (koszul (bracket ![1, 2, c])) 1 = 2 := by
        simp [twist, koszul, bracket]; ring
      have t2 : twist (koszul (bracket ![1, 2, c])) 2 = c := by
        simp [twist, koszul, bracket]; ring
      fin_cases i
      · change twist (koszul (bracket ![1, 2, c])) 0 ≠ 0
        rw [t0]; norm_num
      · change twist (koszul (bracket ![1, 2, c])) 1 ≠ 0
        rw [t1]; norm_num
      · change twist (koszul (bracket ![1, 2, c])) 2 ≠ 0
        rw [t2]; linarith
    · have e : cotton ![(c-1)*(3-c)/2, (3-c)*(1+c)/2, (1+c)*(c-1)/2]
          (koszul (bracket ![1, 2, c])) 2
          = (-(1+c))/2 * (-(1+c)*(2-c)) + (1-c)/2 * (c-1)^2 := by
        simp [cotton, off, sch, koszul, bracket]; ring
      rw [e]
      have a : 0 < -(1+c) := by linarith
      have b : 0 < 2 - c := by linarith
      have d : 0 < 1 - c := by linarith
      have g : 0 < (c-1)^2 := by nlinarith
      have := mul_pos (half_pos a) (mul_pos a b)
      have := mul_pos (half_pos d) g
      linarith
    · rw [OMA_H_S.one _ _ hsk, neg_eq_zero]
      have t0 : twist (koszul (bracket ![1, 2, c])) 0 = 1 := by
        simp [twist, koszul, bracket]; ring
      have t1 : twist (koszul (bracket ![1, 2, c])) 1 = 2 := by
        simp [twist, koszul, bracket]; ring
      have t2 : twist (koszul (bracket ![1, 2, c])) 2 = c := by
        simp [twist, koszul, bracket]; ring
      unfold obstruction
      rw [t0, t1, t2]
      simp
      unfold F at hc
      linear_combination hc
