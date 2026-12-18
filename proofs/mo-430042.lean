import OMAStatements.S_mo_430042
import Mathlib
-- Credit: @pankajarm

namespace X232w1C
open OMA.S_mo_430042

theorem finSum_eq : ∀ {r : Nat} (f : Fin r → Int), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | r + 1, f => by
    rw [Fin.sum_univ_castSucc, ← finSum_eq]
    rfl

theorem bil_eq {r : Nat} (M : Fin r → Fin r → Int) (u v : Fin r → Int) :
    bilinForm M u v = ∑ i, u i * ∑ j, M i j * v j := by
  unfold bilinForm matVec
  simp only [finSum_eq]

theorem matVec_eq {r : Nat} (M : Fin r → Fin r → Int) (v : Fin r → Int) (i : Fin r) :
    matVec M v i = ∑ j, M i j * v j := by
  unfold matVec
  rw [finSum_eq]

theorem negLemma (r : Nat) (E : ExceptionalIntersection r) (v : Fin r → Int)
    (h : ∀ i, matVec E.M v i ≤ 0) : ∀ i, 0 ≤ v i := by
  set M := E.M with hM
  let w : Fin r → Int := fun i => max (-v i) 0
  let p : Fin r → Int := fun i => max (v i) 0
  have hv : ∀ j, v j = p j - w j := by
    intro j
    simp only [p, w]
    rcases le_total 0 (v j) with hj | hj
    · rw [max_eq_left hj, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hj, max_eq_left (by linarith)]; ring
  have key : ∑ i, w i * ∑ j, M i j * v j =
      ∑ i, ∑ j, w i * M i j * p j - ∑ i, w i * ∑ j, M i j * w j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hv j]; ring
  have S1 : ∑ i, w i * ∑ j, M i j * v j ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    have hi := h i
    rw [matVec_eq] at hi
    have : 0 ≤ w i := le_max_right _ _
    nlinarith
  have S2 : 0 ≤ ∑ i, ∑ j, w i * M i j * p j := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i = j
    · subst hij
      have : w i * p i = 0 := by
        simp only [w, p]
        rcases le_total 0 (v i) with hj | hj
        · rw [max_eq_right (by linarith)]; ring
        · rw [max_eq_right hj]; ring
      calc (0:Int) = (w i * p i) * M i i := by rw [this]; ring
        _ = w i * M i i * p i := by ring
        _ ≤ w i * M i i * p i := le_refl _
    · have h1 : 0 ≤ w i := le_max_right _ _
      have h2 : 0 ≤ p j := le_max_right _ _
      have h3 : 0 ≤ M i j := E.off_diag_nonneg i j hij
      exact mul_nonneg (mul_nonneg h1 h3) h2
  have B0 : bilinForm M w w = 0 := by
    have hle := E.neg_semidef w
    rw [bil_eq] at hle ⊢
    linarith
  have hw := E.neg_def w B0
  intro i
  have := hw i
  simp only [w] at this
  have := le_max_left (-v i) 0
  linarith

theorem part1 (r : Nat) (E : ExceptionalIntersection r) (v : Fin r → Int) :
    ((∀ i, matVec E.M v i ≤ 0) → ∀ i, 0 ≤ v i) ∧
      ((∀ i, matVec E.M v i = 0) → ∀ i, v i = 0) := by
  refine ⟨negLemma r E v, fun h i => ?_⟩
  have a := negLemma r E v (fun i => (h i).le) i
  have b := negLemma r E (fun j => - v j) (fun i => by
    have := h i
    rw [matVec_eq] at this ⊢
    have e : ∑ j, E.M i j * (-v j) = -∑ j, E.M i j * v j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e, this]; simp) i
  linarith

theorem eqOfSub (G : AbGroupData) (a b : G.El) (h : abSub G a b = G.zero) : a = b := by
  unfold abSub at h
  have h1 : G.add (G.add a (G.neg b)) b = G.add G.zero b := by rw [h]
  rw [G.add_assoc, G.zero_add, G.add_comm (G.neg b) b] at h1
  have h2 : G.add b (G.neg b) = G.zero := by rw [G.add_comm]; exact G.add_left_neg b
  rw [h2, G.add_comm, G.zero_add] at h1
  exact h1

theorem coeffK (B : BirationalSystem) {W Z : B.Model} (p : B.Mor W Z) (F : B.Val)
    (hF : B.IsDivisorOn F Z) : B.coeff F (B.K W) = B.coeff F (B.K Z) := by
  rw [eqOfSub _ _ _ (B.ramif_zero_on_strict p F hF), B.coeff_pb_on_strict p F _ hF]

theorem part2 (B : BirationalSystem) (Y W1 W2 : B.Model)
      (q1 : B.Mor W1 Y) (q2 : B.Mor W2 Y) (ΔY : B.Divs Y) (F : B.Val)
      (h1 : B.IsDivisorOn F W1) (h2 : B.IsDivisorOn F W2) :
      discrepVia B q1 ΔY F = discrepVia B q2 ΔY F := by
  obtain ⟨W3, p1, p2, hc⟩ := B.commonDom q1 q2
  unfold discrepVia
  have e1 := coeffK B p1 F h1
  have e2 := coeffK B p2 F h2
  have f1 : B.coeff F (B.pb q1 (B.divAdd (B.K Y) ΔY)) =
      B.coeff F (B.pb (B.compMor q1 p1) (B.divAdd (B.K Y) ΔY)) := by
    rw [B.pb_comp, B.coeff_pb_on_strict p1 F _ h1]
  have f2 : B.coeff F (B.pb q2 (B.divAdd (B.K Y) ΔY)) =
      B.coeff F (B.pb (B.compMor q2 p2) (B.divAdd (B.K Y) ΔY)) := by
    rw [B.pb_comp, B.coeff_pb_on_strict p2 F _ h2]
  rw [← e1, ← e2, f1, f2, hc]

theorem part3 (B : BirationalSystem) (X Y Z : B.Model)
      (f : B.Mor Y X) (g : B.Mor Z X) (ΔY : B.Divs Y) (ΔX : B.Divs X) (F : B.Val)
      (hrel : B.divAdd (B.K Y) ΔY = B.pb f (B.divAdd (B.K X) ΔX))
      (hZ : B.IsDivisorOn F Z) :
      ∃ (W : B.Model) (p : B.Mor W Z) (q : B.Mor W Y),
        B.compMor g p = B.compMor f q ∧
        B.IsDivisorOn F W ∧
        discrepVia B q ΔY F = discrepVia B (B.compMor g p) ΔX F ∧
        discrepVia B (B.compMor g p) ΔX F = discrepVia B g ΔX F := by
  obtain ⟨W, p, q, hc⟩ := B.commonDom g f
  refine ⟨W, p, q, hc, B.lift_divisor p F hZ, ?_, ?_⟩
  · unfold discrepVia
    rw [hrel, ← B.pb_comp, hc]
  · unfold discrepVia
    rw [coeffK B p F hZ, B.pb_comp, B.coeff_pb_on_strict p F _ hZ]

def EW : ExceptionalIntersection 2 where
  M := matW
  symm := by decide
  off_diag_nonneg := by decide
  neg_semidef := by
    intro v
    rw [bil_eq]
    simp only [Fin.sum_univ_two]
    have a : matW 0 0 = -2 := rfl
    have b : matW 0 1 = 1 := rfl
    have c : matW 1 0 = 1 := rfl
    have d : matW 1 1 = -1 := rfl
    rw [a, b, c, d]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 - v 1)]
  neg_def := by
    intro v hv
    rw [bil_eq] at hv
    simp only [Fin.sum_univ_two] at hv
    have a : matW 0 0 = -2 := rfl
    have b : matW 0 1 = 1 := rfl
    have c : matW 1 0 = 1 := rfl
    have d : matW 1 1 = -1 := rfl
    rw [a, b, c, d] at hv
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 - v 1)]
    have h1 : v 1 = 0 := by
      rw [h0] at hv
      nlinarith [sq_nonneg (v 1)]
    intro i
    fin_cases i
    · exact h0
    · exact h1

theorem part4 : (¬ FanRefines fanZ fanY ∧
     ¬ FanRefines fanY fanZ ∧
     FanRefines fanW fanY ∧
     FanRefines fanW fanZ ∧
     (∃ E : ExceptionalIntersection 2, E.M = matW) ∧
     matVec matW pullbackE ⟨1, Nat.lt_succ_self 1⟩ = 0 ∧
     matVec matW pullbackE ⟨0, Nat.zero_lt_succ 1⟩ = -1 ∧
     relDiscrepWY ⟨1, Nat.lt_succ_self 1⟩ = toricDiscrepA2 (1, 2) ∧
     relCanWY ⟨1, Nat.lt_succ_self 1⟩ ≠ toricDiscrepA2 (1, 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨EW, rfl⟩, by decide, by decide, by decide, by decide⟩
  · intro h
    have := h (1, 1) (by simp [fanY])
    simp [fanZ] at this
  · intro h
    have := h (1, 2) (by simp [fanZ])
    simp [fanY] at this
  · intro r hr
    simp only [fanY, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [fanW]
  · intro r hr
    simp only [fanZ, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [fanW]

end X232w1C

theorem OMA.solution : type_of% @OMA.S_mo_430042.main :=
  ⟨X232w1C.part1, X232w1C.part2, X232w1C.part3, X232w1C.part4⟩
