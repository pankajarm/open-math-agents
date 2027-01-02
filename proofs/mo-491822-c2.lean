import OMAStatements.S_mo_491822_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

theorem OMA.solution : type_of% @OMA.S_mo_491822_c2.main := by
  intro B _ _ tr h τ good U F T q ε cyc cs hn hom sq gc gs qu cu cl cr cf gt ht he hm cq cF tU R S
  have qq := (cu q qu).1
  have rq : q*R = R := by simp only [R, ← mul_assoc, qq]
  have qr : R*q = R := by simp only [R, mul_assoc, qq]
  have gr : good R := gc T gt
  have terr (x) (hx : x ∈ U) : |tr (x*R*R) - τ x| ≤ 2*ε := by
    obtain ⟨qx,xq,_⟩ := cu x hx
    have eq : x*R*R - x*T*T*q = x*(T*q-q*T)*(T*q) := by
      simp only [R, mul_sub, sub_mul, ← mul_assoc, xq]
      rw [mul_assoc (x*T) q q, qq]
    have rot : tr (x*T*T*q) = tr (x*T*T) := by
      rw [cyc, ← mul_assoc, ← mul_assoc, qx]
    have bound : |tr (x*R*R) - tr (x*T*T)| ≤ ε := by
      rw [← rot, ← map_sub, eq]
      exact (cs _ _).trans ((mul_le_mul ((cl x hx _).trans cq)
        ((cr T).trans ht.le) (hn _) he).trans (mul_one ε).le)
    rw [← sub_add_sub_cancel (tr (x*R*R)) (tr (x*T*T)) (τ x)]
    exact (abs_add_le _ _).trans ((add_le_add bound (tU x hx)).trans (two_mul ε).symm.le)
  have mass := terr q qu
  rw [rq, sq R gr] at mass
  have low : τ q - 2*ε ≤ h R ^ 2 := by linarith [(abs_le.mp mass).1]
  have hp : 0 < h R := (hn R).lt_of_ne (by
    intro hh
    rw [← hh] at low
    linarith)
  have hi := inv_pos.mpr hp
  refine ⟨low, gs _ hi R gr, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hom _ hi R).trans (inv_mul_cancel₀ hp.ne')
  · simp only [S, mul_smul_comm, rq]
  · simp only [S, smul_mul_assoc, qr]
  · intro x hx
    obtain ⟨qx,xq⟩ := cf x hx
    have eq : x*R-R*x = q*(x*T-T*x)*q := by
      simp only [R, mul_sub, sub_mul, ← mul_assoc, xq, qx]
      rw [mul_assoc (q*T) q x, qx, mul_assoc (q*T) x q, xq]
    simp only [S, mul_smul_comm, smul_mul_assoc, ← smul_sub, hom _ hi, eq]
    rw [div_eq_mul_inv, mul_comm ε]
    exact mul_le_mul_of_nonneg_left ((cr _).trans ((cl q qu _).trans (cF x hx))) hi.le
  · intro x hx
    have tp : 0 < τ q := by linarith
    have a : |τ x / τ q| ≤ 1 := by
      rw [abs_div, abs_of_pos tp, div_le_iff₀ tp, one_mul]
      exact (cu x hx).2.2
    have b : |τ x / τ q * (h R ^ 2 - τ q)| ≤ 2*ε := by
      rw [abs_mul]
      exact (mul_le_mul a mass (abs_nonneg _) zero_le_one).trans (one_mul _).le
    have eq : tr (x*S*S) - τ x / τ q =
        ((tr (x*R*R) - τ x) - τ x / τ q * (h R ^ 2 - τ q)) / h R ^ 2 := by
      simp only [S, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
      field_simp
      <;> ring
    rw [eq, abs_div, abs_of_pos (pow_pos hp 2)]
    have bound := (abs_sub _ _).trans (add_le_add (terr x hx) b)
    rw [show 2*ε + 2*ε = 4*ε by ring] at bound
    exact div_le_div₀ (by linarith) bound (by linarith) low
