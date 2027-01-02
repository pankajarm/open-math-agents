import OMAStatements.S_mo_324403_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_324403_c2

theorem OMA.solution : type_of% @OMA.S_mo_324403_c2.main := by
  intro X H ρ w I V G smooth compact A L D M hD hM hw hsmall hshell hcut Q htri hdense hpair hid
  have core : ∀ v, ∀ ε : ℝ, 0 < ε → ∃ z, compact z ∧ Q v z < ε := by
    intro v ε hε
    obtain ⟨y,hy,hyv⟩ := hdense v (ε / 4) (by positivity)
    obtain ⟨B,hB,h⟩ := hcut y hy
    let η := ε / (16 * D * B)
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨r,hr,hr1,hsmall'⟩ := hsmall η hη
    obtain ⟨z,hz,hc⟩ := h r hr hr1
    refine ⟨z, hz, ?_⟩
    have hq : Q y z ≤ D * (η * (2 * B)) := by
      apply hshell r _ hr hr1 (by positivity)
      · intro x hx
        obtain ⟨hv,hg⟩ := (hc x).2.2.2 hx
        simp [hv,hg]
      · intro x hx
        obtain ⟨hg,hv,hgr,_⟩ := hc x
        have h1 : r * V y z x ≤ B := by
          exact (mul_le_mul_of_nonneg_left hv hr.le).trans (mul_le_of_le_one_left hB.le hr1)
        have h2 : r * ρ x * G y z x ≤ B := by
          apply le_trans _ hgr
          rw [sq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hr.le) hg
        calc
          _ = w x * (r * V y z x + r * ρ x * G y z x) := by ring
          _ ≤ w x * (2 * B) := mul_le_mul_of_nonneg_left (by linarith) (hw x)
          _ ≤ η * (2 * B) := mul_le_mul_of_nonneg_right (hsmall' x hx) (by positivity)
    have he : η * (16 * D * B) = ε := div_mul_cancel₀ _ (by positivity)
    linarith [htri v y z]
  refine ⟨core, ?_⟩
  intro v
  by_contra hne
  have hn : A v + L v ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_left h)
  have hp : 0 < (A v + L v)^2 := sq_pos_of_ne_zero hn
  obtain ⟨z,hz,hq⟩ := core v ((A v + L v)^2 / (4 * M)) (by positivity)
  have hlt := (lt_div_iff₀ (by positivity : 0 < 4 * M)).mp hq
  obtain ⟨ha,hl⟩ := hpair v z
  rw [hid z hz] at ha
  linarith [sq_nonneg (A v + L z - (L v - L z))]
