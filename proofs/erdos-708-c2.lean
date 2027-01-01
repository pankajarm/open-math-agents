import OMAStatements.S_erdos_708_c2
import Mathlib

namespace E708Pf
open OMA.S_erdos_708_c2

theorem exists_mult (m b : ℕ) (hb : 0 < b) : ∃ x, m ≤ x ∧ x ≤ m + b - 1 ∧ b ∣ x := by
  refine ⟨(m + b - 1) / b * b, ?_, Nat.div_mul_le_self _ _, Dvd.intro_left _ rfl⟩
  have h := Nat.lt_div_mul_add (a := m + b - 1) hb
  omega

theorem core (a b m : ℕ) (ha : 2 ≤ a) (hab : a < b) :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc m (m + b - 1) ∧ B.card ≤ 2 ∧ a * b ∣ ∏ x ∈ B, x := by
  obtain ⟨x, hx1, hx2, hbx⟩ := exists_mult m b (by omega)
  have hpair : ∀ y, m ≤ y → y ≤ m + b - 1 → y ≠ x → a * b ∣ x * y →
      ∃ B : Finset ℕ, B ⊆ Finset.Icc m (m + b - 1) ∧ B.card ≤ 2 ∧ a * b ∣ ∏ x ∈ B, x := by
    intro y hy1 hy2 hyx hdiv
    refine ⟨{x, y}, ?_, Finset.card_le_two, ?_⟩
    · intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_Icc]
      rcases hz with rfl | rfl <;> omega
    · rw [Finset.prod_pair (Ne.symm hyx)]
      exact hdiv
  by_cases h : ∃ y, m ≤ y ∧ y ≤ m + b - 1 ∧ y ≠ x ∧ a ∣ y
  · obtain ⟨y, hy1, hy2, hyx, hay⟩ := h
    apply hpair y hy1 hy2 hyx
    rw [mul_comm a b]
    exact Nat.mul_dvd_mul hbx hay
  · simp only [not_exists, not_and] at h
    obtain ⟨z, hz1, hz2, haz⟩ := exists_mult m a (by omega)
    have hzx : z = x := by
      by_contra hne
      exact h z hz1 (by omega) hne haz
    subst hzx
    have hlcm : Nat.lcm a b ∣ z := Nat.lcm_dvd haz hbx
    set d := Nat.gcd a b with hd
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left b (by omega)
    have hdb : d ∣ b := Nat.gcd_dvd_right a b
    have hda : d ≤ a := Nat.gcd_le_left b (by omega)
    have h2d : 2 * d ≤ b := by
      obtain ⟨t, ht⟩ := id hdb
      rcases t with _ | _ | t
      · omega
      · omega
      · rw [ht]
        nlinarith
    have hdz : d ∣ z := hdb.trans hbx
    have hab_eq : a * b = Nat.lcm a b * d := by
      rw [hd, mul_comm (Nat.lcm a b), Nat.gcd_mul_lcm]
    by_cases hup : z + d ≤ m + b - 1
    · apply hpair (z + d) (by omega) hup (by omega)
      rw [hab_eq]
      exact Nat.mul_dvd_mul hlcm (Nat.dvd_add hdz dvd_rfl)
    · apply hpair (z - d) (by omega) (by omega) (by omega)
      rw [hab_eq]
      exact Nat.mul_dvd_mul hlcm (Nat.dvd_sub hdz dvd_rfl)

theorem adm22 : AdmissibleSize 2 2 := by
  intro A hA hcard h2 I hI
  obtain ⟨m, rfl⟩ := hI
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hcard
  have hp : 2 ≤ p := h2 p (by simp)
  have hq : 2 ≤ q := h2 q (by simp)
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · have hmax : ({p, q} : Finset ℕ).max' hA = q := by
      apply le_antisymm
      · apply Finset.max'_le
        intro y hy
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        omega
      · exact Finset.le_max' _ q (by simp)
    rw [hmax, Finset.prod_pair hpq]
    exact core p q m hp hlt
  · have hmax : ({p, q} : Finset ℕ).max' hA = p := by
      apply le_antisymm
      · apply Finset.max'_le
        intro y hy
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        omega
      · exact Finset.le_max' _ p (by simp)
    rw [hmax, Finset.prod_pair hpq, mul_comm]
    exact core q p m hq hlt

theorem adm11 : AdmissibleSize 1 1 := by
  intro A hA hcard h2 I hI
  obtain ⟨m, rfl⟩ := hI
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hcard
  have ha : 2 ≤ a := h2 a (by simp)
  rw [Finset.max'_singleton, Finset.prod_singleton]
  obtain ⟨x, hx1, hx2, hax⟩ := exists_mult m a (by omega)
  refine ⟨{x}, ?_, by simp, by simpa using hax⟩
  intro z hz
  rw [Finset.mem_singleton] at hz
  rw [Finset.mem_Icc]
  omega

theorem not21 : ¬ AdmissibleSize 2 1 := by
  intro h
  obtain ⟨B, hB, hc, hd⟩ := h {2, 3} ⟨2, by simp⟩ (by decide) (by decide) (Finset.Icc 1 3)
    ⟨1, by rfl⟩
  have hprod : (∏ a ∈ ({2, 3} : Finset ℕ), a) = 6 := by rfl
  rw [hprod] at hd
  have key : ∀ B ∈ (Finset.Icc 1 3).powerset, B.card ≤ 1 → ¬ 6 ∣ ∏ b ∈ B, b := by decide
  exact key B (Finset.mem_powerset.2 hB) hc hd

theorem not10 : ¬ AdmissibleSize 1 0 := by
  intro h
  obtain ⟨B, -, hc, hd⟩ := h {2} ⟨2, by simp⟩ (by decide) (by decide) (Finset.Icc 1 2) ⟨1, by rfl⟩
  have hB : B = ∅ := Finset.card_eq_zero.1 (by omega)
  subst hB
  rw [Finset.prod_empty, Finset.prod_singleton] at hd
  omega

theorem mono (n k k' : ℕ) (h : AdmissibleSize n k) (hk : k ≤ k') : AdmissibleSize n k' := by
  intro A hA hcard h2 I hI
  obtain ⟨B, hB, hc, hd⟩ := h A hA hcard h2 I hI
  exact ⟨B, hB, hc.trans hk, hd⟩

theorem value_of (n v : ℕ) (hv : AdmissibleSize n v) (hlt : ∀ k < v, ¬ AdmissibleSize n k) :
    g n = v := by
  apply le_antisymm (Nat.sInf_le hv)
  apply le_csInf ⟨v, hv⟩
  intro k hk
  by_contra hcon
  exact hlt k (by omega) hk

end E708Pf

theorem OMA.solution : type_of% @OMA.S_erdos_708_c2.main := by
  refine ⟨E708Pf.value_of 1 1 E708Pf.adm11 ?_, E708Pf.value_of 2 2 E708Pf.adm22 ?_⟩
  · intro k hk h
    exact E708Pf.not10 (E708Pf.mono 1 k 0 h (by omega))
  · intro k hk h
    exact E708Pf.not21 (E708Pf.mono 2 k 1 h (by omega))
