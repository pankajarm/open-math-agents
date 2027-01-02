import OMAStatements.S_arxiv_2011_11206_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2011_11206_c2

open Complex
open scoped ComplexConjugate

private theorem parametrized (p : ℕ) (t : ℂ) :
    (t^(p+1))^p = (conj (conj (t^p)))^(p+1) := by
  rw [starRingEnd_self_apply, ← pow_mul, ← pow_mul, Nat.mul_comm]

private theorem uniqueSize {p : ℕ} (hp : 2 ≤ p) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (eq : u^(p+1)+u^p = v^(p+1)+v^p) : u = v := by
  have mono (x y : ℝ) (h : x < y) (hx : 0 ≤ x) :
      x^(p+1)+x^p < y^(p+1)+y^p :=
    add_lt_add (pow_lt_pow_left₀ h hx (by omega)) (pow_lt_pow_left₀ h hx (by omega))
  rcases lt_trichotomy u v with lt | he | gt
  · exact (ne_of_lt (mono _ _ lt hu) eq).elim
  · exact he
  · exact (ne_of_lt (mono _ _ gt hv) eq.symm).elim

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_11206_c2.main := by
  intro p hp
  have param (z w : ℂ) (hw : w ≠ 0) :
      z^p = (conj w)^(p+1) ↔
      z = (z / conj w)^(p+1) ∧ w = conj ((z / conj w)^p) := by
    constructor
    · intro eq
      have h : conj w ≠ 0 := by simpa using hw
      have ht : (z / conj w)^p = conj w := by
        rw [div_pow, eq, pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ h)]
      constructor
      · rw [pow_succ, ht, mul_comm, div_mul_cancel₀ _ h]
      · rw [ht, starRingEnd_self_apply]
    · rintro ⟨a,b⟩
      exact (congrArg (fun s => s^p) a).trans
        ((parametrized p (z / conj w)).trans (congrArg (fun s => (conj s)^(p+1)) b.symm))
  refine ⟨param, ?_⟩
  intro r hr z w
  constructor
  · rintro ⟨eq,size⟩
    have hw : w ≠ 0 := by
      intro h
      subst w
      have hz : z = 0 := by
        by_contra hn
        exact (pow_ne_zero p hn) (by simpa using eq)
      rw [hz] at size
      have hpos := add_pos (pow_pos hr (p+1)) (pow_pos hr p)
      simp at size
      linarith
    let t := z / conj w
    obtain ⟨a,b⟩ := (param z w hw).mp eq
    have size' : normSq t = r := by
      apply uniqueSize hp (normSq_nonneg _) hr.le
      rw [← map_pow, ← map_pow, ← normSq_conj (t^p)]
      exact (congrArg₂ (fun x y => normSq x + normSq y) a.symm b.symm).trans size
    refine ⟨t, ⟨size',a,b⟩, ?_⟩
    rintro s ⟨hs, hz, he⟩
    have sn : s ≠ 0 := normSq_pos.mp (hs.symm ▸ hr)
    unfold t
    rw [hz, he, starRingEnd_self_apply, pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ sn)]
  · rintro ⟨t,⟨ht,rfl,rfl⟩,_⟩
    exact ⟨parametrized p t, by rw [normSq_conj, map_pow, map_pow, ht]⟩
