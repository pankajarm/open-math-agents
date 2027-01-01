import OMAStatements.S_arxiv_1901_01746_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open OMA.S_arxiv_1901_01746_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_01746_c2.main := by
  intro T V gt ft av mv ρ B P e hmul _ hp hs hi he hfix hdim
  have hcard : (Fintype.card T : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have projected (v : V) : (∑ t : T, ρ t v) = ((Fintype.card T : ℂ) * B e v) • e := by
    have fixed (s : T) : ρ s (∑ t : T, ρ t v) = ∑ t : T, ρ t v := by
      rw [map_sum]
      apply Fintype.sum_equiv (Equiv.mulLeft s)
      intro t
      exact hmul s t v
    obtain ⟨z,hz⟩ := hdim _ fixed
    have hconst (t : T) : B e (ρ t v) = B e v := by
      simpa only [hfix] using hi t e v
    have hz' := congrArg (B e) hz
    simp only [map_sum,hconst,map_smul,he,smul_eq_mul,mul_one,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hz'
    rw [hz',hz]
  have pval (v : V) : P v = B e v * P e := by
    have h := congrArg P (projected v)
    simp only [map_sum,hp,map_smul,smul_eq_mul,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_assoc] at h
    exact mul_left_cancel₀ hcard h
  have alphaVal (v : V) : alpha ρ B v = normSq (B e v) := by
    unfold alpha normSq
    rw [← map_sum,projected,map_smul,smul_eq_mul,hs v e]
    apply (div_eq_iff hcard).mpr
    ring
  have formula (v : V) : normSq (P v) = normSq (P e) * alpha ρ B v := by
    rw [alphaVal,pval]
    unfold normSq
    rw [star_mul]
    ring
  refine ⟨fun v => ⟨pval v,alphaVal v,formula v⟩,?_⟩
  intro C
  constructor
  · intro h
    simpa [alphaVal,he,normSq] using h e
  · intro h v
    rw [formula v,h]
