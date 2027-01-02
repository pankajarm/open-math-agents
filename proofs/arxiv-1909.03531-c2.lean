import OMAStatements.S_arxiv_1909_03531_c2
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_arxiv_1909_03531_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_03531_c2.main := by
  intro V av mv n a _ E F v d hv e0 bracket
  have gen (i : ℕ) (hi : i ≤ d) : Gen d E F v i (string F v i) := by
    induction i with
    | zero => exact Gen.top
    | succ i ih => exact Gen.next hi (ih (by omega))
  have lower (i : ℕ) (hi : i < d) :
      E (string F v (i+1)) = (((i:ℚ)+1)*(d-i)) • string F v i := by
    induction i with
    | zero =>
      change E (F (string F v 0)) = _
      rw [bracket 0 _ (gen 0 (by omega))]
      simp [string,e0]
    | succ i ih =>
      rw [string,bracket (i+1) _ (gen _ (by omega)),ih (by omega),map_smul]
      rw [← string, ← add_smul]
      push_cast
      congr 1
      ring
  have nonzero (i : ℕ) (hi : i ≤ d) : string F v i ≠ 0 := by
    induction i with
    | zero => exact hv
    | succ i ih =>
      intro hz
      have h := lower i hi
      rw [hz,map_zero] at h
      have pos : (0:ℚ) < d-i := sub_pos.mpr (by exact_mod_cast (show i < d from hi))
      have hn : ((i:ℚ)+1)*(d-i) ≠ 0 := by positivity
      apply ih (by omega)
      have he := congrArg (fun x : V => (((i:ℚ)+1)*(d-i))⁻¹ • x) h
      simpa only [← mul_smul,inv_mul_cancel₀ hn, one_smul, smul_zero] using he.symm
  have span (i x) (h : Gen d E F v i x) :
      i ≤ d ∧ ∃ c : ℚ, x = c • string F v i := by
    induction h with
    | top => exact ⟨by omega,1,by simp [string]⟩
    | add _ _ ih jh =>
      obtain ⟨hi,c,rfl⟩ := ih
      obtain ⟨_,b,rfl⟩ := jh
      exact ⟨hi,c+b,(add_smul ..).symm⟩
    | scale c _ ih =>
      obtain ⟨hi,b,rfl⟩ := ih
      exact ⟨hi,c*b,(mul_smul ..).symm⟩
    | next hi _ ih =>
      obtain ⟨_,c,rfl⟩ := ih
      exact ⟨hi,c,map_smul ..⟩
    | @prev j y _ ih =>
      obtain ⟨hj,c,rfl⟩ := ih
      exact ⟨by omega,c*(((j:ℚ)+1)*(d-j)),by rw [map_smul,lower j hj,← mul_smul]⟩
  intro i hi
  refine ⟨nonzero i hi,?_,?_⟩
  · intro x
    constructor
    · intro h
      obtain ⟨c,hc⟩ := (span i x h).2
      refine ⟨c,hc,?_⟩
      intro b hb
      by_contra hne
      have hz : (b-c) • string F v i = 0 := by rw [sub_smul,← hb,← hc,sub_self]
      have he := congrArg (fun x : V => (b-c)⁻¹ • x) hz
      apply nonzero i hi
      simpa [← mul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hne)] using he
    · rintro ⟨c,rfl,_⟩
      exact Gen.scale c (gen i hi)
  · intro T s hT hc x hx
    have action (j : ℕ) : T (string F v j) = s • string F v j := by
      induction j with
      | zero => exact hT
      | succ j ih => rw [string,hc,ih,map_smul]
    obtain ⟨c,rfl⟩ := (span i x hx).2
    rw [map_smul,action,smul_comm]
