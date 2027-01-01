import OMAStatements.S_mo_41501_c2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open OMA.S_mo_41501_c2 Topology

theorem OMA.solution : type_of% @OMA.S_mo_41501_c2.main := by
  intro S _ _ f g hf hg
  have e0 : morph f g 0 = f := by ext1 x; simp [morph]
  have e1 : morph f g 1 = g := by ext1 x; simp [morph]
  refine ⟨e0,e1,?_,?_,?_⟩
  · change Continuous (fun p : ℝ × S => (1-p.1) • f p.2 + p.1 • g p.2)
    fun_prop
  · intro s t
    have e : morph f g s - morph f g t = (s-t) • (g-f) := by
      unfold morph
      module
    rw [dist_eq_norm,e,norm_smul,Real.norm_eq_abs,norm_sub_rev,dist_eq_norm]
  have chord (x y : S) (t : ℝ) :
      morph f g t x - morph f g t y =
      (1-t) • (f x - f y) + t • (g x - g y) := by
    simp only [morph,ContinuousMap.add_apply,ContinuousMap.smul_apply]
    module
  constructor
  · intro he x y hxy a b ha hb eq
    have hp : 0 < a+b := by linarith
    let t := b/(a+b)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hb.le hp.le, (div_le_one hp).mpr (by linarith)⟩
    have e : (a+b)*t = b := mul_div_cancel₀ _ hp.ne'
    have e' : (a+b)*(1-t) = a := by rw [mul_sub,mul_one,e]; ring
    apply hxy
    apply (he t ht).injective
    apply sub_eq_zero.mp
    have hd : (a+b) • (morph f g t x - morph f g t y) = 0 := by
      rw [chord,smul_add,smul_smul,smul_smul,e,e',eq]
    exact (smul_eq_zero.mp hd).resolve_left hp.ne'
  · intro h t ht
    rcases ht.1.eq_or_lt with he | ht0
    · rwa [← he,e0]
    rcases ht.2.eq_or_lt with he | ht1
    · rwa [he,e1]
    apply (Continuous.isClosedEmbedding (morph f g t).continuous _).isEmbedding
    intro x y hxy
    by_contra ne
    exact h x y ne (1-t) t (by linarith) ht0 (by rw [← chord,hxy,sub_self])
