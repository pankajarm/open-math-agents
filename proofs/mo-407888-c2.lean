import OMAStatements.S_mo_407888_c2

open OMA.S_mo_407888_c2
open Finset LinearMap
noncomputable section

private lemma law (g h : H) (p : Fiber) : act (compose g h) p = act g (act h p) := by
  simp only [act, compose, Prod.mk.injEq]
  constructor <;> ring

private def shift (g : H) : Fiber ≃ Fiber where
  toFun := act g
  invFun p := (p.1 - g.1, p.2 - g.2.1 - g.2.2 * (p.1 - g.1))
  left_inv p := by rcases p with ⟨x,y⟩; simp only [act, Prod.mk.injEq]; constructor <;> ring
  right_inv p := by rcases p with ⟨x,y⟩; simp only [act, Prod.mk.injEq]; constructor <;> ring

private def rightShift (h : H) : H ≃ H where
  toFun g := compose g h
  invFun g := (g.1 - h.1, g.2.1 - h.2.1 - (g.2.2-h.2.2)*h.1, g.2.2 - h.2.2)
  left_inv g := by rcases g with ⟨x,y,z⟩; simp only [compose, Prod.mk.injEq]; refine ⟨?_,?_,?_⟩ <;> ring
  right_inv g := by rcases g with ⟨x,y,z⟩; simp only [compose, Prod.mk.injEq]; refine ⟨?_,?_,?_⟩ <;> ring

private lemma zeroRow (g : H) (p : Fiber) : (∑ q, D g p q) = 0 := by
  have ee (q : Fiber) : p = act g q ↔ (shift g).symm p = q :=
    ((shift g).symm_apply_eq).symm
  simp only [D, Matrix.of_apply, ee, sum_sub_distrib]
  simp [Fiber, F, Fintype.card_prod, ZMod.card]

private lemma mulD (g h : H) (p q : Fiber) :
    ∑ r, D g p r * D h r q = D (compose g h) p q := by
  calc
    _ = ∑ r, ((if r = act h q then D g p r else 0) - D g p r * (1/9)) := by
      apply sum_congr rfl
      intro r _
      rw [show D h r q = (if r = act h q then 1 else 0) - 1/9 by rfl]
      split <;> ring
    _ = D g p (act h q) := by rw [sum_sub_distrib, ← sum_mul, zeroRow]; simp
    _ = _ := by simp only [D, Matrix.of_apply, law]

private lemma multiply (d : ℕ) (g h : H) :
    power d g ∘ₗ power d h = power d (compose g h) := by
  unfold power
  rw [← Matrix.toLin'_mul]
  congr 1
  ext p q
  simp only [Matrix.mul_apply, Matrix.of_apply, ← prod_mul_distrib]
  simpa only [mulD] using
    (Fintype.prod_sum (fun i : Fin d => fun r : Fiber => D g (p i) r * D h r (q i))).symm

private def avg (d : ℕ) : W d →ₗ[ℚ] W d := (1/27 : ℚ) • ∑ g : H, power d g

private lemma avg_apply {d : ℕ} (v : W d) :
    avg d v = (1/27 : ℚ) • ∑ g : H, power d g v := by
  simp [avg, LinearMap.sum_apply]

private lemma fixed {d : ℕ} (h : H) (v : W d) : avg d (power d h v) = avg d v := by
  rw [avg_apply, avg_apply]
  congr 1
  refine Fintype.sum_equiv (rightShift h) _ _ ?_
  intro g
  exact congrArg (fun f : W d →ₗ[ℚ] W d => f v) (multiply d g h)

private lemma upper (d : ℕ) : relations d ≤ ker (avg d) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,v,rfl⟩
  rw [SetLike.mem_coe, mem_ker, map_sub, fixed, sub_self]

private lemma residual {d : ℕ} (v : W d) : v - avg d v ∈ relations d := by
  have u : ∑ g : H, (v - power d g v) ∈ relations d :=
    (relations d).sum_mem (fun g _ => Submodule.subset_span ⟨g,v,rfl⟩)
  have hc : Fintype.card H = 27 := by simp [H,F,Fintype.card_prod,ZMod.card]
  rw [sum_sub_distrib, sum_const, card_univ, hc] at u
  have t := (relations d).smul_mem (1/27 : ℚ) u
  rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at t
  norm_num at t
  rw [avg_apply]
  exact t

private lemma rels (d : ℕ) : relations d = ker (avg d) := by
  refine le_antisymm (upper d) ?_
  intro v hv
  rw [mem_ker] at hv
  simpa only [hv, sub_zero] using residual v

private lemma image_projection {V : Type} [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] V) (h : ∀ v, v - f v ∈ ker f) :
    IsProj (LinearMap.range f) f := by
  refine ⟨mem_range_self _,?_⟩
  rintro _ ⟨v,rfl⟩
  have hx := h v
  rw [mem_ker, map_sub, sub_eq_zero] at hx
  exact hx.symm

private lemma character (d : ℕ) (g : H) :
    trace ℚ (W d) (power d g) = (D g).trace ^ d := by
  rw [power, Matrix.trace_toLin'_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    (Fintype.prod_sum (fun _ : Fin d => fun p : Fiber => D g p p)).symm

private def chi (g : H) : ℤ := (∑ p : Fiber, if p = act g p then 1 else 0) - 1

private lemma chi_eq (g : H) : (D g).trace = (chi g : ℚ) := by
  unfold chi
  simp only [Matrix.trace, Matrix.diag_apply, D, Matrix.of_apply, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_prod, F, ZMod.card]
  push_cast
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private lemma count : (∑ g : H, chi g ^ 8) = 16778772 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_407888_c2.main := by
  refine ⟨law,fun g => by simp [act],?_,?_⟩
  · intro d v
    rw [rels,mem_ker,avg_apply,smul_eq_zero]
    norm_num
  · have ht := (image_projection (avg 8) (fun v => upper 8 (residual v))).trace
    have ht' : trace ℚ (W 8) (avg 8) = 621436 := by
      rw [avg,map_smul,map_sum]
      simp only [character,chi_eq, smul_eq_mul]
      have h : (∑ g : H, (chi g : ℚ)^8) = 16778772 := by exact_mod_cast count
      rw [h]
      norm_num
    rw [ht'] at ht
    rw [rels, (avg 8).quotKerEquivRange.finrank_eq]
    exact_mod_cast ht.symm

end
