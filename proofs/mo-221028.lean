import OMAStatements.S_mo_221028
import Mathlib

open Matrix CategoryTheory
namespace OMA_H_S
open OMA.S_mo_221028

noncomputable def av (t : ℝ) : Fin 4 → ℂ := ![(Real.cos (t * (Real.pi/2)) : ℂ), (Real.sin (t * (Real.pi/2)) : ℂ), 0, 0]
noncomputable def Bm (t : ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  !![-(Real.sin (t * (Real.pi/2)) : ℂ), 0; (Real.cos (t * (Real.pi/2)) : ℂ), 0;
    0, (Real.cos (t * (Real.pi/2)) : ℂ); 0, -(Real.sin (t * (Real.pi/2)) : ℂ)]
noncomputable def H (t : ℝ) (r : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  (proj (av t), proj (av t) + Bm t * r * (Bm t)ᴴ)

lemma conj_proj (B : Matrix (Fin 4) (Fin 2) ℂ) (c : Fin 2 → ℂ) : B * proj c * Bᴴ = proj (B *ᵥ c) := by
  unfold proj
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

lemma flag (t : ℝ) (c : Fin 2 → ℂ) (hc : c ⬝ᵥ star c = 1) : H t (proj c) ∈ FlagVar := by
  have h1 : (Real.cos (t * (Real.pi/2)) : ℂ)^2 + (Real.sin (t * (Real.pi/2)) : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq _
  simp [dotProduct, Fin.sum_univ_two] at hc
  refine ⟨av t, Bm t *ᵥ c, ?_, ?_, ?_, ?_, ?_⟩
  · simp [av, dotProduct, Fin.sum_univ_four, Complex.conj_ofReal, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination h1
  · simp [Bm, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Complex.conj_ofReal, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination (c 0 * (starRingEnd ℂ) (c 0) + c 1 * (starRingEnd ℂ) (c 1)) * h1 + hc
  · simp [av, Bm, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Complex.conj_ofReal, -Complex.ofReal_cos, -Complex.ofReal_sin]
    ring
  · simp [av, Bm, om, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    ring
  · unfold H
    rw [conj_proj]

lemma spr (a b : Fin 4 → ℂ) (α : ℂ) (ha : a ⬝ᵥ star a = 1) (hab : a ⬝ᵥ star b = 0)
    (h1 : e *ᵥ a = 0) (h2 : e *ᵥ b = α • a) :
    proj a * (e * proj a) = e * proj a ∧ (proj a + proj b) * (e * (proj a + proj b)) = e * (proj a + proj b) := by
  have k1 : e * proj a = 0 := by
    unfold proj; rw [mul_vecMulVec, h1, zero_vecMulVec]
  have k2 : e * proj b = α • vecMulVec a (star b) := by
    unfold proj; rw [mul_vecMulVec, h2, smul_vecMulVec]
  have hba : star b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hab
  have haa : star a ⬝ᵥ a = 1 := by rw [dotProduct_comm]; exact ha
  have k3 : (proj a + proj b) *ᵥ a = a := by
    unfold proj
    rw [add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, hba, haa]
    simp
  refine ⟨by rw [k1, Matrix.mul_zero], ?_⟩
  rw [Matrix.mul_add e, k1, k2, zero_add, Matrix.mul_smul, mul_vecMulVec, k3]

lemma s0 (c : Fin 2 → ℂ) (hc : c ⬝ᵥ star c = 1) : H 0 (proj c) ∈ Springer := by
  have hf := flag 0 c hc
  refine ⟨hf, ?_⟩
  unfold H
  rw [conj_proj]
  refine spr _ _ (c 1) ?_ ?_ ?_ ?_
  · simp [av, dotProduct, Fin.sum_univ_four]
  · simp [av, Bm, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [av, e, mulVec, dotProduct, Fin.sum_univ_four]
  · ext i; fin_cases i <;> simp [av, Bm, e, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]

lemma s1 (c : Fin 2 → ℂ) (hc : c ⬝ᵥ star c = 1) : H 1 (proj c) ∈ Springer := by
  have hf := flag 1 c hc
  refine ⟨hf, ?_⟩
  unfold H
  rw [conj_proj]
  refine spr _ _ (-c 1) ?_ ?_ ?_ ?_
  · simp [av, dotProduct, Fin.sum_univ_four]
  · simp [av, Bm, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [av, e, mulVec, dotProduct, Fin.sum_univ_four]
  · ext i; fin_cases i <;> simp [av, Bm, e, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]

lemma E00 : (!![1,0;0,0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ P1 := by
  refine ⟨![1,0], by simp [dotProduct, Fin.sum_univ_two], ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj, vecMulVec_apply]

lemma ret (x) (hx : x ∈ Springer) : x.2.submatrix ![1,2] ![1,2] ∈ P1 := by
  obtain ⟨⟨a, b, ha, hb, hab, hom, rfl⟩, k1, k2⟩ := hx
  simp only at k1 k2 ⊢
  have haa : star a ⬝ᵥ a = 1 := by rw [dotProduct_comm]; exact ha
  have hbb : star b ⬝ᵥ b = 1 := by rw [dotProduct_comm]; exact hb
  have hba : star b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hab
  have hab' : star a ⬝ᵥ b = 0 := by
    have := congrArg star hba
    rw [star_dotProduct, star_star, star_zero] at this
    exact this
  have hee : ∀ v : Fin 4 → ℂ, e *ᵥ (e *ᵥ v) = 0 := by
    intro v; ext i; fin_cases i <;> simp [e, mulVec, dotProduct, Fin.sum_univ_four]
  have ea : e *ᵥ a = 0 := by
    have := congrArg (fun M => M *ᵥ a) k1
    simp only [proj, ← mulVec_mulVec, vecMulVec_mulVec, haa, MulOpposite.op_one, one_smul] at this
    simp only [op_smul_eq_smul] at this
    have h2 := congrArg (e *ᵥ ·) this
    simp only [mulVec_smul, hee] at h2
    rcases smul_eq_zero.1 h2 with h | h
    · rw [h, zero_smul] at this; exact this.symm
    · exact h
  have hQa : (proj a + proj b) *ᵥ a = a := by
    unfold proj
    rw [add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, hba, haa]
    simp
  have hQb : (proj a + proj b) *ᵥ b = b := by
    unfold proj
    rw [add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, hab', hbb]
    simp
  have eb : ∃ α : ℂ, e *ᵥ b = α • a := by
    have := congrArg (fun M => M *ᵥ b) k2
    simp only [← mulVec_mulVec, hQb] at this
    unfold proj at this
    rw [add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec] at this
    simp only [op_smul_eq_smul] at this
    have h2 := congrArg (e *ᵥ ·) this
    simp only [mulVec_add, mulVec_smul, hee, ea, smul_zero, zero_add] at h2
    rcases smul_eq_zero.1 h2 with h | h
    · rw [h, zero_smul, add_zero] at this; exact ⟨_, this.symm⟩
    · exact ⟨0, by rw [h, zero_smul]⟩
  obtain ⟨α, eb⟩ := eb
  have a2 : a 2 = 0 := by simpa [e, mulVec, dotProduct, Fin.sum_univ_four] using congrFun ea 0
  have a3 : a 3 = 0 := by simpa [e, mulVec, dotProduct, Fin.sum_univ_four] using congrFun ea 1
  have b2 : b 2 = α * a 0 := by simpa [e, mulVec, dotProduct, Fin.sum_univ_four] using congrFun eb 0
  have b3 : b 3 = α * a 1 := by simpa [e, mulVec, dotProduct, Fin.sum_univ_four] using congrFun eb 1
  have key : α * a 0 * a 1 = 0 := by
    simp [om, mulVec, dotProduct, Fin.sum_univ_four, a2, a3, b2, b3] at hom
    linear_combination hom / 2
  simp [dotProduct, Fin.sum_univ_four, a2, a3] at ha hab
  have hb' := hb
  simp [dotProduct, Fin.sum_univ_four] at hb'
  rcases mul_eq_zero.1 key with h | h0
  rcases mul_eq_zero.1 h with h0 | h0
  · have c2 : b 2 = 0 := by rw [b2, h0, zero_mul]
    have c3 : b 3 = 0 := by rw [b3, h0, zero_mul]
    simp [c2, c3] at hb'
    have o2 := congrArg (starRingEnd ℂ) hab
    simp at o2
    have u : a 1 * (starRingEnd ℂ) (a 1) + b 1 * (starRingEnd ℂ) (b 1) = 1 := by
      linear_combination (1 - b 1 * (starRingEnd ℂ) (b 1)) * ha + a 0 * (starRingEnd ℂ) (a 0) * hb'
        + ((starRingEnd ℂ) (a 1) * b 1) * hab - a 0 * (starRingEnd ℂ) (b 0) * o2
    convert E00
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj, vecMulVec_apply, a2, c2, u]
  · have u : a 1 * (starRingEnd ℂ) (a 1) = 1 := by simpa [h0] using ha
    have n : (starRingEnd ℂ) (a 1) ≠ 0 := by
      intro z; rw [z, mul_zero] at u; exact zero_ne_one u
    have d1 : b 1 = 0 := by
      have o2 := congrArg (starRingEnd ℂ) hab
      simp [h0] at o2
      rcases o2 with h | h
      · exact absurd (by rw [h, map_zero]) n
      · exact h
    have c2 : b 2 = 0 := by rw [b2, h0, mul_zero]
    convert E00
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj, vecMulVec_apply, a2, c2, d1, u]
  · have u : a 0 * (starRingEnd ℂ) (a 0) = 1 := by simpa [h0] using ha
    have n : a 0 ≠ 0 := by
      intro z; rw [z, zero_mul] at u; exact zero_ne_one u
    have d0 : b 0 = 0 := by
      simp [h0] at hab
      rcases hab with h | h
      · exact absurd h n
      · exact h
    have c3 : b 3 = 0 := by rw [b3, h0, mul_zero]
    refine ⟨![b 1, b 2], ?_, ?_⟩
    · simp [d0, c3] at hb'
      simpa [dotProduct, Fin.sum_univ_two] using hb'
    · ext i j; fin_cases i <;> fin_cases j <;> simp [proj, vecMulVec_apply, a2, h0]

lemma contH : Continuous fun p : unitInterval × P1 => H p.1 p.2.1 := by
  have ha : Continuous fun p : unitInterval × P1 => av p.1 := by
    unfold av
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hB : Continuous fun p : unitInterval × P1 => Bm p.1 := by
    unfold Bm
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have hr : Continuous fun p : unitInterval × P1 => p.2.1 := by fun_prop
  have hp : Continuous fun p : unitInterval × P1 => proj (av p.1) := by
    unfold proj
    refine continuous_matrix fun i j => ?_
    simp only [vecMulVec_apply, Pi.star_apply]
    fun_prop
  exact hp.prodMk (hp.add ((hB.matrix_mul hr).matrix_mul hB.matrix_conjTranspose))

lemma memF (t : ℝ) (r : P1) : H t r.1 ∈ FlagVar := by
  obtain ⟨r, c, hc, rfl⟩ := r
  exact flag t c hc

lemma m0 (r : P1) : H 0 r.1 ∈ Springer := by
  obtain ⟨r, c, hc, rfl⟩ := r
  exact s0 c hc

lemma m1 (r : P1) : H 1 r.1 ∈ Springer := by
  obtain ⟨r, c, hc, rfl⟩ := r
  exact s1 c hc

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_221028.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · open OMA.S_mo_221028 in
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, om, Matrix.mul_apply, Fin.sum_univ_four]
  · open OMA.S_mo_221028 in
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, Matrix.mul_apply, Fin.sum_univ_four]
  · apply le_antisymm
    · have h : OMA.S_mo_221028.e = (!![1,0;0,1;0,0;0,0] : Matrix (Fin 4) (Fin 2) ℂ) * (!![0,0,1,0;0,0,0,1] : Matrix (Fin 2) (Fin 4) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_221028.e, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h]
      exact (rank_mul_le_left _ _).trans (rank_le_width _)
    · have h : (!![1,0,0,0;0,1,0,0] : Matrix (Fin 2) (Fin 4) ℂ) * OMA.S_mo_221028.e * (!![0,0;0,0;1,0;0,1] : Matrix (Fin 4) (Fin 2) ℂ) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_221028.e, Matrix.mul_apply, Fin.sum_univ_four]
      have := (rank_mul_le_left (((!![1,0,0,0;0,1,0,0] : Matrix (Fin 2) (Fin 4) ℂ)) * OMA.S_mo_221028.e) (!![0,0;0,0;1,0;0,1] : Matrix (Fin 4) (Fin 2) ℂ)).trans (rank_mul_le_right _ _)
      rw [h, rank_one] at this
      simpa using this
  · intro F hF hP hs
    apply hP
    intro x
    let i0 : TopCat.of OMA.S_mo_221028.P1 ⟶ TopCat.of OMA.S_mo_221028.Springer :=
      TopCat.ofHom ⟨fun r => ⟨_, OMA_H_S.m0 r⟩, by
        exact (OMA_H_S.contH.comp (Continuous.prodMk_right (0 : unitInterval))).subtype_mk _⟩
    let i1 : TopCat.of OMA.S_mo_221028.P1 ⟶ TopCat.of OMA.S_mo_221028.Springer :=
      TopCat.ofHom ⟨fun r => ⟨_, OMA_H_S.m1 r⟩, by
        exact (OMA_H_S.contH.comp (Continuous.prodMk_right (1 : unitInterval))).subtype_mk _⟩
    let q : TopCat.of OMA.S_mo_221028.Springer ⟶ TopCat.of OMA.S_mo_221028.P1 :=
      TopCat.ofHom ⟨fun y => ⟨_, OMA_H_S.ret y.1 y.2⟩, by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_snd.comp continuous_subtype_val).matrix_submatrix _ _⟩
    let pt : TopCat.of OMA.S_mo_221028.P1 ⟶ TopCat.of PUnit.{1} :=
      TopCat.ofHom (ContinuousMap.const OMA.S_mo_221028.P1 PUnit.unit)
    let k : TopCat.of PUnit.{1} ⟶ TopCat.of OMA.S_mo_221028.P1 :=
      TopCat.ofHom (ContinuousMap.const PUnit ⟨_, OMA_H_S.E00⟩)
    have hom : F.map (i0 ≫ OMA.S_mo_221028.incl).op = F.map (i1 ≫ OMA.S_mo_221028.incl).op := by
      apply hF
      refine ⟨{ toFun := fun p => ⟨_, OMA_H_S.memF p.1 p.2⟩, continuous_toFun := OMA_H_S.contH.subtype_mk _,
                map_zero_left := fun r => rfl, map_one_left := fun r => rfl }⟩
    have r0 : i0 ≫ q = 𝟙 _ := by
      refine TopCat.ext fun r => ?_
      refine Subtype.ext ?_
      show (OMA_H_S.H 0 r.1).2.submatrix ![1,2] ![1,2] = r.1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [OMA_H_S.H, Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, OMA.S_mo_221028.proj, vecMulVec_apply, Fin.sum_univ_two, Pi.star_apply] <;>
        simp [OMA_H_S.av, OMA_H_S.Bm]
    have r1 : i1 ≫ q = pt ≫ k := by
      refine TopCat.ext fun r => ?_
      refine Subtype.ext ?_
      show (OMA_H_S.H 1 r.1).2.submatrix ![1,2] ![1,2] = !![1,0;0,0]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [OMA_H_S.H, Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, OMA.S_mo_221028.proj, vecMulVec_apply, Fin.sum_univ_two, Pi.star_apply] <;>
        simp [OMA_H_S.av, OMA_H_S.Bm]
    obtain ⟨y, hy⟩ := hs (F.map q.op x)
    refine ⟨F.map k.op x, ?_⟩
    have A : F.map i0.op (F.map OMA.S_mo_221028.incl.op y) = x := by
      rw [hy, ← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, r0]
      simp
    have B : F.map i1.op (F.map OMA.S_mo_221028.incl.op y) = F.map pt.op (F.map k.op x) := by
      rw [hy, ← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, r1, op_comp, F.map_comp,
        ConcreteCategory.comp_apply]
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp] at A B
    rw [hom] at A
    exact B.symm.trans A
