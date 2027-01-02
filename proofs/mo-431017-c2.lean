import OMAStatements.S_mo_431017_c2
import Mathlib

namespace P431017
open OMA.S_mo_431017_c2 Matrix

lemma left_inv (A : Matrix (Fin 3) (Fin 2) ℤ) (h : Function.Injective A.mulVec) :
    ∃ (B : Matrix (Fin 2) (Fin 3) ℤ) (m : ℤ), m ≠ 0 ∧ B * A = m • 1 := by
  refine ⟨(Aᵀ * A).adjugate * Aᵀ, (Aᵀ * A).det, fun h0 => ?_, ?_⟩
  · obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec] at *
      first
        | simpa [hw0] using congrArg (fun z => w ⬝ᵥ z) hw0
        | (rw [hw0]; simp)
    have h2 := dotProduct_self_eq_zero.1 h1
    exact hw (h (by rw [h2, Matrix.mulVec_zero]))
  · rw [Matrix.mul_assoc, Matrix.adjugate_mul]

abbrev R (A : Matrix (Fin 3) (Fin 2) ℤ) : Matrix (Fin 3) (Fin 2) ℝ := A.map (fun m : ℤ => (m : ℝ))

lemma R_inv (A : Matrix (Fin 3) (Fin 2) ℤ) (B : Matrix (Fin 2) (Fin 3) ℤ) (m : ℤ) (h : B * A = m • 1)
    (x : Fin 2 → ℝ) : B.map (fun m : ℤ => (m : ℝ)) *ᵥ (R A *ᵥ x) = (m : ℝ) • x := by
  have h1 : B.map (Int.castRingHom ℝ) * A.map (Int.castRingHom ℝ) = (m : ℝ) • 1 := by
    rw [← Matrix.map_mul, h]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [Matrix.mulVec_mulVec]
  change (B.map (Int.castRingHom ℝ) * A.map (Int.castRingHom ℝ)) *ᵥ x = _
  rw [h1, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma R_inj (A : Matrix (Fin 3) (Fin 2) ℤ) (h : Function.Injective A.mulVec) :
    Function.Injective (R A).mulVec := by
  obtain ⟨B, m, hm, hB⟩ := left_inv A h
  intro x y hxy
  have h1 := R_inv A B m hB x
  have hxy' : R A *ᵥ x = R A *ᵥ y := hxy
  rw [hxy', R_inv A B m hB y] at h1
  exact (smul_right_injective _ (by exact_mod_cast hm : (m : ℝ) ≠ 0) h1).symm

lemma R_cast (A : Matrix (Fin 3) (Fin 2) ℤ) (u : Fin 2 → ℤ) :
    R A *ᵥ (fun j => (u j : ℝ)) = fun i => (((A *ᵥ u) i : ℤ) : ℝ) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

lemma f_coe (A : Matrix (Fin 3) (Fin 2) ℤ) (b : T 3) (r : Fin 2 → ℝ) (i : Fin 3) :
    f A b (fun j => (r j : UnitAddCircle)) i = (((R A *ᵥ r) i : ℝ) : UnitAddCircle) + b i := by
  simp only [f, Matrix.mulVec, dotProduct, Fin.sum_univ_two, AddCircle.coe_add, Matrix.map_apply,
    ← zsmul_eq_mul, AddCircle.coe_zsmul]

lemma coe_zero (r : ℝ) : (r : UnitAddCircle) = 0 ↔ ∃ n : ℤ, (n : ℝ) = r := by
  rw [AddCircle.coe_eq_zero_iff]; simp

lemma f_cont (A : Matrix (Fin 3) (Fin 2) ℤ) (b : T 3) : Continuous (f A b) := by
  unfold f; fun_prop

lemma emb_iff (A : Matrix (Fin 3) (Fin 2) ℤ) (b : T 3) :
    Topology.IsEmbedding (f A b) ↔ Function.Injective (f A b) :=
  ⟨fun h => h.injective, fun h => ((f_cont A b).isClosedEmbedding h).isEmbedding⟩

lemma key (A : Matrix (Fin 3) (Fin 2) ℤ) (h : Function.Injective A.mulVec) (b : T 3) :
    Topology.IsEmbedding (f A b) ↔
      ∀ (m : ℤ) (v : Fin 3 → ℤ), m ≠ 0 → m • v ∈ Set.range A.mulVec → v ∈ Set.range A.mulVec := by
  rw [emb_iff]
  constructor
  · rintro hf m v hm ⟨u, hu⟩
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have e1 : R A *ᵥ (fun j => (u j : ℝ) / m) = fun i => (v i : ℝ) := by
      have : (fun j => (u j : ℝ) / m) = (m : ℝ)⁻¹ • (fun j => (u j : ℝ)) := by
        ext j; simp [div_eq_inv_mul]
      have hu' : A *ᵥ u = m • v := hu
      rw [this, Matrix.mulVec_smul, R_cast, hu']
      ext i; simp [hm']
    have e2 : f A b (fun j => (((u j : ℝ) / m : ℝ) : UnitAddCircle)) =
        f A b (fun j => ((0 : ℝ) : UnitAddCircle)) := by
      ext i
      rw [f_coe A b (fun j => (u j : ℝ) / m), f_coe A b (fun _ => 0), e1]
      congr 1
      have : R A *ᵥ (fun _ : Fin 2 => (0 : ℝ)) = 0 := Matrix.mulVec_zero _
      rw [this, Pi.zero_apply, AddCircle.coe_zero, coe_zero]
      exact ⟨_, rfl⟩
    have e3 : ∀ j, ∃ n : ℤ, (n : ℝ) = (u j : ℝ) / m := fun j => by
      rw [← coe_zero]
      simpa using congrFun (hf e2) j
    choose n hn using e3
    refine ⟨n, ?_⟩
    have h5 := R_cast A n
    rw [funext hn, e1] at h5
    ext i
    have := congrFun h5 i
    exact_mod_cast this.symm
  · intro hs x y hxy
    obtain ⟨B, m, hm, hB⟩ := left_inv A h
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    choose r hr using fun j => QuotientAddGroup.mk_surjective (x j)
    choose s hs' using fun j => QuotientAddGroup.mk_surjective (y j)
    have ex : x = fun j => (r j : UnitAddCircle) := funext fun j => (hr j).symm
    have ey : y = fun j => (s j : UnitAddCircle) := funext fun j => (hs' j).symm
    have h1 : ∀ i, ∃ n : ℤ, (n : ℝ) = (R A *ᵥ (r - s)) i := fun i => by
      rw [← coe_zero, Matrix.mulVec_sub, Pi.sub_apply, AddCircle.coe_sub, sub_eq_zero]
      have := congrFun hxy i
      rw [ex, ey, f_coe, f_coe] at this
      exact add_right_cancel this
    choose v hv using h1
    have h2 : (fun j => ((B *ᵥ v) j : ℝ)) = (m : ℝ) • (r - s) := by
      rw [← R_inv A B m hB (r - s), ← funext hv]
      ext j; simp [Matrix.mulVec, dotProduct]
    have h3 : A *ᵥ (B *ᵥ v) = m • v := by
      have h4 := R_cast A (B *ᵥ v)
      rw [h2, Matrix.mulVec_smul, ← funext hv] at h4
      ext i
      have := congrFun h4 i
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      exact_mod_cast this.symm
    obtain ⟨u, hu⟩ := hs m v hm ⟨_, h3⟩
    have hu' : A *ᵥ u = v := hu
    have h6 : (fun j => (u j : ℝ)) = r - s := R_inj A h (by
      change R A *ᵥ _ = R A *ᵥ _
      rw [R_cast, ← funext hv, hu'])
    rw [ex, ey]
    ext j
    rw [← sub_eq_zero, ← AddCircle.coe_sub, coe_zero]
    exact ⟨u j, congrFun h6 j⟩

lemma ex_inj (d : ℤ) (hd : 1 ≤ d) : Function.Injective (ex d).mulVec := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [ex, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  ext j
  fin_cases j
  · rcases h0 with h0 | h0
    · exact h0
    · omega
  · exact h1

end P431017

theorem OMA.solution : type_of% @OMA.S_mo_431017_c2.main := by
  refine ⟨fun A h b => ⟨P431017.R_inj A h, P431017.key A h b⟩, fun d hd =>
    ⟨P431017.ex_inj d hd, fun b => ?_⟩⟩
  rw [P431017.key _ (P431017.ex_inj d hd)]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h d ![1, 0, 0] (by omega) ⟨![1, 0], by
      ext i; fin_cases i <;> simp [OMA.S_mo_431017_c2.ex, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
    have h0 := congrFun hu 0
    simp [OMA.S_mo_431017_c2.ex, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    have : d ∣ 1 := ⟨_, h0.symm⟩
    exact le_antisymm (Int.le_of_dvd one_pos this) hd
  · rintro rfl m v hm ⟨u, hu⟩
    have h2 := congrFun hu 2
    simp [OMA.S_mo_431017_c2.ex, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm] at h2
    refine ⟨![v 0, v 1], ?_⟩
    ext i
    fin_cases i <;> simp [OMA.S_mo_431017_c2.ex, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    first | exact h2 | exact h2.symm | omega
