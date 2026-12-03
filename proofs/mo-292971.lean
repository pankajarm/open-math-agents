import OMAStatements.S_mo_292971
import Mathlib

theorem OMA.W267.one_mem {s : ℕ} (d : Fin s → ℕ) :
    (fun _ => (1:ℂ)) ∈ OMA.S_mo_292971.atoms d :=
  ⟨fun _ _ => 1, fun k => by simp⟩

theorem OMA.W267.split_sub_merged (m n r : ℕ) {ι : Type*} (P : Set (ι → ℂ)) :
    OMA.S_mo_292971.Split m n r P ⊆ OMA.S_mo_292971.Merged m n r P := by
  rintro T ⟨x, y, v, hv, hT⟩
  exact ⟨fun a i j => x a i * y a j, v, hv, hT⟩

theorem OMA.W267.merged_sub_split_m (m n r : ℕ) {ι : Type*} (P : Set (ι → ℂ)) :
    OMA.S_mo_292971.Merged m n r P ⊆ OMA.S_mo_292971.Split m n (r * m) P := by
  rintro T ⟨M, v, hv, hT⟩
  let e := (finProdFinEquiv : Fin r × Fin m ≃ Fin (r * m))
  refine ⟨fun p i => if i = (e.symm p).2 then 1 else 0, fun p j => M (e.symm p).1 (e.symm p).2 j,
    fun p => v (e.symm p).1, fun p => hv _, fun i j k => ?_⟩
  rw [hT, ← e.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul]

theorem OMA.W267.merged_sub_split_n (m n r : ℕ) {ι : Type*} (P : Set (ι → ℂ)) :
    OMA.S_mo_292971.Merged m n r P ⊆ OMA.S_mo_292971.Split m n (r * n) P := by
  rintro T ⟨M, v, hv, hT⟩
  let e := (finProdFinEquiv : Fin r × Fin n ≃ Fin (r * n))
  refine ⟨fun p i => M (e.symm p).1 i (e.symm p).2, fun p j => if j = (e.symm p).2 then 1 else 0,
    fun p => v (e.symm p).1, fun p => hv _, fun i j k => ?_⟩
  rw [hT, ← e.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp [mul_ite, ite_mul]

theorem OMA.solution : type_of% @OMA.S_mo_292971.main := by
  intro m n s hm hn d hd
  have hMS : ∀ r, OMA.S_mo_292971.Merged m n r (OMA.S_mo_292971.atoms d) ⊆
      OMA.S_mo_292971.Split m n (r * min m n) (OMA.S_mo_292971.atoms d) := by
    intro r
    rcases le_total m n with h | h
    · rw [min_eq_left h]; exact OMA.W267.merged_sub_split_m _ _ _ _
    · rw [min_eq_right h]; exact OMA.W267.merged_sub_split_n _ _ _ _
  let k0 : (t : Fin s) → Fin (d t) := fun t => ⟨0, hd t⟩
  refine ⟨fun r => ⟨OMA.W267.split_sub_merged _ _ _ _, hMS r,
    closure_mono (OMA.W267.split_sub_merged _ _ _ _), closure_mono (hMS r)⟩, ?_, ?_⟩
  · refine ⟨fun _ _ _ => 1, ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1,
      fun _ => OMA.W267.one_mem d, fun i j k => by simp⟩, ?_⟩
    have h0 : OMA.S_mo_292971.Merged m n 0 (OMA.S_mo_292971.atoms d) = {0} := by
      ext T; constructor
      · rintro ⟨M, v, hv, hT⟩; funext i j k; simp [hT]
      · rintro rfl
        exact ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun i j k => by simp⟩
    rw [h0, closure_singleton]
    intro h
    have := congrFun (congrFun (congrFun h ⟨0, hm⟩) ⟨0, hn⟩) k0
    simp at this
  · let T : Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ :=
      fun i j _ => if (i : ℕ) = (j : ℕ) then 1 else 0
    refine ⟨T, ⟨fun _ i j => if (i : ℕ) = (j : ℕ) then 1 else 0, fun _ _ => 1,
      fun _ => OMA.W267.one_mem d, fun i j k => by simp [T]⟩, ?_⟩
    intro r hr
    let ι1 : Fin (min m n) → Fin m := Fin.castLE (min_le_left m n)
    let ι2 : Fin (min m n) → Fin n := Fin.castLE (min_le_right m n)
    let F : (Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ) → ℂ :=
      fun S => (Matrix.of fun a b => S (ι1 a) (ι2 b) k0).det
    have hF : Continuous F := by
      apply Continuous.matrix_det
      refine continuous_pi fun a => continuous_pi fun b => ?_
      exact (continuous_apply k0).comp ((continuous_apply (ι2 b)).comp (continuous_apply (ι1 a)))
    have hFT : F T = 1 := by
      have : (Matrix.of fun a b => T (ι1 a) (ι2 b) k0) = 1 := by
        ext a b
        simp [T, ι1, ι2, Matrix.one_apply, Fin.ext_iff]
      simp only [F, this, Matrix.det_one]
    have hsub : OMA.S_mo_292971.Split m n r (OMA.S_mo_292971.atoms d) ⊆ F ⁻¹' {0} := by
      rintro S ⟨x, y, v, hv, hS⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, F]
      let X : Matrix (Fin (min m n)) (Fin r) ℂ := Matrix.of fun a c => x c (ι1 a) * v c k0
      let Y : Matrix (Fin r) (Fin (min m n)) ℂ := Matrix.of fun c b => y c (ι2 b)
      have hfac : (Matrix.of fun a b => S (ι1 a) (ι2 b) k0) = X * Y := by
        ext a b
        simp only [Matrix.of_apply, hS, Matrix.mul_apply, X, Y]
        apply Finset.sum_congr rfl
        intro c _
        ring
      rw [hfac]
      by_contra hne
      have hu : IsUnit (X * Y) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne)
      have h1 := Matrix.rank_of_isUnit _ hu
      have h2 := Matrix.rank_mul_le_left X Y
      have h3 := Matrix.rank_le_width X
      simp only [Fintype.card_fin] at h1
      omega
    intro hT
    have := closure_minimal hsub (isClosed_singleton.preimage hF) hT
    simp [hFT] at this
