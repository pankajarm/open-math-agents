import OMAStatements.S_mo_218665_c2
import Mathlib

namespace W6d
open OMA.S_mo_218665_c2 Polynomial

lemma lap_off {n : ℕ} (G : WGraph n) {i j : Fin n} (h : i ≠ j) : lap G i j = - G.edge i j := by
  simp [lap, Matrix.diagonal_apply_ne _ h]

lemma lap_row {n : ℕ} (G : WGraph n) (i : Fin n) : ∑ j, lap G i j = G.vertex i := by
  simp [lap, Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.diagonal_apply]

lemma lap_symm {n : ℕ} (G : WGraph n) : (lap G).IsSymm := by
  ext i j
  by_cases h : i = j
  · subst h; rfl
  · rw [Matrix.transpose_apply, lap_off G h, lap_off G (Ne.symm h), G.symm]

lemma lap_inj {n : ℕ} {G H : WGraph n} (h : lap G = lap H) : G = H := by
  have hv : G.vertex = H.vertex := by
    ext i; rw [← lap_row, ← lap_row, h]
  have he : G.edge = H.edge := by
    ext i j
    by_cases hij : i = j
    · subst hij; rw [G.loopless, H.loopless]
    · have := lap_off G hij
      rw [h, lap_off H hij] at this
      linarith
  cases G; cases H; simp only at hv he; subst hv he; rfl

lemma lap_surj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    ∃! G : WGraph n, lap G = A := by
  suffices h : ∃ G : WGraph n, lap G = A by
    obtain ⟨G, hG⟩ := h
    exact ⟨G, hG, fun H hH => lap_inj (hH.trans hG.symm)⟩
  refine ⟨⟨fun i => ∑ j, A i j, fun i j => if i = j then 0 else - A i j, fun i j => ?_, by simp⟩,
    ?_⟩
  · by_cases h : i = j
    · subst h; rfl
    · simp only [h, Ne.symm h, if_false]; rw [hA.apply]
  · ext i j
    by_cases h : i = j
    · subst h
      have : ∑ k, (if i = k then 0 else - A i k) = A i i - ∑ k, A i k := by
        rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl (g := fun k => if i = k then A i k else 0) fun k _ => by
          split_ifs <;> simp]
        simp
      simp [lap, this]
    · simp [lap, Matrix.diagonal_apply_ne _ h, h]

lemma poly_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (p : ℝ[X]) :
    (aeval A p).IsSymm := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial k a =>
    rw [aeval_monomial, ← Algebra.smul_def]
    exact (hA.pow k).smul a

lemma poly_eig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {u : Fin n → ℝ} {t : ℝ}
    (h : A.mulVec u = t • u) (p : ℝ[X]) : (aeval A p).mulVec u = p.eval t • u := by
  have hk : ∀ k : ℕ, (A ^ k).mulVec u = t ^ k • u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, ← Algebra.smul_def, Matrix.smul_mulVec, hk, smul_smul, eval_monomial]

lemma vertex_eq {n : ℕ} (G : WGraph n) (i : Fin n) :
    (lap G).mulVec (fun _ => 1) i = G.vertex i := by
  rw [← lap_row]; simp [Matrix.mulVec, dotProduct]

/-- the path on three vertices -/
def path : WGraph 3 where
  vertex := fun _ => 0
  edge := ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]
  symm := by intro i j; fin_cases i <;> fin_cases j <;> rfl
  loopless := by intro i; fin_cases i <;> rfl

end W6d

theorem OMA.solution : type_of% @OMA.S_mo_218665_c2.main := by
  refine ⟨fun n A hA => W6d.lap_surj A hA,
    fun n G p => W6d.lap_surj _ (W6d.poly_symm (W6d.lap_symm G) p),
    fun n G H p h => ⟨fun u t hu => h ▸ W6d.poly_eig hu p, ?_, fun c hc i => ?_⟩, ?_⟩
  · rw [h]
    exact (Polynomial.commute_X p).symm.map (Polynomial.aeval (OMA.S_mo_218665_c2.lap G)) |>.symm
      |> fun h => by simpa using h
  · have h1 : (OMA.S_mo_218665_c2.lap G).mulVec (fun _ => 1) = c • (fun _ => 1) := by
      ext j; rw [W6d.vertex_eq, hc]; simp
    have h2 := congrFun (W6d.poly_eig h1 p) i
    rw [← h, W6d.vertex_eq] at h2
    simpa using h2
  · obtain ⟨H, hH, -⟩ := W6d.lap_surj _ ((W6d.lap_symm W6d.path).pow 2)
    refine ⟨W6d.path, H, fun _ => rfl, ?_, hH, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [W6d.path]
    · have h1 := W6d.lap_off H (show (0 : Fin 3) ≠ 2 by decide)
      rw [hH] at h1
      have h2 : (OMA.S_mo_218665_c2.lap W6d.path ^ 2) 0 2 = 1 := by
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three, OMA.S_mo_218665_c2.lap, W6d.path,
          Matrix.diagonal_apply]
      linarith
