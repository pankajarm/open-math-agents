import OMAStatements.S_mo_126796
import Mathlib

namespace OMA.W213_126796
open OMA.S_mo_126796 OMA.S_mo_126796.GridWalk Finset

lemma height_retreat (s : Point) (hs : interior s) (m : Move) :
    height (retreat s m) < height s := by
  obtain ⟨a, b, c⟩ := s
  simp only [GridWalk.interior] at hs
  cases m <;> simp [retreat, step, height] <;> omega

lemma height_retreat_le (s : Point) (N : ℕ) (hs : interior s) (hN : height s ≤ N + 1) (m : Move) :
    height (retreat s m) ≤ N := by
  have := height_retreat s hs m; omega

lemma not_interior_of_height (s : Point) (h : height s = 0) : ¬ interior s := by
  obtain ⟨a, b, c⟩ := s
  simp only [GridWalk.interior, height] at *
  omega

lemma sum_succ (N : ℕ) (F : (Fin (N+1) → Move) → ℝ) :
    ∑ w, F w = ∑ m, ∑ w' : Fin N → Move, F (Fin.cons m w') := by
  rw [← (Fin.consEquiv fun _ => Move).sum_comp, Fintype.sum_prod_type]
  rfl

lemma uniq (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) :
    ∀ N t, height t ≤ N → f t = value p b N t := by
  intro N
  induction N with
  | zero =>
    intro t ht
    rw [hf.1 t (not_interior_of_height t (by omega))]; rfl
  | succ N ih =>
    intro t ht
    by_cases hi : interior t
    · rw [hf.2 t hi]
      simp only [value, if_pos hi]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ih _ (height_retreat_le t N hi ht m)]
    · rw [hf.1 t hi]; simp [value, hi]

lemma value_succ (p : Point → Move → ℝ) (b : Point → ℝ) (N : ℕ) (t : Point) :
    value p b (N+1) t = if interior t then ∑ m, p t m * value p b N (retreat t m) else b t := rfl

lemma stab (p : Point → Move → ℝ) (b : Point → ℝ) :
    ∀ N t, height t ≤ N → value p b (N+1) t = value p b N t := by
  intro N
  induction N with
  | zero =>
    intro t ht
    simp [value, not_interior_of_height t (by omega)]
  | succ N ih =>
    intro t ht
    by_cases hi : interior t
    · rw [value_succ, value_succ, if_pos hi, if_pos hi]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ih _ (height_retreat_le t N hi ht m)]
    · rw [value_succ, value_succ, if_neg hi, if_neg hi]

lemma stab' (p : Point → Move → ℝ) (b : Point → ℝ) (t : Point) :
    ∀ N, height t ≤ N → value p b N t = solution p b t := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih => rw [stab p b N t hN, ih]

lemma exists_sol (p : Point → Move → ℝ) (b : Point → ℝ) : IsSolution p b (solution p b) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · unfold solution
    cases h : height s with
    | zero => rfl
    | succ N => simp [value, hs]
  · unfold solution
    have h3 : height s ≠ 0 := fun h => not_interior_of_height s h hs
    obtain ⟨N, hN⟩ : ∃ N, height s = N + 1 := ⟨height s - 1, by omega⟩
    rw [hN]
    simp only [value, if_pos hs]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [stab' p b _ N (height_retreat_le s N hs hN.le m)]
    rfl

lemma part1 (p : Point → Move → ℝ) (b : Point → ℝ) : ∃! f, IsSolution p b f := by
  refine ⟨solution p b, exists_sol p b, fun f hf => ?_⟩
  funext t
  exact uniq p b f hf (height t) t le_rfl

lemma coeff_zero_of_bounded (a : ℝ) (h : ∀ n : ℕ, |(n : ℝ) * a| ≤ 1) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| := abs_pos.mpr ha
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / |a|)
  have := h n
  rw [abs_mul, Nat.abs_cast] at this
  rw [div_lt_iff₀ hpos] at hn
  linarith

lemma part6 (c : ℝ) (a : ℝ × ℝ × ℝ) (h : ∀ s, GridWalk.interior s →
      0 ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ 1) : a = (0,0,0) := by
  obtain ⟨a1, a2, a3⟩ := a
  have h1 : a1 = 0 := by
    apply coeff_zero_of_bounded
    intro n
    have A := h (n+1, 1, 1) (by simp [GridWalk.interior])
    have B := h (1, 1, 1) (by simp [GridWalk.interior])
    simp [GridAffine.affine] at A B
    rw [abs_le]; constructor <;> nlinarith
  have h2 : a2 = 0 := by
    apply coeff_zero_of_bounded
    intro n
    have A := h (1, n+1, 1) (by simp [GridWalk.interior])
    have B := h (1, 1, 1) (by simp [GridWalk.interior])
    simp [GridAffine.affine] at A B
    rw [abs_le]; constructor <;> nlinarith
  have h3 : a3 = 0 := by
    apply coeff_zero_of_bounded
    intro n
    have A := h (1, 1, n+1) (by simp [GridWalk.interior])
    have B := h (1, 1, 1) (by simp [GridWalk.interior])
    simp [GridAffine.affine] at A B
    rw [abs_le]; constructor <;> nlinarith
  simp [h1, h2, h3]

lemma pick (a x lo hi : ℝ) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    ∃ y, (y = lo ∨ y = hi) ∧ a * y ≤ a * x := by
  rcases le_total 0 a with ha | ha
  · exact ⟨lo, Or.inl rfl, mul_le_mul_of_nonneg_left h1 ha⟩
  · exact ⟨hi, Or.inr rfl, mul_le_mul_of_nonpos_left h2 ha⟩

lemma pick_nat (a : ℝ) (x lo hi : ℕ) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    ∃ y : ℕ, (y = lo ∨ y = hi) ∧ a * y ≤ a * x := by
  rcases le_total 0 a with ha | ha
  · exact ⟨lo, Or.inl rfl, mul_le_mul_of_nonneg_left (by exact_mod_cast h1) ha⟩
  · exact ⟨hi, Or.inr rfl, mul_le_mul_of_nonpos_left (by exact_mod_cast h2) ha⟩

lemma part7 (top : Point) (htop : GridWalk.interior top) (c : ℝ) (a : ℝ × ℝ × ℝ) (l h : ℝ) :
    (∀ s, GridAffine.inBox top s → l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) ↔
    (∀ s, GridAffine.corner top s → l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) := by
  obtain ⟨t1, t2, t3⟩ := top
  obtain ⟨a1, a2, a3⟩ := a
  simp only [GridWalk.interior] at htop
  constructor
  · intro H s hs
    apply H
    obtain ⟨s1, s2, s3⟩ := s
    simp only [GridAffine.corner, GridAffine.inBox, GridWalk.interior] at hs ⊢
    omega
  · intro H s hs
    obtain ⟨s1, s2, s3⟩ := s
    simp only [GridAffine.inBox, GridWalk.interior] at hs
    obtain ⟨y1, hy1, e1⟩ := pick_nat a1 s1 1 t1 (by omega) (by omega)
    obtain ⟨y2, hy2, e2⟩ := pick_nat a2 s2 1 t2 (by omega) (by omega)
    obtain ⟨y3, hy3, e3⟩ := pick_nat a3 s3 1 t3 (by omega) (by omega)
    obtain ⟨z1, hz1, f1⟩ := pick_nat (-a1) s1 1 t1 (by omega) (by omega)
    obtain ⟨z2, hz2, f2⟩ := pick_nat (-a2) s2 1 t2 (by omega) (by omega)
    obtain ⟨z3, hz3, f3⟩ := pick_nat (-a3) s3 1 t3 (by omega) (by omega)
    have Hy := (H (y1, y2, y3) ⟨hy1, hy2, hy3⟩).1
    have Hz := (H (z1, z2, z3) ⟨hz1, hz2, hz3⟩).2
    simp only [GridAffine.affine] at Hy Hz ⊢
    constructor <;> linarith

noncomputable def walkSum (p : Point → Move → ℝ) (N : ℕ) (t : Point) (F : Point → ℝ) : ℝ :=
  ∑ w : Fin N → Move, GridWalk.weight p N t w * F (endpoint N t w)

lemma walk_succ (p : Point → Move → ℝ) (N : ℕ) (t : Point) (F : Point → ℝ) :
    walkSum p (N+1) t F = ∑ m, coefficient p t m * walkSum p N (next t m) F := by
  unfold walkSum
  rw [sum_succ]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [GridWalk.weight, endpoint, Fin.cons_zero, Fin.tail_cons]
  ring

lemma walk_zero (p : Point → Move → ℝ) (t : Point) (F : Point → ℝ) :
    walkSum p 0 t F = F t := by
  simp [walkSum, GridWalk.weight, endpoint]

lemma walk_bdry (p : Point → Move → ℝ) (F : Point → ℝ) (t : Point) (ht : ¬ interior t) :
    ∀ N, walkSum p N t F = F t := by
  intro N
  induction N with
  | zero => exact walk_zero p t F
  | succ N ih =>
    rw [walk_succ]
    simp only [next, coefficient, if_neg ht, ih]
    simp

lemma walk_sol (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) :
    ∀ N t, height t ≤ N → f t = walkSum p N t b := by
  intro N
  induction N with
  | zero =>
    intro t ht
    rw [walk_zero, hf.1 t (not_interior_of_height t (by omega))]
  | succ N ih =>
    intro t ht
    by_cases hi : interior t
    · rw [walk_succ, hf.2 t hi]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [next, coefficient, if_pos hi]
      rw [ih _ (height_retreat_le t N hi ht m)]
    · rw [walk_bdry p b t hi, hf.1 t hi]

lemma exits_sum (p : Point → Move → ℝ) (s : Point) (F : Point → ℝ) :
    ∑ z ∈ exits s, hit p s z * F z = walkSum p (height s) s F := by
  unfold walkSum hit
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hmem : endpoint (height s) s w ∈ exits s := Finset.mem_image_of_mem _ (Finset.mem_univ w)
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [hmem]

lemma endpoint_bdry (t : Point) (ht : ¬ interior t) :
    ∀ N (w : Fin N → Move), endpoint N t w = t := by
  intro N
  induction N with
  | zero => intro w; rfl
  | succ N ih =>
    intro w
    simp only [endpoint, next, if_neg ht]
    exact ih _

lemma endpoint_exit : ∀ N t (w : Fin N → Move), height t ≤ N → ¬ interior (endpoint N t w) := by
  intro N
  induction N with
  | zero => intro t w ht; exact not_interior_of_height t (by omega)
  | succ N ih =>
    intro t w ht
    by_cases hi : interior t
    · simp only [endpoint, next, if_pos hi]
      exact ih _ _ (height_retreat_le t N hi ht _)
    · rw [endpoint_bdry t hi]; exact hi

lemma weight_nonneg (p : Point → Move → ℝ) (hp : ∀ s, GridWalk.interior s → ∀ m, 0 ≤ p s m) :
    ∀ N t (w : Fin N → Move), 0 ≤ GridWalk.weight p N t w := by
  intro N
  induction N with
  | zero => intro t w; simp [GridWalk.weight]
  | succ N ih =>
    intro t w
    simp only [GridWalk.weight]
    refine mul_nonneg ?_ (ih _ _)
    unfold coefficient
    split_ifs with h1 h2
    · exact hp t h1 _
    · norm_num
    · norm_num

lemma walk_one (p : Point → Move → ℝ) (hp : ∀ s, GridWalk.interior s → ∑ m, p s m = 1) :
    ∀ N t, walkSum p N t (fun _ => 1) = 1 := by
  intro N
  induction N with
  | zero => intro t; exact walk_zero p t _
  | succ N ih =>
    intro t
    rw [walk_succ]
    simp only [ih, mul_one]
    unfold coefficient
    by_cases hi : interior t
    · simp only [if_pos hi]; exact hp t hi
    · simp [hi]

lemma part5 (p : Move → ℝ) (j : ℕ) (d : Point) :
    (GridGreen.stepPolynomial p ^ j).coeff d = ∑ k ∈ piAntidiag univ j,
        if GridGreen.displacement k = d then GridGreen.weight p k else 0 := by
  classical
  unfold GridGreen.stepPolynomial
  rw [Finset.sum_pow_eq_sum_piAntidiag, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [AddMonoidAlgebra.single_pow]
  rw [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, zero_add]
  simp only [GridGreen.displacement, GridGreen.weight]
  congr 1

lemma retreat_eq (s : Point) (m : Move) : retreat s m = s - step m := rfl

lemma pt_add_eq (e d x : Point) (h : e ≤ d) : e + x = d ↔ x = d - e := by
  obtain ⟨e1, e2, e3⟩ := e; obtain ⟨d1, d2, d3⟩ := d; obtain ⟨x1, x2, x3⟩ := x
  simp only [Prod.mk_le_mk] at h
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma pt_add_ne (e d x : Point) (h : ¬ e ≤ d) : e + x ≠ d := by
  obtain ⟨e1, e2, e3⟩ := e; obtain ⟨d1, d2, d3⟩ := d; obtain ⟨x1, x2, x3⟩ := x
  simp only [Prod.mk_le_mk] at h
  simp only [Prod.mk_add_mk, ne_eq, Prod.mk.injEq]
  omega

lemma height_sub_lt (d : Point) (m : Move) (h : step m ≤ d) : height (d - step m) < height d := by
  obtain ⟨d1, d2, d3⟩ := d
  cases m <;> simp only [step, Prod.mk_le_mk] at h <;>
    simp only [height, step, Prod.mk_sub_mk] <;> omega

lemma interior_mono (t u : Point) (h : u ≤ t) (hu : interior u) : interior t := by
  obtain ⟨t1, t2, t3⟩ := t; obtain ⟨u1, u2, u3⟩ := u
  simp only [Prod.mk_le_mk] at h
  simp only [GridWalk.interior] at *
  omega

lemma step_le (s : Point) (hs : interior s) (m : Move) : step m ≤ s := by
  obtain ⟨s1, s2, s3⟩ := s
  simp only [GridWalk.interior] at hs
  cases m <;> simp only [step, Prod.mk_le_mk] <;> omega

lemma sub_le_self' (t d : Point) : t - d ≤ t := by
  obtain ⟨t1, t2, t3⟩ := t; obtain ⟨d1, d2, d3⟩ := d
  simp only [Prod.mk_sub_mk, Prod.mk_le_mk]
  omega

lemma sub_sub' (s d e : Point) (h1 : e ≤ d) : s - d = (s - e) - (d - e) := by
  obtain ⟨e1, e2, e3⟩ := e; obtain ⟨d1, d2, d3⟩ := d; obtain ⟨s1, s2, s3⟩ := s
  simp only [Prod.mk_le_mk] at h1
  simp only [Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma translate (s e : Point) (he : e ≤ s) (H : Point → ℝ) :
    ∑ d ∈ Iic s, (if e ≤ d then H (d - e) else 0) = ∑ d ∈ Iic (s - e), H d := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun d => d - e) (fun d => d + e) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Iic] at hd ⊢
    obtain ⟨e1, e2, e3⟩ := e; obtain ⟨d1, d2, d3⟩ := d; obtain ⟨s1, s2, s3⟩ := s
    simp only [Prod.mk_le_mk, Prod.mk_sub_mk] at hd ⊢
    omega
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Iic] at hd ⊢
    obtain ⟨e1, e2, e3⟩ := e; obtain ⟨d1, d2, d3⟩ := d; obtain ⟨s1, s2, s3⟩ := s
    simp only [Prod.mk_le_mk, Prod.mk_sub_mk, Prod.mk_add_mk] at hd he ⊢
    omega
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Iic] at hd
    obtain ⟨e1, e2, e3⟩ := e; obtain ⟨d1, d2, d3⟩ := d
    simp only [Prod.mk_le_mk, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq] at hd ⊢
    omega
  · intro d _
    obtain ⟨e1, e2, e3⟩ := e; obtain ⟨d1, d2, d3⟩ := d
    simp only [Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  · intro d _; rfl

noncomputable def cf (p : Move → ℝ) (j : ℕ) (d : Point) : ℝ := (GridGreen.stepPolynomial p ^ j).coeff d

lemma cf_zero (p : Move → ℝ) (d : Point) : cf p 0 d = if d = 0 then 1 else 0 := by
  classical
  simp only [cf, pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

lemma cf_succ (p : Move → ℝ) (j : ℕ) (d : Point) :
    cf p (j+1) d = ∑ m, p m * (if step m ≤ d then cf p j (d - step m) else 0) := by
  classical
  simp only [cf]
  rw [pow_succ', GridGreen.stepPolynomial, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (d - step m)]
    intro x _
    exact pt_add_eq _ _ _ h
  · rw [AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne]
    · ring
    · intro x; exact pt_add_ne _ _ _ h

lemma cf_vanish (p : Move → ℝ) : ∀ j d, height d < j → cf p j d = 0 := by
  intro j
  induction j with
  | zero => intro d h; omega
  | succ j ih =>
    intro d h
    rw [cf_succ]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with hm
    · rw [ih _ (by have := height_sub_lt d m hm; omega)]; ring
    · ring

noncomputable def RR (p : Move → ℝ) (b : Point → ℝ) (K : ℕ) (t : Point) : ℝ :=
  ∑ j ∈ range K, ∑ d ∈ Iic t, cf p j d * GridGreen.lastStep p b (t - d)

lemma green_RR (p : Move → ℝ) (b : Point → ℝ) (t : Point) (K : ℕ) (hK : height t < K) :
    ∑ d ∈ Iic t, GridGreen.green p d * GridGreen.lastStep p b (t - d) = RR p b K t := by
  unfold RR GridGreen.green
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_mul]
  have hdt : height d ≤ height t := by
    rw [Finset.mem_Iic] at hd
    obtain ⟨t1, t2, t3⟩ := t; obtain ⟨d1, d2, d3⟩ := d
    simp only [Prod.mk_le_mk] at hd
    simp only [height]; omega
  apply Finset.sum_subset
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
  · intro j hj hj'
    simp only [Finset.mem_range] at hj hj'
    rw [← cf, cf_vanish p j d (by omega), zero_mul]

lemma lastStep_bdry (p : Move → ℝ) (b : Point → ℝ) (t : Point) (ht : ¬ interior t) (d : Point) :
    GridGreen.lastStep p b (t - d) = 0 := by
  unfold GridGreen.lastStep
  rw [if_neg]
  intro h
  exact ht (interior_mono t _ (sub_le_self' t d) h)

lemma RR_bdry (p : Move → ℝ) (b : Point → ℝ) (t : Point) (ht : ¬ interior t) (K : ℕ) :
    RR p b K t = 0 := by
  unfold RR
  simp [lastStep_bdry p b t ht]

lemma RR_succ (p : Move → ℝ) (b : Point → ℝ) (s : Point) (hs : interior s) (K : ℕ) :
    RR p b (K+1) s = GridGreen.lastStep p b s + ∑ m, p m * RR p b K (s - step m) := by
  unfold RR
  rw [Finset.sum_range_succ']
  rw [add_comm]
  congr 1
  · simp only [cf_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp
  · have perj : ∀ j, ∑ d ∈ Iic s, cf p (j+1) d * GridGreen.lastStep p b (s - d) =
        ∑ m, p m * ∑ d ∈ Iic (s - step m), cf p j d * GridGreen.lastStep p b (s - step m - d) := by
      intro j
      have h1 : ∀ m, ∑ d ∈ Iic (s - step m), cf p j d * GridGreen.lastStep p b (s - step m - d) =
          ∑ d ∈ Iic s, (if step m ≤ d then cf p j (d - step m) *
            GridGreen.lastStep p b (s - step m - (d - step m)) else 0) := fun m =>
        (translate s (step m) (step_le s hs m)
          (fun d' => cf p j d' * GridGreen.lastStep p b (s - step m - d'))).symm
      simp only [h1]
      simp_rw [cf_succ, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => ?_
      split_ifs with h
      · rw [← sub_sub' s d (step m) h]; ring
      · ring
    rw [Finset.sum_congr rfl (fun j _ => perj j), Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]

lemma part4 (p : Move → ℝ) (b f : Point → ℝ) (hf : IsSolution (fun _ => p) b f) :
    ∀ s, GridWalk.interior s →
      f s = ∑ d ∈ Iic s, GridGreen.green p d * GridGreen.lastStep p b (s - d) := by
  have key : ∀ K t, height t < K → interior t → f t = RR p b K t := by
    intro K
    induction K with
    | zero => intro t h; omega
    | succ K ih =>
      intro t ht hi
      rw [RR_succ p b t hi, hf.2 t hi, GridGreen.lastStep, if_pos hi, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← retreat_eq]
      have hlt := height_retreat t hi m
      by_cases hr : interior (retreat t m)
      · rw [if_pos hr, ← ih _ (by omega) hr]; ring
      · rw [if_neg hr, RR_bdry p b _ hr, hf.1 _ hr]; ring
  intro s hs
  rw [green_RR p b s (height s + 1) (by omega)]
  exact key _ s (by omega) hs

open scoped Matrix

noncomputable def extv (top : Point) (v : GridMatrix.Cell top → ℝ) (t : Point) : ℝ :=
  if h : t ∈ Finset.Icc (1,1,1) top then v ⟨t, h⟩ else 0

lemma T_mulVec (top : Point) (p : Point → Move → ℝ) (v : GridMatrix.Cell top → ℝ)
    (u : GridMatrix.Cell top) :
    (GridMatrix.transition top p *ᵥ v) u = ∑ m, p u m * extv top v (retreat u m) := by
  classical
  simp only [Matrix.mulVec, dotProduct, GridMatrix.transition, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [ite_mul, zero_mul]
  unfold extv
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨retreat u m, h⟩]
    · simp
    · intro t ht
      rw [if_neg]
      intro e; apply ht; exact Subtype.ext e.symm
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [if_neg]
    intro e; apply h; rw [e]; exact t.2

lemma cell_interior (top : Point) (u : GridMatrix.Cell top) : interior u.val := by
  obtain ⟨⟨u1, u2, u3⟩, hu⟩ := u
  obtain ⟨t1, t2, t3⟩ := top
  simp only [Finset.mem_Icc, Prod.mk_le_mk] at hu
  simp only [GridWalk.interior]; omega

lemma mem_cell_iff (top : Point) (u : GridMatrix.Cell top) (m : Move) :
    retreat u.val m ∈ Finset.Icc (1,1,1) top ↔ interior (retreat u.val m) := by
  obtain ⟨⟨u1, u2, u3⟩, hu⟩ := u
  obtain ⟨t1, t2, t3⟩ := top
  simp only [Finset.mem_Icc, Prod.mk_le_mk] at hu
  cases m <;> simp only [retreat, step, GridWalk.interior, Finset.mem_Icc, Prod.mk_le_mk] <;> omega

lemma part2c (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) (s : Point) :
    (fun u : GridMatrix.Cell s => f u.val) =
        (1-GridMatrix.transition s p)⁻¹ *ᵥ GridMatrix.boundaryTerm s p b := by
  set A := 1 - GridMatrix.transition s p with hA
  have hAv : A *ᵥ (fun u : GridMatrix.Cell s => f u.val) = GridMatrix.boundaryTerm s p b := by
    funext u
    rw [hA, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, T_mulVec,
      hf.2 _ (cell_interior s u), GridMatrix.boundaryTerm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold extv
    by_cases hr : interior (retreat u.val m)
    · rw [dif_pos ((mem_cell_iff s u m).mpr hr), if_pos hr]; ring
    · rw [dif_neg (fun h => hr ((mem_cell_iff s u m).mp h)), if_neg hr, hf.1 _ hr]; ring
  have hinj : Function.Injective A.mulVec := by
    intro w1 w2 hw
    have h0 : A *ᵥ (w1 - w2) = 0 := by rw [Matrix.mulVec_sub, hw, sub_self]
    set w := w1 - w2 with hwdef
    have hfix : ∀ u, w u = ∑ m, p u m * extv s w (retreat u m) := by
      intro u
      have := congrFun h0 u
      rw [hA, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, T_mulVec] at this
      simp only [Pi.zero_apply] at this
      linarith
    have hz : ∀ N (u : GridMatrix.Cell s), height u.val ≤ N → w u = 0 := by
      intro N
      induction N with
      | zero =>
        intro u hu
        exact absurd (cell_interior s u) (not_interior_of_height _ (by omega))
      | succ N ih =>
        intro u hu
        rw [hfix u]
        refine Finset.sum_eq_zero fun m _ => ?_
        unfold extv
        split_ifs with h
        · rw [ih ⟨_, h⟩ (height_retreat_le _ N (cell_interior s u) hu m)]; ring
        · ring
    have : w = 0 := funext fun u => hz _ u le_rfl
    exact sub_eq_zero.mp this
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  rw [← hAv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]

end OMA.W213_126796

open OMA.S_mo_126796 OMA.S_mo_126796.GridWalk OMA.W213_126796 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_126796.main := by
  refine ⟨part1, ?_, ?_, ?_, ?_, part6, part7⟩
  · intro p b f hf s
    have ha : f s = walkSum p (height s) s b := walk_sol p b f hf _ s le_rfl
    refine ⟨ha, ?_, ?_⟩
    · rw [ha, exits_sum]
    · exact part2c p b f hf s
  · intro p hp0 hp1 s
    refine ⟨fun z => ?_, ?_, ?_, ?_⟩
    · unfold hit
      refine Finset.sum_nonneg fun w _ => ?_
      split_ifs
      · exact weight_nonneg p hp0 _ _ _
      · exact le_rfl
    · have := exits_sum p s (fun _ => 1)
      simp only [mul_one] at this
      rw [this, walk_one p hp1]
    · intro z hz
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
      exact endpoint_exit _ _ _ le_rfl
    · intro b hb
      have e := walk_sol p b _ (exists_sol p b) (height s) s le_rfl
      have e1 := walk_one p hp1 (height s) s
      unfold walkSum at e e1
      rw [e]
      constructor
      · refine Finset.sum_nonneg fun w _ => mul_nonneg (weight_nonneg p hp0 _ _ _) ?_
        exact (hb _ (endpoint_exit _ _ _ le_rfl)).1
      · rw [← e1]
        refine Finset.sum_le_sum fun w _ => ?_
        rw [mul_one]
        exact mul_le_of_le_one_right (weight_nonneg p hp0 _ _ _) (hb _ (endpoint_exit _ _ _ le_rfl)).2
  · exact part4
  · exact part5

