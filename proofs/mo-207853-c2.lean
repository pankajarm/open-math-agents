import OMAStatements.S_mo_207853_c2
import Mathlib

namespace P207853

open MeasureTheory SchwartzMap LineDeriv OMA.S_mo_207853_c2

variable {n : ℕ}

lemma int_mul (u v : 𝓢(E n, ℝ)) : Integrable (fun x => u x * v x) := by
  have := (smulLeftCLM ℝ (u : E n → ℝ) v).integrable (μ := volume)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  rw [smulLeftCLM_apply_apply u.hasTemperateGrowth, smul_eq_mul]

lemma ip_add_right (k : ℕ) : ∀ u v w : 𝓢(E n, ℝ), ip k u (v + w) = ip k u v + ip k u w := by
  induction k with
  | zero =>
    intro u v w
    change ∫ x, u x * (v x + w x) = _
    simp_rw [mul_add]
    exact integral_add (int_mul u v) (int_mul u w)
  | succ k ih =>
    intro u v w
    simp only [ip, ih, map_add, Finset.sum_add_distrib]; ring

lemma ip_smul_right (k : ℕ) : ∀ (u v : 𝓢(E n, ℝ)) (c : ℝ), ip k u (c • v) = c * ip k u v := by
  induction k with
  | zero =>
    intro u v c
    change ∫ x, u x * (c * v x) = c * ∫ x, u x * v x
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  | succ k ih =>
    intro u v c
    simp only [ip, ih, map_smul, mul_add, Finset.mul_sum]

lemma ip_comm (k : ℕ) : ∀ u v : 𝓢(E n, ℝ), ip k u v = ip k v u := by
  induction k with
  | zero => intro u v; exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  | succ k ih => intro u v; simp only [ip]; rw [ih]; congr 1; exact Finset.sum_congr rfl fun i _ => ih _ _

/-- the product as a linear form -/
noncomputable def ipL (k : ℕ) (u : 𝓢(E n, ℝ)) : 𝓢(E n, ℝ) →ₗ[ℝ] ℝ where
  toFun := ip k u
  map_add' := ip_add_right k u
  map_smul' := fun c v => by simpa using ip_smul_right k u v c

lemma ip_sum {ι : Type} (s : Finset ι) (k : ℕ) (u : 𝓢(E n, ℝ)) (v : ι → 𝓢(E n, ℝ)) :
    ip k u (∑ i ∈ s, v i) = ∑ i ∈ s, ip k u (v i) := map_sum (ipL k u) v s

lemma ip_sub (k : ℕ) (u v w : 𝓢(E n, ℝ)) : ip k u (v - w) = ip k u v - ip k u w := map_sub (ipL k u) v w

lemma parts (i : Fin n) (u v : 𝓢(E n, ℝ)) : ip 0 u (der i v) = - ip 0 (der i u) v :=
  integral_mul_lineDerivOp_right_eq_neg_left u v _

lemma der_apply (i : Fin n) (u : 𝓢(E n, ℝ)) (x : E n) : der i u x = fderiv ℝ u x (EuclideanSpace.single i 1) :=
  lineDerivOp_apply_eq_fderiv _ _ _

lemma der_comm (i j : Fin n) (u : 𝓢(E n, ℝ)) : der i (der j u) = der j (der i u) := by
  have hd : ∀ x, DifferentiableAt ℝ (fderiv ℝ (u : E n → ℝ)) x := fun x =>
    ((u.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have key : ∀ (i j : Fin n) x, der i (der j u) x =
      fderiv ℝ (fderiv ℝ (u : E n → ℝ)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro i j x
    rw [der_apply]
    have : (der j u : E n → ℝ) = fun y => fderiv ℝ (u : E n → ℝ) y (EuclideanSpace.single j 1) :=
      funext fun y => der_apply j u y
    rw [this, fderiv_clm_apply (hd x) (differentiableAt_const _)]
    simp
  ext x
  rw [key, key]
  exact ((u.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

lemma ip_eq (k : ℕ) : ∀ u v : 𝓢(E n, ℝ), ip k u v = ip 0 u ((Lam ^ k) v) := by
  have hc : ∀ i : Fin n, Commute (der i) (Lam : Module.End ℝ 𝓢(E n, ℝ)) := by
    intro i
    have hij : ∀ j : Fin n, Commute (der i) (der j : Module.End ℝ 𝓢(E n, ℝ)) := by
      intro j
      refine LinearMap.ext fun u => ?_
      exact der_comm i j u
    refine (Commute.one_right _).sub_right (Commute.sum_right _ _ _ fun j _ => ?_)
    exact (hij j).mul_right (hij j)
  induction k with
  | zero => intro u v; simp
  | succ k ih =>
    intro u v
    have h1 : ∀ i, ip k (der i u) (der i v) = - ip 0 u (der i (der i ((Lam ^ k) v))) := by
      intro i
      have h2 : (Lam ^ k) (der i v) = der i ((Lam ^ k) v) := (LinearMap.congr_fun ((hc i).pow_right k).eq v).symm
      rw [ih, h2, parts i u, neg_neg]
    change ip k u v + ∑ i, ip k (der i u) (der i v) = _
    rw [ih, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_neg_distrib, ← ip_sum, ← sub_eq_add_neg, ← ip_sub, pow_succ']
    congr 1
    change _ = (1 - lap : Module.End ℝ 𝓢(E n, ℝ)) ((Lam ^ k) v)
    simp [lap]

lemma nondeg (w : 𝓢(E n, ℝ)) (h : ip 0 w w = 0) : w = 0 := by
  have h1 : (fun x => w x * w x) = 0 := by
    have h2 := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (w x)) (int_mul w w)).1 h
    exact (Continuous.ae_eq_iff_eq volume (w.continuous.mul w.continuous) continuous_zero).1 h2
  ext x
  exact mul_self_eq_zero.1 (congrFun h1 x)

lemma nondeg' {v w : 𝓢(E n, ℝ)} (h : ∀ u, ip 0 u v = ip 0 u w) : v = w := by
  rw [← sub_eq_zero]
  refine nondeg _ ?_
  rw [ip_sub, h, sub_self]

lemma part1 (L : 𝓢(E n, ℝ) →ₗ[ℝ] 𝓢(E n, ℝ)) (hL : SymmetricIn 0 L) (k : ℕ) (v w : 𝓢(E n, ℝ)) :
    (∀ u, ip k (L u) v = ip k u w) ↔ (Lam ^ k) w = L ((Lam ^ k) v) := by
  constructor
  · intro h
    refine nondeg' fun u => ?_
    rw [← hL, ← ip_eq k u w, ← ip_eq k (L u) v, h]
  · intro h u
    rw [ip_eq k (L u), ip_eq k u, h, hL]

lemma part2 (L : 𝓢(E n, ℝ) →ₗ[ℝ] 𝓢(E n, ℝ)) (hL : SymmetricIn 0 L) : SymmetricIn 1 L ↔ L ∘ₗ lap = lap ∘ₗ L := by
  have h1 : SymmetricIn 1 L ↔ ∀ v, (Lam ^ 1) (L v) = L ((Lam ^ 1) v) := by
    constructor
    · intro h v; exact (part1 L hL 1 v (L v)).1 fun u => h u v
    · intro h u v; exact (part1 L hL 1 v (L v)).2 (h v) u
  rw [h1, LinearMap.ext_iff]
  refine forall_congr' fun v => ?_
  rw [pow_one]
  change L v - lap (L v) = L (v - lap v) ↔ L (lap v) = lap (L v)
  rw [map_sub, sub_right_inj, eq_comm]

lemma part3 (L : 𝓢(E n, ℝ) →ₗ[ℝ] 𝓢(E n, ℝ)) (hL : SymmetricIn 0 L) (h : L ∘ₗ lap = lap ∘ₗ L) (k : ℕ) :
    SymmetricIn k L := by
  have hc : Commute (L : Module.End ℝ 𝓢(E n, ℝ)) (Lam ^ k) := 
    Commute.pow_right ((Commute.one_right _).sub_right h) k
  intro u v
  exact (part1 L hL k v (L v)).2 (LinearMap.congr_fun hc.eq v).symm u

lemma box_apply (h : Fin n → Fin n → E n → ℝ) (v : 𝓢(E n, ℝ)) :
    box h v = ∑ i, ∑ j, der i (smulLeftCLM ℝ (h i j) (der j v)) := by
  simp [box, LinearMap.sum_apply]

lemma mul_move {g : E n → ℝ} (hg : g.HasTemperateGrowth) (u v : 𝓢(E n, ℝ)) :
    ip 0 u (smulLeftCLM ℝ g v) = ip 0 (smulLeftCLM ℝ g u) v := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smulLeftCLM_apply_apply hg, smul_eq_mul]; ring

lemma box_symm (h : Fin n → Fin n → E n → ℝ) (hs : ∀ i j, h i j = h j i) (ht : ∀ i j, (h i j).HasTemperateGrowth) :
    SymmetricIn 0 (box h) := by
  intro u v
  have key : ∀ u v, ip 0 u (box h v) = -∑ i, ∑ j, ip 0 (der i u) (smulLeftCLM ℝ (h i j) (der j v)) := by
    intro u v
    rw [box_apply, ip_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ip_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => parts i _ _
  rw [ip_comm, key, key, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_move (ht j i), ip_comm, hs]

lemma box_const (a : Fin n → Fin n → ℝ) :
    box (fun i j _ => a i j) ∘ₗ lap = lap ∘ₗ box (fun i j (_ : E n) => a i j) := by
  refine LinearMap.ext fun v => ?_
  have h1 : ∀ v, box (fun i j (_ : E n) => a i j) v = ∑ i, ∑ j, a i j • der i (der j v) := by
    intro v
    rw [box_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smulLeftCLM_const]
    simp
  have h2 : ∀ v : 𝓢(E n, ℝ), lap v = ∑ k, der k (der k v) := fun v => by simp [lap]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, h1, h2, h2]
  simp only [map_sum, map_smul, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [der_comm j k, der_comm i k, der_comm j k, der_comm i k]

/-- multiplication by the coordinate `x_1` -/
noncomputable def X1 : 𝓢(E 2, ℝ) →L[ℝ] 𝓢(E 2, ℝ) := smulLeftCLM ℝ (fun x : E 2 => x 1)

lemma tg1 : (fun x : E 2 => x 1).HasTemperateGrowth :=
  (EuclideanSpace.proj (1 : Fin 2) : E 2 →L[ℝ] ℝ).hasTemperateGrowth

lemma leib (i : Fin 2) (u : 𝓢(E 2, ℝ)) : der i (X1 u) = X1 (der i u) + (if i = 1 then (1 : ℝ) else 0) • u := by
  ext x
  have h1 : (X1 u : E 2 → ℝ) = fun x => (EuclideanSpace.proj (1 : Fin 2) : E 2 →L[ℝ] ℝ) x * u x := by
    ext x; exact smulLeftCLM_apply_apply tg1 u x
  have h2 := ((EuclideanSpace.proj (1 : Fin 2) : E 2 →L[ℝ] ℝ).hasFDerivAt (x := x)).mul (u.hasFDerivAt x)
  have h3 : X1 (der i u) x = x 1 * der i u x := smulLeftCLM_apply_apply tg1 _ x
  rw [add_apply, smul_apply, h3, der_apply, der_apply, h1]
  rw [show (fun x => (EuclideanSpace.proj (1 : Fin 2) : E 2 →L[ℝ] ℝ) x * u x) = (EuclideanSpace.proj (1 : Fin 2) : E 2 →L[ℝ] ℝ) * u from rfl, h2.fderiv]
  by_cases hi : i = 1
  · subst hi; simp
  · have : i = 0 := by omega
    subst this; simp

lemma der_inj (w : 𝓢(E 2, ℝ)) (h : der 1 w = 0) : w = 0 := by
  refine nondeg _ ?_
  have h1 := parts 1 (X1 w) w
  rw [h] at h1
  have h2 := leib 1 w
  rw [h, map_zero, zero_add, if_pos rfl, one_smul] at h2
  rw [h2] at h1
  have h3 : ip 0 (X1 w) (0 : 𝓢(E 2, ℝ)) = 0 := map_zero (ipL 0 (X1 w))
  linarith

lemma exists_ne : ∃ u : 𝓢(E 2, ℝ), u ≠ 0 := by
  let b : ContDiffBump (0 : E 2) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b.hasCompactSupport.toSchwartzMap b.contDiff, fun h => ?_⟩
  have h1 : b 0 = 0 := congrArg (fun u : 𝓢(E 2, ℝ) => u 0) h
  rw [b.one_of_mem_closedBall (by simp [b])] at h1
  exact one_ne_zero h1

lemma hEx_tg (i j : Fin 2) : (hEx i j).HasTemperateGrowth := by
  fin_cases i <;> fin_cases j
  · exact Function.HasTemperateGrowth.const 0
  · exact Function.HasTemperateGrowth.const 1
  · exact Function.HasTemperateGrowth.const 1
  · exact tg1

lemma box_hEx (v : 𝓢(E 2, ℝ)) : box hEx v = (2 : ℝ) • der 0 (der 1 v) + der 1 (X1 (der 1 v)) := by
  have e00 : hEx 0 0 = fun _ => 0 := rfl
  have e01 : hEx 0 1 = fun _ => 1 := rfl
  have e10 : hEx 1 0 = fun _ => 1 := rfl
  have e11 : hEx 1 1 = fun x => x 1 := rfl
  rw [box_apply]
  simp only [Fin.sum_univ_two, e00, e01, e10, e11, smulLeftCLM_const]
  rw [der_comm 0 1]
  change der 0 ((0 : ℝ) • der 0 v) + der 0 ((1 : ℝ) • der 1 v) + (der 1 ((1 : ℝ) • der 0 v) + der 1 (X1 (der 1 v))) = _
  rw [zero_smul, map_zero, one_smul, one_smul, der_comm 0 1, two_smul]
  abel

lemma not_comm : ¬ (box hEx ∘ₗ lap = lap ∘ₗ box hEx) := by
  intro h
  obtain ⟨u, hu⟩ := exists_ne
  have h1 := LinearMap.congr_fun h u
  have h2 : ∀ v : 𝓢(E 2, ℝ), lap v = der 0 (der 0 v) + der 1 (der 1 v) := fun v => by
    simp [lap]
  have e0 : ∀ v, der 0 (X1 v) = X1 (der 0 v) := fun v => by rw [leib]; simp
  have e1 : ∀ v, der 1 (X1 v) = X1 (der 1 v) + v := fun v => by rw [leib]; simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, box_hEx, box_hEx, h2, h2] at h1
  simp only [map_add, map_smul, e0, e1, der_comm 1 0] at h1
  have h3 : (2 : ℝ) • der 1 (der 1 (der 1 u)) = 0 := by
    rw [← sub_eq_zero] at h1
    rw [← neg_eq_zero, ← h1]
    simp only [two_smul]
    abel
  have h4 := (smul_eq_zero.1 h3).resolve_left two_ne_zero
  exact hu (der_inj _ (der_inj _ (der_inj _ h4)))

end P207853

open P207853 OMA.S_mo_207853_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_207853_c2.main := by
  have hx : SymmetricIn 0 (box hEx) := box_symm hEx (by
    intro i j; fin_cases i <;> fin_cases j <;> rfl) hEx_tg
  refine ⟨fun n L hL => ⟨part1 L hL, part2 L hL, fun h => part3 L hL ((part2 L hL).1 h)⟩, fun n h hs ht => box_symm h hs ht,
    fun n a ha k => part3 _ (box_symm _ (fun i j => by rw [ha]) fun i j => Function.HasTemperateGrowth.const _) (box_const a) k,
    fun x => ?_, hx, fun h => not_comm ((part2 _ hx).1 h)⟩
  rw [Matrix.det_fin_two]
  simp [hEx]
