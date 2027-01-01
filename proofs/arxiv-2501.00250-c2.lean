import OMAStatements.S_arxiv_2501_00250_c2
import Mathlib

/-! Proof: expand the trace over closed paths, substitute `k ↦ -2k`, reverse the Pochhammer symbols; for the determinant
use unitarity of the two Fourier matrices and a reordering of the product of Pochhammer symbols. -/

namespace BWYProof
open scoped BigOperators Matrix
open OMA.S_arxiv_2501_00250_c2

lemma zpw_eq {n : ℕ} [NeZero n] {q : ℂ} (h : q ^ n = 1) (x : ZMod n) : zpw q x = AddChar.zmodChar n h x :=
  (AddChar.zmodChar_apply h x).symm

lemma zpw_int {n : ℕ} [NeZero n] {q : ℂ} (h : q ^ n = 1) (z : ℤ) : zpw q (z : ZMod n) = q ^ z := by
  have hq : q ≠ 0 := by rintro rfl; simp [NeZero.ne n] at h
  unfold zpw
  rw [← zpow_natCast, ZMod.val_intCast]
  conv_rhs => rw [← Int.mul_ediv_add_emod z n]
  rw [zpow_add₀ hq, zpow_mul, zpow_natCast, h, one_zpow, one_mul]

lemma path {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) (M : Fin N → Matrix ι ι ℂ) (a b : ι) :
    (List.ofFn M).prod a b = ∑ k : Fin N → ι, if (Fin.cons a k : Fin (N + 1) → ι) (Fin.last N) = b then
      ∏ i : Fin N, M i ((Fin.cons a k : Fin (N + 1) → ι) i.castSucc) (k i) else 0 := by
  induction N generalizing a with
  | zero => simp [Matrix.one_apply]
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, ← (Fin.consEquiv (fun _ => ι)).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (Fin.cons a (Fin.cons c k : Fin (N+1) → ι) : Fin (N + 2) → ι) (Fin.last (N+1)) =
      (Fin.cons c k : Fin (N+1) → ι) (Fin.last N) := by rw [← Fin.succ_last, Fin.cons_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    rw [mul_ite, mul_zero]
    refine if_congr (by rw [h1]) ?_ rfl
    rw [Fin.prod_univ_succ]
    simp

lemma trace_path {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N] (M : Fin N → Matrix ι ι ℂ) :
    (List.ofFn M).prod.trace = ∑ k : Fin N → ι, ∏ i, M i (k (i - 1)) (k i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  simp only [Matrix.trace, Matrix.diag_apply, path]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 (a : ι) : (Fin.cons a k : Fin (m + 2) → ι) (Fin.last (m+1)) = k (Fin.last m) := by
    rw [← Fin.succ_last, Fin.cons_succ]
  simp only [Nat.succ_eq_add_one, h1, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  refine Fin.cases ?_ (fun j => ?_) i
  · have : (0 : Fin (m+1)) - 1 = Fin.last m := by
      rw [sub_eq_iff_eq_add]; simp
    rw [this]; simp
  · have : (j.succ : Fin (m+1)) - 1 = j.castSucc := by
      rw [sub_eq_iff_eq_add]; simp
    rw [this, ← Fin.succ_castSucc, Fin.cons_succ]

lemma poch_full {n : ℕ} (hn : 0 < n) {w : ℂ} (h : IsPrimitiveRoot w n) (x : ℂ) : poch x w n = 1 - x ^ n := by
  have := h.pow_sub_pow_eq_prod_sub_mul 1 x hn
  rw [one_pow] at this
  rw [this, poch]
  refine Finset.prod_nbij (fun i => w ^ i) ?_ ?_ ?_ ?_
  · intro i _
    simp only [Polynomial.mem_nthRootsFinset hn]
    rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  · intro i hi j hj hij
    exact h.pow_inj (by simpa using hi) (by simpa using hj) hij
  · intro y hy
    have hy' : y ^ n = 1 := by simpa [Polynomial.mem_nthRootsFinset hn] using hy
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨i, hi, rfl⟩ := h.eq_pow_of_pow_eq_one hy'
    exact ⟨i, by simpa using hi, rfl⟩
  · intros; rfl

lemma poch_mul {n : ℕ} {w : ℂ} (h : w ^ n = 1) (x : ℂ) (M : ℕ) : poch x w (n * M) = poch x w n ^ M := by
  induction M with
  | zero => simp [poch]
  | succ M ih =>
    rw [Nat.mul_succ, poch, Finset.prod_range_add, pow_succ, ← ih]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [pow_add, pow_mul, h, one_pow, one_mul]

lemma weight {n : ℕ} (hn : 0 < n) {z : ℂ} (h : IsPrimitiveRoot z n) {x d : ℂ} (hd : d ^ n * (1 - x ^ n) = 1)
    (r s : ℕ) (hrs : n ∣ r + s) : d ^ r * poch x z⁻¹ r = (d ^ s)⁻¹ / poch (z * x) z s := by
  obtain ⟨M, hM⟩ := hrs
  have hz : z ≠ 0 := h.ne_zero hn.ne'
  have h1 : poch (z * x) z s = ∏ j ∈ Finset.range s, (1 - z⁻¹ ^ (r + j) * x) := by
    rw [poch, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have : z ^ (s - 1 - j) * z = z⁻¹ ^ (r + j) := by
      rw [← pow_succ, inv_pow, ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ hz), ← pow_add,
        show s - 1 - j + 1 + (r + j) = n * M by omega, pow_mul, h.pow_eq_one, one_pow]
    rw [← mul_assoc, this]
  have h2 : poch x z⁻¹ r * poch (z * x) z s = (1 - x ^ n) ^ M := by
    rw [h1, ← poch_full hn h.inv, ← poch_mul h.inv.pow_eq_one, ← hM]
    exact (Finset.prod_range_add _ _ _).symm
  have h3 : (d ^ r * poch x z⁻¹ r) * (d ^ s * poch (z * x) z s) = 1 := by
    calc _ = d ^ (r + s) * (poch x z⁻¹ r * poch (z * x) z s) := by ring
      _ = 1 := by rw [h2, hM, pow_mul, ← mul_pow, hd, one_pow]
  rw [eq_mul_inv_of_mul_eq_one₀' h3]
where
  eq_mul_inv_of_mul_eq_one₀' {a b c : ℂ} (h : a * (b * c) = 1) : a = b⁻¹ / c := by
    rw [eq_inv_of_mul_eq_one_left h, mul_inv, div_eq_mul_inv]

lemma letterQ_form {N : ℕ} [NeZero N] (s : Fin N) (c : Letter) (A : Fin N → ℤ) :
    A ⬝ᵥ letterQ s c *ᵥ A = match c with
      | .L => 2 * (A (s - 1) * A s)
      | .R => (A (s - 1) - A s) ^ 2 := by
  cases c
  · simp only [letterQ, dotProduct, Matrix.mulVec, add_mul, ite_and, Finset.sum_add_distrib, mul_add]
    simp [Finset.sum_ite_eq', Finset.sum_ite_irrel]
    ring
  · have : ∀ i, (letterQ s .R *ᵥ A) i = ((if i = s - 1 then 1 else 0) - (if i = s then 1 else 0)) *
        (A (s - 1) - A s) := by
      intro i
      simp only [letterQ, dotProduct, Matrix.mulVec, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp [sub_mul, Finset.sum_sub_distrib]
    simp only [dotProduct, this, sub_mul, mul_sub, Finset.sum_sub_distrib]
    simp
    ring

lemma wordQ_form {N : ℕ} [NeZero N] (φ : Fin N → Letter) (A : Fin N → ℤ) :
    A ⬝ᵥ wordQ φ *ᵥ A = ∑ s, A ⬝ᵥ letterQ s (φ s) *ᵥ A := by
  rw [wordQ, Matrix.sum_mulVec, dotProduct_sum]

lemma wordQ_symm {N : ℕ} [NeZero N] (φ : Fin N → Letter) (i j : Fin N) : wordQ φ i j = wordQ φ j i := by
  simp only [wordQ, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases φ s
  · simp only [letterQ]; rw [add_comm]; simp only [and_comm]
  · simp only [letterQ]; rw [mul_comm]

lemma fourier_entry {n : ℕ} [NeZero n] (ho : Odd n) {q : ℂ} (h : q ^ n = 1) {N : ℕ} [NeZero N] (s : Fin N)
    (c : Letter) (k : Fin N → ZMod n) :
    fourierMat n q c (-2 * k (s - 1)) (-2 * k s) =
      ((√(n : ℝ) : ℝ) : ℂ)⁻¹ * (q ^ 2) ^ (rep k ⬝ᵥ letterQ s c *ᵥ rep k) := by
  have h2 : (2⁻¹ : ZMod n) * 2 = 1 := by
    have : IsUnit ((2 : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.2 ho)
    exact ZMod.inv_mul_of_unit _ (by simpa using this)
  have hr : ∀ i, ((rep k i : ℤ) : ZMod n) = k i := by intro i; simp [rep]
  have h3 : ∀ z : ℤ, (q ^ 2) ^ z = zpw q ((2 * z : ℤ) : ZMod n) := by
    intro z; rw [zpw_int h, zpow_mul]; norm_cast
  rw [letterQ_form, h3]
  cases c
  · simp only [fourierMat]
    congr 2
    push_cast
    rw [hr, hr]; ring
  · simp only [fourierMat]
    congr 2
    push_cast
    rw [hr, hr]
    linear_combination ((2 : ZMod n) * (k (s-1) - k s)^2) * h2

lemma trace_formula {n N : ℕ} [NeZero n] [NeZero N] {q : ℂ} (φ : Fin N → Letter) (θ d : Fin N → ℂ)
    (ho : Odd n) (hq : IsPrimitiveRoot q n) (hd : ∀ i, d i ^ n * (1 - (θ i)⁻¹ ^ n) = 1) :
    (holonomy n q φ θ d).trace = (((√(n : ℝ) : ℝ) : ℂ)⁻¹) ^ N * ∑ k : Fin N → ZMod n,
        (q ^ 2) ^ (rep k ⬝ᵥ wordQ φ *ᵥ rep k) *
          ∏ i, (d i ^ (2 * (k i).val))⁻¹ / poch (q ^ 2 * (θ i)⁻¹) (q ^ 2) (2 * (k i).val) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hζ : IsPrimitiveRoot (q ^ 2) n := hq.pow_of_coprime 2 (Nat.coprime_two_left.2 ho)
  have hz : q ^ 2 ≠ 0 := hζ.ne_zero hn.ne'
  have hu : IsUnit (-2 : ZMod n) := by
    have : IsUnit ((2 : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.2 ho)
    simpa using this.neg
  have hb : Function.Bijective fun k : Fin N → ZMod n => fun i => -2 * k i := by
    apply Function.Injective.bijective_of_finite
    intro a b hab
    funext i
    exact hu.mul_left_cancel (congrFun hab i)
  rw [holonomy, trace_path, ← hb.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : (((√(n : ℝ) : ℝ) : ℂ)⁻¹) ^ N = ∏ _i : Fin N, ((√(n : ℝ) : ℝ) : ℂ)⁻¹ := by simp
  have hs : (q ^ 2) ^ (rep k ⬝ᵥ wordQ φ *ᵥ rep k) = ∏ s, (q ^ 2) ^ (rep k ⬝ᵥ letterQ s (φ s) *ᵥ rep k) := by
    rw [wordQ_form]
    exact Finset.induction_on (Finset.univ : Finset (Fin N)) (by simp) (fun a s ha ih => by
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hz, ih])
  rw [hs, hc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [factor, Matrix.mul_diagonal, fourier_entry ho hq.pow_eq_one, mul_assoc]
  congr 2
  refine weight hn hζ (hd i) _ _ ?_
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring

lemma norm_det_of_kernel {n : ℕ} [NeZero n] {q : ℂ} (hq : IsPrimitiveRoot q n) (F : Matrix (ZMod n) (ZMod n) ℂ)
    (g u w : ZMod n → ZMod n → ZMod n) (hF : ∀ i j, F i j = ((√(n : ℝ) : ℝ) : ℂ)⁻¹ * zpw q (g i j))
    (hg : ∀ i j k, g i k + -g j k = u i j + k * w i j) (hu : ∀ i, u i i = 0) (hw : ∀ i j, w i j = 0 ↔ i = j) :
    ‖F.det‖ = 1 := by
  have h := hq.pow_eq_one
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hconj : ∀ x : ZMod n, star (zpw q x) = zpw q (-x) := by
    intro x
    have h1 : ‖zpw q x‖ = 1 := by
      rw [zpw, norm_pow, Complex.norm_eq_one_of_pow_eq_one h hn.ne', one_pow]
    have h2 : zpw q x * zpw q (-x) = 1 := by
      rw [zpw_eq h, zpw_eq h, ← AddChar.map_add_eq_mul]; simp
    have := Complex.inv_eq_conj h1
    rw [← starRingEnd_apply, ← this, inv_eq_of_mul_eq_one_right h2]
  have hc : ((√(n : ℝ) : ℝ) : ℂ)⁻¹ * ((√(n : ℝ) : ℝ) : ℂ)⁻¹ = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n)]; simp
  have hU : F * Fᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have : ∀ k, F i k * Fᴴ k j = (n : ℂ)⁻¹ * (zpw q (u i j) * AddChar.zmodChar n h (k * w i j)) := by
      intro k
      rw [Matrix.conjTranspose_apply, hF, hF, star_mul', hconj, ← hc]
      have e : zpw q (g i k) * zpw q (-g j k) = zpw q (u i j) * AddChar.zmodChar n h (k * w i j) := by
        rw [zpw_eq h, zpw_eq h, zpw_eq h, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hg]
      rw [← e]
      have : star (((√(n : ℝ) : ℝ) : ℂ)⁻¹) = ((√(n : ℝ) : ℝ) : ℂ)⁻¹ := by
        rw [← starRingEnd_apply, map_inv₀, Complex.conj_ofReal]
      rw [this]; ring
    simp only [this]
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      AddChar.sum_mulShift (w i j) (AddChar.zmodChar_primitive_of_primitive_root n hq)]
    by_cases hij : i = j
    · subst hij
      rw [if_pos ((hw i i).2 rfl), hu, ZMod.card, Matrix.one_apply_eq]
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      simp [zpw, this]
    · rw [if_neg (fun h => hij ((hw i j).1 h)), Matrix.one_apply_ne hij]; simp
  have h1 := congrArg (fun M => ‖Matrix.det M‖) hU
  simp only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, norm_mul, norm_star, norm_one] at h1
  nlinarith [norm_nonneg F.det]

lemma norm_det_fourier {n : ℕ} [NeZero n] (ho : Odd n) {q : ℂ} (hq : IsPrimitiveRoot q n) (c : Letter) :
    ‖(fourierMat n q c).det‖ = 1 := by
  have h2 : (2⁻¹ : ZMod n) * 2 = 1 := by
    have : IsUnit ((2 : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.2 ho)
    exact ZMod.inv_mul_of_unit _ (by simpa using this)
  cases c
  · exact norm_det_of_kernel hq _ (fun i j => i * j) (fun _ _ => 0) (fun i j => i - j) (fun _ _ => rfl)
      (fun i j k => by ring) (fun _ => rfl) (fun i j => sub_eq_zero)
  · exact norm_det_of_kernel hq _ (fun i j => 2⁻¹ * (i - j) ^ 2) (fun i j => 2⁻¹ * (i ^ 2 - j ^ 2))
      (fun i j => j - i) (fun _ _ => rfl)
      (fun i j k => by linear_combination (k * (j - i)) * h2) (fun _ => by ring)
      (fun i j => sub_eq_zero.trans eq_comm)

lemma reorder (g : ℕ → ℂ) (m : ℕ) :
    (∏ k ∈ Finset.range (m + 1), ∏ j ∈ Finset.range k, g j) * ∏ j ∈ Finset.range (m + 1), g j ^ j =
      (∏ j ∈ Finset.range (m + 1), g j) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ (fun j => g j ^ j), Finset.prod_range_succ g (m + 1),
      mul_pow, pow_succ (∏ j ∈ Finset.range (m + 1), g j), ← ih]
    ring

lemma prod_zmod {n : ℕ} [NeZero n] (f : ℕ → ℂ) : ∏ k : ZMod n, f k.val = ∏ k ∈ Finset.range n, f k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact Fin.prod_univ_eq_prod_range f (m + 1)

lemma norm_det_diag {n : ℕ} [NeZero n] (ho : Odd n) {z : ℂ} (h : IsPrimitiveRoot z n) {x d : ℂ}
    (hd : d ^ n * (1 - x ^ n) = 1) :
    ‖(Matrix.diagonal fun k : ZMod n => d ^ k.val * poch x z⁻¹ k.val).det‖ =
      ‖1 - x ^ n‖ ^ ((n - 1) / 2) / ‖cyclicDilog n z⁻¹ x‖ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hne : 1 - x ^ n ≠ 0 := right_ne_zero_of_mul_eq_one hd
  obtain ⟨t, ht⟩ := ho
  have hfull := poch_full hn h.inv x
  have hD : cyclicDilog n z⁻¹ x = ∏ j ∈ Finset.range n, (1 - z⁻¹ ^ j * x) ^ j := by
    rw [cyclicDilog, Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot hn]; simp
  have hR := reorder (fun j => 1 - z⁻¹ ^ j * x) (2 * t)
  rw [← ht, ← hD] at hR
  have hR' : (∏ k ∈ Finset.range n, poch x z⁻¹ k) * cyclicDilog n z⁻¹ x = (1 - x ^ n) ^ (2 * t) := by
    rw [← hfull]; exact hR
  have hDne : cyclicDilog n z⁻¹ x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hR'; exact pow_ne_zero _ hne hR'.symm
  have hsum : ∑ k ∈ Finset.range n, k = n * t := by
    have := Finset.sum_range_id_mul_two n
    have h3 : n - 1 = t * 2 := by omega
    rw [h3, ← mul_assoc] at this
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) this
  rw [Matrix.det_diagonal, prod_zmod (fun k => d ^ k * poch x z⁻¹ k), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hsum, pow_mul, show (n - 1) / 2 = t by omega, eq_div_iff (norm_ne_zero_iff.2 hDne),
    ← norm_mul, mul_assoc, hR', ← norm_pow]
  congr 1
  calc (d ^ n) ^ t * (1 - x ^ n) ^ (2 * t) = (d ^ n * (1 - x ^ n)) ^ t * (1 - x ^ n) ^ t := by
        rw [mul_pow, two_mul, pow_add]; ring
    _ = _ := by rw [hd, one_pow, one_mul]

lemma det_formula {n N : ℕ} [NeZero n] [NeZero N] {q : ℂ} (φ : Fin N → Letter) (θ d : Fin N → ℂ)
    (ho : Odd n) (hq : IsPrimitiveRoot q n) (hd : ∀ i, d i ^ n * (1 - (θ i)⁻¹ ^ n) = 1) :
    ‖(holonomy n q φ θ d).det‖ =
        ∏ i, ‖1 - (θ i)⁻¹ ^ n‖ ^ ((n - 1) / 2) / ‖cyclicDilog n (q ^ 2)⁻¹ (θ i)⁻¹‖ := by
  have hζ : IsPrimitiveRoot (q ^ 2) n := hq.pow_of_coprime 2 (Nat.coprime_two_left.2 ho)
  have h1 : (holonomy n q φ θ d).det = ∏ i, (factor n q (φ i) (θ i) (d i)).det := by
    have := map_list_prod (Matrix.detMonoidHom (n := ZMod n) (R := ℂ))
      (List.ofFn fun i => factor n q (φ i) (θ i) (d i))
    rw [List.map_ofFn, List.prod_ofFn] at this
    exact this
  rw [h1, norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [factor, Matrix.det_mul, norm_mul, norm_det_fourier ho hq, one_mul, norm_det_diag ho hζ (hd i)]

lemma zpow_sum' {ι : Type} (s : Finset ι) {a : ℂ} (ha : a ≠ 0) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  exact Finset.induction_on s (by simp) (fun x s hx ih => by
      rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add₀ ha, ih])

lemma summand {N : ℕ} [NeZero N] {q : ℂ} (hq : q ≠ 0) (φ : Fin N → Letter) (θ d : Fin N → ℂ)
    (hθ : ∀ i, θ i ≠ 0) (m : ℤ) (β η : Fin N → ℤ)
    (h : ∀ i, d i ^ 2 = q ^ (2 * m * β i) * (-q) ^ (-η i) * ∏ j, θ j ^ wordQ φ i j) (k : Fin N → ℕ) (K : Fin N → ℤ)
    (hK : ∀ i, K i = k i) :
    ∏ i, (d i ^ (2 * k i))⁻¹ = (-1) ^ (K ⬝ᵥ η) * (q ^ 2) ^ (-(m * (K ⬝ᵥ β))) * q ^ (K ⬝ᵥ η) *
      ∏ i, θ i ^ (-(wordQ φ *ᵥ K) i) := by
  have hq' : -q ≠ 0 := neg_ne_zero.2 hq
  have h1 : ∀ i, (d i ^ (2 * k i))⁻¹ = (q ^ 2) ^ (-(m * (K i * β i))) * (-q) ^ (K i * η i) *
      ∏ j, θ j ^ (-(wordQ φ j i * K i)) := by
    intro i
    have e : (d i ^ (2 * k i))⁻¹ = (d i ^ 2) ^ (-K i) := by
      rw [hK, zpow_neg, zpow_natCast, pow_mul]
    rw [e, h, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← Finset.prod_zpow]
    congr 1
    · congr 1
      · rw [← zpow_natCast q 2, ← zpow_mul]; congr 1; push_cast; ring
      · congr 1; ring
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [← zpow_mul, wordQ_symm φ i j]; congr 1; ring
  simp only [h1, Finset.prod_mul_distrib]
  rw [Finset.prod_comm, ← zpow_sum' _ (pow_ne_zero 2 hq), ← zpow_sum' _ hq']
  have h2 : ∀ j, ∏ i, θ j ^ (-(wordQ φ j i * K i)) = θ j ^ (-(wordQ φ *ᵥ K) j) := by
    intro j
    rw [← zpow_sum' _ (hθ j)]
    simp [Matrix.mulVec, dotProduct]
  simp only [h2]
  have h3 : ∑ i, -(m * (K i * β i)) = -(m * (K ⬝ᵥ β)) := by
    simp [dotProduct, Finset.mul_sum]
  have h4 : ∑ i, K i * η i = K ⬝ᵥ η := rfl
  rw [h3, h4, neg_eq_neg_one_mul q, mul_zpow]
  ring

end BWYProof

open BWYProof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00250_c2.main := by
  intro n N _ _ q φ θ d ho hq hθ hd
  refine ⟨trace_formula φ θ d ho hq hd, det_formula φ θ d ho hq hd, ?_⟩
  intro m β η h
  have hq0 : q ≠ 0 := hq.ne_zero (NeZero.ne n)
  rw [trace_formula φ θ d ho hq hd]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib,
    summand hq0 φ θ d hθ m β η h (fun i => (k i).val) (OMA.S_arxiv_2501_00250_c2.rep k) (fun _ => rfl),
    sub_eq_add_neg, zpow_add₀ (pow_ne_zero 2 hq0)]
  ring
