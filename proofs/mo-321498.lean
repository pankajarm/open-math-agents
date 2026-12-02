import OMAStatements.S_mo_321498
import Mathlib

namespace OMA.P321498
open Finset

def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

lemma sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]

lemma S_bij {k : ℕ} (f : Fin k → Fin k) (hf : Function.Bijective f) :
    ∑ ε : Fin k → Bool, (∏ j, sg (ε j)) * ∏ l, sg (ε (f l)) = 2 ^ k := by
  have h : ∀ ε : Fin k → Bool, (∏ j, sg (ε j)) * ∏ l, sg (ε (f l)) = 1 := by
    intro ε
    have e : ∏ l, sg (ε (f l)) = ∏ j, sg (ε j) :=
      Equiv.prod_comp (Equiv.ofBijective f hf) (fun j => sg (ε j))
    rw [e, ← Finset.prod_mul_distrib]
    simp [sg_sq]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; ring

lemma S_nsurj {k : ℕ} (f : Fin k → Fin k) (j0 : Fin k) (hj0 : ∀ l, f l ≠ j0) :
    ∑ ε : Fin k → Bool, (∏ j, sg (ε j)) * ∏ l, sg (ε (f l)) = 0 := by
  set F : (Fin k → Bool) → ℝ := fun ε => (∏ j, sg (ε j)) * ∏ l, sg (ε (f l)) with hF
  let φ : (Fin k → Bool) → (Fin k → Bool) := fun ε => Function.update ε j0 (!ε j0)
  have hinv : Function.Involutive φ := by
    intro ε
    funext j
    by_cases h : j = j0
    · subst h; simp [φ]
    · simp [φ, Function.update_of_ne h]
  have hneg : ∀ ε, F (φ ε) = - F ε := by
    intro ε
    simp only [hF]
    have e1 : ∏ l, sg (φ ε (f l)) = ∏ l, sg (ε (f l)) := by
      apply Finset.prod_congr rfl
      intro l _
      simp [φ, Function.update_of_ne (hj0 l)]
    have e2 : ∏ j, sg (φ ε j) = - ∏ j, sg (ε j) := by
      rw [Fintype.prod_eq_mul_prod_compl j0, Fintype.prod_eq_mul_prod_compl j0 (fun j => sg (ε j))]
      have e3 : ∏ j ∈ {j0}ᶜ, sg (φ ε j) = ∏ j ∈ {j0}ᶜ, sg (ε j) := by
        apply Finset.prod_congr rfl
        intro j hj
        have : j ≠ j0 := by simpa using hj
        simp [φ, Function.update_of_ne this]
      rw [e3]
      simp [φ, sg_not]
    rw [e1, e2]; ring
  have hsum : ∑ ε, F ε = ∑ ε, F (φ ε) :=
    (Equiv.sum_comp hinv.toPerm F).symm
  simp only [hneg, Finset.sum_neg_distrib] at hsum
  show ∑ ε, F ε = 0
  linarith

lemma polar {k : ℕ} (x : Fin k → Fin k → ℝ) :
    ∑ ε : Fin k → Bool, (∏ j, sg (ε j)) * ∏ l, (∑ j, sg (ε j) * x j l) =
      2 ^ k * ∑ σ : Equiv.Perm (Fin k), ∏ l, x (σ l) l := by
  have h1 : ∀ ε : Fin k → Bool, (∏ j, sg (ε j)) * ∏ l, (∑ j, sg (ε j) * x j l) =
      ∑ f : Fin k → Fin k, (∏ l, x (f l) l) * ((∏ j, sg (ε j)) * ∏ l, sg (ε (f l))) := by
    intro ε
    rw [Fintype.prod_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.prod_mul_distrib]; ring
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have h2 : ∀ f : Fin k → Fin k, (∏ l, x (f l) l) *
      ∑ ε : Fin k → Bool, ((∏ j, sg (ε j)) * ∏ l, sg (ε (f l))) =
      if Function.Bijective f then 2 ^ k * ∏ l, x (f l) l else 0 := by
    intro f
    split_ifs with hf
    · rw [S_bij f hf]; ring
    · have hns : ¬ Function.Surjective f := by
        intro hs
        exact hf ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
      simp only [Function.Surjective, not_forall] at hns
      obtain ⟨j0, hj0⟩ := hns
      rw [S_nsurj f j0 (fun l h => hj0 ⟨l, h⟩)]; ring
  simp only [h2]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  have himg : (Finset.univ.filter fun f : Fin k → Fin k => Function.Bijective f) =
      Finset.univ.image (fun σ : Equiv.Perm (Fin k) => (σ : Fin k → Fin k)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hf; exact ⟨Equiv.ofBijective f hf, rfl⟩
    · rintro ⟨σ, -, rfl⟩; exact σ.bijective
  rw [himg, Finset.sum_image]
  intro a _ b _ hab
  exact DFunLike.coe_injective hab

end OMA.P321498

namespace OMA.P321498
open Finset OMA.S_mo_321498

lemma esum_apply {ι κ : Type*} [Fintype κ] (s : Finset ι) (f : ι → EuclideanSpace ℝ κ) (a : κ) :
    (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
  show (WithLp.ofLp (∑ x ∈ s, f x)) a = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]

lemma tpow_apply (n k : ℕ) (v : EuclideanSpace ℝ (Fin n)) (I : Fin k → Fin n) :
    tpow n k v I = ∏ j, v (I j) := rfl

lemma norm_tpow (n k : ℕ) (v : EuclideanSpace ℝ (Fin n)) : ‖tpow n k v‖ = ‖v‖ ^ k := by
  have h : ‖tpow n k v‖ ^ 2 = (‖v‖ ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp only [tpow_apply, ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (a : Fin n) => v a ^ 2)]
    simp
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

lemma mem_costs {n k : ℕ} {T : EuclideanSpace ℝ (Fin k → Fin n)} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin n)) (h : T = ∑ x, c x • tpow n k (v x)) :
    ∑ x, ‖c x • tpow n k (v x)‖ ∈ costs n k T := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, c ∘ e.symm, v ∘ e.symm, ?_, ?_⟩
  · rw [h]; exact (Equiv.sum_comp e.symm (fun x => c x • tpow n k (v x))).symm
  · exact (Equiv.sum_comp e.symm (fun x => ‖c x • tpow n k (v x)‖)).symm

lemma sum_abs_le (n k : ℕ) (T : EuclideanSpace ℝ (Fin k → Fin n)) :
    ∑ I, |T I| ≤ √((n : ℝ) ^ k) * ‖T‖ := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k → Fin n)))
    (f := fun I => |T I|)
  simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    sq_abs] at h1
  rw [← EuclideanSpace.real_norm_sq_eq] at h1
  have h0 : 0 ≤ ∑ I, |T I| := Finset.sum_nonneg (fun I _ => abs_nonneg _)
  rw [← Real.sqrt_sq h0, ← Real.sqrt_sq (norm_nonneg T), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  push_cast at h1
  linarith

def vv {n k : ℕ} (p : (Fin k → Fin n) × (Fin k → Bool)) : EuclideanSpace ℝ (Fin n) :=
  ∑ j, sg (p.2 j) • PiLp.single 2 (β := fun _ : Fin n => ℝ) (p.1 j) (1 : ℝ)

lemma vv_apply {n k : ℕ} (p : (Fin k → Fin n) × (Fin k → Bool)) (a : Fin n) :
    vv p a = ∑ j, sg (p.2 j) * (if a = p.1 j then 1 else 0) := by
  unfold vv
  rw [esum_apply]
  simp [PiLp.smul_apply]

lemma vv_norm {n k : ℕ} (p : (Fin k → Fin n) × (Fin k → Bool)) : ‖vv p‖ ≤ k := by
  unfold vv
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j, ‖sg (p.2 j) • PiLp.single 2 (β := fun _ : Fin n => ℝ) (p.1 j) (1 : ℝ)‖ = 1 := by
    intro j
    rw [norm_smul, PiLp.norm_single]
    cases p.2 j <;> simp [sg]
  simp [this]

lemma part1 (n k : ℕ) (T : EuclideanSpace ℝ (Fin k → Fin n))
    (hT : ∀ (σ : Equiv.Perm (Fin k)) (I : Fin k → Fin n), T (I ∘ σ) = T I) :
    ∃ s ∈ costs n k T, s ≤ (k : ℝ) ^ k / k.factorial * √((n : ℝ) ^ k) * ‖T‖ := by
  set D : ℝ := 2 ^ k * k.factorial with hD
  have hDpos : 0 < D := by positivity
  let cc : (Fin k → Fin n) × (Fin k → Bool) → ℝ := fun p => T p.1 * (∏ j, sg (p.2 j)) / D
  have hdec : T = ∑ p, cc p • tpow n k (vv p) := by
    ext J
    rw [esum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, tpow_apply, vv_apply, cc]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ I : Fin k → Fin n,
        ∑ ε : Fin k → Bool, T I * (∏ j, sg (ε j)) / D *
          ∏ l, ∑ j, sg (ε j) * (if J l = I j then 1 else 0) =
        T I / D * 2 ^ k * ∑ σ : Equiv.Perm (Fin k), (if I = J ∘ σ.symm then 1 else 0) := by
      intro I
      have hp := polar (k := k) (fun j l => if J l = I j then (1 : ℝ) else 0)
      have h2 : ∀ σ : Equiv.Perm (Fin k),
          ∏ l, (if J l = I (σ l) then (1 : ℝ) else 0) = if I = J ∘ σ.symm then 1 else 0 := by
        intro σ
        rw [Fintype.prod_boole]
        congr 1
        apply propext
        constructor
        · intro h; funext i; simp only [Function.comp]
          rw [h (σ.symm i), Equiv.apply_symm_apply]
        · intro h l; rw [h]; simp
      simp only [h2] at hp
      rw [mul_assoc, ← hp, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ε _
      ring
    simp only [h1]
    simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h3 : ∀ σ : Equiv.Perm (Fin k), T (J ∘ σ.symm) = T J := fun σ => hT σ.symm J
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    rw [hD]
    field_simp
  refine ⟨_, mem_costs cc vv hdec, ?_⟩
  have h4 : ∀ p : (Fin k → Fin n) × (Fin k → Bool),
      ‖cc p • tpow n k (vv p)‖ ≤ |T p.1| / D * (k : ℝ) ^ k := by
    intro p
    rw [norm_smul, norm_tpow, Real.norm_eq_abs]
    have habs : |cc p| = |T p.1| / D := by
      simp only [cc, abs_div, abs_mul, Finset.abs_prod, abs_of_pos hDpos]
      have : ∀ j, |sg (p.2 j)| = 1 := by intro j; cases p.2 j <;> simp [sg]
      simp [this]
    rw [habs]
    apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (vv_norm p) k)
    positivity
  calc ∑ p, ‖cc p • tpow n k (vv p)‖ ≤ ∑ p : (Fin k → Fin n) × (Fin k → Bool),
        |T p.1| / D * (k : ℝ) ^ k := Finset.sum_le_sum (fun p _ => h4 p)
    _ = (k : ℝ) ^ k / k.factorial * ∑ I, |T I| := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro I _
        rw [hD]; push_cast; field_simp
    _ ≤ (k : ℝ) ^ k / k.factorial * (√((n : ℝ) ^ k) * ‖T‖) :=
        mul_le_mul_of_nonneg_left (sum_abs_le n k T) (by positivity)
    _ = _ := by ring

end OMA.P321498

namespace OMA.P321498
open Finset OMA.S_mo_321498

lemma cost_ge {n k : ℕ} (T : EuclideanSpace ℝ (Fin k → Fin n))
    (hb : ∀ v : EuclideanSpace ℝ (Fin n), |∑ J, T J * tpow n k v J| ≤ ‖tpow n k v‖) :
    ∀ s ∈ costs n k T, ‖T‖ ^ 2 ≤ s := by
  rintro s ⟨r, c, v, h, rfl⟩
  have hJ : ∀ J, T J = ∑ i, c i * tpow n k (v i) J := by
    intro J
    conv_lhs => rw [h]
    rw [esum_apply]
    simp [PiLp.smul_apply]
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ J, T J ^ 2 = ∑ J, T J * ∑ i, c i * tpow n k (v i) J := by
        apply Finset.sum_congr rfl; intro J _; rw [sq]; congr 1; exact hJ J
    _ = ∑ i, c i * ∑ J, T J * tpow n k (v i) J := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro J _
        ring
    _ ≤ ∑ i, |c i| * ‖tpow n k (v i)‖ := by
        apply Finset.sum_le_sum; intro i _
        calc c i * ∑ J, T J * tpow n k (v i) J ≤ |c i * ∑ J, T J * tpow n k (v i) J| :=
              le_abs_self _
          _ = |c i| * |∑ J, T J * tpow n k (v i) J| := abs_mul _ _
          _ ≤ |c i| * ‖tpow n k (v i)‖ := mul_le_mul_of_nonneg_left (hb (v i)) (abs_nonneg _)
    _ = ∑ i, ‖c i • tpow n k (v i)‖ := by
        apply Finset.sum_congr rfl; intro i _
        rw [norm_smul, Real.norm_eq_abs]

noncomputable def ww (m : ℕ) : Fin (m + 2) → ℂ := Fin.cons 1 (Fin.cons Complex.I (fun _ => 0))

noncomputable def TT (m k : ℕ) : EuclideanSpace ℝ (Fin k → Fin (m + 2)) :=
  WithLp.toLp 2 fun J => (∏ j, ww m (J j)).re

lemma TT_apply (m k : ℕ) (J : Fin k → Fin (m + 2)) : TT m k J = (∏ j, ww m (J j)).re := rfl

lemma TT_symm (m k : ℕ) (σ : Equiv.Perm (Fin k)) (I : Fin k → Fin (m + 2)) :
    TT m k (I ∘ σ) = TT m k I := by
  rw [TT_apply, TT_apply]
  congr 1
  exact Equiv.prod_comp σ (fun j => ww m (I j))

lemma TT_bound (m k : ℕ) (v : EuclideanSpace ℝ (Fin (m + 2))) :
    |∑ J, TT m k J * tpow (m + 2) k v J| ≤ ‖tpow (m + 2) k v‖ := by
  have e1 : ∑ J, TT m k J * tpow (m + 2) k v J =
      ((∑ a, (v a : ℂ) * ww m a) ^ k).re := by
    have : (∑ a, (v a : ℂ) * ww m a) ^ k = ∏ _j : Fin k, ∑ a, (v a : ℂ) * ww m a := by simp
    rw [this, Fintype.prod_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro J _
    rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, Complex.re_ofReal_mul, TT_apply,
      tpow_apply, mul_comm]
  have e2 : ∑ a, (v a : ℂ) * ww m a = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [ww]
  have e3 : √(v 0 ^ 2 + v 1 ^ 2) ≤ ‖v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.real_norm_sq_eq]
    apply Real.sqrt_le_sqrt
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have : 0 ≤ ∑ i : Fin m, v i.succ.succ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    simp only [Fin.succ_zero_eq_one]
    linarith
  rw [e1, norm_tpow]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_pow, e2, Complex.norm_add_mul_I]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) e3 k

lemma TT_norm_sq (m k : ℕ) (hk : 1 ≤ k) : ‖TT m k‖ ^ 2 * 2 = 2 ^ k := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hre : ∀ z : ℂ, z.re ^ 2 * 2 = Complex.normSq z + (z ^ 2).re := by
    intro z; rw [Complex.normSq_apply, sq, sq, Complex.mul_re]; ring
  have hA : ∑ a, Complex.normSq (ww m a) = 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [ww]; norm_num
  have hB : ∑ a, (ww m a) ^ 2 = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [ww]
  have s1 : ∑ J : Fin k → Fin (m + 2), Complex.normSq (∏ j, ww m (J j)) = 2 ^ k := by
    simp only [map_prod]
    rw [← Fintype.prod_sum (fun (_ : Fin k) a => Complex.normSq (ww m a)), hA]
    simp
  have s2 : ∑ J : Fin k → Fin (m + 2), ((∏ j, ww m (J j)) ^ 2).re = 0 := by
    rw [← Complex.re_sum]
    simp only [← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun (_ : Fin k) a => (ww m a) ^ 2), hB]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_pow (by omega)]; simp
  rw [Finset.sum_mul]
  simp only [TT_apply, hre]
  rw [Finset.sum_add_distrib, s1, s2, add_zero]

end OMA.P321498

open OMA.S_mo_321498 OMA.P321498 in
theorem OMA.solution : type_of% @OMA.S_mo_321498.main := by
  refine ⟨part1, ?_⟩
  intro n hn ⟨C, hC⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C ^ 2) (by norm_num : (1 : ℝ) < 2)
  have hk : 3 ≤ N + 3 := by omega
  have h1 := hC (N + 3) hk (TT m (N + 3)) (TT_symm m (N + 3))
  obtain ⟨s0, hs0, -⟩ := part1 (m + 2) (N + 3) (TT m (N + 3)) (TT_symm m (N + 3))
  have h2 : ‖TT m (N + 3)‖ ^ 2 ≤ sInf (costs (m + 2) (N + 3) (TT m (N + 3))) :=
    le_csInf ⟨s0, hs0⟩ (cost_ge _ (TT_bound m (N + 3)))
  have h3 := TT_norm_sq m (N + 3) (by omega)
  have h4 : (2 : ℝ) ^ (N + 3) = 2 ^ N * 8 := by rw [pow_add]; norm_num
  rw [h4] at h3
  have hpos : 0 < (2 : ℝ) ^ N := by positivity
  set x := ‖TT m (N + 3)‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg _
  have h5 : x ^ 2 ≤ C * x := h2.trans h1
  nlinarith
