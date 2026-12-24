import OMAStatements.S_mo_285943
import Mathlib

namespace OMA_H_S

open OMA.S_mo_285943

lemma skew (n : ℕ) (u v : Fin (2 * n) → ℝ) : stdOmega n u v = -stdOmega n v u := by
  unfold stdOmega
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _; ring

def J (n : ℕ) (u : Fin (2 * n) → ℝ) : Fin (2 * n) → ℝ :=
  fun j => if h : j.val < n then -u ⟨n + j.val, by omega⟩ else u ⟨j.val - n, by omega⟩

lemma J1 (n : ℕ) (u : Fin (2 * n) → ℝ) (i : Fin n) :
    J n u ⟨i.val, by omega⟩ = -u ⟨n + i.val, by omega⟩ := by
  simp [J, i.isLt]

lemma J2 (n : ℕ) (u : Fin (2 * n) → ℝ) (i : Fin n) :
    J n u ⟨n + i.val, by omega⟩ = u ⟨i.val, by omega⟩ := by
  simp [J]

lemma nondeg (n : ℕ) (u : Fin (2 * n) → ℝ) (h : stdOmega n u (J n u) = 0) : u = 0 := by
  unfold stdOmega at h
  simp only [J1, J2] at h
  have h' : ∑ i : Fin n, (u ⟨i.val, by omega⟩ ^ 2 + u ⟨n + i.val, by omega⟩ ^ 2) = 0 := by
    rw [← h]; apply Finset.sum_congr rfl; intro i _; ring
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at h'
  funext j
  by_cases hj : j.val < n
  · have := h' ⟨j.val, hj⟩ (Finset.mem_univ _)
    have h2 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 this
    simpa using h2.1
  · have := h' ⟨j.val - n, by omega⟩ (Finset.mem_univ _)
    have h2 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 this
    have h3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2.2
    have e : (⟨n + (j.val - n), by omega⟩ : Fin (2*n)) = j := by ext; simp; omega
    rw [e] at h3; simpa using h3

def Jl (n : ℕ) : (Fin (2 * n) → ℝ) →ₗ[ℝ] (Fin (2 * n) → ℝ) where
  toFun := J n
  map_add' a b := by
    funext j; simp only [J, Pi.add_apply]; split <;> simp [add_comm]
  map_smul' c a := by
    funext j; simp only [J, Pi.smul_apply, RingHom.id_apply]; split <;> simp

lemma iso (n : ℕ) (L : Submodule ℝ (Fin (2 * n) → ℝ))
    (h : ∀ u ∈ L, ∀ v ∈ L, stdOmega n u v = 0) : Module.finrank ℝ L ≤ n := by
  have hinj : Function.Injective (Jl n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    apply nondeg
    change stdOmega n u (Jl n u) = 0
    rw [hu]; simp [stdOmega]
  have hd : Disjoint L (L.map (Jl n)) := by
    rw [Submodule.disjoint_def]
    rintro x hx ⟨u, hu, rfl⟩
    have : u = 0 := nondeg n u (h u hu _ hx)
    simp [this]
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint hd
  have h2 := (Submodule.equivMapOfInjective (Jl n) hinj L).finrank_eq
  rw [← h2, Module.finrank_fin_fun] at h1
  omega

def emb (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (2 * n) → ℝ) where
  toFun a := fun j => if h : j.val < n then a ⟨j.val, h⟩ else 0
  map_add' a b := by
    funext j; simp only [Pi.add_apply]; split <;> simp
  map_smul' c a := by
    funext j; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

lemma zs (n : ℕ) : Module.finrank ℝ (zeroSec n) = n := by
  have hinj : Function.Injective (emb n) := by
    intro a b hab
    funext i
    have := congrFun hab ⟨i.val, by omega⟩
    simpa [emb, i.isLt] using this
  have hr : LinearMap.range (emb n) = zeroSec n := by
    apply le_antisymm
    · rintro x ⟨a, rfl⟩ i
      simp [emb]
    · intro x hx
      refine ⟨fun i => x ⟨i.val, by omega⟩, ?_⟩
      funext j
      by_cases hj : j.val < n
      · simp [emb, hj]
      · have := hx ⟨j.val - n, by omega⟩
        have e : (⟨n + (j.val - n), by omega⟩ : Fin (2*n)) = j := by ext; simp; omega
        rw [e] at this
        simp [emb, hj, this]
  rw [← hr, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

lemma dtheta (n : ℕ) (x u v : Fin (2 * n) → ℝ) :
    deriv (fun s : ℝ => liouvilleTheta n (x + s • u) v) 0 = liouvilleTheta n u v := by
  have : HasDerivAt (fun s : ℝ => liouvilleTheta n (x + s • u) v) (liouvilleTheta n u v) 0 := by
    unfold liouvilleTheta
    apply HasDerivAt.fun_sum
    intro i _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := (((hasDerivAt_id (0:ℝ)).mul_const (u ⟨i.val, by omega⟩)).const_add (x ⟨i.val, by omega⟩)).mul_const (v ⟨n + i.val, by omega⟩)
    simpa using this
  exact this.deriv

lemma pd (k : ℕ) (j : Fin k) (f : (Fin k → ℝ) → ℝ) (q : Fin k → ℝ) (hf : DifferentiableAt ℝ f q) :
    HasDerivAt (fun s => f (Function.update q j s)) (fderiv ℝ f q (Pi.single j 1)) (q j) := by
  have h1 := hasDerivAt_update q j (q j)
  have h2 : HasFDerivAt f (fderiv ℝ f q) (Function.update q j (q j)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  exact h2.comp_hasDerivAt (q j) h1

lemma curv (k n : ℕ) (ι : (Fin k → ℝ) → (Fin (2 * n) → ℝ)) (q : Fin k → ℝ) (i j : Fin k)
    (hι : ContDiff ℝ 2 ι) :
    let dι := fun (a : Fin k) (p : Fin k → ℝ) (r : Fin (2 * n)) => pDeriv k a (fun y => ι y r) p
    let A := fun (a : Fin k) (p : Fin k → ℝ) => liouvilleTheta n (ι p) (dι a p)
    pDeriv k i (A j) q - pDeriv k j (A i) q = stdOmega n (dι i q) (dι j q) := by
  intro dι A
  have hc : ∀ r, ContDiff ℝ 2 (fun y => ι y r) := fun r => contDiff_pi.1 hι r
  have hd : ∀ r, Differentiable ℝ (fun y => ι y r) := fun r => (hc r).differentiable (by norm_num)
  have hdι : ∀ a p r, dι a p r = fderiv ℝ (fun y => ι y r) p (Pi.single a 1) :=
    fun a p r => (pd k a _ p (hd r p)).deriv
  have hg : ∀ (a : Fin k) r, Differentiable ℝ (fun p => dι a p r) := by
    intro a r
    have : (fun p => dι a p r) = fun p => fderiv ℝ (fun y => ι y r) p (Pi.single a 1) := by
      funext p; exact hdι a p r
    rw [this]
    have h1 : ContDiff ℝ 1 (fderiv ℝ (fun y => ι y r)) := (hc r).fderiv_right (by norm_num)
    exact (h1.differentiable (by norm_num)).clm_apply (differentiable_const _)
  have key : ∀ a b : Fin k, pDeriv k a (A b) q =
      ∑ t : Fin n, (dι a q ⟨t.val, by omega⟩ * dι b q ⟨n + t.val, by omega⟩ +
        ι q ⟨t.val, by omega⟩ * fderiv ℝ (fun p => dι b p ⟨n + t.val, by omega⟩) q (Pi.single a 1)) := by
    intro a b
    apply HasDerivAt.deriv
    change HasDerivAt (fun s => ∑ t : Fin n, ι (Function.update q a s) ⟨t.val, by omega⟩ *
      dι b (Function.update q a s) ⟨n + t.val, by omega⟩) _ (q a)
    apply HasDerivAt.fun_sum
    intro t _
    have h1 := pd k a (fun y => ι y ⟨t.val, by omega⟩) q (hd _ q)
    have h2 := pd k a (fun p => dι b p ⟨n + t.val, by omega⟩) q (hg b _ q)
    have := h1.mul h2
    simp only [Function.update_eq_self, ← hdι] at this
    exact this
  have sym : ∀ r, fderiv ℝ (fun p => dι j p r) q (Pi.single i 1)
      = fderiv ℝ (fun p => dι i p r) q (Pi.single j 1) := by
    intro r
    have h1 : ContDiff ℝ 1 (fderiv ℝ (fun y => ι y r)) := (hc r).fderiv_right (by norm_num)
    have hD := (h1.differentiable (by norm_num)) q
    have e : ∀ a : Fin k, (fun p => dι a p r) = fun p => fderiv ℝ (fun y => ι y r) p (Pi.single a 1) := by
      intro a; funext p; exact hdι a p r
    have f : ∀ a b : Fin k, fderiv ℝ (fun p => dι a p r) q (Pi.single b 1)
        = fderiv ℝ (fderiv ℝ (fun y => ι y r)) q (Pi.single b 1) (Pi.single a 1) := by
      intro a b
      rw [e a, fderiv_clm_apply hD (differentiableAt_const _)]
      simp
    rw [f, f]
    exact ((hc r).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  rw [key, key, ← Finset.sum_sub_distrib]
  unfold stdOmega
  apply Finset.sum_congr rfl
  intro t _
  rw [sym]; ring

end OMA_H_S

open OMA.S_mo_285943 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_285943.main := by
  refine ⟨?_, iso, ?_, ?_, ?_⟩
  · intro n x u v
    refine ⟨skew n u v, fun h => nondeg n u (h _), ?_, ?_⟩
    · unfold stdOmega liouvilleTheta liouvilleZ
      apply Finset.sum_congr rfl
      intro i _
      simp [i.isLt]
    · rw [dtheta, dtheta]
      unfold stdOmega liouvilleTheta
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _; ring
  · intro n
    refine ⟨?_, zs n, ?_⟩
    · intro u hu v hv
      unfold stdOmega
      apply Finset.sum_eq_zero
      intro i _
      rw [hu i, hv i]; ring
    · intro x _ v hv
      unfold liouvilleTheta
      apply Finset.sum_eq_zero
      intro i _
      rw [hv i]; ring
  · intro k n ι q i j hι dι A
    have h := curv k n ι q i j hι
    exact ⟨h, fun h0 => h.trans h0⟩
  · intro m hm
    haveI : Fact (1 < m) := ⟨by omega⟩
    have h2 : m • ((0 : ℤ), (1 : ZMod m)) = 0 := by
      ext <;> simp
    refine ⟨?_, h2, fun φ => ?_⟩
    · intro h
      exact one_ne_zero (congrArg Prod.snd h)
    · have := congrArg φ h2
      rw [map_nsmul, map_zero, nsmul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast (by omega : m ≠ 0))
