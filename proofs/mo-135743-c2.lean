import OMAStatements.S_mo_135743_c2
import Mathlib

namespace P135743

open OMA.S_mo_135743_c2

section ring
variable {A : Type} [Ring A] (S : Ideal A) [S.IsTwoSided] {n : ℕ} (e : Fin n → A)

lemma nil_pow' (he : ∀ i, e i * e i = e i) (h0 : ∀ i j, i ≠ j → e i * e j = 0) (h1 : ∑ i, e i = 1) (N : A)
    (hN : ∀ i j : Fin n, i ≤ j → e j * N * e i ∈ S) :
    ∀ m : ℕ, ∀ i j : Fin n, (i : ℕ) < j + m → e j * N ^ m * e i ∈ S := by
  intro m
  induction m with
  | zero =>
    intro i j hij
    rw [pow_zero, mul_one, h0 j i (by rintro rfl; simp at hij)]
    exact S.zero_mem
  | succ m ih =>
    intro i j hij
    have : e j * N ^ (m + 1) * e i = ∑ l, (e j * N ^ m * e l) * (e l * N * e i) := by
      calc e j * N ^ (m + 1) * e i = e j * N ^ m * (∑ l, e l) * N * e i := by
            rw [h1, mul_one, pow_succ]; noncomm_ring
        _ = ∑ l, (e j * N ^ m * e l) * (N * e i) := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => by noncomm_ring
        _ = _ := Finset.sum_congr rfl fun l _ => by
            conv_lhs => rw [← he l]
            noncomm_ring
    rw [this]
    refine S.sum_mem fun l _ => ?_
    by_cases hl : (l : ℕ) < j + m
    · exact S.mul_mem_right _ (ih l j hl)
    · exact S.mul_mem_left _ (hN i l (by rw [Fin.le_def]; omega))

lemma pow_mem (he : ∀ i, e i * e i = e i) (h0 : ∀ i j, i ≠ j → e i * e j = 0) (h1 : ∑ i, e i = 1) (N : A)
    (hN : ∀ i j : Fin n, i ≤ j → e j * N * e i ∈ S) : N ^ n ∈ S := by
  have : N ^ n = ∑ j, ∑ i, e j * N ^ n * e i := by
    simp_rw [← Finset.mul_sum, h1, mul_one, ← Finset.sum_mul, h1, one_mul]
  rw [this]
  exact S.sum_mem fun j _ => S.sum_mem fun i _ => nil_pow' S e he h0 h1 N hN n i j (by omega)

lemma exists_P (he : ∀ i, e i * e i = e i) (h0 : ∀ i j, i ≠ j → e i * e j = 0) (h1 : ∑ i, e i = 1) (d : A)
    (hdd : d * d = 0) (hd : ∀ i j : Fin n, i < j → e j * d * e i = 0) (p : Fin n → A)
    (hp : ∀ i, (e i * d * e i) * p i + p i * (e i * d * e i) - e i ∈ S) :
    let P0 := ∑ i, e i * p i * e i
    let P := P0 * ∑ m ∈ Finset.range n, (1 - (d * P0 + P0 * d)) ^ m
    d * P + P * d - 1 ∈ S := by
  intro P0 P
  set T := d * P0 + P0 * d with hT
  have hl : ∀ j, e j * P0 = e j * p j * e j := by
    intro j
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [← mul_assoc, ← mul_assoc, he]
    · intro i _ hij
      rw [← mul_assoc, ← mul_assoc, h0 j i hij.symm]; simp
    · simp
  have hr : ∀ i, P0 * e i = e i * p i * e i := by
    intro j
    rw [Finset.sum_mul, Finset.sum_eq_single j]
    · rw [mul_assoc, he]
    · intro i _ hij
      rw [mul_assoc, h0 i j hij]; simp
    · simp
  have hN : ∀ i j : Fin n, i ≤ j → e j * (1 - T) * e i ∈ S := by
    intro i j hij
    have e1 : e j * (1 - T) * e i = e j * e i - (e j * d) * (P0 * e i) - (e j * P0) * (d * e i) := by
      rw [hT]; noncomm_ring
    rw [e1, hl, hr]
    rcases hij.eq_or_lt with rfl | hlt
    · have := S.mul_mem_right (e i) (S.mul_mem_left (e i) (hp i))
      have h2 := S.neg_mem this
      convert h2 using 1
      have a1 : e i * (e i * d * e i * p i + p i * (e i * d * e i) - e i) * e i
         = (e i * e i) * d * e i * p i * e i + e i * p i * e i * d * (e i * e i) - e i * e i * e i := by noncomm_ring
      rw [a1]
      simp only [he]
      noncomm_ring
    · have a2 : e j * d * (e i * p i * e i) = (e j * d * e i) * (p i * e i) := by noncomm_ring
      have a3 : e j * p j * e j * (d * e i) = (e j * p j) * (e j * d * e i) := by noncomm_ring
      rw [a2, a3, hd i j hlt, h0 j i hlt.ne']
      simp
  have hc : Commute d (1 - T) := by
    have : Commute d T := by
      change d * T = T * d
      have b1 : d * T = (d * d) * P0 + d * P0 * d := by rw [hT]; noncomm_ring
      have b2 : T * d = d * P0 * d + P0 * (d * d) := by rw [hT]; noncomm_ring
      rw [b1, b2, hdd]; simp
    exact (Commute.one_right d).sub_right this
  have hc2 : Commute d (∑ m ∈ Finset.range n, (1 - T) ^ m) := Commute.sum_right _ _ _ fun m _ => hc.pow_right m
  have hfin : d * P + P * d - 1 = -(1 - T) ^ n := by
    have c1 : d * P + P * d = T * ∑ m ∈ Finset.range n, (1 - T) ^ m := by
      change d * (P0 * _) + P0 * _ * d = _
      rw [mul_assoc P0, ← hc2.eq, hT]; noncomm_ring
    have c2 := mul_neg_geom_sum (1 - T) n
    rw [sub_sub_cancel] at c2
    rw [c1, c2]; noncomm_ring
  rw [hfin]
  exact S.neg_mem (pow_mem S e he h0 h1 _ hN)
end ring

variable {M : Type} [AddCommGroup M] [Module ℂ M] {G : ℤ → Submodule ℂ M}

lemma deg_mul {r s : ℤ} {T U : Module.End ℂ M} (hT : HasDegree G r T) (hU : HasDegree G s U) :
    HasDegree G (s + r) (T * U) := by
  intro q x hx
  rw [← add_assoc]
  exact hT _ _ (hU q x hx)

lemma deg_add {r : ℤ} {T U : Module.End ℂ M} (hT : HasDegree G r T) (hU : HasDegree G r U) :
    HasDegree G r (T + U) := fun q x hx => (G _).add_mem (hT q x hx) (hU q x hx)

lemma deg_sub {r : ℤ} {T U : Module.End ℂ M} (hT : HasDegree G r T) (hU : HasDegree G r U) :
    HasDegree G r (T - U) := fun q x hx => (G _).sub_mem (hT q x hx) (hU q x hx)

lemma deg_one : HasDegree G 0 (1 : Module.End ℂ M) := fun q x hx => by simpa using hx

lemma deg_pow {T : Module.End ℂ M} (hT : HasDegree G 0 T) (m : ℕ) : HasDegree G 0 (T ^ m) := by
  induction m with
  | zero => simpa using deg_one
  | succ m ih => rw [pow_succ]; simpa using deg_mul ih hT

lemma deg_sum {ι : Type} (s : Finset ι) {r : ℤ} (T : ι → Module.End ℂ M) (hT : ∀ i, HasDegree G r (T i)) :
    HasDegree G r (∑ i ∈ s, T i) := fun q x hx => by
  rw [LinearMap.sum_apply]; exact (G _).sum_mem fun i _ => hT i q x hx

end P135743

open P135743 OMA.S_mo_135743_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_135743_c2.main := by
  intro M _ _ G Psi S _ n e d hd1 hdd he1 he h0 h1 hdF hp
  choose p hpd hp using hp
  have h0' : ∀ (i j : Fin n) (x : M), i ≠ j → (e i : Module.End ℂ M) ((e j : Module.End ℂ M) x) = 0 := by
    intro i j x hij
    have := congrArg (fun a : Psi => (a : Module.End ℂ M) x) (h0 i j hij)
    simpa using this
  have htri : ∀ i j : Fin n, i < j → e j * d * e i = 0 := by
    intro i j hij
    apply Subtype.ext
    ext1 x
    have hx : (e i : Module.End ℂ M) x ∈ Fil e (i + 1) := by
      intro l hl
      exact h0' l i x (by rintro rfl; omega)
    exact hdF _ _ hx j (by rw [Fin.lt_def] at hij; omega)
  refine ⟨_, ?_, ?_, exists_P S e he h0 h1 d hdd htri p hp⟩
  · have hP0 : HasDegree G (-1) ((∑ i, e i * p i * e i : Psi) : Module.End ℂ M) := by
      rw [AddSubmonoidClass.coe_finsetSum]
      refine deg_sum _ _ fun i => ?_
      have := deg_mul (deg_mul (he1 i) (hpd i)) (he1 i)
      simpa using this
    have hT := deg_add (deg_mul hd1 hP0) (by simpa using deg_mul hP0 hd1)
    have hs : HasDegree G 0 ((∑ m ∈ Finset.range n, (1 - (d * (∑ i, e i * p i * e i) + (∑ i, e i * p i * e i) * d)) ^ m : Psi) :
        Module.End ℂ M) := by
      rw [AddSubmonoidClass.coe_finsetSum]
      refine deg_sum _ _ fun m => ?_
      have := deg_pow (deg_sub deg_one (by simpa using hT)) m
      simpa using this
    have := deg_mul hP0 hs
    simpa using this
  · -- the filtration
    have mk : ∀ (T : Psi), (∀ i j : Fin n, i < j → e j * T * e i = 0) →
        ∀ k, ∀ x ∈ Fil e k, (T : Module.End ℂ M) x ∈ Fil e k := by
      intro T hT k x hx j hj
      have hx1 : x = ∑ i, (e i : Module.End ℂ M) x := by
        have := congrArg (fun a : Psi => (a : Module.End ℂ M) x) h1
        simpa [AddSubmonoidClass.coe_finsetSum] using this.symm
      rw [hx1, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : k ≤ (i : ℕ)
      · rw [hx i hi]; simp
      · have := congrArg (fun a : Psi => (a : Module.End ℂ M) x) (hT i j (by rw [Fin.lt_def]; omega))
        simpa using this
    have hP0 : ∀ k, ∀ x ∈ Fil e k, ((∑ i, e i * p i * e i : Psi) : Module.End ℂ M) x ∈ Fil e k := by
      apply mk
      intro i j hij
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : j = l
      · subst hl
        rw [mul_assoc, mul_assoc, h0 j i hij.ne']; simp
      · rw [← mul_assoc, ← mul_assoc, h0 j l hl]; simp
    have hadd : ∀ k, ∀ x ∈ Fil e k, ∀ y ∈ Fil e k, x + y ∈ Fil e k := by
      intro k x hx y hy i hi; rw [map_add, hx i hi, hy i hi, add_zero]
    have hsub : ∀ k, ∀ x ∈ Fil e k, ∀ y ∈ Fil e k, x - y ∈ Fil e k := by
      intro k x hx y hy i hi; rw [map_sub, hx i hi, hy i hi, sub_zero]
    intro k x hx
    have hpow : ∀ m : ℕ, ∀ x ∈ Fil e k, (((1 - (d * (∑ i, e i * p i * e i) + (∑ i, e i * p i * e i) * d)) ^ m : Psi) :
        Module.End ℂ M) x ∈ Fil e k := by
      intro m
      induction m with
      | zero => intro x hx; simpa using hx
      | succ m ih =>
        intro x hx
        rw [pow_succ]
        exact ih _ (hsub k _ hx _ (hadd k _ (hdF k _ (hP0 k _ hx)) _ (hP0 k _ (hdF k _ hx))))
    refine hP0 k _ ?_
    rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    intro i hi
    rw [map_sum]
    exact Finset.sum_eq_zero fun m _ => hpow m x hx i hi
