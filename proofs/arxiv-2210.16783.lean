import OMAStatements.S_arxiv_2210_16783
import Mathlib

namespace OMA.W241
open OMA.S_arxiv_2210_16783

noncomputable def deltaL (m : ℕ) : Chains m →ₗ[R m] Chains m where
  toFun := delta
  map_add' p q := by
    funext s
    simp only [delta, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs <;> ring
  map_smul' c p := by
    funext s
    simp only [delta, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs <;> ring

noncomputable def wedge {m : ℕ} (j : Fin (m + 1)) (z : Chains m) : Chains m :=
  fun s => if j ∈ s then koszulSign j (s.erase j) * z (s.erase j) else 0

lemma ks_sq {m : ℕ} (j : Fin (m + 1)) (s : Finset (Fin (m + 1))) :
    koszulSign j s * koszulSign j s = 1 := by
  unfold koszulSign
  rw [← map_mul, ← mul_pow]
  simp

lemma ks_insert {m : ℕ} (i j : Fin (m + 1)) (t : Finset (Fin (m + 1))) (hj : j ∉ t) :
    koszulSign i (insert j t) = if j < i then -koszulSign i t else koszulSign i t := by
  unfold koszulSign
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ]
    simp
  · rfl

lemma ks_swap {m : ℕ} (i j : Fin (m + 1)) (t : Finset (Fin (m + 1))) (hij : i ≠ j)
    (hi : i ∉ t) (hj : j ∉ t) :
    koszulSign i (insert j t) * koszulSign j (insert i t) =
      -(koszulSign j t * koszulSign i t) := by
  rw [ks_insert i j t hj, ks_insert j i t hi]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [if_neg (not_lt.mpr h.le), if_pos h]; ring
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring

lemma delta_wedge {m : ℕ} (j : Fin (m + 1)) (z : Chains m) (hz : delta z = 0) :
    delta (wedge j z) = relation m j • z := by
  funext s
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hjs : j ∈ s
  · set t := s.erase j with ht
    have hjt : j ∉ t := by simp [ht]
    have hcyc := congrFun hz t
    simp only [delta, Pi.zero_apply] at hcyc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), if_neg hjt,
      Finset.insert_erase hjs] at hcyc
    unfold delta
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), if_pos hjs, zero_add]
    have hrest : ∀ i ∈ Finset.univ.erase j,
        (if i ∈ s then (0 : R m) else koszulSign i s * relation m i * wedge j z (insert i s)) =
        -koszulSign j t * (if i ∈ t then 0 else koszulSign i t * relation m i * z (insert i t)) := by
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hit : i ∈ t ↔ i ∈ s := by simp [ht, hij]
      by_cases his : i ∈ s
      · rw [if_pos his, if_pos (hit.mpr his)]; ring
      · rw [if_neg his, if_neg (fun h => his (hit.mp h))]
        have hw : wedge j z (insert i s) = koszulSign j (insert i t) * z (insert i t) := by
          unfold wedge
          rw [if_pos (Finset.mem_insert_of_mem hjs), Finset.erase_insert_of_ne hij]
        rw [hw]
        have hs : s = insert j t := by rw [ht, Finset.insert_erase hjs]
        have key := ks_swap i j t hij (fun h => his (hit.mp h)) hjt
        rw [← hs] at key
        linear_combination (relation m i * z (insert i t)) * key
    rw [Finset.sum_congr rfl hrest, ← Finset.mul_sum]
    have hsum := eq_neg_of_add_eq_zero_right hcyc
    rw [hsum]
    have := ks_sq j t
    linear_combination (relation m j * z s) * this
  · unfold delta
    rw [Finset.sum_eq_single j]
    · rw [if_neg hjs]
      unfold wedge
      rw [if_pos (Finset.mem_insert_self j s), Finset.erase_insert hjs]
      have := ks_sq j s
      linear_combination (relation m j * z s) * this
    · intro i _ hij
      split_ifs with h1
      · rfl
      · unfold wedge
        rw [if_neg]
        · ring
        · intro h
          rcases Finset.mem_insert.mp h with h | h
          · exact hij h.symm
          · exact hjs h
    · simp


noncomputable def Irel (m : ℕ) : Ideal (R m) := Ideal.span (Set.range (relation m))

noncomputable def Jh (m : ℕ) : Ideal (R m) :=
  Ideal.span {x | ∃ i : Fin (m + 1), (m + 1) / 2 ≤ i.val ∧ x = MvPolynomial.X i}

lemma IZ_le_B (m : ℕ) :
    (Irel m) • LinearMap.ker (deltaL m) ≤ LinearMap.range (deltaL m) := by
  rw [Submodule.smul_le]
  intro r hr z hz
  rw [LinearMap.mem_ker] at hz
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact ⟨wedge j z, delta_wedge j z hz⟩
  | zero => simp
  | add x y _ _ hx hy => rw [add_smul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ c hx

lemma X_mem_rad (m : ℕ) : ∀ k, 2 * k ≤ m → ∀ hk : m - k < m + 1,
    MvPolynomial.X (⟨m - k, hk⟩ : Fin (m + 1)) ∈ (Irel m).radical := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro h2k hk
  set c : Fin (m + 1) := ⟨m - k, hk⟩ with hc
  have hjj : m - 2 * k < m + 1 := by omega
  have hrel : relation m ⟨m - 2 * k, hjj⟩ ∈ (Irel m).radical :=
    Ideal.le_radical (Ideal.subset_span ⟨_, rfl⟩)
  have hdiff : ∀ a b : Fin (m + 1),
      ((if a.val + b.val = m + (m - 2 * k) then (MvPolynomial.X a * MvPolynomial.X b : R m) else 0) -
        (if a = c ∧ b = c then (MvPolynomial.X a * MvPolynomial.X b : R m) else 0)) ∈
        (Irel m).radical := by
    intro a b
    by_cases hab : a = c ∧ b = c
    · obtain ⟨rfl, rfl⟩ := hab
      rw [if_pos (by simp [hc]; omega), if_pos ⟨rfl, rfl⟩, sub_self]
      exact zero_mem _
    · rw [if_neg hab, sub_zero]
      split_ifs with hs
      · have hlt : c.val < a.val ∨ c.val < b.val := by
          by_contra hcon
          push Not at hcon
          apply hab
          simp only [hc] at hcon ⊢
          constructor <;> ext <;> simp <;> omega
        rcases hlt with h | h
        · apply Ideal.mul_mem_right
          simp only [hc] at h
          have := ih (m - a.val) (by omega) (by omega) (by omega)
          convert this using 2
          ext
          simp
          omega
        · apply Ideal.mul_mem_left
          simp only [hc] at h
          have := ih (m - b.val) (by omega) (by omega) (by omega)
          convert this using 2
          ext
          simp
          omega
      · exact zero_mem _
  have hsum := Ideal.sum_mem _ (fun a (_ : a ∈ Finset.univ) =>
    Ideal.sum_mem _ (fun b (_ : b ∈ Finset.univ) => hdiff a b))
  simp only [Finset.sum_sub_distrib] at hsum
  have hcc : (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
      (if a = c ∧ b = c then (MvPolynomial.X a * MvPolynomial.X b : R m) else 0)) =
      MvPolynomial.X c * MvPolynomial.X c := by
    simp [ite_and]
  rw [hcc] at hsum
  have hsq : (MvPolynomial.X c : R m) ^ 2 ∈ (Irel m).radical := by
    have := sub_mem hrel hsum
    unfold relation at this
    simp only [sub_sub_cancel] at this
    rw [pow_two]
    exact this
  exact Ideal.mem_radical_of_pow_mem hsq

lemma Jh_le_rad (m : ℕ) : Jh m ≤ (Irel m).radical := by
  rw [Jh, Ideal.span_le]
  rintro x ⟨i, hi, rfl⟩
  have hk : m - (m - i.val) < m + 1 := by omega
  have := X_mem_rad m (m - i.val) (by omega) hk
  have he : (⟨m - (m - i.val), hk⟩ : Fin (m + 1)) = i := by
    ext
    simp only
    omega
  rw [he] at this
  exact this

lemma exists_pow_Jh (m : ℕ) : ∃ M : ℕ, Jh m ^ M ≤ Irel m :=
  Ideal.exists_pow_le_of_le_radical_of_fg (Jh_le_rad m) (IsNoetherian.noetherian _)


lemma mono_mem (m n : ℕ) (e : Fin (m + 1) →₀ ℕ) (c : ℚ)
    (he : n ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => (m + 1) / 2 ≤ i.val), e i) :
    (MvPolynomial.monomial e c : R m) ∈ Jh m ^ n := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin (m + 1) => (m + 1) / 2 ≤ i.val)]
  apply Ideal.mul_mem_left
  apply Ideal.mul_mem_right
  apply Ideal.pow_le_pow_right he
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Ideal.prod_mem_prod
  intro i hi
  apply Ideal.pow_mem_pow
  apply Ideal.subset_span
  exact ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩

lemma poly_mem (m n : ℕ) (f : R m)
    (h : ∀ e, MvPolynomial.coeff e f ≠ 0 →
      n ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => (m + 1) / 2 ≤ i.val), e i) :
    f ∈ Jh m ^ n := by
  rw [MvPolynomial.as_sum f]
  exact Ideal.sum_mem _ (fun e he => mono_mem m n e _ (h e (MvPolynomial.mem_support_iff.mp he)))

lemma pi_mem (m n : ℕ) (p : Chains m) (h : ∀ s, p s ∈ Jh m ^ n) :
    p ∈ (Jh m ^ n) • (⊤ : Submodule (R m) (Chains m)) := by
  have hp : p = ∑ s, (p s) • (Pi.single s 1 : Chains m) := by
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hp]
  exact Submodule.sum_mem _ (fun s _ => Submodule.smul_mem_smul (h s) Submodule.mem_top)

lemma count (m a k n : ℕ) (hm : 4 ≤ m) (ha : 2 * ((m + 1) / 2) ≤ a)
    (s : Finset (Fin (m + 1))) (e : Fin (m + 1) →₀ ℕ)
    (hw : weight s e = k) (hd : degree s e = a * (k - 3) + 4 * m - 1)
    (hk : 3 * ((m + 1) / 2) + m * n + 2 * m * (m + 1) + 2 * (m + 1) + 3 ≤ k) :
    n ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => (m + 1) / 2 ≤ i.val), e i := by
  set N := (m + 1) / 2 with hN
  have hN1 : 1 ≤ N := by omega
  set u := ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => N ≤ i.val), e i with hu
  set E := ∑ i, e i with hE
  set c := s.card with hc
  set S2 := ∑ i : Fin (m + 1), 2 * i.val * e i with hS2
  set T := ∑ j ∈ s, (2 * (m + j.val) - 1) with hT
  have hw' : 2 * c + E = k := hw
  have hd' : T + S2 = a * (k - 3) + 4 * m - 1 := hd
  have hTle : T ≤ c * (4 * m) := by
    have := Finset.sum_le_card_nsmul s (fun j : Fin (m + 1) => 2 * (m + j.val) - 1) (4 * m)
      (fun j _ => by have := j.isLt; omega)
    simpa [smul_eq_mul] using this
  have hcle : c ≤ m + 1 := by
    have := Finset.card_le_univ s
    simpa using this
  have hS : S2 + 2 * E ≤ 2 * N * E + 2 * m * u := by
    have hpt : ∀ i : Fin (m + 1), 2 * i.val * e i + 2 * e i ≤
        2 * N * e i + (if N ≤ i.val then 2 * m * e i else 0) := by
      intro i
      have hi := i.isLt
      split_ifs with h
      · have : 2 * i.val + 2 ≤ 2 * N + 2 * m := by omega
        have := Nat.mul_le_mul_right (e i) this
        nlinarith
      · have : 2 * i.val + 2 ≤ 2 * N := by omega
        have := Nat.mul_le_mul_right (e i) this
        nlinarith
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter] at this
    rw [hS2, hE, hu, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    convert this using 2
  have hk3 : 3 ≤ k := by omega
  have h1 : 2 * N * (k - 3) ≤ a * (k - 3) := Nat.mul_le_mul_right _ ha
  have h2 : 2 * N * (k - 3) + 6 * N = 2 * N * k := by
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have h3 : 2 * N * k = 4 * N * c + 2 * N * E := by rw [← hw']; ring
  have h4 : m * c ≤ m * (m + 1) := Nat.mul_le_mul_left _ hcle
  by_contra hcon
  have h5 : m * (u + 1) ≤ m * n := Nat.mul_le_mul_left _ (by omega)
  have hd2 : T + S2 + 1 = a * (k - 3) + 4 * m := by
    have : 1 ≤ 4 * m := by omega
    omega
  have hu1 : u + 1 ≤ n := by omega
  have h0 : 0 ≤ N * c := Nat.zero_le _
  nlinarith

theorem aux : type_of% @OMA.S_arxiv_2210_16783.main := by
  intro m hm a ha1 ha2 _
  obtain ⟨M, hM⟩ := exists_pow_Jh m
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul (Jh m) (LinearMap.ker (deltaL m))
  refine ⟨3 * ((m + 1) / 2) + m * (M + c) + 2 * m * (m + 1) + 2 * (m + 1) + 3, ?_⟩
  intro k hk p hp hδ
  have hpJ : p ∈ (Jh m ^ (M + c)) • (⊤ : Submodule (R m) (Chains m)) := by
    apply pi_mem
    intro s
    apply poly_mem
    intro e he
    obtain ⟨hw, hd⟩ := hp s e he
    exact count m a k (M + c) hm ha1 s e hw hd hk
  have hpZ : p ∈ LinearMap.ker (deltaL m) := hδ
  have h1 : p ∈ Jh m ^ (M + c) • ⊤ ⊓ LinearMap.ker (deltaL m) := ⟨hpJ, hpZ⟩
  rw [hc (M + c) (by omega), Nat.add_sub_cancel] at h1
  have h2 : p ∈ Irel m • LinearMap.ker (deltaL m) :=
    Submodule.smul_mono hM inf_le_right h1
  obtain ⟨q, hq⟩ := IZ_le_B m h2
  exact ⟨q, hq⟩

end OMA.W241

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_16783.main := OMA.W241.aux
