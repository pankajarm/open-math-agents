import OMAStatements.S_mo_184908_c2
import Mathlib

namespace W184908
open OMA.S_mo_184908_c2

lemma greedy {ι : Type} [Fintype ι] (G : SimpleGraph ι) (N : ℕ)
    (h : ∀ (i : ι) (s : Finset ι), (∀ j ∈ s, G.Adj i j) → s.card < N) : G.Colorable N := by
  classical
  have key : ∀ s : Finset ι, ∃ c : ι → Fin N, ∀ a ∈ s, ∀ b ∈ s, G.Adj a b → c a ≠ c b := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun i => ⟨0, by simpa using h i ∅ (by simp)⟩, by simp⟩
    | insert i s hi ih =>
      obtain ⟨c, hc⟩ := ih
      let u := (s.filter (G.Adj i)).image c
      have hu : u.card < (Finset.univ : Finset (Fin N)).card := by
        rw [Finset.card_fin]
        exact Finset.card_image_le.trans_lt (h i _ (fun j hj => (Finset.mem_filter.1 hj).2))
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
      have hk' : ∀ b ∈ s, G.Adj i b → c b ≠ k := fun b hb hib e =>
        hk (Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hib⟩, e⟩)
      refine ⟨Function.update c i k, ?_⟩
      intro a ha b hb hab
      have hne := hab.ne
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact absurd rfl hne
        · rw [Function.update_self, Function.update_of_ne hne.symm]
          exact (hk' b hb hab).symm
      · rcases hb with rfl | hb
        · rw [Function.update_self, Function.update_of_ne hne]
          exact hk' a ha hab.symm
        · have h1 : a ≠ i := by rintro rfl; exact hi ha
          have h2 : b ≠ i := by rintro rfl; exact hi hb
          rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hc a ha b hb hab
  obtain ⟨c, hc⟩ := key Finset.univ
  exact ⟨SimpleGraph.Coloring.mk c fun {a b} hab => hc a (Finset.mem_univ _) b (Finset.mem_univ _) hab⟩

lemma part1 (ι : Type) [Fintype ι] (d : ℕ) (a : ℝ) (x : ι → Point d) (ha : 0 < a) (hs : Separated a x) :
    (contactGraph a x).Colorable (5 ^ d) := by
  classical
  apply greedy
  intro i s hadj
  have hi : i ∉ s := fun h => (hadj i h).1 rfl
  let f : ι → Point d := fun j => a⁻¹ • (x j - x i)
  have hd : ∀ j k, ‖f j - f k‖ = a⁻¹ * dist (x j) (x k) := by
    intro j k
    simp only [f]
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, dist_eq_norm, Real.norm_of_nonneg (by positivity)]
  have hsep : ∀ j k, j ≠ k → 1 ≤ ‖f j - f k‖ := by
    intro j k hjk
    rw [hd, ← inv_mul_cancel₀ ha.ne']
    exact mul_le_mul_of_nonneg_left (hs j k hjk) (by positivity)
  have hinj : Function.Injective f := by
    intro j k e
    by_contra hjk
    have := hsep j k hjk
    rw [e, sub_self, norm_zero] at this
    norm_num at this
  have hfi : f i = 0 := by simp [f]
  have := Besicovitch.card_le_of_separated ((insert i s).image f) (by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [hfi]; simp
    · have e := hd j i
      rw [hfi, sub_zero, dist_comm, (hadj j hj).2, inv_mul_cancel₀ ha.ne'] at e
      rw [e]; norm_num) (by
    intro c hc c' hc' hne
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc'
    exact hsep j k (fun e => hne (by rw [e])))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_insert_of_notMem hi, finrank_euclideanSpace_fin] at this
  omega

/-- A nonzero vector with at most `D` nonzero coordinates has a nonzero syndrome. -/
lemma syndrome {F : Type} [Field F] {d D : ℕ} (a : Fin d → F) (ha : Function.Injective a) (w : Fin d → F)
    (S : Finset (Fin d)) (hS : S.card ≤ D) (hw : ∀ k, k ∉ S → w k = 0)
    (h : ∀ j < D, ∑ k, w k * a k ^ j = 0) : w = 0 := by
  classical
  have hP : ∀ P : Polynomial F, P.natDegree < D → ∑ k, w k * P.eval (a k) = 0 := by
    intro P hP
    simp_rw [Polynomial.eval_eq_sum_range' hP, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    calc _ = P.coeff j * ∑ k, w k * a k ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [h j hj, mul_zero]
  ext k0
  by_cases hk : k0 ∈ S
  swap
  · exact hw k0 hk
  let P : Polynomial F := ∏ k ∈ S.erase k0, (Polynomial.X - Polynomial.C (a k))
  have hdeg : P.natDegree < D := by
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem hk]
    have := Finset.card_pos.2 ⟨k0, hk⟩
    omega
  have e := hP P hdeg
  rw [Finset.sum_eq_single k0] at e
  · rcases mul_eq_zero.1 e with e | e
    · exact e
    · exfalso
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at e
      obtain ⟨k, hk, e⟩ := e
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at e
      exact (Finset.mem_erase.1 hk).1 (ha (sub_eq_zero.1 e)).symm
  · intro k _ hne
    by_cases hkS : k ∈ S
    · rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hkS⟩) (by simp), mul_zero]
    · rw [hw k hkS, zero_mul]
  · simp

lemma part2 (ι : Type) (d D : ℕ) (x : ι → Point d) (hD : 0 < D) (hx : ∀ i k, ∃ z : ℤ, x i k = z) :
    (contactGraph (Real.sqrt D) x).Colorable ((2 * max d D) ^ D) := by
  classical
  choose z hz using hx
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (max d D) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hdp : d < p := (le_max_left _ _).trans_lt hlt
  have hDp : D < p := (le_max_right _ _).trans_lt hlt
  let a : Fin d → ZMod p := fun k => ((k : ℕ) : ZMod p)
  have ha : Function.Injective a := by
    intro k l e
    have := congrArg ZMod.val e
    simp only [a] at this
    rw [ZMod.val_cast_of_lt (k.2.trans hdp), ZMod.val_cast_of_lt (l.2.trans hdp)] at this
    exact Fin.ext this
  let c : ι → (Fin D → ZMod p) := fun i j => ∑ k, (z i k : ZMod p) * a k ^ (j : ℕ)
  have hc : ∀ {i j}, (contactGraph (Real.sqrt D) x).Adj i j → c i ≠ c j := by
    intro i j hij e
    have h2 := hij.2
    let y : Fin d → ℤ := fun k => z i k - z j k
    have hy : ∑ k, y k ^ 2 = (D : ℤ) := by
      rw [EuclideanSpace.dist_eq] at h2
      have := (Real.sqrt_inj (by positivity) (by positivity)).1 h2
      simp only [hz, Real.dist_eq, sq_abs] at this
      exact_mod_cast this
    have hyk : ∀ k, y k ^ 2 ≤ D := fun k => by
      rw [← hy]
      exact Finset.single_le_sum (f := fun k => y k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have h0 : ∀ k, ((y k : ℤ) : ZMod p) = 0 → y k = 0 := by
      intro k hk
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
      apply Int.eq_zero_of_abs_lt_dvd hk
      have h1 : |y k| ≤ y k ^ 2 := by rw [← sq_abs]; exact Int.le_self_sq _
      have := hyk k
      omega
    let S : Finset (Fin d) := Finset.univ.filter (fun k => y k ≠ 0)
    have hS : S.card ≤ D := by
      have : ((S.card : ℕ) : ℤ) ≤ ∑ k ∈ S, y k ^ 2 := by
        rw [Finset.card_eq_sum_ones]; push_cast
        refine Finset.sum_le_sum fun k hk => ?_
        have : y k ≠ 0 := (Finset.mem_filter.1 hk).2
        have := sq_pos_of_ne_zero this
        omega
      have h3 : ∑ k ∈ S, y k ^ 2 ≤ ∑ k, y k ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      omega
    have hw := syndrome a ha (fun k => ((y k : ℤ) : ZMod p)) S hS
      (fun k hk => by
        have : y k = 0 := by simpa [S] using hk
        simp [this])
      (fun j hj => by
        have := congrFun e ⟨j, hj⟩
        simp only [c] at this
        simp only [y, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
        rw [this, sub_self])
    have : ∑ k, y k ^ 2 = 0 := Finset.sum_eq_zero fun k _ => by rw [h0 k (congrFun hw k)]; rfl
    omega
  have := (SimpleGraph.Coloring.mk c hc).colorable
  refine this.mono ?_
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact Nat.pow_le_pow_left hle D

end W184908

theorem OMA.solution : type_of% @OMA.S_mo_184908_c2.main := by
  exact ⟨W184908.part1, W184908.part2⟩
