import OMAStatements.S_erdos_558_c2
import Mathlib

namespace E558
open OMA.S_erdos_558_c2 Finset

lemma mono {k s t m m' : ℕ} (h : Forces k s t m) (hm : m ≤ m') : Forces k s t m' := by
  intro c
  obtain ⟨i, S, T, hd, hS, hT, hc⟩ := h (fun e => c (e.map (Fin.castLE hm)))
  refine ⟨i, S.map (Fin.castLEEmb hm), T.map (Fin.castLEEmb hm), ?_, by simpa, by simpa, ?_⟩
  · exact (Finset.disjoint_map _).2 hd
  · intro u hu v hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hv
    simpa using hc u' hu' v' hv'

lemma bounds {k s t a b : ℕ} (hb : Forces k s t b) (ha : ¬ Forces k s t a) :
    Forces k s t (R k s t) ∧ a + 1 ≤ R k s t ∧ R k s t ≤ b := by
  have h1 : Forces k s t (R k s t) := Nat.sInf_mem (s := {m | Forces k s t m}) ⟨b, hb⟩
  refine ⟨h1, ?_, Nat.sInf_le hb⟩
  by_contra h
  exact ha (mono h1 (by omega))

lemma star_up (k s : ℕ) (hs : 1 ≤ s) : Forces k 1 s (k * (s - 1) + 2) := by
  intro c
  have hcard : (univ : Finset (Fin k)).card * (s - 1)
      < ((univ : Finset (Fin (k * (s - 1) + 2))).erase 0).card := by
    rw [card_erase_of_mem (mem_univ _)]; simp
  obtain ⟨i, -, hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun v => c s(0, v)) (fun _ _ => mem_univ _) hcard
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (Nat.le_of_pred_lt hi)
  refine ⟨i, {0}, T, ?_, by simp, hTc, ?_⟩
  · rw [disjoint_singleton_left]
    intro h0
    have := hT h0
    simp at this
  · intro u hu v hv
    rw [mem_singleton] at hu
    subst hu
    exact (mem_filter.1 (hT hv)).2

lemma star_low (k s : ℕ) (hs : 1 ≤ s) : ¬ Forces k 1 s (k * (s - 1)) := by
  intro h
  rcases Nat.eq_zero_or_pos (k * (s - 1)) with h0 | h0
  · rw [h0] at h
    have hk : k = 0 ∨ s = 1 := by
      rcases Nat.mul_eq_zero.1 h0 with h | h
      · exact Or.inl h
      · right; omega
    obtain ⟨i, S, T, -, hS, -, -⟩ := h (fun e => (Sym2.ind (fun a _ => a.elim0) e : False).elim)
    have : S = ∅ := by ext x; exact x.elim0
    simp [this] at hS
  · have hs1 : 0 < s - 1 := Nat.pos_of_mul_pos_left h0
    obtain ⟨i, S, T, -, hS, hT, hc⟩ := h (Sym2.lift ⟨fun u v =>
      ⟨((u.1 + v.1) % (k * (s - 1))) / (s - 1),
        Nat.div_lt_of_lt_mul (by rw [mul_comm (s-1)]; exact Nat.mod_lt _ h0)⟩,
      fun u v => by simp [add_comm]⟩)
    obtain ⟨u, hu⟩ := card_eq_one.1 hS
    have hcc : ∀ v ∈ T, ((u.1 + v.1) % (k * (s - 1))) / (s - 1) = i.1 := by
      intro v hv
      have := hc u (by simp [hu]) v hv
      simpa using congrArg Fin.val this
    have : T.card ≤ (range (s - 1)).card := by
      apply card_le_card_of_injOn (fun v => ((u.1 + v.1) % (k * (s - 1))) % (s - 1))
      · intro v _
        simpa using Nat.mod_lt _ hs1
      · intro v hv w hw hvw
        have e : (u.1 + v.1) % (k * (s - 1)) = (u.1 + w.1) % (k * (s - 1)) := by
          rw [← Nat.div_add_mod ((u.1 + v.1) % (k * (s - 1))) (s - 1),
            ← Nat.div_add_mod ((u.1 + w.1) % (k * (s - 1))) (s - 1), hcc v hv, hcc w hw]
          simp only at hvw
          rw [hvw]
        have e2 : v.1 ≡ w.1 [MOD k * (s - 1)] := Nat.ModEq.add_left_cancel' u.1 e
        exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt e2 v.2 w.2)
    rw [hT, card_range] at this
    omega

lemma c4_up (k : ℕ) (hk : 1 ≤ k) : Forces k 2 2 (k ^ 2 + k + 2) := by
  obtain ⟨m, hm⟩ : ∃ m, m = k ^ 2 + k + 2 := ⟨_, rfl⟩
  rw [← hm]
  intro c
  let N : Fin m × Fin k → Finset (Fin m) :=
    fun x => (univ.erase x.1).filter (fun u => c s(x.1, u) = x.2)
  have hN : ∀ w : Fin m, ∑ i : Fin k, (N (w, i)).card = k ^ 2 + k + 1 := by
    intro w
    have := card_eq_sum_card_fiberwise (f := fun u => c s(w, u)) (s := univ.erase w)
      (t := (univ : Finset (Fin k))) (fun _ _ => mem_coe.2 (mem_univ _))
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    simp only [N]
    rw [← this]
    omega
  have hone : ∀ w : Fin m, k * (k ^ 2 + k + 1) + 1 ≤ ∑ i : Fin k, (N (w, i)).offDiag.card := by
    intro w
    have h1 : ∀ i : Fin k, (2 * k * ((N (w, i)).card : ℤ) - k ^ 2 - k)
        ≤ ((N (w, i)).offDiag.card : ℤ) := by
      intro i
      rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
      push_cast
      have : (0:ℤ) ≤ (((N (w, i)).card : ℤ) - k) * (((N (w, i)).card : ℤ) - k - 1) := by
        rcases le_or_gt ((N (w, i)).card : ℤ) k with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · exact mul_nonneg (by linarith) (by linarith [Int.add_one_le_iff.2 h])
      nlinarith
    have h2 := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin k))) => h1 i)
    have h3 : (∑ i : Fin k, ((N (w, i)).card : ℤ)) = k ^ 2 + k + 1 := by exact_mod_cast hN w
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, h3] at h2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hk' : (1:ℤ) ≤ k := by exact_mod_cast hk
    have : ((k * (k ^ 2 + k + 1) + 1 : ℕ) : ℤ) ≤ ((∑ i : Fin k, (N (w, i)).offDiag.card : ℕ) : ℤ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  let A : Finset (Σ _ : Fin m × Fin k, Fin m × Fin m) := univ.sigma (fun x => (N x).offDiag)
  let B : Finset (Fin k × (Fin m × Fin m)) := univ ×ˢ (univ : Finset (Fin m)).offDiag
  have hA : m * (k * (k ^ 2 + k + 1) + 1) ≤ A.card := by
    rw [card_sigma, Fintype.sum_prod_type]
    calc m * (k * (k ^ 2 + k + 1) + 1) = ∑ _w : Fin m, (k * (k ^ 2 + k + 1) + 1) := by simp
      _ ≤ _ := sum_le_sum (fun w _ => hone w)
  have hB : B.card = k * (m * (k ^ 2 + k + 1)) := by
    rw [card_product, offDiag_card]
    simp only [card_univ, Fintype.card_fin]
    have : m * m - m = m * (k ^ 2 + k + 1) := by
      rw [← Nat.mul_sub_one]; congr 1; omega
    rw [this]
  have hlt : B.card < A.card := by
    rw [hB]
    have : 0 < m := by omega
    nlinarith
  obtain ⟨⟨⟨w, i⟩, ⟨u, v⟩⟩, hx, ⟨⟨w', i'⟩, ⟨u', v'⟩⟩, hy, hne, he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (f := fun x => (x.1.2, x.2)) hlt (by
      rintro ⟨⟨w, i⟩, ⟨u, v⟩⟩ hx
      simp only [A, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_offDiag] at hx
      simp only [B, coe_product, Set.mem_prod, mem_coe, mem_offDiag, mem_univ, true_and]
      exact hx.2.2.2)
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hww : w ≠ w' := by rintro rfl; exact hne rfl
  simp only [A, mem_sigma, mem_univ, true_and, mem_offDiag, N, mem_filter, mem_erase, and_true] at hx hy
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := hx
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ := hy
  refine ⟨i, {w, w'}, {u, v}, ?_, card_pair hww, card_pair a5, ?_⟩
  · simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or]
    exact ⟨⟨a1.symm, a3.symm⟩, b1.symm, b3.symm⟩
  · intro x hx y hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption

lemma c4_low (p k : ℕ) (hp : p.Prime) (hpk : p ≤ k) : ¬ Forces k 2 2 (p ^ 2) := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  have hc : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  let e : Fin (p ^ 2) ≃ ZMod p × ZMod p := (Fintype.equivFinOfCardEq hc).symm
  let g : ZMod p → Fin k := fun x => Fin.castLE hpk (Fintype.equivFinOfCardEq (ZMod.card p) x)
  have hg : Function.Injective g := (Fin.castLE_injective hpk).comp (Equiv.injective _)
  obtain ⟨i, S, T, -, hS, hT, hcol⟩ := h (Sym2.lift ⟨fun u v =>
    g ((e u).2 + (e v).2 - (e u).1 * (e v).1), fun u v => by
      show g _ = g _
      rw [add_comm (e u).2, mul_comm (e u).1]⟩)
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hS
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hT
  have h1 := hcol a (by simp) x (by simp)
  have h2 := hcol a (by simp) y (by simp)
  have h3 := hcol b (by simp) x (by simp)
  have h4 := hcol b (by simp) y (by simp)
  simp only [Sym2.lift_mk] at h1 h2 h3 h4
  have q1 := hg (h1.trans h3.symm)
  have q2 := hg (h2.trans h4.symm)
  have q3 := hg (h1.trans h2.symm)
  have q : ((e a).1 - (e b).1) * ((e x).1 - (e y).1) = 0 := by
    linear_combination q2 - q1
  rcases mul_eq_zero.1 q with q | q
  · have r := sub_eq_zero.1 q
    apply hab
    apply e.injective
    refine Prod.ext r ?_
    linear_combination q1 + (e x).1 * r
  · have r := sub_eq_zero.1 q
    apply hxy
    apply e.injective
    refine Prod.ext r ?_
    linear_combination q3 + (e a).1 * r

end E558

open E558 in
theorem OMA.solution : type_of% @OMA.S_erdos_558_c2.main := by
  refine ⟨fun k s _ hs => bounds (star_up k s hs) (star_low k s hs), fun k hk => ?_, fun p hp =>
    (bounds (c4_up p hp.one_lt.le) (c4_low p p hp le_rfl)).2.1⟩
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · obtain rfl : k = 1 := by omega
    obtain ⟨a, b, c⟩ := bounds (a := 0) (c4_up 1 le_rfl) (by
      intro h
      obtain ⟨i, S, T, -, hS, -, -⟩ := h (fun _ => 0)
      have : S = ∅ := by ext x; exact x.elim0
      simp [this] at hS)
    exact ⟨a, by omega, c⟩
  · obtain ⟨p, hp, h3, h4⟩ := Nat.exists_prime_lt_and_le_two_mul (k / 2) (by omega)
    obtain ⟨a, b, c⟩ := bounds (c4_up k hk) (c4_low p k hp (by omega))
    refine ⟨a, ?_, c⟩
    have : k + 1 ≤ 2 * p := by omega
    nlinarith
