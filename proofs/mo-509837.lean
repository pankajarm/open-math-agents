import OMAStatements.S_mo_509837

namespace OMA.S_mo_509837.Sol8

theorem cardPair (n : ℕ) : 2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) := by
  have e : {p : Fin n × Fin n // p.1 < p.2} ≃ Σ b : Fin n, {a : Fin n // a < b} :=
    { toFun := fun p => ⟨p.1.2, p.1.1, p.2⟩
      invFun := fun q => ⟨(q.2.1, q.1), q.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have h : ∀ b : Fin n, Fintype.card {a : Fin n // a < b} = (b : ℕ) := by
    intro b
    rw [Fintype.card_subtype]
    have := Fin.card_Iio b
    rw [← this]; congr 1; ext; simp
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, mul_comm, Finset.sum_range_id_mul_two]

theorem diff_single (n g : ℕ) (p : Pair n) :
    differential n g (Pi.single p 1) = diag n g p := by
  simp [differential, Fintype.linearCombination_apply_single]

end OMA.S_mo_509837.Sol8

open OMA.S_mo_509837 OMA.S_mo_509837.Sol8

theorem OMA.solution : type_of% @OMA.S_mo_509837.main := by
  refine ⟨fun n g hg => ?_, fun n hn => ?_⟩
  · have hinj : Function.Injective (differential n g) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      funext p
      have := congr_fun hc (Sum.inr (p, (⟨0, hg⟩, false), (⟨0, hg⟩, true)))
      simp only [differential, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at this
      rw [Finset.sum_eq_single p] at this
      · simpa [diag] using this
      · intro q _ hq
        simp [diag, Ne.symm hq]
      · simp
    refine ⟨hinj, ?_⟩
    have hk : LinearMap.ker (differential n g) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    rw [Module.finrank_prod, (Submodule.finrank_eq_zero).mpr hk, Module.finrank_fintype_fun_eq_card]
    simp [Fintype.card_prod]
    ring
  · have hrange : LinearMap.range (differential n 0) = ⊤ := by
      have hd : ∀ a b : Fin n, a ≠ b → ∃ p : Pair n,
          ∀ l, diag n 0 p (Sum.inl l) = if l = a ∨ l = b then 1 else 0 := by
        intro a b hab
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨⟨(a, b), h⟩, fun l => rfl⟩
        · refine ⟨⟨(b, a), h⟩, fun l => ?_⟩
          simp only [diag]
          by_cases h1 : l = a <;> by_cases h2 : l = b <;> simp [h1, h2]
      have hmem : ∀ p : Pair n, diag n 0 p ∈ LinearMap.range (differential n 0) :=
        fun p => ⟨Pi.single p 1, diff_single n 0 p⟩
      have hsingle : ∀ i : Fin n,
          (Pi.single (Sum.inl i) 1 : Basis2 n 0 → ℚ) ∈ LinearMap.range (differential n 0) := by
        intro i
        have h2 : 1 < Fintype.card (Fin n) := by simp; omega
        obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card h2 i
        have h3 : ({i, j} : Finset (Fin n)) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun h => ?_⟩
          have := congr_arg Finset.card h
          rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair (Ne.symm hj)] at this
          omega
        obtain ⟨k, -, hk⟩ := Finset.exists_of_ssubset h3
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        obtain ⟨p1, hp1⟩ := hd i j (Ne.symm hj)
        obtain ⟨p2, hp2⟩ := hd i k (Ne.symm hk.1)
        obtain ⟨p3, hp3⟩ := hd j k (Ne.symm hk.2)
        have heq : (Pi.single (Sum.inl i) 1 : Basis2 n 0 → ℚ) =
            (1/2 : ℚ) • (diag n 0 p1 + diag n 0 p2 - diag n 0 p3) := by
          funext x
          rcases x with l | ⟨q, ⟨x, _⟩, _⟩
          · simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, hp1, hp2, hp3, smul_eq_mul]
            rw [Pi.single_apply]
            by_cases h1 : l = i
            · subst h1; simp [Ne.symm hj, Ne.symm hk.1]; norm_num
            · by_cases h2 : l = j
              · subst h2; simp [h1, Ne.symm hk.2]
              · by_cases h3 : l = k
                · subst h3; simp [h1, h2]
                · simp [h1, h2, h3]
          · exact x.elim0
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _ (hmem p1) (hmem p2)) (hmem p3))
      rw [eq_top_iff, ← (Pi.basisFun ℚ (Basis2 n 0)).span_eq, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      rcases x with l | ⟨q, ⟨x, _⟩, _⟩
      · simpa using hsingle l
      · exact x.elim0
    have hrn := LinearMap.finrank_range_add_finrank_ker (differential n 0)
    rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at hrn
    have hc : 2 * Fintype.card (Pair n) = n * (n - 1) := cardPair n
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hrn ⊢
    simp only [zero_mul, mul_zero, add_zero, zero_add] at hrn ⊢
    have : n * (n - 3) + 2 * n = n * (n - 1) := by
      rcases n with _ | _ | _ | n <;> simp [Nat.mul_succ] at * <;> ring_nf <;> omega
    omega
