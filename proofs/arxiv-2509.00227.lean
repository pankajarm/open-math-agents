import OMAStatements.S_arxiv_2509_00227

open OMA.S_arxiv_2509_00227

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_00227.main := by
  intro m n G
  let S : ℕ := ∑ i : Fin m, ∑ j : Fin n, G i j
  let T := Σ q : Fin (S + 1),
    (Fin m → Fin q.val → Fin (S + 1)) × (Fin q.val → Fin n → Fin (S + 1))
  let f : T → Σ q : ℕ, Matrix (Fin m) (Fin q) ℕ × Matrix (Fin q) (Fin n) ℕ :=
    fun t => ⟨t.1.val, (Matrix.of fun i k => (t.2.1 i k).val, Matrix.of fun k j => (t.2.2 k j).val)⟩
  refine (Set.finite_range f).subset ?_
  rintro ⟨q, A, B⟩ ⟨hAB, hA, hB⟩
  have hG_le : ∀ i j, G i j ≤ S := fun i j => by
    have h1 : G i j ≤ ∑ j' : Fin n, G i j' :=
      Finset.single_le_sum (f := fun j' => G i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : (∑ j' : Fin n, G i j') ≤ ∑ i' : Fin m, ∑ j' : Fin n, G i' j' :=
      Finset.single_le_sum (f := fun i' => ∑ j' : Fin n, G i' j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact h1.trans h2
  have hprod_le : ∀ (i : Fin m) (k : Fin q) (j : Fin n), A i k * B k j ≤ G i j := fun i k j => by
    dsimp only at hAB
    rw [← hAB, Matrix.mul_apply]
    exact Finset.single_le_sum (f := fun k' => A i k' * B k' j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hA_le : ∀ i k, A i k ≤ S := fun i k => by
    obtain ⟨j, hj⟩ := hB.1 k
    calc A i k = A i k * 1 := (Nat.mul_one _).symm
      _ ≤ A i k * B k j := Nat.mul_le_mul_left _ hj
      _ ≤ G i j := hprod_le i k j
      _ ≤ S := hG_le i j
  have hB_le : ∀ k j, B k j ≤ S := fun k j => by
    obtain ⟨i, hi⟩ := hA.2 k
    calc B k j = 1 * B k j := (Nat.one_mul _).symm
      _ ≤ A i k * B k j := Nat.mul_le_mul_right _ hi
      _ ≤ G i j := hprod_le i k j
      _ ≤ S := hG_le i j
  have hq_le : q ≤ S := by
    have hsum_ge : q ≤ ∑ k : Fin q, ∑ i : Fin m, ∑ j : Fin n, A i k * B k j := by
      calc q = ∑ _k : Fin q, 1 := by simp
        _ ≤ ∑ k : Fin q, ∑ i : Fin m, ∑ j : Fin n, A i k * B k j := by
            refine Finset.sum_le_sum fun k _ => ?_
            obtain ⟨i, hi⟩ := hA.2 k
            obtain ⟨j, hj⟩ := hB.1 k
            have h1 : 1 ≤ A i k * B k j := Nat.mul_pos hi hj
            have h2 : A i k * B k j ≤ ∑ j' : Fin n, A i k * B k j' :=
              Finset.single_le_sum (f := fun j' => A i k * B k j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            have h3 : (∑ j' : Fin n, A i k * B k j') ≤
                ∑ i' : Fin m, ∑ j' : Fin n, A i' k * B k j' :=
              Finset.single_le_sum (f := fun i' => ∑ j' : Fin n, A i' k * B k j')
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            exact h1.trans (h2.trans h3)
    have hsum_eq : (∑ k : Fin q, ∑ i : Fin m, ∑ j : Fin n, A i k * B k j) = S := by
      calc ∑ k : Fin q, ∑ i : Fin m, ∑ j : Fin n, A i k * B k j
          = ∑ i : Fin m, ∑ k : Fin q, ∑ j : Fin n, A i k * B k j := Finset.sum_comm
        _ = ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin q, A i k * B k j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin m, ∑ j : Fin n, (A * B) i j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mul_apply]
        _ = S := by rw [hAB]
    omega
  refine ⟨⟨⟨q, Nat.lt_succ_of_le hq_le⟩,
    (fun i k => ⟨A i k, Nat.lt_succ_of_le (hA_le i k)⟩,
     fun k j => ⟨B k j, Nat.lt_succ_of_le (hB_le k j)⟩)⟩, ?_⟩
  rfl
