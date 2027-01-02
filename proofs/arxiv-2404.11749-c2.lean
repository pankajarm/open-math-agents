import OMAStatements.S_arxiv_2404_11749_c2
open OMA.S_arxiv_2404_11749_c2

namespace RowLimits

variable {S : Type} [CommSemiring S] {l m B : ℕ}

private theorem bound {n B : ℕ} (f : Fin n → ℕ) (h : ∀ i, f i ≤ B) :
    ∑ i, f i ≤ n*B := by
  calc
    _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => h i
    _ = n*B := by simp

private theorem size {n : ℕ} (d : Counts n B) : mass d ≤ n*B :=
  bound (fun i => (d i).val) fun i => (d i).is_le

private theorem projectLeft (E : ℕ → S) (P : ℕ → ℤ → S)
    (R : ℤ) (k : ℕ) (h : (l:ℤ) + 2*((l*B+B:ℕ):ℤ) < 2*k+R)
    (d : Counts l B) :
    leftBoxes (project E P R) k d = ∏ i : Fin l, (root E i l) ^ (d i).val := by
  apply Finset.prod_congr rfl
  intro i _
  have b : before d i ≤ l*B := by
    apply bound
    intro j
    split
    · exact (d j).is_le
    · exact Nat.zero_le _
  rw [← Finset.card_range (d i).val, ← Finset.prod_const, Finset.card_range]
  apply Finset.prod_congr rfl
  intro s hs
  have eq := Finset.mem_range.mp hs
  unfold root
  apply Finset.prod_congr rfl
  intro j hj
  have jl := Finset.mem_range.mp hj
  have di := (d i).isLt
  dsimp [project]
  rw [if_pos (show (j:ℤ) - 2*((k:ℤ)-1-before d i-s) < R by omega)]

private theorem first (l m B : ℕ) (E : ℕ → S) (P N : ℕ → ℤ → S)
    (R : ℤ) (k : ℕ) (kbig : l*B+m*B ≤ k)
    (h : (l:ℤ) + 2*((l*B+B:ℕ):ℤ) < 2*k+R) :
    rows l m B k (project E P R) N = constantPart l B E * tailPart l m B N := by
  unfold rows constantPart geom tailPart
  rw [Fintype.prod_sum (κ := fun _ => Fin (B+1))
    (fun (i : Fin l) (s : Fin (B+1)) => root E i l ^ s.val), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [if_pos ((Nat.add_le_add (size d) (size f)).trans kbig), projectLeft E P R k h]

private theorem second (l m B : ℕ) (F : ℕ → S) (N : ℕ → ℤ → S) (R : ℤ)
    (h : R ≤ -2*((m*B+B:ℕ):ℤ)) :
    tailPart l m B (project F N R) = tailPart l m B N := by
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.prod_congr rfl
  intro i _
  have b : afterCount f i ≤ m*B := by
    apply bound
    intro j
    split
    · exact (f j).is_le
    · exact Nat.zero_le _
  apply Finset.prod_congr rfl
  intro s hs
  have eq := Finset.mem_range.mp hs
  have di := (f i).isLt
  apply Finset.prod_congr rfl
  intro j _
  unfold project
  rw [if_neg (by omega)]

private theorem flip (l m B : ℕ) (F : ℕ → S) :
    constantPart l B F = formula61 l m B F := by
  unfold formula61 constantPart
  rw [Finset.prod_eq_single_of_mem l (Finset.mem_range.mpr (by omega))]
  · rw [Fin.prod_univ_eq_prod_range (fun i => geom B (root F i l)) l]
    apply Finset.prod_congr rfl
    intro i hi
    have ne : i ≠ l := Nat.ne_of_lt (Finset.mem_range.mp hi)
    simp [ne]
  · intro j _ hj
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i = l <;> simp [hj,hi]

end RowLimits

open RowLimits in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11749_c2.main := by
  intro S _ l m B E F P N
  refine ⟨fun R => first l m B E P (project F N R) R, ?_, flip l m B F, ?_⟩
  · intro R h
    rw [second l m B F N R h]
  · intro R k big hk hr
    rw [first l m B F P _ R k big hk, second l m B F N R hr, flip l m B F]
