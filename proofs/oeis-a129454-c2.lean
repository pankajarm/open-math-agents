import OMAStatements.S_oeis_a129454_c2

/-!
Proof outline. The exponent of p in a product is the sum of the exponents, and the exponent
of p in a positive m <= N is the number of i in 1..N+1 with p^i | m. Exchanging the two sums,
the exponent of p in the table is the sum over i of the number of triples all of whose
entries are divisible by p^i, and that number is floor(N/p^i)^3.
-/

namespace OMA.P_oeis_a129454_c2

open OMA.S_oeis_a129454_c2 Finset

theorem gcd_dvd {N : ℕ} (v : Fin 3 → Fin N) (j : Fin 3) : tupleGCD v ∣ (v j).val + 1 :=
  Finset.gcd_dvd (Finset.mem_univ j)

theorem gcd_pos {N : ℕ} (v : Fin 3 → Fin N) : 0 < tupleGCD v := by
  have h := gcd_dvd v 0
  exact Nat.pos_of_dvd_of_pos h (Nat.succ_pos _)

theorem gcd_le {N : ℕ} (v : Fin 3 → Fin N) : tupleGCD v ≤ N := by
  have h := Nat.le_of_dvd (Nat.succ_pos _) (gcd_dvd v 0)
  have := (v 0).isLt
  omega

theorem fact_card (p m B : ℕ) (hp : p.Prime) (hm : 0 < m) (hB : m ≤ B) :
    m.factorization p = #{i ∈ Ico 1 (B + 2) | p ^ i ∣ m} := by
  have hlt : m.factorization p < m := Nat.factorization_lt p (by omega)
  have e : {i ∈ Ico 1 (B + 2) | p ^ i ∣ m} = Icc 1 (m.factorization p) := by
    ext i
    simp only [mem_filter, mem_Ico, mem_Icc]
    rw [hp.pow_dvd_iff_le_factorization (by omega)]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  rw [e]
  simp

theorem card_div (N d : ℕ) : #{x : Fin N | d ∣ x.val + 1} = N / d := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun k => if d ∣ k + 1 then 1 else 0) N,
    ← Finset.card_filter]
  exact Nat.card_multiples N d

theorem card_tuples (N d : ℕ) :
    #{v : Fin 3 → Fin N | d ∣ tupleGCD v} = (N / d) ^ 3 := by
  have e : (univ.filter fun v : Fin 3 → Fin N => d ∣ tupleGCD v)
      = Fintype.piFinset (fun _ : Fin 3 => univ.filter fun x : Fin N => d ∣ x.val + 1) := by
    ext v
    rw [mem_filter, Fintype.mem_piFinset]
    unfold tupleGCD
    rw [Finset.dvd_gcd_iff]
    simp
  rw [e, Fintype.card_piFinset]
  simp [card_div]

theorem val_table (N p : ℕ) (hp : p.Prime) :
    (table 3 N).factorization p = ∑ i ∈ Ico 1 (N + 2), (N / p ^ i) ^ 3 := by
  unfold table
  rw [Nat.factorization_prod (fun v _ => (gcd_pos v).ne'), Finsupp.finsetSum_apply]
  have h1 : ∀ v ∈ (univ : Finset (Fin 3 → Fin N)),
      (tupleGCD v).factorization p
        = ∑ i ∈ Ico 1 (N + 2), if p ^ i ∣ tupleGCD v then 1 else 0 := by
    intro v _
    rw [fact_card p (tupleGCD v) N hp (gcd_pos v) (gcd_le v), Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter, card_tuples]

theorem main' : ∀ n p : ℕ, p.Prime →
    (table 3 (n-1)).factorization p = ∑ i ∈ Finset.Ico 1 (n+1), ((n-1)/p^i)^3 := by
  intro n p hp
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp [table]
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    have h := val_table N p hp
    simpa using h

end OMA.P_oeis_a129454_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a129454_c2.main := OMA.P_oeis_a129454_c2.main'
