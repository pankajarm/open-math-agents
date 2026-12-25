import OMAStatements.S_mo_315201

namespace OMA.S_mo_315201.Sol5

open OMA.S_mo_315201

lemma memV (n : ℕ) (x : Fin 4 → ℤ) :
    x ∈ V n ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = (n : ℤ) := by
  simp [V, Fin.sum_univ_four]

lemma memW (n : ℕ) (y : Fin 4 → ℤ) :
    y ∈ W n ↔ (Odd (y 0) ∧ Odd (y 1) ∧ Odd (y 2) ∧ Odd (y 3)) ∧
      y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = 4 * (n : ℤ) := by
  simp only [W, Set.mem_setOf_eq, Fin.sum_univ_four, Fin.forall_fin_succ, Fin.forall_fin_one]
  push_cast
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, -⟩, h⟩
    exact ⟨⟨h0, h1, h2, h3⟩, h⟩
  · rintro ⟨⟨h0, h1, h2, h3⟩, h⟩
    refine ⟨⟨h0, h1, h2, h3, ?_⟩, h⟩
    intro i; exact i.elim0

lemma sq_par (a : ℤ) : ∃ c, a ^ 2 = a + 2 * c := by
  obtain ⟨c, hc⟩ := Int.even_mul_pred_self a
  exact ⟨c, by linear_combination hc⟩

lemma odd_sq8 (y : ℤ) (h : Odd y) : ∃ b, y ^ 2 = 8 * b + 1 := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨c, hc⟩ := Int.even_mul_succ_self a
  exact ⟨c, by linear_combination 4 * hc⟩

lemma sum_par (n : ℕ) (x : Fin 4 → ℤ) (hx : x ∈ V n) :
    ∃ k, x 0 + x 1 + x 2 + x 3 = n + 2 * k := by
  rw [memV] at hx
  obtain ⟨c0, h0⟩ := sq_par (x 0)
  obtain ⟨c1, h1⟩ := sq_par (x 1)
  obtain ⟨c2, h2⟩ := sq_par (x 2)
  obtain ⟨c3, h3⟩ := sq_par (x 3)
  exact ⟨-(c0 + c1 + c2 + c3), by linarith⟩

def f (x : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 + x 1 + x 2 + x 3, x 0 + x 1 - x 2 - x 3, x 0 - x 1 + x 2 - x 3, x 0 - x 1 - x 2 + x 3]

def g (x : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 + x 1 + x 2 + x 3, x 0 + x 1 - x 2 - x 3, x 0 - x 1 + x 2 - x 3, -(x 0 - x 1 - x 2 + x 3)]

lemma ext4 {a b : Fin 4 → ℤ} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) (h3 : a 3 = b 3) :
    a = b := by
  funext i; fin_cases i <;> assumption

lemma f_inj : Function.Injective f := by
  intro a b h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  simp [f] at e0 e1 e2 e3
  apply ext4 <;> omega

lemma g_inj : Function.Injective g := by
  intro a b h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  simp [g] at e0 e1 e2 e3
  apply ext4 <;> omega

lemma Vfin (n : ℕ) : (V n).Finite := by
  apply (Set.Finite.pi (t := fun _ : Fin 4 => Set.Icc (-(n : ℤ)) n)
    (fun _ => Set.finite_Icc _ _)).subset
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  have hs : ∑ i, x i ^ 2 = (n : ℤ) := hx
  intro i
  have hle : x i ^ 2 ≤ (n : ℤ) := by
    rw [← hs]
    exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  constructor <;> nlinarith [sq_nonneg (x i - 1), sq_nonneg (x i + 1)]

lemma WsubV (n : ℕ) : W n ⊆ V (4 * n) := by
  intro y hy
  have := hy.2
  show ∑ i, y i ^ 2 = ((4 * n : ℕ) : ℤ)
  push_cast; exact this

lemma Wempty (n : ℕ) (hn : Even n) : W n = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  rw [memW] at hy
  obtain ⟨⟨h0, h1, h2, h3⟩, h⟩ := hy
  obtain ⟨b0, e0⟩ := odd_sq8 _ h0
  obtain ⟨b1, e1⟩ := odd_sq8 _ h1
  obtain ⟨b2, e2⟩ := odd_sq8 _ h2
  obtain ⟨b3, e3⟩ := odd_sq8 _ h3
  obtain ⟨m, hm⟩ := hn
  have : (n : ℤ) = m + m := by exact_mod_cast hm
  omega

lemma Wodd (n : ℕ) (hn : Odd n) : (W n).ncard = 2 * (V n).ncard := by
  have hW : W n = f '' V n ∪ g '' V n := by
    ext y
    constructor
    · intro hy
      rw [memW] at hy
      obtain ⟨⟨⟨a0, h0⟩, ⟨a1, h1⟩, ⟨a2, h2⟩, ⟨a3, h3⟩⟩, h⟩ := hy
      by_cases hc : (y 0 + y 1 + y 2 + y 3) % 4 = 0
      · left
        refine ⟨![(y 0 + y 1 + y 2 + y 3) / 4, (y 0 + y 1 - y 2 - y 3) / 4,
          (y 0 - y 1 + y 2 - y 3) / 4, (y 0 - y 1 - y 2 + y 3) / 4], ?_, ?_⟩
        · rw [memV]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
          have q0 : 4 * ((y 0 + y 1 + y 2 + y 3) / 4) = y 0 + y 1 + y 2 + y 3 := by omega
          have q1 : 4 * ((y 0 + y 1 - y 2 - y 3) / 4) = y 0 + y 1 - y 2 - y 3 := by omega
          have q2 : 4 * ((y 0 - y 1 + y 2 - y 3) / 4) = y 0 - y 1 + y 2 - y 3 := by omega
          have q3 : 4 * ((y 0 - y 1 - y 2 + y 3) / 4) = y 0 - y 1 - y 2 + y 3 := by omega
          generalize (y 0 + y 1 + y 2 + y 3) / 4 = u0 at q0 ⊢
          generalize (y 0 + y 1 - y 2 - y 3) / 4 = u1 at q1 ⊢
          generalize (y 0 - y 1 + y 2 - y 3) / 4 = u2 at q2 ⊢
          generalize (y 0 - y 1 - y 2 + y 3) / 4 = u3 at q3 ⊢
          have : 16 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) = 16 * (n : ℤ) := by
            rw [show 16 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) = (4*u0)^2 + (4*u1)^2 + (4*u2)^2 + (4*u3)^2 by ring,
              q0, q1, q2, q3]
            linear_combination 4 * h
          linarith
        · apply ext4 <;> simp [f] <;> omega
      · right
        refine ⟨![(y 0 + y 1 + y 2 - y 3) / 4, (y 0 + y 1 - y 2 + y 3) / 4,
          (y 0 - y 1 + y 2 + y 3) / 4, (y 0 - y 1 - y 2 - y 3) / 4], ?_, ?_⟩
        · rw [memV]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
          have q0 : 4 * ((y 0 + y 1 + y 2 - y 3) / 4) = y 0 + y 1 + y 2 - y 3 := by omega
          have q1 : 4 * ((y 0 + y 1 - y 2 + y 3) / 4) = y 0 + y 1 - y 2 + y 3 := by omega
          have q2 : 4 * ((y 0 - y 1 + y 2 + y 3) / 4) = y 0 - y 1 + y 2 + y 3 := by omega
          have q3 : 4 * ((y 0 - y 1 - y 2 - y 3) / 4) = y 0 - y 1 - y 2 - y 3 := by omega
          generalize (y 0 + y 1 + y 2 - y 3) / 4 = u0 at q0 ⊢
          generalize (y 0 + y 1 - y 2 + y 3) / 4 = u1 at q1 ⊢
          generalize (y 0 - y 1 + y 2 + y 3) / 4 = u2 at q2 ⊢
          generalize (y 0 - y 1 - y 2 - y 3) / 4 = u3 at q3 ⊢
          have : 16 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) = 16 * (n : ℤ) := by
            rw [show 16 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) = (4*u0)^2 + (4*u1)^2 + (4*u2)^2 + (4*u3)^2 by ring,
              q0, q1, q2, q3]
            linear_combination 4 * h
          linarith
        · apply ext4 <;> simp [g] <;> omega
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · obtain ⟨k, hk⟩ := sum_par n x hx
        obtain ⟨m, hm⟩ := hn
        have hm' : (n : ℤ) = 2 * m + 1 := by exact_mod_cast hm
        rw [memV] at hx
        rw [memW]
        simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        refine ⟨⟨⟨m + k, by omega⟩, ⟨m + k - x 2 - x 3, by omega⟩, ⟨m + k - x 1 - x 3, by omega⟩,
          ⟨m + k - x 1 - x 2, by omega⟩⟩, by linear_combination 4 * hx⟩
      · obtain ⟨k, hk⟩ := sum_par n x hx
        obtain ⟨m, hm⟩ := hn
        have hm' : (n : ℤ) = 2 * m + 1 := by exact_mod_cast hm
        rw [memV] at hx
        rw [memW]
        simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        refine ⟨⟨⟨m + k, by omega⟩, ⟨m + k - x 2 - x 3, by omega⟩, ⟨m + k - x 1 - x 3, by omega⟩,
          ⟨-(m + k - x 1 - x 2) - 1, by omega⟩⟩, by linear_combination 4 * hx⟩
  have hdisj : Disjoint (f '' V n) (g '' V n) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    obtain ⟨k, hk⟩ := sum_par n x' hx'
    obtain ⟨m, hm⟩ := hn
    have hm' : (n : ℤ) = 2 * m + 1 := by exact_mod_cast hm
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    have e2 := congrFun he 2
    have e3 := congrFun he 3
    simp [f, g] at e0 e1 e2 e3
    omega
  rw [hW, Set.ncard_union_eq hdisj ((Vfin n).image _) ((Vfin n).image _),
    Set.ncard_image_of_injective _ f_inj, Set.ncard_image_of_injective _ g_inj]
  ring

end OMA.S_mo_315201.Sol5

open OMA.S_mo_315201.Sol5 in
theorem OMA.solution : type_of% @OMA.S_mo_315201.main := by
  open OMA.S_mo_315201 in
  refine ⟨fun n => ⟨Vfin n, (Vfin (4 * n)).subset (WsubV n)⟩, Wodd, Wempty, ?_⟩
  intro n
  have hc : ∀ x ∈ V n, (-1 : ℤ) ^ (∑ i, x i).natAbs = (-1 : ℤ) ^ n := by
    intro x hx
    obtain ⟨k, hk⟩ := sum_par n x hx
    have hs : ∑ i, x i = n + 2 * k := by rw [Fin.sum_univ_four]; exact hk
    rw [hs]
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow]
      apply Even.neg_one_pow
      rw [Int.natAbs_even]
      obtain ⟨m, hm⟩ := h
      exact ⟨m + k, by push_cast [hm]; ring⟩
    · rw [h.neg_one_pow]
      apply Odd.neg_one_pow
      rw [Int.natAbs_odd]
      obtain ⟨m, hm⟩ := h
      exact ⟨m + k, by push_cast [hm]; ring⟩
  rw [finsum_mem_congr rfl hc, finsum_mem_eq_finite_toFinset_sum _ (Vfin n), Finset.sum_const,
    ← Set.ncard_eq_toFinset_card _ (Vfin n)]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, Wempty n h]
    simp
  · rw [h.neg_one_pow, Wodd n h]
    push_cast
    simp
    ring
