import OMAStatements.S_oeis_a188786_c2
import Mathlib

namespace P188786c2

open OMA.S_oeis_a188786_c2

def dir (d : Fin 4 × Bool) : Vertex := Pi.single d.1 (if d.2 then 1 else -1)

lemma g_eq (n : ℕ) (a b : ℤ) :
    ((Finset.Ico 0 (n:ℤ)).filter fun x => x + a ∈ Finset.Ico 0 (n:ℤ) ∧ x + b ∈ Finset.Ico 0 (n:ℤ)).card
      = (min (n:ℤ) (min (n - a) (n - b)) - max 0 (max (-a) (-b))).toNat := by
  rw [← Int.card_Ico]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico]
  omega

lemma unit_iff (v : Vertex) : ∑ i, |v i| = 1 ↔ ∃ d, v = dir d := by
  constructor
  · intro h
    obtain ⟨a, b, c, f, rfl⟩ : ∃ a b c f, v = ![a, b, c, f] :=
      ⟨v 0, v 1, v 2, v 3, by funext i; fin_cases i <;> rfl⟩
    simp [Fin.sum_univ_four] at h
    have h0 := abs_nonneg a; have h1 := abs_nonneg b
    have h2 := abs_nonneg c; have h3 := abs_nonneg f
    obtain ⟨b0l, b0u⟩ : -1 ≤ a ∧ a ≤ 1 := abs_le.mp (by linarith)
    obtain ⟨b1l, b1u⟩ : -1 ≤ b ∧ b ≤ 1 := abs_le.mp (by linarith)
    obtain ⟨b2l, b2u⟩ : -1 ≤ c ∧ c ≤ 1 := abs_le.mp (by linarith)
    obtain ⟨b3l, b3u⟩ : -1 ≤ f ∧ f ≤ 1 := abs_le.mp (by linarith)
    clear h0 h1 h2 h3
    interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases f <;>
      norm_num at h
    all_goals first
      | (refine ⟨(0, true), ?_⟩; funext j; fin_cases j <;> simp [dir]; done)
      | (refine ⟨(0, false), ?_⟩; funext j; fin_cases j <;> simp [dir]; done)
      | (refine ⟨(1, true), ?_⟩; funext j; fin_cases j <;> simp [dir]; done)
      | (refine ⟨(1, false), ?_⟩; funext j; fin_cases j <;> simp [dir]; done)
      | (refine ⟨(2, true), ?_⟩; funext j; fin_cases j <;> simp [dir]; done)
      | (refine ⟨(2, false), ?_⟩; funext j; fin_cases j <;> simp [dir]; done)
      | (refine ⟨(3, true), ?_⟩; funext j; fin_cases j <;> simp [dir]; done)
      | (refine ⟨(3, false), ?_⟩; funext j; fin_cases j <;> simp [dir])
  · rintro ⟨⟨i, s⟩, rfl⟩
    fin_cases i <;> cases s <;> simp [dir, Fin.sum_univ_four, Pi.single_apply]

noncomputable def T (n : ℕ) : Finset (Vertex × (Fin 4 × Bool) × (Fin 4 × Bool)) :=
  (cube n ×ˢ Finset.univ).filter fun x =>
    x.2.1 ≠ x.2.2 ∧ x.1 + dir x.2.1 ∈ cube n ∧ x.1 + dir x.2.2 ∈ cube n

lemma dir_inj {d e : Fin 4 × Bool} (h : dir d = dir e) : d = e := by
  rcases d with ⟨i, s⟩; rcases e with ⟨j, t⟩
  have h0 := congrFun h 0; have h1 := congrFun h 1
  have h2 := congrFun h 2; have h3 := congrFun h 3
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;> simp_all [dir]

lemma dir_ne_zero (d : Fin 4 × Bool) : dir d ≠ 0 := by
  rcases d with ⟨i, s⟩
  intro h
  have := congrFun h i
  cases s <;> simp [dir] at this

lemma card_walks (n : ℕ) : (walks n).card = (T n).card := by
  symm
  refine Finset.card_bij (fun x _ => (x.1 + dir x.2.1, x.1, x.1 + dir x.2.2)) ?_ ?_ ?_
  · rintro ⟨p, d1, d2⟩ hx
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hx
    obtain ⟨hp, hne, h1, h2⟩ := hx
    simp only [walks, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨h1, hp, h2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Adj] using (unit_iff (dir d1)).2 ⟨d1, rfl⟩
    · have := (unit_iff (dir d2)).2 ⟨d2, rfl⟩
      simpa [Adj, abs_sub_comm] using this
    · intro h; exact dir_ne_zero d1 (by simpa using h)
    · intro h; exact hne (dir_inj (by simpa using h))
    · intro h; exact dir_ne_zero d2 (by simpa using h.symm)
  · rintro ⟨p, d1, d2⟩ _ ⟨q, e1, e2⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl, h2⟩ := h
    simp only [add_right_inj] at h1 h2
    rw [dir_inj h1, dir_inj h2]
  · rintro ⟨a, b, c⟩ hw
    simp only [walks, Finset.mem_filter, Finset.mem_product] at hw
    obtain ⟨⟨ha, hb, hc⟩, hab, hbc, -, hac, -⟩ := hw
    obtain ⟨d1, hd1⟩ := (unit_iff (a - b)).1 (by simpa using hab)
    obtain ⟨d2, hd2⟩ := (unit_iff (c - b)).1 (by simpa [abs_sub_comm] using hbc)
    have ea : a = b + dir d1 := by rw [← hd1]; abel
    have ec : c = b + dir d2 := by rw [← hd2]; abel
    refine ⟨(b, d1, d2), ?_, ?_⟩
    · simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      refine ⟨hb, ?_, ea ▸ ha, ec ▸ hc⟩
      rintro rfl; exact hac (ea.trans ec.symm)
    · simp [← ea, ← ec]

noncomputable def gcount (n : ℕ) (a b : ℤ) : ℕ :=
  ((Finset.Ico 0 (n:ℤ)).filter fun x => x + a ∈ Finset.Ico 0 (n:ℤ) ∧ x + b ∈ Finset.Ico 0 (n:ℤ)).card

lemma filter_cube (n : ℕ) (a b : Vertex) :
    (cube n).filter (fun p => p + a ∈ cube n ∧ p + b ∈ cube n) =
      Fintype.piFinset fun j => (Finset.Ico 0 (n:ℤ)).filter
        fun x => x + a j ∈ Finset.Ico 0 (n:ℤ) ∧ x + b j ∈ Finset.Ico 0 (n:ℤ) := by
  ext p
  simp only [cube, Finset.mem_filter, Fintype.mem_piFinset, Pi.add_apply, forall_and]

lemma card_T (n : ℕ) : (T n).card =
    ∑ d : (Fin 4 × Bool) × (Fin 4 × Bool),
      if d.1 ≠ d.2 then ∏ j, gcount n (dir d.1 j) (dir d.2 j) else 0 := by
  rw [T, Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs with hd
  · simp only [hd, ne_eq, not_false_eq_true, true_and]
    rw [← Finset.card_filter, filter_cube, Fintype.card_piFinset]
    rfl
  · simp [hd]

lemma g00 (n : ℕ) : gcount n 0 0 = n := by
  rw [gcount, g_eq]; omega
lemma g10 (n : ℕ) : gcount n 1 0 = n - 1 := by
  rw [gcount, g_eq]; omega
lemma g01 (n : ℕ) : gcount n 0 1 = n - 1 := by
  rw [gcount, g_eq]; omega
lemma gm0 (n : ℕ) : gcount n (-1) 0 = n - 1 := by
  rw [gcount, g_eq]; omega
lemma g0m (n : ℕ) : gcount n 0 (-1) = n - 1 := by
  rw [gcount, g_eq]; omega
lemma g1m (n : ℕ) : gcount n 1 (-1) = n - 2 := by
  rw [gcount, g_eq]; omega
lemma gm1 (n : ℕ) : gcount n (-1) 1 = n - 2 := by
  rw [gcount, g_eq]; omega

lemma card_walks_eq (n : ℕ) : (walks n).card = 8 * (n - 2) * n ^ 3 + 48 * (n - 1) ^ 2 * n ^ 2 := by
  rw [card_walks, card_T]
  simp [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.prod_univ_four, dir, Pi.single_apply,
    g00, g10, g01, gm0, g0m, g1m, gm1]
  ring

/-- The former edition's proof, copied from upstream main proofs/oeis-a188786.lean with namespaces
renamed (earlier versions: caa1982 PR 26457, romechenko PR 42957, jagraj28 PR 50116). -/
theorem parent :
    (∀ n : ℕ, lag 0 n - 5*lag 1 n + 10*lag 2 n - 10*lag 3 n + 5*lag 4 n - lag 5 n = numerator n) ∧
    (∀ k : ℕ, sequence (k+7) = 5*sequence (k+6) - 10*sequence (k+5) + 10*sequence (k+4) - 5*sequence (k+3) + sequence (k+2)) := by
  have hs : shapes = [(8, 2, 0, 0, 0), (48, 1, 1, 0, 0)] := by decide +kernel
  have R : ∀ k, sequence (k+7) = 5*sequence (k+6) - 10*sequence (k+5) + 10*sequence (k+4) - 5*sequence (k+3) + sequence (k+2) := fun k => by
    simp (disch := omega) [OMA.S_oeis_a188786_c2.sequence, hs, placed]
    ring
  refine ⟨fun n => ?_, R⟩
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;> decide +kernel
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    simp (disch := omega) [lag, numerator, R]
    ring

theorem count_eq (n : ℕ) : walkCount n = sequence n := by
  have hs : shapes = [(8, 2, 0, 0, 0), (48, 1, 1, 0, 0)] := by decide +kernel
  rw [walkCount, card_walks_eq, OMA.S_oeis_a188786_c2.sequence, hs]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, placed]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega, Nat.sub_zero]
    push_cast
    ring

end P188786c2

theorem OMA.solution : type_of% @OMA.S_oeis_a188786_c2.main := by
  have hc : OMA.S_oeis_a188786_c2.walkCount = OMA.S_oeis_a188786_c2.sequence :=
    funext P188786c2.count_eq
  have hl : OMA.S_oeis_a188786_c2.walkLag = OMA.S_oeis_a188786_c2.lag := by
    funext d n
    simp only [OMA.S_oeis_a188786_c2.walkLag, OMA.S_oeis_a188786_c2.lag, hc]
  refine ⟨P188786c2.parent, P188786c2.count_eq, ?_⟩
  rw [hl, hc]
  exact P188786c2.parent
