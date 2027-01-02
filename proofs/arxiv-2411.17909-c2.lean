import OMAStatements.S_arxiv_2411_17909_c2

open OMA.S_arxiv_2411_17909_c2

private theorem divide {p : ℕ} {a : ℕ → ℕ → ℕ}
    (law : ∀ N m, tame p N → 0 < m → 0 < a N m ∧
        ∃ e : ℕ, e ≤ N ∧ m*e = N*a N m)
    (step : ∀ q N m, Nat.Prime q → q ≠ p → tame p N → 0 < m → a (q*N) (q*m) = a N m)
    (m : ℕ) (hm : 0 < m) (N : ℕ) (hn : tame p N) :
    a N m = 1 ↔ m ∣ N := by
  constructor
  · intro h
    obtain ⟨_, e, _, he⟩ := law N m hn hm
    rw [h, mul_one] at he
    exact ⟨e, he.symm⟩
  induction m using Nat.strong_induction_on generalizing N with
  | h m ih =>
    intro h
    by_cases h₁ : m = 1
    · subst m
      obtain ⟨hpos, e, hl, he⟩ := law N 1 hn hm
      have hle : N * a N 1 ≤ N * 1 := by rw [← he, one_mul, mul_one]; exact hl
      exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left hle hn.1) hpos
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd h₁
    have hne : q ≠ p := fun e => hn.2 (e ▸ dvd_trans hd h)
    obtain ⟨r, rfl⟩ := hd
    obtain ⟨s, rfl⟩ := h
    rw [Nat.mul_assoc] at hn ⊢
    have hr : 0 < r := Nat.pos_of_mul_pos_left hm
    have ht : tame p (r*s) :=
      ⟨Nat.pos_of_mul_pos_left hn.1, fun h => hn.2 (dvd_mul_of_dvd_right h q)⟩
    rw [step q _ r hq hne ht hr]
    exact ih r (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hq.one_lt hr)
      hr _ ht (dvd_mul_right _ _)

private theorem volBound {L : Fiber} {c : ℝ} (h : ∀ i ∈ L, 0 < i.1 ∧ c ≤ i.2) :
    (total L : ℝ)*c ≤ volume L := by
  induction L with
  | nil => simp [total, volume]
  | cons i L ih =>
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    change ((i.1 + total L : ℕ) : ℝ)*c ≤ (i.1:ℝ) * i.2 + volume L
    rw [Nat.cast_add, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i (by simp)).2 (Nat.cast_nonneg _)) ht

private theorem degBound {p : ℕ} (hp : p.Prime) (L : Fiber)
    (h : ∀ i ∈ L, 0 < i.1) (ht : total L < p) :
    degree L ≤ 2 ^ total L ∧ tame p (degree L) := by
  induction L with
  | nil => exact ⟨le_rfl, Nat.zero_lt_one, hp.not_dvd_one⟩
  | cons i L ih =>
    change i.1 + total L < p at ht
    obtain ⟨hl, hd, hn⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) (by omega)
    have hi := h i (by simp)
    change Nat.lcm i.1 (degree L) ≤ 2^(i.1+total L) ∧ tame p (Nat.lcm i.1 (degree L))
    refine ⟨?_, Nat.lcm_pos hi hd, ?_⟩
    · rw [pow_add]
      exact (Nat.le_of_dvd (Nat.mul_pos hi hd) (Nat.lcm_dvd_mul _ _)).trans
        (Nat.mul_le_mul Nat.lt_two_pow_self.le hl)
    · intro bad
      rcases hp.dvd_mul.mp (dvd_trans bad (Nat.lcm_dvd_mul _ _)) with hu | hu
      · have := Nat.le_of_dvd hi hu
        omega
      · exact hn hu

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17909_c2.main := by
  intro p a L v c hp law step hc hv hpc h
  have hb := (volBound h).trans hv
  have ht : total L < p := Nat.cast_lt.mp (lt_of_mul_lt_mul_right (hb.trans_lt hpc) hc.le)
  obtain ⟨hd, htame⟩ := degBound hp L (fun i hi => (h i hi).1) ht
  have equiv (N : ℕ) (hn : tame p N) : reduced a L N ↔ degree L ∣ N := by
    have split (S : Fiber) : (∀ i ∈ S, i.1 ∣ N) ↔ degree S ∣ N := by
      induction S with
      | nil => simp [degree]
      | cons i S ih =>
        change (∀ j ∈ i :: S, j.1 ∣ N) ↔ Nat.lcm i.1 (degree S) ∣ N
        rw [List.forall_mem_cons, Nat.lcm_dvd_iff, ih]
    rw [← split]
    exact forall_congr' fun i => forall_congr' fun hi => divide law step _ (h i hi).1 N hn
  exact ⟨hb, ht, hd, htame, (equiv _ htame).mpr (dvd_refl _), equiv⟩
