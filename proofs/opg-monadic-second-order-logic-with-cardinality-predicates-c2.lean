import OMAStatements.S_opg_monadic_second_order_logic_with_cardinality_predicates_c2

open OMA.S_opg_monadic_second_order_logic_with_cardinality_predicates_c2

private theorem hue_mem (h : Hue) : h ∈ hues := by cases h <;> simp [hues]

private theorem count_le (h : Hue) (p : Painting) : count h p ≤ size (shape p) := by
  induction p with
  | tip c => simp only [count, size, shape]; split <;> omega
  | link l r hl hr => exact Nat.add_le_add hl hr

private theorem candidate (p : Painting) : row p ∈ candidates (size (shape p)) := by
  simp only [row, candidates, List.mem_product, List.mem_range]
  exact ⟨hue_mem _, Nat.lt_succ_of_le (count_le _ _),
    Nat.lt_succ_of_le (count_le _ _), Nat.lt_succ_of_le (count_le _ _)⟩

private theorem table_spec (t : Tree) (z : Row) :
    z ∈ table t ↔ ∃ p, shape p = t ∧ proper p ∧ row p = z := by
  induction t generalizing z with
  | tip =>
    rw [table, List.mem_map]
    constructor
    · rintro ⟨h, _, e⟩
      exact ⟨.tip h, rfl, trivial, e⟩
    · rintro ⟨p, hp, _, e⟩
      cases p with
      | tip h => exact ⟨h, hue_mem _, e⟩
      | link l r => cases hp
  | link l r il ir =>
    simp only [table, List.mem_filter, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, x, hx, y, hy, ne, hz⟩
      obtain ⟨a, ha, pa, rfl⟩ := (il x).1 hx
      obtain ⟨b, hb, pb, rfl⟩ := (ir y).1 hy
      exact ⟨.link a b, by simp [shape, ha, hb], ⟨pa, pb, ne⟩, hz⟩
    · rintro ⟨p, hp, pp, rfl⟩
      have h := candidate p
      rw [hp, size] at h
      refine ⟨h, ?_⟩
      cases p with
      | tip _ => cases hp
      | link a b =>
        obtain ⟨ha, hb⟩ := Tree.link.inj hp
        exact ⟨row a, (il _).2 ⟨a, ha, pp.1, rfl⟩,
          row b, (ir _).2 ⟨b, hb, pp.2.1, rfl⟩, pp.2.2, rfl⟩

private theorem cap_mono {a b : Nat} (h : a ≤ b) : cap a ≤ cap b :=
  let hs := Nat.succ_le_succ h
  Nat.mul_le_mul_left 3 (Nat.mul_le_mul hs (Nat.mul_le_mul hs hs))

private theorem csize (n : Nat) : (candidates n).length = cap n := by
  simp only [candidates, List.length_product, List.length_range]
  rfl

private theorem bound (t : Tree) : (table t).length ≤ cap (size t) := by
  cases t with
  | tip => decide
  | link l r =>
    rw [table, size, ← csize]
    exact List.length_filter_le _ _

private theorem positiveSize (t : Tree) : 0 < size t := by
  induction t with
  | tip => exact Nat.zero_lt_one
  | link l r hl hr => rw [size]; omega

private theorem scans_bound (t : Tree) (N : Nat) (h : size t ≤ N) :
    scans t ≤ (size t - 1) * (cap N * (cap N * cap N)) := by
  induction t with
  | tip => exact Nat.zero_le _
  | link l r il ir =>
    rw [size] at h
    have hl : size l ≤ N := by omega
    have hr : size r ≤ N := by omega
    have hp := positiveSize l
    have hq := positiveSize r
    have he : size l + size r - 1 = (size l - 1) + (size r - 1) + 1 := by omega
    rw [scans, size, he, Nat.add_mul, Nat.add_mul, Nat.one_mul, csize]
    exact Nat.add_le_add (Nat.add_le_add (il hl) (ir hr))
      (Nat.mul_le_mul (cap_mono h) (Nat.mul_le_mul
        (Nat.le_trans (bound l) (cap_mono hl)) (Nat.le_trans (bound r) (cap_mono hr))))

theorem OMA.solution :
    type_of% @OMA.S_opg_monadic_second_order_logic_with_cardinality_predicates_c2.main := by
  intro A t
  refine ⟨?_, table_spec t, bound t, scans_bound t _ (Nat.le_refl _)⟩
  simp only [accepts, List.any_eq_true, decide_eq_true_eq, query]
  constructor
  · rintro ⟨z, hz, e⟩
    obtain ⟨p, hp, pp, rfl⟩ := (table_spec t z).1 hz
    exact ⟨p, hp, pp, e⟩
  · rintro ⟨p, hp, pp, e⟩
    exact ⟨row p, (table_spec t _).2 ⟨p, hp, pp, rfl⟩, e⟩
