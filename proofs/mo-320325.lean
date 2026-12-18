import OMAStatements.S_mo_320325

namespace OMA.S_mo_320325.Proof

open OMA.S_mo_320325

/-! ### Part 1: Ideal invariants `V^I` form a `g`-submodule -/

private theorem vzero_add {g : ConcreteLieAlgebra} (M : ConcreteLieModule g) (v : M.V) :
    M.vadd M.vzero v = v := by
  rw [M.vadd_comm, M.vadd_zero]

private theorem vneg_vzero {g : ConcreteLieAlgebra} (M : ConcreteLieModule g) :
    M.vneg M.vzero = M.vzero := by
  have h := M.vadd_neg M.vzero
  rw [vzero_add] at h
  exact h

private theorem eq_vzero_of_vneg_eq_vzero {g : ConcreteLieAlgebra} (M : ConcreteLieModule g)
    (v : M.V) (h : M.vneg v = M.vzero) : v = M.vzero := by
  have h1 := M.vadd_neg v
  rw [h, M.vadd_zero] at h1
  exact h1

private theorem part1 (g : ConcreteLieAlgebra) (I : ConcreteLieIdeal g) (M : ConcreteLieModule g) :
    (∃ S : ConcreteLieSubmodule M, ∀ v : M.V, S.mem v ↔ IsIdealInvariant I M v) ∧
    (IsIrreducibleLieModule M →
      (∃ v : M.V, v ≠ M.vzero ∧ IsIdealInvariant I M v) →
      ∀ (x : g.Carrier), I.mem x → ∀ (v : M.V), M.act x v = M.vzero) := by
  let S : ConcreteLieSubmodule M :=
    { mem := IsIdealInvariant I M
      zero_mem := fun x _ => M.act_zero_right x
      add_mem := fun hu hv x hx => by
        rw [M.act_add_right, hu x hx, hv x hx, M.vadd_zero]
      neg_mem := fun hv x hx => by
        rw [M.act_neg_right, hv x hx, vneg_vzero]
      act_mem := fun y v hv x hx => by
        have hbr : I.mem (g.bracket y x) := I.bracket_mem y hx
        have h1 : M.act (g.bracket y x) v = M.vzero := hv (g.bracket y x) hbr
        rw [M.act_bracket, hv x hx, M.act_zero_right, vzero_add] at h1
        exact eq_vzero_of_vneg_eq_vzero M _ h1 }
  refine ⟨⟨S, fun _ => Iff.rfl⟩, ?_⟩
  intro hirr ⟨v0, hv0_ne, hv0_inv⟩ x hx v
  rcases hirr S with hzero | hall
  · exact absurd (hzero v0 hv0_inv) hv0_ne
  · exact hall v x hx

/-! ### Part 2: Monotonicity of `d6WeylDim` -/

private theorem evalD6Root_mono (r a b : D6Weight) (h : D6WeightLE a b) :
    evalD6Root r a ≤ evalD6Root r b := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  unfold evalD6Root
  have m1 := Nat.mul_le_mul_left r.1 (Nat.add_le_add_right h1 1)
  have m2 := Nat.mul_le_mul_left r.2.1 (Nat.add_le_add_right h2 1)
  have m3 := Nat.mul_le_mul_left r.2.2.1 (Nat.add_le_add_right h3 1)
  have m4 := Nat.mul_le_mul_left r.2.2.2.1 (Nat.add_le_add_right h4 1)
  have m5 := Nat.mul_le_mul_left r.2.2.2.2.1 (Nat.add_le_add_right h5 1)
  have m6 := Nat.mul_le_mul_left r.2.2.2.2.2 (Nat.add_le_add_right h6 1)
  omega

private theorem prodD6Roots_mono (rs : List D6Weight) (a b : D6Weight) (h : D6WeightLE a b) :
    prodD6Roots rs a ≤ prodD6Roots rs b := by
  induction rs with
  | nil => exact Nat.le_refl 1
  | cons r rest ih =>
    simp only [prodD6Roots]
    exact Nat.mul_le_mul (evalD6Root_mono r a b h) ih

private theorem part2 (a b : D6Weight) (h : D6WeightLE a b) :
    d6WeylDim a ≤ d6WeylDim b :=
  Nat.div_le_div_right (prodD6Roots_mono d6PosRoots a b h)

/-! ### Parts 3–5: Exhaustive enumeration of `d6WeylDim a ≤ 134805` via branch-and-bound -/

private def smallDims : List Nat :=
  [ 1, 12, 32, 66, 77, 220, 352, 462, 495, 560, 792, 1287, 1638, 1728, 2079, 2112,
    2860, 4004, 4224, 4752, 4928, 8008, 8085, 8800, 9152, 9504, 11011, 11088, 11232,
    13728, 14014, 21021, 21450, 23100, 27027, 27456, 28314, 32032, 35750, 36036,
    36960, 41184, 43680, 45045, 45760, 48048, 48114, 54912, 55055, 57344, 63206,
    66528, 75504, 82368, 84942, 90090, 91520, 96096, 99099, 100672, 112112, 112320,
    132132, 133056 ]

private def check5 (a0 a1 a2 a3 a4 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let d := d6WeylDim (a0, a1, a2, a3, a4, k)
    (134805 < d || d ∈ smallDims) && check5 a0 a1 a2 a3 a4 k

private def check4 (a0 a1 a2 a3 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (134805 < d6WeylDim (a0, a1, a2, a3, k, 0) || check5 a0 a1 a2 a3 k 5) &&
    check4 a0 a1 a2 a3 k

private def check3 (a0 a1 a2 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (134805 < d6WeylDim (a0, a1, a2, k, 0, 0) || check4 a0 a1 a2 k 5) &&
    check3 a0 a1 a2 k

private def check2 (a0 a1 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (134805 < d6WeylDim (a0, a1, k, 0, 0, 0) || check3 a0 a1 k 3) &&
    check2 a0 a1 k

private def check1 (a0 : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (134805 < d6WeylDim (a0, k, 0, 0, 0, 0) || check2 a0 k 3) &&
    check1 a0 k

private def check0 : Nat → Bool
  | 0 => true
  | k + 1 =>
    (134805 < d6WeylDim (k, 0, 0, 0, 0, 0) || check1 k 4) &&
    check0 k

private theorem check0_ok : check0 9 = true := by decide

private theorem check5_sound (a0 a1 a2 a3 a4 n a5 : Nat)
    (hc : check5 a0 a1 a2 a3 a4 n = true) (ha : a5 < n)
    (hle : d6WeylDim (a0, a1, a2, a3, a4, a5) ≤ 134805) :
    d6WeylDim (a0, a1, a2, a3, a4, a5) ∈ smallDims := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [check5, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    by_cases heq : a5 = k
    · subst heq
      rcases hc.1 with hgt | hmem
      · omega
      · exact hmem
    · exact ih hc.2 (by omega)

private theorem check4_sound (a0 a1 a2 a3 n a4 a5 : Nat)
    (hc : check4 a0 a1 a2 a3 n = true) (ha4 : a4 < n) (ha5 : a5 < 5)
    (hle : d6WeylDim (a0, a1, a2, a3, a4, a5) ≤ 134805) :
    d6WeylDim (a0, a1, a2, a3, a4, a5) ∈ smallDims := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [check4, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    by_cases heq : a4 = k
    · rw [heq] at hle ⊢
      rcases hc.1 with hgt | h5
      · have hm : d6WeylDim (a0, a1, a2, a3, k, 0) ≤ d6WeylDim (a0, a1, a2, a3, k, a5) :=
          part2 _ _ ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.zero_le _⟩
        omega
      · exact check5_sound a0 a1 a2 a3 k 5 a5 h5 ha5 hle
    · exact ih hc.2 (by omega)

private theorem check3_sound (a0 a1 a2 n a3 a4 a5 : Nat)
    (hc : check3 a0 a1 a2 n = true) (ha3 : a3 < n) (ha4 : a4 < 5) (ha5 : a5 < 5)
    (hle : d6WeylDim (a0, a1, a2, a3, a4, a5) ≤ 134805) :
    d6WeylDim (a0, a1, a2, a3, a4, a5) ∈ smallDims := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [check3, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    by_cases heq : a3 = k
    · rw [heq] at hle ⊢
      rcases hc.1 with hgt | h4
      · have hm : d6WeylDim (a0, a1, a2, k, 0, 0) ≤ d6WeylDim (a0, a1, a2, k, a4, a5) :=
          part2 _ _ ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, Nat.zero_le _⟩
        omega
      · exact check4_sound a0 a1 a2 k 5 a4 a5 h4 ha4 ha5 hle
    · exact ih hc.2 (by omega)

private theorem check2_sound (a0 a1 n a2 a3 a4 a5 : Nat)
    (hc : check2 a0 a1 n = true) (ha2 : a2 < n) (ha3 : a3 < 3) (ha4 : a4 < 5) (ha5 : a5 < 5)
    (hle : d6WeylDim (a0, a1, a2, a3, a4, a5) ≤ 134805) :
    d6WeylDim (a0, a1, a2, a3, a4, a5) ∈ smallDims := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [check2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    by_cases heq : a2 = k
    · rw [heq] at hle ⊢
      rcases hc.1 with hgt | h3
      · have hm : d6WeylDim (a0, a1, k, 0, 0, 0) ≤ d6WeylDim (a0, a1, k, a3, a4, a5) :=
          part2 _ _ ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
        omega
      · exact check3_sound a0 a1 k 3 a3 a4 a5 h3 ha3 ha4 ha5 hle
    · exact ih hc.2 (by omega)

private theorem check1_sound (a0 n a1 a2 a3 a4 a5 : Nat)
    (hc : check1 a0 n = true) (ha1 : a1 < n) (ha2 : a2 < 3) (ha3 : a3 < 3) (ha4 : a4 < 5) (ha5 : a5 < 5)
    (hle : d6WeylDim (a0, a1, a2, a3, a4, a5) ≤ 134805) :
    d6WeylDim (a0, a1, a2, a3, a4, a5) ∈ smallDims := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [check1, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    by_cases heq : a1 = k
    · rw [heq] at hle ⊢
      rcases hc.1 with hgt | h2
      · have hm : d6WeylDim (a0, k, 0, 0, 0, 0) ≤ d6WeylDim (a0, k, a2, a3, a4, a5) :=
          part2 _ _ ⟨Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
        omega
      · exact check2_sound a0 k 3 a2 a3 a4 a5 h2 ha2 ha3 ha4 ha5 hle
    · exact ih hc.2 (by omega)

private theorem check0_sound (n a0 a1 a2 a3 a4 a5 : Nat)
    (hc : check0 n = true) (ha0 : a0 < n) (ha1 : a1 < 4) (ha2 : a2 < 3) (ha3 : a3 < 3) (ha4 : a4 < 5) (ha5 : a5 < 5)
    (hle : d6WeylDim (a0, a1, a2, a3, a4, a5) ≤ 134805) :
    d6WeylDim (a0, a1, a2, a3, a4, a5) ∈ smallDims := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [check0, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    by_cases heq : a0 = k
    · rw [heq] at hle ⊢
      rcases hc.1 with hgt | h1
      · have hm : d6WeylDim (k, 0, 0, 0, 0, 0) ≤ d6WeylDim (k, a1, a2, a3, a4, a5) :=
          part2 _ _ ⟨Nat.le_refl _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
        omega
      · exact check1_sound k 4 a1 a2 a3 a4 a5 h1 ha1 ha2 ha3 ha4 ha5 hle
    · exact ih hc.2 (by omega)

private theorem mem_smallDims_of_le (a : D6Weight) (hle : d6WeylDim a ≤ 134805) :
    d6WeylDim a ∈ smallDims := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5⟩
  have h0 : a0 < 9 := match Nat.lt_or_ge a0 9 with
    | Or.inl h => h
    | Or.inr hge =>
      have hm : d6WeylDim (9, 0, 0, 0, 0, 0) ≤ d6WeylDim (a0, a1, a2, a3, a4, a5) :=
        part2 _ _ ⟨hge, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      have hv : 134805 < d6WeylDim (9, 0, 0, 0, 0, 0) := by decide
      by omega
  have h1 : a1 < 4 := match Nat.lt_or_ge a1 4 with
    | Or.inl h => h
    | Or.inr hge =>
      have hm : d6WeylDim (0, 4, 0, 0, 0, 0) ≤ d6WeylDim (a0, a1, a2, a3, a4, a5) :=
        part2 _ _ ⟨Nat.zero_le _, hge, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      have hv : 134805 < d6WeylDim (0, 4, 0, 0, 0, 0) := by decide
      by omega
  have h2 : a2 < 3 := match Nat.lt_or_ge a2 3 with
    | Or.inl h => h
    | Or.inr hge =>
      have hm : d6WeylDim (0, 0, 3, 0, 0, 0) ≤ d6WeylDim (a0, a1, a2, a3, a4, a5) :=
        part2 _ _ ⟨Nat.zero_le _, Nat.zero_le _, hge, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      have hv : 134805 < d6WeylDim (0, 0, 3, 0, 0, 0) := by decide
      by omega
  have h3 : a3 < 3 := match Nat.lt_or_ge a3 3 with
    | Or.inl h => h
    | Or.inr hge =>
      have hm : d6WeylDim (0, 0, 0, 3, 0, 0) ≤ d6WeylDim (a0, a1, a2, a3, a4, a5) :=
        part2 _ _ ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hge, Nat.zero_le _, Nat.zero_le _⟩
      have hv : 134805 < d6WeylDim (0, 0, 0, 3, 0, 0) := by decide
      by omega
  have h4 : a4 < 5 := match Nat.lt_or_ge a4 5 with
    | Or.inl h => h
    | Or.inr hge =>
      have hm : d6WeylDim (0, 0, 0, 0, 5, 0) ≤ d6WeylDim (a0, a1, a2, a3, a4, a5) :=
        part2 _ _ ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hge, Nat.zero_le _⟩
      have hv : 134805 < d6WeylDim (0, 0, 0, 0, 5, 0) := by decide
      by omega
  have h5 : a5 < 5 := match Nat.lt_or_ge a5 5 with
    | Or.inl h => h
    | Or.inr hge =>
      have hm : d6WeylDim (0, 0, 0, 0, 0, 5) ≤ d6WeylDim (a0, a1, a2, a3, a4, a5) :=
        part2 _ _ ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hge⟩
      have hv : 134805 < d6WeylDim (0, 0, 0, 0, 0, 5) := by decide
      by omega
  exact check0_sound 9 a0 a1 a2 a3 a4 a5 check0_ok h0 h1 h2 h3 h4 h5 hle

private theorem part3 (a : D6Weight) : d6WeylDim a ≠ 134805 := by
  intro heq
  have hmem := mem_smallDims_of_le a (by omega)
  rw [heq] at hmem
  exact absurd hmem (by decide)

private theorem part4 (a b : D6Weight) : d6WeylDim a + d6WeylDim b ≠ 134805 := by
  intro heq
  have ha := mem_smallDims_of_le a (by omega)
  have hb := mem_smallDims_of_le b (by omega)
  have hno : smallDims.all (fun x => smallDims.all (fun y => x + y != 134805)) = true := by decide
  have hx := List.all_eq_true.mp hno (d6WeylDim a) ha
  have hy := List.all_eq_true.mp hx (d6WeylDim b) hb
  simp [heq] at hy

private theorem part5 (a : D6Weight) :
    d6WeylDim a ≠ 44 ∧ d6WeylDim a ≠ 99 ∧ d6WeylDim a ≠ 891 ∧ d6WeylDim a ≠ 945 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro heq; have hmem := mem_smallDims_of_le a (by omega); rw [heq] at hmem; exact absurd hmem (by decide))

end OMA.S_mo_320325.Proof

theorem OMA.solution : type_of% @OMA.S_mo_320325.main := by
  open OMA.S_mo_320325 OMA.S_mo_320325.Proof in
  exact ⟨part1, part2, part3, part4, part5, by decide, by decide, by decide⟩
