import OMAStatements.S_mo_484466

open OMA.S_mo_484466

private lemma finSum_congr (m : Nat) (f g : Nat → Int) (h : ∀ j, j < m → f j = g j) :
    finSum m f = finSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

private lemma finSum_zero (m : Nat) (f : Nat → Int) (h : ∀ j, j < m → f j = 0) :
    finSum m f = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]
    rfl

private lemma finSum_add (m : Nat) (f g : Nat → Int) :
    finSum m (fun j => f j + g j) = finSum m f + finSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, ih]
    omega

private lemma finSum_mul_left (m : Nat) (c : Int) (f : Nat → Int) :
    c * finSum m f = finSum m (fun j => c * f j) := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, Int.mul_add, ih]

private lemma finSum_mul_right (m : Nat) (f : Nat → Int) (c : Int) :
    finSum m f * c = finSum m (fun j => f j * c) := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, Int.add_mul, ih]

private lemma finSum_succ_left (m : Nat) (f : Nat → Int) :
    finSum (m + 1) f = f 0 + finSum m (fun j => f (j + 1)) := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    rw [finSum, ih, finSum]
    omega

private lemma finSum_rev (k : Nat) (f : Nat → Int) :
    finSum (k + 1) (fun j => f (k - j)) = finSum (k + 1) f := by
  induction k generalizing f with
  | zero => simp [finSum]
  | succ k ih =>
    rw [finSum_succ_left]
    simp only [Nat.sub_zero]
    have hsub : finSum (k + 1) (fun j => f (k + 1 - (j + 1))) = finSum (k + 1) (fun j => f (k - j)) := by
      apply finSum_congr
      intro j _
      rw [Nat.succ_sub_succ]
    rw [hsub, ih]
    simp only [finSum]
    omega

private lemma finSum_cauchy_assoc (k : Nat) (F : Nat → Nat → Nat → Int) :
    finSum (k + 1) (fun i => finSum (i + 1) (fun j => F j (i - j) (k - i))) =
    finSum (k + 1) (fun j => finSum (k - j + 1) (fun r => F j r (k - j - r))) := by
  induction k generalizing F with
  | zero => simp [finSum]
  | succ k ih =>
    -- Split LHS at i = k + 1, split RHS at r = k + 1 - j
    rw [finSum]
    -- On LHS, the first term is ∑_{i=0}^k ∑_{j=0}^i F j (i - j) (k + 1 - i)
    -- Apply ih to F' j r s = F j r (s + 1)
    have hlhs : finSum (k + 1) (fun i => finSum (i + 1) (fun j => F j (i - j) (k + 1 - i))) =
        finSum (k + 1) (fun j => finSum (k - j + 1) (fun r => F j r (k - j - r + 1))) := by
      have h1 : finSum (k + 1) (fun i => finSum (i + 1) (fun j => F j (i - j) (k + 1 - i))) =
          finSum (k + 1) (fun i => finSum (i + 1) (fun j => F j (i - j) (k - i + 1))) := by
        apply finSum_congr
        intro i hi
        apply finSum_congr
        intro j _
        have : k + 1 - i = k - i + 1 := by omega
        rw [this]
      rw [h1]
      exact ih (fun j r s => F j r (s + 1))
    rw [hlhs]
    -- On LHS second term: finSum (k + 2) (fun j => F j (k + 1 - j) 0)
    have hlast : finSum (k + 1 + 1) (fun j => F j (k + 1 - j) (k + 1 - (k + 1))) =
        finSum (k + 1) (fun j => F j (k + 1 - j) 0) + F (k + 1) 0 0 := by
      simp only [Nat.sub_self, finSum]
    rw [hlast]
    -- On RHS: split at j = k + 1
    have hrhs_last : finSum (k + 1 - (k + 1) + 1) (fun r => F (k + 1) r (k + 1 - (k + 1) - r)) =
        F (k + 1) 0 0 := by
      simp [finSum]
    have hrhs :
        finSum (k + 1 + 1) (fun j => finSum (k + 1 - j + 1) (fun r => F j r (k + 1 - j - r))) =
        finSum (k + 1) (fun j => finSum (k + 1 - j + 1) (fun r => F j r (k + 1 - j - r))) +
          F (k + 1) 0 0 := by
      rw [finSum, hrhs_last]
    rw [hrhs]
    -- Combine the two finSum (k + 1) terms on LHS
    have hcomb :
        finSum (k + 1) (fun j => finSum (k - j + 1) (fun r => F j r (k - j - r + 1))) +
        finSum (k + 1) (fun j => F j (k + 1 - j) 0) =
        finSum (k + 1) (fun j => finSum (k + 1 - j + 1) (fun r => F j r (k + 1 - j - r))) := by
      rw [← finSum_add]
      apply finSum_congr
      intro j hj
      have hkj : k + 1 - j = k - j + 1 := by omega
      rw [hkj]
      have hsub1 : finSum (k - j + 1) (fun r => F j r (k - j + 1 - r)) =
          finSum (k - j + 1) (fun r => F j r (k - j - r + 1)) := by
        apply finSum_congr
        intro r hr
        have : k - j + 1 - r = k - j - r + 1 := by omega
        rw [this]
      symm
      rw [finSum, hsub1, Nat.sub_self]
    omega

private lemma kawasakiEmbed_mul {n : Nat} (L : KawasakiScale n) (u v : CohVec n) :
    kawasakiEmbed L (kawasakiMul L u v) = truncMul (kawasakiEmbed L u) (kawasakiEmbed L v) := by
  funext k
  simp only [kawasakiEmbed, kawasakiMul, truncMul, finSum_mul_left]
  apply finSum_congr
  intro j hj
  have hjk : j ≤ k.val := Nat.le_of_lt_succ hj
  simp only [dif_pos hjk]
  have hdvd : L.scale k.val ∣ L.scale j * L.scale (k.val - j) := by
    have hadd : j + (k.val - j) = k.val := Nat.add_sub_of_le hjk
    have hle : j + (k.val - j) ≤ n := by omega
    have h := L.scale_dvd j (k.val - j) hle
    rwa [hadd] at h
  have hnat : L.scale k.val * ((L.scale j * L.scale (k.val - j)) / L.scale k.val) =
      L.scale j * L.scale (k.val - j) := Nat.mul_div_cancel' hdvd
  have hint : Int.ofNat (L.scale k.val) *
      Int.ofNat ((L.scale j * L.scale (k.val - j)) / L.scale k.val) =
      Int.ofNat (L.scale j) * Int.ofNat (L.scale (k.val - j)) := by
    change Int.ofNat (L.scale k.val * ((L.scale j * L.scale (k.val - j)) / L.scale k.val)) =
      Int.ofNat (L.scale j * L.scale (k.val - j))
    rw [hnat]
  rw [← Int.mul_assoc, ← Int.mul_assoc, hint]
  -- Now both sides are products of 4 Ints: l_j * l_{k-j} * u_j * v_{k-j} vs (l_j * u_j) * (l_{k-j} * v_{k-j})
  simp only [Int.mul_assoc]
  rw [Int.mul_left_comm (Int.ofNat (L.scale (k.val - j))) (u ⟨j, Nat.lt_of_le_of_lt hjk k.isLt⟩)]

private lemma kawasakiEmbed_inj {n : Nat} (L : KawasakiScale n) (u v : CohVec n)
    (h : kawasakiEmbed L u = kawasakiEmbed L v) : u = v := by
  funext k
  have hk := congrFun h k
  simp only [kawasakiEmbed] at hk
  have hpos : 0 < L.scale k.val := L.scale_pos k.val (Nat.le_of_lt_succ k.isLt)
  have hne : Int.ofNat (L.scale k.val) ≠ 0 :=
    fun h0 => Nat.ne_of_gt hpos (Int.ofNat.inj h0)
  exact Int.eq_of_mul_eq_mul_left hne hk

private lemma kawasakiEmbed_one {n : Nat} (L : KawasakiScale n) :
    kawasakiEmbed L (vecOne n) = vecOne n := by
  funext k
  simp only [kawasakiEmbed, vecOne]
  by_cases h0 : k.val = 0
  · simp [h0, L.scale_zero]
  · simp [h0]

private lemma kawasakiEmbed_add {n : Nat} (L : KawasakiScale n) (u v : CohVec n) :
    kawasakiEmbed L (vecAdd u v) = vecAdd (kawasakiEmbed L u) (kawasakiEmbed L v) := by
  funext k
  simp only [kawasakiEmbed, vecAdd, Int.mul_add]

private lemma truncMul_comm {n : Nat} (u v : CohVec n) :
    truncMul u v = truncMul v u := by
  funext k
  simp only [truncMul]
  rw [← finSum_rev k.val]
  apply finSum_congr
  intro j hj
  have hjk : j ≤ k.val := Nat.le_of_lt_succ hj
  have hkj : k.val - j ≤ k.val := Nat.sub_le k.val j
  simp only [dif_pos hjk, dif_pos hkj]
  have hsub : k.val - (k.val - j) = j := Nat.sub_sub_self hjk
  rw [Int.mul_comm]
  congr 1
  congr 1
  exact Fin.ext hsub

private lemma truncMul_one {n : Nat} (u : CohVec n) :
    truncMul (vecOne n) u = u := by
  funext k
  simp only [truncMul]
  rw [finSum_succ_left]
  have h0 : 0 ≤ k.val := Nat.zero_le _
  simp only [dif_pos h0, vecOne, ite_true, Int.one_mul, Nat.sub_zero]
  have hrest : finSum k.val (fun j =>
      if hj : j + 1 ≤ k.val then
        (if j + 1 = 0 then (1 : Int) else 0) *
          u ⟨k.val - (j + 1), Nat.lt_of_le_of_lt (Nat.sub_le k.val (j + 1)) k.isLt⟩
      else 0) = 0 := by
    apply finSum_zero
    intro j _
    by_cases hj : j + 1 ≤ k.val
    · simp [hj]
    · simp [hj]
  rw [hrest, Int.add_zero]

private lemma truncMul_add {n : Nat} (u v w : CohVec n) :
    truncMul u (vecAdd v w) = vecAdd (truncMul u v) (truncMul u w) := by
  funext k
  simp only [truncMul, vecAdd, ← finSum_add]
  apply finSum_congr
  intro j hj
  have hjk : j ≤ k.val := Nat.le_of_lt_succ hj
  simp only [dif_pos hjk, Int.mul_add]

private lemma truncMul_assoc {n : Nat} (u v w : CohVec n) :
    truncMul (truncMul u v) w = truncMul u (truncMul v w) := by
  funext k
  simp only [truncMul]
  have hlhs :
      finSum (k.val + 1) (fun i =>
        if hi : i ≤ k.val then
          finSum (i + 1) (fun j =>
            if hj : j ≤ i then
              u ⟨j, Nat.lt_of_le_of_lt hj (Nat.lt_of_le_of_lt hi k.isLt)⟩ *
              v ⟨i - j, Nat.lt_of_le_of_lt (Nat.sub_le i j) (Nat.lt_of_le_of_lt hi k.isLt)⟩
            else 0) *
          w ⟨k.val - i, Nat.lt_of_le_of_lt (Nat.sub_le k.val i) k.isLt⟩
        else 0) =
      finSum (k.val + 1) (fun i =>
        finSum (i + 1) (fun j =>
          if h : j ≤ n ∧ i - j ≤ n ∧ k.val - i ≤ n then
            u ⟨j, Nat.lt_succ_of_le h.1⟩ *
            v ⟨i - j, Nat.lt_succ_of_le h.2.1⟩ *
            w ⟨k.val - i, Nat.lt_succ_of_le h.2.2⟩
          else 0)) := by
    apply finSum_congr
    intro i hi
    have hik : i ≤ k.val := Nat.le_of_lt_succ hi
    simp only [dif_pos hik, finSum_mul_right]
    apply finSum_congr
    intro j hj
    have hji : j ≤ i := Nat.le_of_lt_succ hj
    have hcond : j ≤ n ∧ i - j ≤ n ∧ k.val - i ≤ n := by omega
    simp only [dif_pos hji, dif_pos hcond]
  have hrhs :
      finSum (k.val + 1) (fun j =>
        if hj : j ≤ k.val then
          u ⟨j, Nat.lt_of_le_of_lt hj k.isLt⟩ *
          finSum (k.val - j + 1) (fun r =>
            if hr : r ≤ k.val - j then
              v ⟨r, Nat.lt_of_le_of_lt hr (Nat.lt_of_le_of_lt (Nat.sub_le k.val j) k.isLt)⟩ *
              w ⟨k.val - j - r, Nat.lt_of_le_of_lt (Nat.sub_le (k.val - j) r)
                (Nat.lt_of_le_of_lt (Nat.sub_le k.val j) k.isLt)⟩
            else 0)
        else 0) =
      finSum (k.val + 1) (fun j =>
        finSum (k.val - j + 1) (fun r =>
          if h : j ≤ n ∧ r ≤ n ∧ k.val - j - r ≤ n then
            u ⟨j, Nat.lt_succ_of_le h.1⟩ *
            v ⟨r, Nat.lt_succ_of_le h.2.1⟩ *
            w ⟨k.val - j - r, Nat.lt_succ_of_le h.2.2⟩
          else 0)) := by
    apply finSum_congr
    intro j hj
    have hjk : j ≤ k.val := Nat.le_of_lt_succ hj
    simp only [dif_pos hjk, finSum_mul_left]
    apply finSum_congr
    intro r hr
    have hrkj : r ≤ k.val - j := Nat.le_of_lt_succ hr
    have hcond : j ≤ n ∧ r ≤ n ∧ k.val - j - r ≤ n := by omega
    simp only [dif_pos hrkj, dif_pos hcond, Int.mul_assoc]
  rw [hlhs, hrhs]
  exact finSum_cauchy_assoc k.val (fun a b c =>
    if h : a ≤ n ∧ b ≤ n ∧ c ≤ n then
      u ⟨a, Nat.lt_succ_of_le h.1⟩ * v ⟨b, Nat.lt_succ_of_le h.2.1⟩ * w ⟨c, Nat.lt_succ_of_le h.2.2⟩
    else 0)

private lemma chernShift_vecBasis_lt {n : Nat} (c : Fin (n + 1) → Int) (k : Nat) (hk : k < n) :
    chernShift c (vecBasis n ⟨k, Nat.lt_succ_of_lt hk⟩) = vecBasis n ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
  funext i
  simp only [chernShift, vecBasis]
  have hkn : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨k, Nat.lt_succ_of_lt hk⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  simp only [if_neg hkn, Int.mul_zero, Int.sub_zero]
  by_cases hi0 : i.val = 0
  · simp only [dif_pos hi0]
    have hne : i ≠ ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    simp [hne]
  · simp only [dif_neg hi0]
    by_cases hik : i = ⟨k + 1, Nat.succ_lt_succ hk⟩
    · subst hik
      simp
    · have hne : (⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hi0) Nat.zero_lt_one) i.isLt⟩ : Fin (n + 1)) ≠
          ⟨k, Nat.lt_succ_of_lt hk⟩ := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        apply hik
        exact Fin.ext (by simp; omega)
      simp [hik, hne]

private lemma iterShift_vecOne {n : Nat} (c : Fin (n + 1) → Int) (k : Fin (n + 1)) :
    iterShift c k.val (vecOne n) = vecBasis n k := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    funext i
    simp only [iterShift, vecOne, vecBasis]
    by_cases hi : i.val = 0
    · have : i = ⟨0, hk⟩ := Fin.ext hi
      simp [hi, this]
    · have hne : i ≠ ⟨0, hk⟩ := fun h => hi (congrArg Fin.val h)
      simp only [hi, ite_false]
      rw [if_neg hne]
  | succ k ih =>
    simp only [iterShift]
    rw [ih (Nat.lt_of_succ_lt hk)]
    exact chernShift_vecBasis_lt c k (Nat.lt_of_succ_lt_succ hk)

private def mkPlaneScale (a b : Nat) (ha : 0 < a) (hb : 0 < b) : KawasakiScale 2 where
  scale := fun k => if k = 0 then 1 else a * b
  scale_zero := rfl
  scale_pos := by
    intro k _
    by_cases h0 : k = 0
    · simp [h0]
    · simp [h0, Nat.mul_pos ha hb]
  scale_dvd := by
    intro j k hjk
    by_cases hj : j = 0
    · subst hj; simp
    · by_cases hk : k = 0
      · subst hk; simp
      · have hne : j + k ≠ 0 := by omega
        simp only [if_neg hj, if_neg hk, if_neg hne]
        exact Nat.dvd_mul_right _ _

theorem OMA.solution : type_of% @OMA.S_mo_484466.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n L u v w
    refine ⟨kawasakiEmbed_mul L u v, kawasakiEmbed_inj L u v, ?_, ?_, ?_, ?_⟩
    · apply kawasakiEmbed_inj L
      rw [kawasakiEmbed_mul, kawasakiEmbed_mul, kawasakiEmbed_mul, kawasakiEmbed_mul]
      exact truncMul_assoc _ _ _
    · apply kawasakiEmbed_inj L
      rw [kawasakiEmbed_mul, kawasakiEmbed_mul]
      exact truncMul_comm _ _
    · apply kawasakiEmbed_inj L
      rw [kawasakiEmbed_mul, kawasakiEmbed_one]
      exact truncMul_one _
    · apply kawasakiEmbed_inj L
      rw [kawasakiEmbed_mul, kawasakiEmbed_add, kawasakiEmbed_add,
        kawasakiEmbed_mul, kawasakiEmbed_mul]
      exact truncMul_add _ _ _
  · intro n c
    refine ⟨iterShift_vecOne c, ?_⟩
    intro i
    simp only [iterShift]
    rw [iterShift_vecOne c ⟨n, Nat.lt_succ_self n⟩]
    simp only [chernShift, vecBasis, ite_true, Int.mul_one]
    by_cases hi0 : i.val = 0
    · simp only [dif_pos hi0]
      omega
    · simp only [dif_neg hi0]
      have hne : (⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hi0) Nat.zero_lt_one) i.isLt⟩ : Fin (n + 1)) ≠
          ⟨n, Nat.lt_succ_self n⟩ := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      simp only [if_neg hne]
      omega
  · intro a b ha hb
    refine ⟨mkPlaneScale a b ha hb, rfl, rfl, ?_⟩
    have hab : 0 < a * b := Nat.mul_pos ha hb
    simp [kawasakiMul, mkPlaneScale, finSum, vecBasis, Nat.mul_div_cancel_left _ hab]
  · refine ⟨mkPlaneScale 2 3 (by omega) (by omega), ?_, ?_, ?_⟩
    · rfl
    · intro u v hu0 hv0
      refine ⟨u ⟨1, by omega⟩ * v ⟨1, by omega⟩, ?_⟩
      change u 0 = 0 at hu0
      change v 0 = 0 at hv0
      simp [kawasakiMul, mkPlaneScale, finSum, hu0, hv0, Int.mul_assoc]
    · rfl
