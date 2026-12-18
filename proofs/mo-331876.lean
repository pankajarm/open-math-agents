import OMAStatements.S_mo_331876

namespace OMA.S_mo_331876

/-! ### Basic `FieldData` and vector helpers -/

private lemma fd_add_zero (F : FieldData) (a : F.Carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private lemma fd_mul_zero (F : FieldData) (a : F.Carrier) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, fd_add_zero]
  have h2 := congrArg (fun z => F.add z (F.neg (F.mul a F.zero))) h
  rw [F.add_assoc, F.add_neg, fd_add_zero, F.add_neg] at h2
  exact h2

private lemma fd_mul_one (F : FieldData) (a : F.Carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private def stdBasis (F : FieldData) {n : Nat} (j : Fin n) : Fin n → F.Carrier :=
  fun t => if t = j then F.one else F.zero

private lemma finLinComb_apply (F : FieldData) {n k : Nat}
    (c : Fin k → F.Carrier) (B : Fin k → (Fin n → F.Carrier)) (t : Fin n)
    (h0 : ∀ i : Fin k, B i t = F.zero) : finLinComb F c B t = F.zero := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [finLinComb, vecAdd, vecSmul]
    rw [ih (fun i => c i.castSucc) (fun i => B i.castSucc) (fun i => h0 i.castSucc),
        h0 ⟨m, Nat.lt_succ_self m⟩, fd_mul_zero, F.zero_add]

private lemma finLinComb_single (F : FieldData) {n k : Nat}
    (c : Fin k → F.Carrier) (B : Fin k → (Fin n → F.Carrier)) (t : Fin n) (i0 : Fin k)
    (h1 : B i0 t = F.one) (h0 : ∀ i : Fin k, i ≠ i0 → B i t = F.zero) :
    finLinComb F c B t = c i0 := by
  induction k with
  | zero => exact Fin.elim0 i0
  | succ m ih =>
    simp only [finLinComb, vecAdd, vecSmul]
    by_cases hlast : i0.val = m
    · have hi0 : i0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
      subst hi0
      rw [finLinComb_apply F _ _ t (fun i => h0 i.castSucc (fun heq => by
            have := congrArg Fin.val heq; dsimp at this; omega)),
          F.zero_add, h1, fd_mul_one]
    · have hlt : i0.val < m := by omega
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ i0 := fun heq => hlast (congrArg Fin.val heq).symm
      rw [h0 ⟨m, Nat.lt_succ_self m⟩ hne, fd_mul_zero, fd_add_zero]
      exact ih (fun i => c i.castSucc) (fun i => B i.castSucc) ⟨i0.val, hlt⟩ h1
        (fun i hi => h0 i.castSucc (fun heq => hi (Fin.ext (by have := congrArg Fin.val heq; dsimp at this ⊢; exact this))))

/-! ### `hookN` iteration and `HookSYT` properties -/

private lemma iterN_hookN_pos (F : FieldData) (a b r : Nat) (hr : 1 ≤ r)
    (v : Fin (a + b) → F.Carrier) (t : Fin (a + b)) :
    iterN (hookN F a b) r v t =
      if h : t.val + r < a then v ⟨t.val + r, Nat.lt_of_lt_of_le h (Nat.le_add_right a b)⟩
      else F.zero := by
  induction r generalizing t with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero =>
      simp only [iterN, hookN]
    | succ r'' =>
      rw [iterN, hookN]
      by_cases h1 : t.val + 1 < a
      · rw [dif_pos h1, ih (by omega) ⟨t.val + 1, Nat.lt_of_lt_of_le h1 (Nat.le_add_right a b)⟩]
        by_cases h2 : t.val + (r'' + 2) < a
        · have h2' : (⟨t.val + 1, Nat.lt_of_lt_of_le h1 (Nat.le_add_right a b)⟩ : Fin (a + b)).val + (r'' + 1) < a := by
            dsimp; omega
          rw [dif_pos h2', dif_pos h2]
          congr 1; exact Fin.ext (by dsimp; omega)
        · have h2' : ¬ (⟨t.val + 1, Nat.lt_of_lt_of_le h1 (Nat.le_add_right a b)⟩ : Fin (a + b)).val + (r'' + 1) < a := by
            dsimp; omega
          rw [dif_neg h2', dif_neg h2]
      · have h2 : ¬ t.val + (r'' + 2) < a := by omega
        rw [dif_neg h1, dif_neg h2]

private lemma iterN_hookN_mem (F : FieldData) {a b : Nat}
    (fl : CompleteSpringerFlag F (hookN F a b)) (m s : Nat) (hm : m ≤ a + b) (hs : s ≤ m)
    (v : Fin (a + b) → F.Carrier) (hv : (fl.space ⟨m, Nat.lt_succ_of_le hm⟩).mem v) :
    (fl.space ⟨m - s, Nat.lt_succ_of_le (by omega)⟩).mem (iterN (hookN F a b) s v) := by
  induction s with
  | zero => exact hv
  | succ s' ih =>
    simp only [iterN]
    have hprev := ih (by omega)
    have hlt : m - (s' + 1) < a + b := by omega
    have hstep := fl.n_stable (m - (s' + 1)) hlt (iterN (hookN F a b) s' v)
    have heq : (⟨m - (s' + 1) + 1, Nat.succ_lt_succ hlt⟩ : Fin (a + b + 1)) =
        ⟨m - s', Nat.lt_succ_of_le (by omega)⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at hstep
    exact hstep hprev

private lemma flag_mono_le (F : FieldData) {n : Nat} {N : (Fin n → F.Carrier) → (Fin n → F.Carrier)}
    (fl : CompleteSpringerFlag F N) {k1 k2 : Nat} (h12 : k1 ≤ k2) (h2 : k2 ≤ n)
    {v : Fin n → F.Carrier} (hv : (fl.space ⟨k1, Nat.lt_succ_of_le (Nat.le_trans h12 h2)⟩).mem v) :
    (fl.space ⟨k2, Nat.lt_succ_of_le h2⟩).mem v := by
  induction k2 with
  | zero =>
    have hk : k1 = 0 := by omega
    subst hk; exact hv
  | succ k2' ih =>
    by_cases h : k1 = k2' + 1
    · subst h; exact hv
    · exact fl.mono k2' (by omega) v (ih (by omega) (by omega) hv)

private lemma hookSYT_rc_le {a b : Nat} (T : HookSYT a b) (m : Nat) (hm : m ≤ a + b) :
    T.rowCount ⟨m, Nat.lt_succ_of_le hm⟩ ≤ m := by
  induction m with
  | zero => rw [T.zero_val]; exact Nat.le_refl 0
  | succ m' ih =>
    have hprev := ih (Nat.le_of_succ_le hm)
    rcases T.step m' (by omega) with h | h <;> omega

private lemma hookSYT_mono {a b : Nat} (T : HookSYT a b) {m1 m2 : Nat}
    (h12 : m1 ≤ m2) (h2 : m2 ≤ a + b) :
    T.rowCount ⟨m1, Nat.lt_succ_of_le (Nat.le_trans h12 h2)⟩ ≤
    T.rowCount ⟨m2, Nat.lt_succ_of_le h2⟩ := by
  induction m2 with
  | zero =>
    have h1 : m1 = 0 := by omega
    subst h1; exact Nat.le_refl _
  | succ m2' ih =>
    by_cases h : m1 = m2' + 1
    · subst h; exact Nat.le_refl _
    · have := ih (by omega) (by omega)
      rcases T.step m2' (by omega) with hs | hs <;> omega

private lemma hookSYT_rc_le_a {a b : Nat} (T : HookSYT a b) (m : Nat) (hm : m ≤ a + b) :
    T.rowCount ⟨m, Nat.lt_succ_of_le hm⟩ ≤ a := by
  have htop := hookSYT_mono T hm (Nat.le_refl (a + b))
  rw [T.top_val] at htop
  exact htop

private lemma hookLastRow_bounds {a b : Nat} (ha : 1 ≤ a) (T : HookSYT a b) :
    ∃ hL : hookLastRow T ≤ a + b,
      a ≤ hookLastRow T ∧
      T.rowCount ⟨hookLastRow T, Nat.lt_succ_of_le hL⟩ = a := by
  have haux : ∀ k (hk : k ≤ a + b),
      T.rowCount ⟨k, Nat.lt_succ_of_le hk⟩ = a →
      ∃ hlt : hookLastRowAux T k ≤ k,
        T.rowCount ⟨hookLastRowAux T k, Nat.lt_succ_of_le (Nat.le_trans hlt hk)⟩ = a := by
    intro k
    induction k with
    | zero => intro _ h0; rw [T.zero_val] at h0; omega
    | succ k' ih =>
      intro hk hka
      rw [hookLastRowAux, dif_pos hk]
      by_cases hprev : T.rowCount ⟨k', Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ = a
      · rw [if_pos hprev]
        obtain ⟨hlt, heq⟩ := ih (Nat.le_of_succ_le hk) hprev
        exact ⟨Nat.le_succ_of_le hlt, heq⟩
      · rw [if_neg hprev]
        exact ⟨Nat.le_refl _, hka⟩
  obtain ⟨hlt, heq⟩ := haux (a + b) (Nat.le_refl _) T.top_val
  refine ⟨hlt, ?_, heq⟩
  have := hookSYT_rc_le T (hookLastRow T) hlt
  unfold hookLastRow at this ⊢
  omega

/-! ### Part 1: Faithfulness of hook component equations -/

private theorem part1 :
    ∀ (F : FieldData) (a b : Nat), 1 ≤ a → ∀ (T : HookSYT a b)
      (fl : CompleteSpringerFlag F (hookN F a b)),
      InHookStratum T fl → InHookComponent T fl := by
  intro F a b ha T fl ⟨hker, ⟨hL, v, hvL, hv_nz⟩⟩
  refine ⟨hker, ?_⟩
  intro r hr1 hra hsub w ⟨u, hu⟩
  have ha2 : 2 ≤ a := by omega
  have hva : v ⟨a - 1, by omega⟩ ≠ F.zero := by
    intro h0
    apply hv_nz
    funext t
    rw [iterN_hookN_pos F a b (a - 1) (by omega) v t]
    by_cases ht : t.val + (a - 1) < a
    · rw [dif_pos ht]
      have heq : (⟨t.val + (a - 1), Nat.lt_of_lt_of_le ht (Nat.le_add_right a b)⟩ : Fin (a + b)) =
          ⟨a - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact h0
    · rw [dif_neg ht]; rfl
  obtain ⟨_, hLge, _⟩ := hookLastRow_bounds ha T
  -- Strong induction: for all k ≤ a - r, all j < k satisfy stdBasis F j ∈ F_{L - r}
  have hbasis_strong : ∀ k (hk : k ≤ a - r), ∀ j (hj : j < k),
      (fl.space ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩).mem (stdBasis F ⟨j, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k' ih =>
      intro hk j hj
      by_cases hjlt : j < k'
      · exact ih (by omega) j hjlt
      · have hjeq : j = k' := by omega
        subst j
        have hs_pos : 1 ≤ a - 1 - k' := by omega
        have hvs := iterN_hookN_mem F fl (hookLastRow T) (a - 1 - k') hL (by omega) v hvL
        have hvs' := flag_mono_le F fl (k1 := hookLastRow T - (a - 1 - k')) (k2 := hookLastRow T - r)
          (by omega) hsub hvs
        -- Zero out coordinates < k' one by one
        have hzero_below : ∀ m (hm : m ≤ k'),
            (fl.space ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩).mem
              (fun t : Fin (a + b) =>
                if t.val < m then F.zero else iterN (hookN F a b) (a - 1 - k') v t) := by
          intro m
          induction m with
          | zero =>
            intro _
            have : (fun t : Fin (a + b) =>
                if t.val < 0 then F.zero else iterN (hookN F a b) (a - 1 - k') v t) =
                iterN (hookN F a b) (a - 1 - k') v := by
              funext t; simp
            rw [this]; exact hvs'
          | succ m' ihm =>
            intro hm
            have hprev := ihm (by omega)
            have hem := ih (by omega) m' (by omega)
            have hcoeff := (fl.space ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩).smul_mem
              (F.neg (iterN (hookN F a b) (a - 1 - k') v ⟨m', by omega⟩)) hem
            have hadd := (fl.space ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩).add_mem hprev hcoeff
            have heq : vecAdd F
                (fun t : Fin (a + b) =>
                  if t.val < m' then F.zero else iterN (hookN F a b) (a - 1 - k') v t)
                (vecSmul F (F.neg (iterN (hookN F a b) (a - 1 - k') v ⟨m', by omega⟩))
                  (stdBasis F ⟨m', by omega⟩)) =
                (fun t : Fin (a + b) =>
                  if t.val < m' + 1 then F.zero else iterN (hookN F a b) (a - 1 - k') v t) := by
              funext t
              simp only [vecAdd, vecSmul, stdBasis]
              by_cases htm : t.val < m'
              · have hne : t ≠ ⟨m', by omega⟩ := fun h => by rw [h] at htm; dsimp at htm; omega
                have htm1 : t.val < m' + 1 := by omega
                rw [if_pos htm, if_neg hne, if_pos htm1, fd_mul_zero, F.zero_add]
              · by_cases hteq : t.val = m'
                · have htfin : t = ⟨m', by omega⟩ := Fin.ext hteq
                  have htm1 : t.val < m' + 1 := by omega
                  rw [if_neg htm, if_pos htfin, if_pos htm1, fd_mul_one, htfin, F.add_neg]
                · have hne : t ≠ ⟨m', by omega⟩ := fun h => hteq (congrArg Fin.val h)
                  have htm1 : ¬ t.val < m' + 1 := by omega
                  rw [if_neg htm, if_neg hne, if_neg htm1, fd_mul_zero, fd_add_zero]
            rwa [heq] at hadd
        have hclean := hzero_below k' (Nat.le_refl k')
        have hsmul := (fl.space ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩).smul_mem
          (F.inv (v ⟨a - 1, by omega⟩)) hclean
        have heq_std : vecSmul F (F.inv (v ⟨a - 1, by omega⟩))
            (fun t : Fin (a + b) =>
              if t.val < k' then F.zero else iterN (hookN F a b) (a - 1 - k') v t) =
            stdBasis F ⟨k', by omega⟩ := by
          funext t
          simp only [vecSmul, stdBasis]
          by_cases hlt : t.val < k'
          · have hne : t ≠ ⟨k', by omega⟩ := fun h => by rw [h] at hlt; dsimp at hlt; omega
            rw [if_pos hlt, if_neg hne, fd_mul_zero]
          · rw [if_neg hlt, iterN_hookN_pos F a b (a - 1 - k') hs_pos v t]
            by_cases hta : t.val + (a - 1 - k') < a
            · rw [dif_pos hta]
              have hteq : t = ⟨k', by omega⟩ := Fin.ext (by dsimp; omega)
              rw [if_pos hteq]
              have hidx : (⟨t.val + (a - 1 - k'), Nat.lt_of_lt_of_le hta (Nat.le_add_right a b)⟩ : Fin (a + b)) =
                  ⟨a - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hidx, F.mul_comm, F.mul_inv _ hva]
            · rw [dif_neg hta, fd_mul_zero]
              have hne : t ≠ ⟨k', by omega⟩ := fun h => hta (by rw [h]; dsimp; omega)
              rw [if_neg hne]
        rwa [heq_std] at hsmul
  -- Every w = N^r u is supported on {0, ..., a - 1 - r}, hence in F_{L - r}
  have hbuild : ∀ m (hm : m ≤ a - r),
      (fl.space ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩).mem
        (fun t : Fin (a + b) => if t.val < m then w t else F.zero) := by
    intro m
    induction m with
    | zero =>
      intro _
      have : (fun t : Fin (a + b) => if t.val < 0 then w t else F.zero) = vecZero F (a + b) := by
        funext t; simp [vecZero]
      rw [this]; exact (fl.space _).zero_mem
    | succ m' ihm =>
      intro hm
      have hprev := ihm (by omega)
      have hbm := hbasis_strong (a - r) (Nat.le_refl _) m' (by omega)
      have hsmul := (fl.space ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩).smul_mem (w ⟨m', by omega⟩) hbm
      have hadd := (fl.space ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩).add_mem hprev hsmul
      have heq : vecAdd F (fun t : Fin (a + b) => if t.val < m' then w t else F.zero)
          (vecSmul F (w ⟨m', by omega⟩) (stdBasis F ⟨m', by omega⟩)) =
          (fun t : Fin (a + b) => if t.val < m' + 1 then w t else F.zero) := by
        funext t
        simp only [vecAdd, vecSmul, stdBasis]
        by_cases htm : t.val < m'
        · have hne : t ≠ ⟨m', by omega⟩ := fun h => by rw [h] at htm; dsimp at htm; omega
          have htm1 : t.val < m' + 1 := by omega
          rw [if_pos htm, if_neg hne, if_pos htm1, fd_mul_zero, fd_add_zero]
        · by_cases hteq : t.val = m'
          · have htfin : t = ⟨m', by omega⟩ := Fin.ext hteq
            have htm1 : t.val < m' + 1 := by omega
            rw [if_neg htm, if_pos htfin, if_pos htm1, fd_mul_one, F.zero_add, htfin]
          · have hne : t ≠ ⟨m', by omega⟩ := fun h => hteq (congrArg Fin.val h)
            have htm1 : ¬ t.val < m' + 1 := by omega
            rw [if_neg htm, if_neg hne, if_neg htm1, fd_mul_zero, F.zero_add]
      rwa [heq] at hadd
  have hw_eq : (fun t : Fin (a + b) => if t.val < a - r then w t else F.zero) = w := by
    funext t
    by_cases ht : t.val < a - r
    · rw [if_pos ht]
    · rw [if_neg ht, ← hu, iterN_hookN_pos F a b r hr1 u t, dif_neg (by omega)]
  rw [← hw_eq]
  exact hbuild (a - r) (Nat.le_refl _)

/-! ### Part 2: Exact combinatorial criterion for hook Springer fibers -/

private def hookMinSYT {a b : Nat} (T1 T2 : HookSYT a b) : HookSYT a b where
  rowCount m := min (T1.rowCount m) (T2.rowCount m)
  zero_val := by rw [T1.zero_val, T2.zero_val]; rfl
  top_val := by rw [T1.top_val, T2.top_val]; exact Nat.min_self a
  first_in_row ha := by rw [T1.first_in_row ha, T2.first_in_row ha]; rfl
  step m hm := by
    rcases T1.step m hm with h1 | h1 <;> rcases T2.step m hm with h2 | h2 <;>
      rw [h1, h2] <;> omega
  col_bound m hm := by
    have h1 := T1.col_bound m hm
    have h2 := T2.col_bound m hm
    omega

private def hookCoordFlag (F : FieldData) {a b : Nat} (T : HookSYT a b) :
    CompleteSpringerFlag F (hookN F a b) where
  space m := {
    mem := fun v =>
      (∀ t : Fin (a + b), t.val < a → T.rowCount m ≤ t.val → v t = F.zero) ∧
      (∀ t : Fin (a + b), a ≤ t.val → m.val - T.rowCount m ≤ t.val - a → v t = F.zero)
    zero_mem := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    add_mem := fun {_ _} ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ =>
      ⟨fun t hta hle => by simp only [vecAdd, hu1 t hta hle, hv1 t hta hle, F.zero_add],
       fun t hta hle => by simp only [vecAdd, hu2 t hta hle, hv2 t hta hle, F.zero_add]⟩
    smul_mem := fun c {_} ⟨hv1, hv2⟩ =>
      ⟨fun t hta hle => by simp only [vecSmul, hv1 t hta hle, fd_mul_zero],
       fun t hta hle => by simp only [vecSmul, hv2 t hta hle, fd_mul_zero]⟩
  }
  bot v hv := by
    funext t
    by_cases hta : t.val < a
    · exact hv.1 t hta (by rw [T.zero_val]; omega)
    · exact hv.2 t (by omega) (by rw [T.zero_val]; dsimp; omega)
  top v :=
    ⟨fun t hta hle => by rw [T.top_val] at hle; omega,
     fun t hta hle => by rw [T.top_val] at hle; dsimp at hle; omega⟩
  mono k hk v hv := by
    rcases T.step k hk with h | h
    · refine ⟨fun t hta hle => hv.1 t hta (by omega), fun t hta hle => hv.2 t hta (by dsimp at hle ⊢; omega)⟩
    · refine ⟨fun t hta hle => hv.1 t hta (by omega), fun t hta hle => hv.2 t hta (by dsimp at hle ⊢; omega)⟩
  n_stable k hk v hv := by
    have hstep := T.step k hk
    refine ⟨fun t hta hle => ?_, fun t hta _ => by simp only [hookN, dif_neg (by omega : ¬ t.val + 1 < a)]⟩
    simp only [hookN]
    by_cases h1 : t.val + 1 < a
    · rw [dif_pos h1]
      apply hv.1 ⟨t.val + 1, Nat.lt_of_lt_of_le h1 (Nat.le_add_right a b)⟩ h1
      dsimp
      rcases hstep with h | h <;> omega
    · rw [dif_neg h1]
  has_basis k hk := by
    let r := T.rowCount ⟨k, Nat.lt_succ_of_le hk⟩
    have hr_le_k : r ≤ k := hookSYT_rc_le T k hk
    have hr_le_a : r ≤ a := hookSYT_rc_le_a T k hk
    have hcol : k ≤ r + b := T.col_bound k hk
    let idx : Fin k → Fin (a + b) := fun i =>
      if h : i.val < r then ⟨i.val, by omega⟩
      else ⟨a + (i.val - r), by omega⟩
    have hidx_inj : ∀ i j : Fin k, idx i = idx j → i = j := by
      intro i j hij
      have hv := congrArg Fin.val hij
      simp only [idx] at hv
      by_cases hi : i.val < r <;> by_cases hj : j.val < r
      · rw [dif_pos hi, dif_pos hj] at hv; dsimp at hv; exact Fin.ext hv
      · rw [dif_pos hi, dif_neg hj] at hv; dsimp at hv; omega
      · rw [dif_neg hi, dif_pos hj] at hv; dsimp at hv; omega
      · rw [dif_neg hi, dif_neg hj] at hv; dsimp at hv; exact Fin.ext (by omega)
    let B : Fin k → (Fin (a + b) → F.Carrier) := fun i => stdBasis F (idx i)
    refine ⟨B, ?_, ?_⟩
    · intro c hc i
      have hi := congrFun hc (idx i)
      rw [finLinComb_single F c B (idx i) i (by simp [B, stdBasis])
          (fun j hj => by
            simp only [B, stdBasis]
            rw [if_neg (fun h => hj (hidx_inj j i h.symm))])] at hi
      exact hi
    · intro v
      constructor
      · intro ⟨hv1, hv2⟩
        refine ⟨fun i => v (idx i), ?_⟩
        funext t
        by_cases hta : t.val < a
        · by_cases htr : t.val < r
          · let i0 : Fin k := ⟨t.val, by omega⟩
            have hidx0 : idx i0 = t := by
              simp only [idx, i0, dif_pos htr]
            rw [finLinComb_single F _ B t i0 (by simp [B, stdBasis, hidx0])
                (fun j hj => by
                  simp only [B, stdBasis]
                  rw [if_neg (fun h => hj (hidx_inj j i0 (h.symm.trans hidx0.symm)))])]
            rw [hidx0]
          · rw [finLinComb_apply F _ B t (fun j => by
                simp only [B, stdBasis]
                rw [if_neg (fun h => by
                  have hv := congrArg Fin.val h
                  simp only [idx] at hv
                  by_cases hj : j.val < r
                  · rw [dif_pos hj] at hv; dsimp at hv; omega
                  · rw [dif_neg hj] at hv; dsimp at hv; omega)])]
            exact (hv1 t hta (by omega)).symm
        · by_cases htb : t.val - a < k - r
          · let i0 : Fin k := ⟨r + (t.val - a), by omega⟩
            have hidx0 : idx i0 = t := by
              simp only [idx, i0]
              have hnot : ¬ r + (t.val - a) < r := by omega
              rw [dif_neg hnot]
              exact Fin.ext (by dsimp; omega)
            rw [finLinComb_single F _ B t i0 (by simp [B, stdBasis, hidx0])
                (fun j hj => by
                  simp only [B, stdBasis]
                  rw [if_neg (fun h => hj (hidx_inj j i0 (h.symm.trans hidx0.symm)))])]
            rw [hidx0]
          · rw [finLinComb_apply F _ B t (fun j => by
                simp only [B, stdBasis]
                rw [if_neg (fun h => by
                  have hv := congrArg Fin.val h
                  simp only [idx] at hv
                  by_cases hj : j.val < r
                  · rw [dif_pos hj] at hv; dsimp at hv; omega
                  · rw [dif_neg hj] at hv; dsimp at hv; omega)])]
            exact (hv2 t (by omega) (by dsimp; omega)).symm
      · rintro ⟨c, rfl⟩
        refine ⟨fun t hta hle => ?_, fun t hta hle => ?_⟩
        · exact finLinComb_apply F c B t (fun j => by
            simp only [B, stdBasis]
            rw [if_neg (fun h => by
              have hv := congrArg Fin.val h
              simp only [idx] at hv
              by_cases hj : j.val < r
              · rw [dif_pos hj] at hv; dsimp at hv; omega
              · rw [dif_neg hj] at hv; dsimp at hv; omega)])
        · exact finLinComb_apply F c B t (fun j => by
            simp only [B, stdBasis]
            rw [if_neg (fun h => by
              have hv := congrArg Fin.val h
              simp only [idx] at hv
              by_cases hj : j.val < r
              · rw [dif_pos hj] at hv; dsimp at hv; omega
              · rw [dif_neg hj] at hv; dsimp at hv hle; omega)])

private theorem part2 :
    ∀ (F : FieldData) (a b : Nat), 1 ≤ a → ∀ (T1 T2 : HookSYT a b),
      (∃ fl : CompleteSpringerFlag F (hookN F a b),
        InHookComponent T1 fl ∧ InHookComponent T2 fl) ↔
      HookInterCrit T1 T2 := by
  intro F a b ha T1 T2
  constructor
  · rintro ⟨fl, ⟨hker1, him1⟩, ⟨hker2, him2⟩⟩
    intro r hr1 hra L hL
    let w : Fin (a + b) → F.Carrier := iterN (hookN F a b) r (stdBasis F ⟨a - 1, by omega⟩)
    have hw_im : InIm (hookN F a b) r w := ⟨stdBasis F ⟨a - 1, by omega⟩, rfl⟩
    have hw_mem : (fl.space ⟨L - r, Nat.lt_succ_of_le hL⟩).mem w := by
      by_cases h12 : hookLastRow T1 ≤ hookLastRow T2
      · have hLeq : L = hookLastRow T1 := Nat.min_eq_left h12
        have hsub : hookLastRow T1 - r ≤ a + b := by omega
        have hmem := him1 r hr1 hra hsub w hw_im
        have hfin : (⟨hookLastRow T1 - r, Nat.lt_succ_of_le hsub⟩ : Fin (a + b + 1)) =
            ⟨L - r, Nat.lt_succ_of_le hL⟩ := Fin.ext (by dsimp; omega)
        rwa [hfin] at hmem
      · have hLeq : L = hookLastRow T2 := Nat.min_eq_right (by omega)
        have hsub : hookLastRow T2 - r ≤ a + b := by omega
        have hmem := him2 r hr1 hra hsub w hw_im
        have hfin : (⟨hookLastRow T2 - r, Nat.lt_succ_of_le hsub⟩ : Fin (a + b + 1)) =
            ⟨L - r, Nat.lt_succ_of_le hL⟩ := Fin.ext (by dsimp; omega)
        rwa [hfin] at hmem
    have hker_bound : ∀ s, InKer (hookN F a b) s w → a ≤ r + s := by
      intro s hs
      by_cases hlt : r + s < a
      · exfalso
        have hval := congrFun hs ⟨a - 1 - r - s, by omega⟩
        simp only [w, vecZero] at hval
        have hiter : ∀ p q (u : Fin (a + b) → F.Carrier),
            iterN (hookN F a b) p (iterN (hookN F a b) q u) = iterN (hookN F a b) (p + q) u := by
          intro p q u
          induction p with
          | zero => simp [iterN]
          | succ p' ih => simp only [iterN, ih, Nat.succ_add]
        rw [hiter s r, iterN_hookN_pos F a b (s + r) (by omega)] at hval
        have hlt' : (⟨a - 1 - r - s, by omega⟩ : Fin (a + b)).val + (s + r) < a := by dsimp; omega
        rw [dif_pos hlt'] at hval
        have hidx : (⟨(⟨a - 1 - r - s, by omega⟩ : Fin (a + b)).val + (s + r),
            Nat.lt_of_lt_of_le hlt' (Nat.le_add_right a b)⟩ : Fin (a + b)) = ⟨a - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hval
        simp only [stdBasis, ite_true] at hval
        exact F.zero_ne_one hval.symm
      · omega
    have h1 := hker_bound _ (hker1 (L - r) hL w hw_mem)
    have h2 := hker_bound _ (hker2 (L - r) hL w hw_mem)
    omega
  · intro hcrit
    let Tmin := hookMinSYT T1 T2
    refine ⟨hookCoordFlag F Tmin, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro m hm v ⟨hv1, hv2⟩
        funext t
        by_cases hrc : T1.rowCount ⟨m, Nat.lt_succ_of_le hm⟩ = 0
        · rw [hrc, iterN]
          have hm0 : m = 0 := by
            by_cases hmpos : 0 < m
            · have := hookSYT_mono T1 (m1 := 1) (m2 := m) (by omega) hm
              rw [T1.first_in_row ha, hrc] at this; omega
            · omega
          subst hm0
          by_cases hta : t.val < a
          · exact hv1 t hta (by rw [Tmin.zero_val]; omega)
          · exact hv2 t (by omega) (by rw [Tmin.zero_val]; dsimp; omega)
        · rw [iterN_hookN_pos F a b _ (by omega)]
          by_cases ht : t.val + T1.rowCount ⟨m, Nat.lt_succ_of_le hm⟩ < a
          · rw [dif_pos ht]
            apply hv1 _ ht
            simp only [Tmin, hookMinSYT]; omega
          · rw [dif_neg ht]; rfl
      · intro r hr1 hra hsub w ⟨u, hu⟩
        have hLle : min (hookLastRow T1) (hookLastRow T2) ≤ hookLastRow T1 := Nat.min_le_left _ _
        have hLsub : min (hookLastRow T1) (hookLastRow T2) - r ≤ a + b := by omega
        have hc := hcrit r hr1 hra hLsub
        have hrc_ge := hookSYT_mono Tmin (m1 := min (hookLastRow T1) (hookLastRow T2) - r)
          (m2 := hookLastRow T1 - r) (by omega) hsub
        refine ⟨fun t hta hle => ?_, fun t hta _ => ?_⟩
        · rw [← hu, iterN_hookN_pos F a b r hr1 u t,
              dif_neg (by simp only [Tmin, hookMinSYT] at hrc_ge hle; omega)]
        · rw [← hu, iterN_hookN_pos F a b r hr1 u t, dif_neg (by omega)]
    · refine ⟨?_, ?_⟩
      · intro m hm v ⟨hv1, hv2⟩
        funext t
        by_cases hrc : T2.rowCount ⟨m, Nat.lt_succ_of_le hm⟩ = 0
        · rw [hrc, iterN]
          have hm0 : m = 0 := by
            by_cases hmpos : 0 < m
            · have := hookSYT_mono T2 (m1 := 1) (m2 := m) (by omega) hm
              rw [T2.first_in_row ha, hrc] at this; omega
            · omega
          subst hm0
          by_cases hta : t.val < a
          · exact hv1 t hta (by rw [Tmin.zero_val]; omega)
          · exact hv2 t (by omega) (by rw [Tmin.zero_val]; dsimp; omega)
        · rw [iterN_hookN_pos F a b _ (by omega)]
          by_cases ht : t.val + T2.rowCount ⟨m, Nat.lt_succ_of_le hm⟩ < a
          · rw [dif_pos ht]
            apply hv1 _ ht
            simp only [Tmin, hookMinSYT]; omega
          · rw [dif_neg ht]; rfl
      · intro r hr1 hra hsub w ⟨u, hu⟩
        have hLle : min (hookLastRow T1) (hookLastRow T2) ≤ hookLastRow T2 := Nat.min_le_right _ _
        have hLsub : min (hookLastRow T1) (hookLastRow T2) - r ≤ a + b := by omega
        have hc := hcrit r hr1 hra hLsub
        have hrc_ge := hookSYT_mono Tmin (m1 := min (hookLastRow T1) (hookLastRow T2) - r)
          (m2 := hookLastRow T2 - r) (by omega) hsub
        refine ⟨fun t hta hle => ?_, fun t hta _ => ?_⟩
        · rw [← hu, iterN_hookN_pos F a b r hr1 u t,
              dif_neg (by simp only [Tmin, hookMinSYT] at hrc_ge hle; omega)]
        · rw [← hu, iterN_hookN_pos F a b r hr1 u t, dif_neg (by omega)]

/-! ### Part 3: Smallest disjoint example `λ = (3, 1)` -/

private def syt31_1 : HookSYT 3 1 where
  rowCount m := match m.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3
  zero_val := rfl
  top_val := rfl
  first_in_row _ := rfl
  step m hm := by
    match m with
    | 0 => right; rfl
    | 1 => right; rfl
    | 2 => right; rfl
    | 3 => left; rfl
  col_bound m hm := by
    match m with
    | 0 => exact Nat.le_succ 0
    | 1 => exact Nat.le_succ 1
    | 2 => exact Nat.le_succ 2
    | 3 => exact Nat.le_succ 3
    | 4 => exact Nat.le_refl 4

private def syt31_2 : HookSYT 3 1 where
  rowCount m := match m.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | _ => 3
  zero_val := rfl
  top_val := rfl
  first_in_row _ := rfl
  step m hm := by
    match m with
    | 0 => right; rfl
    | 1 => right; rfl
    | 2 => left; rfl
    | 3 => right; rfl
  col_bound m hm := by
    match m with
    | 0 => exact Nat.le_succ 0
    | 1 => exact Nat.le_succ 1
    | 2 => exact Nat.le_succ 2
    | 3 => exact Nat.le_refl 3
    | 4 => exact Nat.le_refl 4

private def syt31_3 : HookSYT 3 1 where
  rowCount m := match m.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | _ => 3
  zero_val := rfl
  top_val := rfl
  first_in_row _ := rfl
  step m hm := by
    match m with
    | 0 => right; rfl
    | 1 => left; rfl
    | 2 => right; rfl
    | 3 => right; rfl
  col_bound m hm := by
    match m with
    | 0 => exact Nat.le_succ 0
    | 1 => exact Nat.le_succ 1
    | 2 => exact Nat.le_refl 2
    | 3 => exact Nat.le_refl 3
    | 4 => exact Nat.le_refl 4

private theorem part3 :
    ∃ (T1 T2 T3 : HookSYT 3 1),
      ∀ (F : FieldData),
        (∃ fl : CompleteSpringerFlag F (hookN F 3 1), InHookComponent T1 fl ∧ InHookComponent T2 fl) ∧
        (∃ fl : CompleteSpringerFlag F (hookN F 3 1), InHookComponent T2 fl ∧ InHookComponent T3 fl) ∧
        ¬ (∃ fl : CompleteSpringerFlag F (hookN F 3 1), InHookComponent T1 fl ∧ InHookComponent T3 fl) := by
  refine ⟨syt31_1, syt31_2, syt31_3, fun F => ?_⟩
  rw [part2 F 3 1 (by omega) syt31_1 syt31_2,
      part2 F 3 1 (by omega) syt31_2 syt31_3,
      part2 F 3 1 (by omega) syt31_1 syt31_3]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr1 hra _
    match r with
    | 1 => decide
    | 2 => decide
  · intro r hr1 hra _
    match r with
    | 1 => decide
    | 2 => decide
  · intro h
    have h1 := h 1 (by omega) (by omega) (by decide)
    exact absurd h1 (by decide)

/-! ### Part 4: Universal intersection for two-row rectangular fibers `ℬ_{(k, k)}` -/

private lemma iterN_twoRowN (F : FieldData) (k r : Nat) (v : Fin (2 * k) → F.Carrier)
    (t : Fin (2 * k)) :
    iterN (twoRowN F k) r v t =
      if h : t.val + 2 * r < 2 * k then v ⟨t.val + 2 * r, h⟩
      else F.zero := by
  induction r generalizing t with
  | zero =>
    simp only [iterN, Nat.mul_zero, Nat.add_zero, t.isLt, dif_pos]
  | succ r' ih =>
    simp only [iterN, twoRowN]
    by_cases h1 : t.val + 2 < 2 * k
    · rw [dif_pos h1, ih ⟨t.val + 2, h1⟩]
      by_cases h2 : t.val + 2 * (r' + 1) < 2 * k
      · have h2' : (⟨t.val + 2, h1⟩ : Fin (2 * k)).val + 2 * r' < 2 * k := by dsimp; omega
        rw [dif_pos h2', dif_pos h2]
        congr 1; exact Fin.ext (by dsimp; omega)
      · have h2' : ¬ (⟨t.val + 2, h1⟩ : Fin (2 * k)).val + 2 * r' < 2 * k := by dsimp; omega
        rw [dif_neg h2', dif_neg h2]
    · have h2 : ¬ t.val + 2 * (r' + 1) < 2 * k := by omega
      rw [dif_neg h1, dif_neg h2]

private def twoRowCoordFlag (F : FieldData) (k : Nat) :
    CompleteSpringerFlag F (twoRowN F k) where
  space m := {
    mem := fun v => ∀ t : Fin (2 * k), m.val ≤ t.val → v t = F.zero
    zero_mem := fun _ _ => rfl
    add_mem := fun hu hv t hle => by simp only [vecAdd, hu t hle, hv t hle, F.zero_add]
    smul_mem := fun c {_} hv t hle => by simp only [vecSmul, hv t hle, fd_mul_zero]
  }
  bot v hv := funext fun t => hv t (Nat.zero_le _)
  top v t hle := by dsimp at hle; omega
  mono m hm v hv t hle := hv t (by dsimp at hle ⊢; omega)
  n_stable m hm v hv t hle := by
    simp only [twoRowN]
    by_cases h2 : t.val + 2 < 2 * k
    · rw [dif_pos h2]
      exact hv ⟨t.val + 2, h2⟩ (by dsimp at hle ⊢; omega)
    · rw [dif_neg h2]
  has_basis m hm := by
    let B : Fin m → (Fin (2 * k) → F.Carrier) := fun i => stdBasis F ⟨i.val, by omega⟩
    refine ⟨B, ?_, ?_⟩
    · intro c hc i
      have hi := congrFun hc ⟨i.val, by omega⟩
      rw [finLinComb_single F c B ⟨i.val, by omega⟩ i (by simp [B, stdBasis])
          (fun j hj => by
            simp only [B, stdBasis]
            rw [if_neg (fun h => hj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this.symm)))])] at hi
      exact hi
    · intro v
      constructor
      · intro hv
        refine ⟨fun i => v ⟨i.val, by omega⟩, ?_⟩
        funext t
        by_cases htm : t.val < m
        · let i0 : Fin m := ⟨t.val, htm⟩
          rw [finLinComb_single F _ B t i0 (by simp [B, stdBasis, i0])
              (fun j hj => by
                simp only [B, stdBasis]
                rw [if_neg (fun h => hj (Fin.ext (by have := congrArg Fin.val h; dsimp [i0] at this ⊢; omega)))])]
        · rw [finLinComb_apply F _ B t (fun j => by
              simp only [B, stdBasis]
              rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega)])]
          exact (hv t (by dsimp; omega)).symm
      · rintro ⟨c, rfl⟩ t hle
        exact finLinComb_apply F c B t (fun j => by
          simp only [B, stdBasis]
          rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp at this hle; omega)])

private theorem part4 :
    ∀ (F : FieldData) (k : Nat),
      ∃ fl : CompleteSpringerFlag F (twoRowN F k),
        ∀ (cups : List (Cup k)), InTwoRowComponent cups fl := by
  intro F k
  refine ⟨twoRowCoordFlag F k, fun cups c _ v hv t hle => ?_⟩
  rw [iterN_twoRowN]
  by_cases h2 : t.val + 2 * ((c.right - c.left + 1) / 2) < 2 * k
  · rw [dif_pos h2]
    have hodd := c.odd_diff
    have hlt := c.lt_lr
    exact hv ⟨t.val + 2 * ((c.right - c.left + 1) / 2), h2⟩ (by dsimp at hle ⊢; omega)
  · rw [dif_neg h2]

end OMA.S_mo_331876

theorem OMA.solution : type_of% @OMA.S_mo_331876.main :=
  ⟨OMA.S_mo_331876.part1, OMA.S_mo_331876.part2, OMA.S_mo_331876.part3, OMA.S_mo_331876.part4⟩
