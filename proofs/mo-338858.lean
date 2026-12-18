import OMAStatements.S_mo_338858

open OMA.S_mo_338858

private lemma klR_eq_zero_of_ge_four (u v : Fin 6) (k : Nat) (hk : 4 ≤ k) :
    klR u v k = 0 := by
  unfold klR
  have h0 : (k == 0) = false := by revert hk; cases k <;> simp
  have h1 : (k == 1) = false := by revert hk; cases k with | zero => simp | succ k => cases k <;> simp
  have h2 : (k == 2) = false := by
    revert hk; cases k with | zero => simp | succ k => cases k with | zero => simp | succ k => cases k <;> simp
  have h3 : (k == 3) = false := by
    revert hk; cases k with | zero => simp | succ k => cases k with | zero => simp | succ k => cases k with | zero => simp | succ k => cases k <;> simp
  split
  · simp [h0]
  · split
    · split <;> simp [h0, h1, h2, h3]
    · rfl

private lemma part3a :
    ∀ u v s : Fin 6, ∀ k : Nat,
      (s = 1 ∨ s = 2) → s3Len (s3Mul s v) < s3Len v →
      klR u v k =
        if s3Len (s3Mul s u) < s3Len u then
          klR (s3Mul s u) (s3Mul s v) k
        else
          (if k = 0 then 0 else klR (s3Mul s u) (s3Mul s v) (k - 1)) +
            ((if k = 0 then 0 else klR u (s3Mul s v) (k - 1)) - klR u (s3Mul s v) k) := by
  intro u v s k hs hlen
  by_cases hk : k < 5
  · have hfin : ∀ (u v s : Fin 6) (k : Fin 5),
        (s = 1 ∨ s = 2) → s3Len (s3Mul s v) < s3Len v →
        klR u v k.val =
          if s3Len (s3Mul s u) < s3Len u then
            klR (s3Mul s u) (s3Mul s v) k.val
          else
            (if k.val = 0 then 0 else klR (s3Mul s u) (s3Mul s v) (k.val - 1)) +
              ((if k.val = 0 then 0 else klR u (s3Mul s v) (k.val - 1)) - klR u (s3Mul s v) k.val) := by
      decide
    exact hfin u v s ⟨k, hk⟩ hs hlen
  · have hk4 : 4 ≤ k := by omega
    have hk1 : 4 ≤ k - 1 := by omega
    have hk0 : k ≠ 0 := by omega
    rw [klR_eq_zero_of_ge_four u v k hk4]
    split
    · rw [klR_eq_zero_of_ge_four _ _ k hk4]
    · simp [hk0, klR_eq_zero_of_ge_four _ _ (k - 1) hk1, klR_eq_zero_of_ge_four _ _ k hk4]

private lemma polyMul_zero (f g : Nat → Int) : polyMul f g 0 = f 0 * g 0 := by
  simp [polyMul, List.range, List.range.loop]

private lemma klDualityRHS_zero_eq (u v : Fin 6) (P : Fin 6 → Fin 6 → Nat → Int)
    (hP : ∀ z : Fin 6, s3Bruhat u z = true → u ≠ z → s3Bruhat z v = true → P z v 0 = 1) :
    klDualityRHS u v P 0 =
      (List.finRange 6).foldl
        (fun acc z =>
          if s3Bruhat u z && u != z && s3Bruhat z v then acc + klR u z 0 else acc)
        0 := by
  unfold klDualityRHS
  have hgen : ∀ (l : List (Fin 6)) (acc : Int),
      l.foldl (fun acc z =>
        if s3Bruhat u z && u != z && s3Bruhat z v then acc + polyMul (klR u z) (P z v) 0 else acc) acc =
      l.foldl (fun acc z =>
        if s3Bruhat u z && u != z && s3Bruhat z v then acc + klR u z 0 else acc) acc := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons z zs ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hcond : (s3Bruhat u z && u != z && s3Bruhat z v) = true
      · rw [if_pos hcond, if_pos hcond]
        have h1 : s3Bruhat u z = true := by
          cases h : s3Bruhat u z <;> simp [h] at hcond; rfl
        have h2 : u ≠ z := by
          intro heq; subst heq; simp at hcond
        have h3 : s3Bruhat z v = true := by
          cases h : s3Bruhat z v <;> simp [h] at hcond; rfl
        rw [polyMul_zero, hP z h1 h2 h3, Int.mul_one]
        exact ih _
      · rw [if_neg hcond, if_neg hcond]
        exact ih _
  exact hgen (List.finRange 6) 0

private lemma klR_sum_zero_neg_one :
    ∀ u v : Fin 6, s3Bruhat u v = true → u ≠ v →
      (List.finRange 6).foldl
        (fun acc z =>
          if s3Bruhat u z && u != z && s3Bruhat z v then acc + klR u z 0 else acc)
        0 = -1 := by
  decide

private lemma s3Bruhat_len_lt :
    ∀ u v : Fin 6, s3Bruhat u v = true → u ≠ v → s3Len u < s3Len v := by
  decide

private lemma part3b :
    ∀ P : Fin 6 → Fin 6 → Nat → Int,
      (∀ u, P u u 0 = 1) →
      (∀ u v k, s3Bruhat u v = true → u ≠ v → s3Len v - s3Len u ≤ 2 * k → P u v k = 0) →
      (∀ u v k, s3Bruhat u v = true → u ≠ v →
        (if k ≤ s3Len v - s3Len u then P u v (s3Len v - s3Len u - k) else 0) - P u v k =
          klDualityRHS u v P k) →
      ∀ u v, s3Bruhat u v = true → P u v 0 = 1 := by
  intro P hdiag hdeg hdual
  have hstrong : ∀ d : Nat, ∀ u v : Fin 6,
      s3Bruhat u v = true → s3Len v - s3Len u = d → P u v 0 = 1 := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro u v huv hd
      by_cases heq : u = v
      · subst heq; exact hdiag u
      · have hlt : s3Len u < s3Len v := s3Bruhat_len_lt u v huv heq
        have hpos : 0 < s3Len v - s3Len u := by omega
        have h0 := hdual u v 0 huv heq
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h0
        have htop : P u v (s3Len v - s3Len u) = 0 := hdeg u v (s3Len v - s3Len u) huv heq (by omega)
        rw [htop] at h0
        have hrhs : klDualityRHS u v P 0 = -1 := by
          rw [klDualityRHS_zero_eq u v P]
          · exact klR_sum_zero_neg_one u v huv heq
          · intro z huz hne hzv
            have hltz : s3Len u < s3Len z := s3Bruhat_len_lt u z huz hne
            exact ih (s3Len v - s3Len z) (by omega) z v hzv rfl
        rw [hrhs] at h0
        omega
  intro u v huv
  exact hstrong (s3Len v - s3Len u) u v huv rfl

private def klP (u v : Fin 6) (k : Nat) : Int :=
  if s3Bruhat u v && (k == 0) then 1 else 0

private lemma polyMul_klP_eq_zero (u z v : Fin 6) (k : Nat) (hk : 4 ≤ k) :
    polyMul (klR u z) (klP z v) k = 0 := by
  unfold polyMul
  have hgen : ∀ (l : List Nat), (∀ i ∈ l, klR u z i * klP z v (k - i) = 0) →
      l.foldl (fun acc i => acc + klR u z i * klP z v (k - i)) 0 = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro h
      simp only [List.foldl_cons, h x (List.mem_cons_self ..), Int.zero_add]
      exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
  apply hgen
  intro i hi
  by_cases hi4 : 4 ≤ i
  · rw [klR_eq_zero_of_ge_four u z i hi4, Int.zero_mul]
  · have hki : k - i ≠ 0 := by omega
    unfold klP
    have hfalse : ((k - i) == 0) = false := by
      cases h : k - i with
      | zero => exact absurd h hki
      | succ _ => rfl
    simp [hfalse]

private lemma klDualityRHS_klP_eq_zero (u v : Fin 6) (k : Nat) (hk : 4 ≤ k) :
    klDualityRHS u v klP k = 0 := by
  unfold klDualityRHS
  have hgen : ∀ (l : List (Fin 6)),
      l.foldl (fun acc z =>
        if s3Bruhat u z && u != z && s3Bruhat z v then acc + polyMul (klR u z) (klP z v) k else acc) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.foldl_cons]
      split
      · rw [polyMul_klP_eq_zero u z v k hk, Int.zero_add]; exact ih
      · exact ih
  exact hgen (List.finRange 6)

private lemma part3c_dual :
    ∀ u v : Fin 6, ∀ k : Nat, s3Bruhat u v = true → u ≠ v →
      (if k ≤ s3Len v - s3Len u then klP u v (s3Len v - s3Len u - k) else 0) - klP u v k =
        klDualityRHS u v klP k := by
  intro u v k huv hne
  by_cases hk : k < 4
  · have hfin : ∀ (u v : Fin 6) (k : Fin 4), s3Bruhat u v = true → u ≠ v →
        (if k.val ≤ s3Len v - s3Len u then klP u v (s3Len v - s3Len u - k.val) else 0) - klP u v k.val =
          klDualityRHS u v klP k.val := by
      decide
    exact hfin u v ⟨k, hk⟩ huv hne
  · have hk4 : 4 ≤ k := by omega
    have hlen : s3Len v - s3Len u ≤ 3 := by
      have : ∀ x : Fin 6, s3Len x ≤ 3 := by decide
      have := this v
      omega
    have hnotle : ¬ (k ≤ s3Len v - s3Len u) := by omega
    have hP0 : klP u v k = 0 := by
      unfold klP
      have hfalse : (k == 0) = false := by cases k with | zero => omega | succ _ => rfl
      simp [hfalse]
    rw [if_neg hnotle, hP0, klDualityRHS_klP_eq_zero u v k hk4]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_338858.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1
    intro W le len extDim hmono hprop y w hlt j
    by_cases h0 : extDim y w j = 0
    · exact h0
    · exfalso
      have h1 := hprop y w j h0
      have h2 := hmono y w h1.1
      omega
  · -- Part 2
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · -- Part 3
    refine ⟨part3a, part3b, ?_⟩
    refine ⟨klP, ?_, ?_, ?_, part3c_dual, ?_, ?_⟩
    · intro u k
      have hrefl : s3Bruhat u u = true := by revert u; decide
      unfold klP
      rw [hrefl]
      cases k <;> simp
    · intro u v k hf
      unfold klP
      simp [hf]
    · intro u v k huv hne hdeg
      have hlt : s3Len u < s3Len v := s3Bruhat_len_lt u v huv hne
      have hk : k ≠ 0 := by omega
      unfold klP
      have hfalse : (k == 0) = false := by cases k with | zero => omega | succ _ => rfl
      simp [hfalse]
    · intro y w j hne
      unfold parabolicExtDim at hne
      by_cases h1 : s3Bruhat y w = true
      · by_cases h2 : j ≤ s3Len w - s3Len y
        · by_cases h3 : (s3Len w - s3Len y - j) % 2 = 0
          · have hlen : s3Len y ≤ s3Len w := by
              have : ∀ a b : Fin 6, s3Bruhat a b = true → s3Len a ≤ s3Len b := by decide
              exact this y w h1
            exact ⟨h1, by omega⟩
          · simp [h1, h2, h3] at hne
        · simp [h1, h2] at hne
      · simp [h1] at hne
    · intro w hw hlen
      have hfin : ∀ w : Fin 6, inWI w = true → s3Len 0 < s3Len w →
          klP (s3Mul 1 0) (s3Mul 1 w) 0 = 1 ∧ parabolicExtDim klP 0 w (s3Len w) = 1 := by
        decide
      have ⟨h1, h2⟩ := hfin w hw hlen
      exact ⟨h1, s3Len w, h2⟩
