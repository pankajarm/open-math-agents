import OMAStatements.S_mo_510687

namespace OMA_mo_510687

open OMA.S_mo_510687

-- Helpers for boolAllLt and boolAnyLt

private lemma boolAllLt_eq_true (m : Nat) (f : Nat → Bool) :
    boolAllLt m f = true ↔ ∀ v, v < m → f v = true := by
  induction m with
  | zero =>
    simp [boolAllLt]
  | succ m ih =>
    simp only [boolAllLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ v hv
      by_cases hvm : v < m
      · exact h1 v hvm
      · have heq : v = m := by omega
        subst heq; exact h2
    · intro h
      exact ⟨fun v hv => h v (by omega), h m (by omega)⟩

private lemma boolAnyLt_eq_true (m : Nat) (f : Nat → Bool) :
    boolAnyLt m f = true ↔ ∃ v, v < m ∧ f v = true := by
  induction m with
  | zero =>
    simp [boolAnyLt]
  | succ m ih =>
    simp only [boolAnyLt, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨v, hv, hf⟩ | hm)
      · exact ⟨v, by omega, hf⟩
      · exact ⟨m, by omega, hm⟩
    · rintro ⟨v, hv, hf⟩
      by_cases hvm : v < m
      · exact Or.inl ⟨v, hvm, hf⟩
      · have heq : v = m := by omega
        subst heq; exact Or.inr hf

-- Part 1: Truncated semiring laws and absorbing top element

private lemma part1a (n a b c : Nat) (ha : a ≤ n) (_hb : b ≤ n) (_hc : c ≤ n) :
    truncAdd n a b = truncAdd n b a ∧
    truncAdd n (truncAdd n a b) c = truncAdd n a (truncAdd n b c) ∧
    truncAdd n a 0 = a ∧
    truncAdd n a n = n ∧
    truncMul n a b = truncMul n b a ∧
    truncMul n (truncMul n a b) c = truncMul n a (truncMul n b c) ∧
    truncMul n a 0 = 0 ∧
    (1 ≤ n → truncMul n a 1 = a) ∧
    truncMul n a (truncAdd n b c) = truncAdd n (truncMul n a b) (truncMul n a c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [truncAdd]; omega
  · simp only [truncAdd]; omega
  · simp only [truncAdd]; omega
  · simp only [truncAdd]; omega
  · simp only [truncMul, Nat.mul_comm]
  · -- truncMul assoc
    simp only [truncMul]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · by_cases hb0 : b = 0
      · subst hb0; simp
      · by_cases hc0 : c = 0
        · subst hc0; simp
        · have hge : ∀ x y : Nat, 1 ≤ x → n ≤ y → n ≤ x * y := fun x y hx hy => by
            calc n ≤ y := hy
              _ = 1 * y := (Nat.one_mul y).symm
              _ ≤ x * y := Nat.mul_le_mul_right y hx
          have hgeR : ∀ x y : Nat, n ≤ x → 1 ≤ y → n ≤ x * y := fun x y hx hy => by
            rw [Nat.mul_comm]; exact hge y x hy hx
          have h1 : min (min (a * b) n * c) n = min (a * b * c) n := by
            by_cases hab : a * b ≤ n
            · simp [Nat.min_eq_left hab]
            · have hle : n ≤ a * b := by omega
              rw [Nat.min_eq_right hle]
              have hnc : n ≤ n * c := hgeR n c (Nat.le_refl n) (by omega)
              have habc : n ≤ a * b * c := hgeR (a * b) c hle (by omega)
              rw [Nat.min_eq_right hnc, Nat.min_eq_right habc]
          have h2 : min (a * min (b * c) n) n = min (a * (b * c)) n := by
            by_cases hbc : b * c ≤ n
            · simp [Nat.min_eq_left hbc]
            · have hle : n ≤ b * c := by omega
              rw [Nat.min_eq_right hle]
              have han : n ≤ a * n := hge a n (by omega) (Nat.le_refl n)
              have habc : n ≤ a * (b * c) := hge a (b * c) (by omega) hle
              rw [Nat.min_eq_right han, Nat.min_eq_right habc]
          rw [h1, h2, Nat.mul_assoc]
  · simp only [truncMul, Nat.mul_zero]; omega
  · intro _; simp only [truncMul, Nat.mul_one]; omega
  · -- truncMul left distrib over truncAdd
    simp only [truncMul, truncAdd]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hge : ∀ y : Nat, n ≤ y → n ≤ a * y := fun y hy => by
        calc n ≤ y := hy
          _ = 1 * y := (Nat.one_mul y).symm
          _ ≤ a * y := Nat.mul_le_mul_right y (by omega)
      have hL : min (a * min (b + c) n) n = min (a * b + a * c) n := by
        rw [← Nat.mul_add]
        by_cases hbc : b + c ≤ n
        · simp [Nat.min_eq_left hbc]
        · have hle : n ≤ b + c := by omega
          rw [Nat.min_eq_right hle, Nat.min_eq_right (hge n (Nat.le_refl n)),
              Nat.min_eq_right (hge (b + c) hle)]
      rw [hL]
      omega

private lemma part1b :
    let φTop : ArithForm := .ex 0 (.all 1 (.eq (.add (.var 1) (.var 0)) (.var 0)));
    (∀ n : Nat, satFin n (fun _ => 0) φTop = true) ∧
    ¬ satNat (fun _ => 0) φTop := by
  constructor
  · intro n
    simp only [satFin, boolAnyLt_eq_true, boolAllLt_eq_true]
    refine ⟨n, by omega, fun v hv => ?_⟩
    simp [evalTermFin, updateEnv, truncAdd]
  · rintro ⟨m, hm⟩
    have h1 := hm 1
    simp [satNat, evalTermNat, updateEnv] at h1

-- Part 2: Full first-order induction schema in every `[n]`

private lemma part2 (n x : Nat) (env : Nat → Nat) (φ : ArithForm)
    (h0 : satFin n (updateEnv env x 0) φ = true)
    (hstep : ∀ k : Nat, k ≤ n → satFin n (updateEnv env x k) φ = true →
      satFin n (updateEnv env x (truncAdd n k 1)) φ = true) :
    ∀ k : Nat, k ≤ n → satFin n (updateEnv env x k) φ = true := by
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hnext := hstep k (by omega) hprev
    have htr : truncAdd n k 1 = k + 1 := by simp only [truncAdd]; omega
    rw [htr] at hnext
    exact hnext

-- Part 3: Term stabilization and exact Δ₀ transfer

private lemma term_stab (t : ArithTerm) (env : Nat → Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → evalTermFin n env t = evalTermNat env t := by
  induction t with
  | var i =>
    refine ⟨env i, fun n hn => ?_⟩
    simp only [evalTermFin, evalTermNat]; omega
  | zero =>
    exact ⟨0, fun _ _ => rfl⟩
  | one =>
    refine ⟨1, fun n hn => ?_⟩
    simp only [evalTermFin, evalTermNat]; omega
  | add s t ihs iht =>
    obtain ⟨Ns, hs⟩ := ihs
    obtain ⟨Nt, ht⟩ := iht
    refine ⟨max (max Ns Nt) (evalTermNat env s + evalTermNat env t), fun n hn => ?_⟩
    simp only [evalTermFin, evalTermNat, truncAdd]
    rw [hs n (by omega), ht n (by omega)]
    omega
  | mul s t ihs iht =>
    obtain ⟨Ns, hs⟩ := ihs
    obtain ⟨Nt, ht⟩ := iht
    refine ⟨max (max Ns Nt) (evalTermNat env s * evalTermNat env t), fun n hn => ?_⟩
    simp only [evalTermFin, evalTermNat, truncMul]
    rw [hs n (by omega), ht n (by omega)]
    omega

private lemma uniform_bound (m : Nat) (P : Nat → Nat → Prop)
    (hmono : ∀ v N₁ N₂, N₁ ≤ N₂ → P v N₁ → P v N₂)
    (hex : ∀ v, v < m → ∃ N, P v N) :
    ∃ N : Nat, ∀ v, v < m → P v N := by
  induction m with
  | zero => exact ⟨0, fun _ hv => absurd hv (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨N₁, hN₁⟩ := ih (fun v hv => hex v (by omega))
    obtain ⟨N₂, hN₂⟩ := hex m (by omega)
    refine ⟨max N₁ N₂, fun v hv => ?_⟩
    by_cases hvm : v < m
    · exact hmono v N₁ (max N₁ N₂) (Nat.le_max_left _ _) (hN₁ v hvm)
    · have heq : v = m := by omega
      subst heq
      exact hmono v N₂ (max N₁ N₂) (Nat.le_max_right _ _) hN₂

private lemma delta0_transfer (φ : ArithForm) (hφ : IsDelta0 φ) :
    ∀ env : Nat → Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → (satFin n env φ = true ↔ satNat env φ) := by
  induction φ with
  | eq s t =>
    intro env
    obtain ⟨Ns, hs⟩ := term_stab s env
    obtain ⟨Nt, ht⟩ := term_stab t env
    refine ⟨max Ns Nt, fun n hn => ?_⟩
    simp only [satFin, satNat, decide_eq_true_eq, hs n (by omega), ht n (by omega)]
  | lt s t =>
    intro env
    obtain ⟨Ns, hs⟩ := term_stab s env
    obtain ⟨Nt, ht⟩ := term_stab t env
    refine ⟨max Ns Nt, fun n hn => ?_⟩
    simp only [satFin, satNat, decide_eq_true_eq, hs n (by omega), ht n (by omega)]
  | not ψ ih =>
    intro env
    obtain ⟨N, hN⟩ := ih hφ env
    refine ⟨N, fun n hn => ?_⟩
    simp only [satFin, satNat, Bool.not_eq_true']
    constructor
    · intro hf ht; rw [(hN n hn).mpr ht] at hf; exact Bool.noConfusion hf
    · intro hnt
      cases h : satFin n env ψ
      · rfl
      · exact absurd ((hN n hn).mp h) hnt
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro env
    obtain ⟨N₁, hN₁⟩ := ih₁ hφ.1 env
    obtain ⟨N₂, hN₂⟩ := ih₂ hφ.2 env
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    simp only [satFin, satNat, Bool.and_eq_true, hN₁ n (by omega), hN₂ n (by omega)]
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro env
    obtain ⟨N₁, hN₁⟩ := ih₁ hφ.1 env
    obtain ⟨N₂, hN₂⟩ := ih₂ hφ.2 env
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    simp only [satFin, satNat, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro (hf | ht) h1
      · rw [(hN₁ n (by omega)).mpr h1] at hf; exact Bool.noConfusion hf
      · exact (hN₂ n (by omega)).mp ht
    · intro himp
      cases h1 : satFin n env ψ₁
      · exact Or.inl rfl
      · exact Or.inr ((hN₂ n (by omega)).mpr (himp ((hN₁ n (by omega)).mp h1)))
  | ball x b body ih =>
    intro env
    obtain ⟨Nb, hb⟩ := term_stab b env
    obtain ⟨Nbody, hbody⟩ := uniform_bound (evalTermNat env b)
      (fun v N => ∀ n, N ≤ n → (satFin n (updateEnv env x v) body = true ↔ satNat (updateEnv env x v) body))
      (fun _ _ _ hle h n hn => h n (Nat.le_trans hle hn))
      (fun v _ => ih hφ (updateEnv env x v))
    refine ⟨max Nb Nbody, fun n hn => ?_⟩
    simp only [satFin, satNat, boolAllLt_eq_true, hb n (by omega)]
    exact ⟨fun h v hv => (hbody v hv n (by omega)).mp (h v hv),
           fun h v hv => (hbody v hv n (by omega)).mpr (h v hv)⟩
  | bex x b body ih =>
    intro env
    obtain ⟨Nb, hb⟩ := term_stab b env
    obtain ⟨Nbody, hbody⟩ := uniform_bound (evalTermNat env b)
      (fun v N => ∀ n, N ≤ n → (satFin n (updateEnv env x v) body = true ↔ satNat (updateEnv env x v) body))
      (fun _ _ _ hle h n hn => h n (Nat.le_trans hle hn))
      (fun v _ => ih hφ (updateEnv env x v))
    refine ⟨max Nb Nbody, fun n hn => ?_⟩
    simp only [satFin, satNat, boolAnyLt_eq_true, hb n (by omega)]
    exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, (hbody v hv n (by omega)).mp h⟩,
           fun ⟨v, hv, h⟩ => ⟨v, hv, (hbody v hv n (by omega)).mpr h⟩⟩
  | all _ _ => exact False.elim hφ
  | ex _ _ => exact False.elim hφ

-- Part 4: Σ₁ preservation, Π₁ soundness, and strict Π₁ separation

private lemma part4a (x : Nat) (ψ : ArithForm) (hψ : IsDelta0 ψ)
    (h : satNat (fun _ => 0) (.ex x ψ)) : InThBd (.ex x ψ) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨N, hN⟩ := delta0_transfer ψ hψ (updateEnv (fun _ => 0) x v)
  refine ⟨max N v, fun n hn => ?_⟩
  simp only [satFin, boolAnyLt_eq_true]
  exact ⟨v, by omega, (hN n (by omega)).mpr hv⟩

private lemma part4b (x : Nat) (ψ : ArithForm) (hψ : IsDelta0 ψ)
    (h : InThBd (.all x ψ)) : satNat (fun _ => 0) (.all x ψ) := by
  obtain ⟨N, hN⟩ := h
  intro v
  obtain ⟨Nv, hNv⟩ := delta0_transfer ψ hψ (updateEnv (fun _ => 0) x v)
  let n := max N (max Nv v)
  have hsat := hN n (by omega)
  simp only [satFin, boolAllLt_eq_true] at hsat
  exact (hNv n (by omega)).mp (hsat v (by omega))

private lemma part4c :
    let φNoFix : ArithForm := .all 0 (.not (.eq (.add (.var 0) .one) (.var 0)));
    satNat (fun _ => 0) φNoFix ∧
    ∀ n : Nat, satFin n (fun _ => 0) φNoFix = false := by
  constructor
  · intro v
    simp only [satNat, evalTermNat, updateEnv]
    omega
  · intro n
    cases h : satFin n (fun _ => 0) (.all 0 (.not (.eq (.add (.var 0) .one) (.var 0))))
    · rfl
    · exfalso
      simp only [satFin, boolAllLt_eq_true] at h
      have hn := h n (by omega)
      simp [evalTermFin, updateEnv, truncAdd] at hn

-- Part 5: Consistency and logical closure of `Th_bd(ℕ)`

private lemma part5 (φ ψ : ArithForm) :
    ¬ (InThBd φ ∧ InThBd (.not φ)) ∧
    (InThBd (.imp φ ψ) → InThBd φ → InThBd ψ) ∧
    (InThBd (.and φ ψ) ↔ (InThBd φ ∧ InThBd ψ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨N₁, h1⟩, ⟨N₂, h2⟩⟩
    have ha := h1 (max N₁ N₂) (Nat.le_max_left _ _)
    have hb := h2 (max N₁ N₂) (Nat.le_max_right _ _)
    simp only [satFin, ha] at hb
    exact Bool.noConfusion hb
  · rintro ⟨N₁, h1⟩ ⟨N₂, h2⟩
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have ha := h1 n (by omega)
    have hb := h2 n (by omega)
    simp only [satFin, hb] at ha
    exact ha
  · constructor
    · rintro ⟨N, hN⟩
      exact ⟨⟨N, fun n hn => (Bool.and_eq_true _ _ |>.mp (hN n hn)).1⟩,
             ⟨N, fun n hn => (Bool.and_eq_true _ _ |>.mp (hN n hn)).2⟩⟩
    · rintro ⟨⟨N₁, h1⟩, ⟨N₂, h2⟩⟩
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      simp only [satFin, h1 n (by omega), h2 n (by omega), Bool.and_self]

end OMA_mo_510687

theorem OMA.solution : type_of% @OMA.S_mo_510687.main :=
  ⟨OMA_mo_510687.part1a, OMA_mo_510687.part1b, OMA_mo_510687.part2,
   OMA_mo_510687.term_stab, OMA_mo_510687.delta0_transfer,
   OMA_mo_510687.part4a, OMA_mo_510687.part4b, OMA_mo_510687.part4c,
   OMA_mo_510687.part5⟩
