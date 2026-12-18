import OMAStatements.S_mo_503448
import Mathlib.Tactic

namespace OMA.S_mo_503448.Proof

/-! ### Basic `zpEq` and `PadicValGe` lemmas -/

private lemma zpEq_refl (p : ℕ) (x : ZP) : zpEq p x x := rfl

private lemma zpEq_symm {p : ℕ} {x y : ZP} (h : zpEq p x y) : zpEq p y x := h.symm

private lemma zpEq_trans {p : ℕ} (hp : 2 ≤ p) {x y z : ZP}
    (h1 : zpEq p x y) (h2 : zpEq p y z) : zpEq p x z := by
  unfold zpEq at *
  have hpy : ((p ^ y.2 : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast ne_of_gt (pow_pos (by omega : 0 < p) y.2)
  apply mul_right_cancel₀ hpy
  calc
    x.1 * ((p ^ z.2 : ℕ) : ℤ) * ((p ^ y.2 : ℕ) : ℤ)
        = (x.1 * ((p ^ y.2 : ℕ) : ℤ)) * ((p ^ z.2 : ℕ) : ℤ) := by ring
    _ = (y.1 * ((p ^ x.2 : ℕ) : ℤ)) * ((p ^ z.2 : ℕ) : ℤ) := by rw [h1]
    _ = (y.1 * ((p ^ z.2 : ℕ) : ℤ)) * ((p ^ x.2 : ℕ) : ℤ) := by ring
    _ = (z.1 * ((p ^ y.2 : ℕ) : ℤ)) * ((p ^ x.2 : ℕ) : ℤ) := by rw [h2]
    _ = z.1 * ((p ^ x.2 : ℕ) : ℤ) * ((p ^ y.2 : ℕ) : ℤ) := by ring

private lemma zpEq_zero_iff {p : ℕ} (hp : 2 ≤ p) (x : ZP) :
    zpEq p x zpZero ↔ x.1 = 0 := by
  simp [zpEq, zpZero]

private lemma zpSub_self_eq_zero (p : ℕ) (x : ZP) : zpEq p (zpSub p x x) zpZero := by
  simp [zpEq, zpSub, zpAdd, zpNeg, zpZero]

private lemma zpSub_eq_zero_iff {p : ℕ} (hp : 2 ≤ p) (x y : ZP) :
    zpEq p (zpSub p x y) zpZero ↔ zpEq p x y := by
  simp only [zpEq, zpSub, zpAdd, zpNeg, zpZero, pow_zero, Nat.cast_one, mul_one, zero_mul]
  constructor <;> intro h <;> linarith

private lemma zpSub_add_cancel {p : ℕ} (x y : ZP) :
    zpEq p (zpSub p (zpAdd p x y) y) x := by
  simp only [zpEq, zpSub, zpAdd, zpNeg, pow_add, Nat.cast_mul]
  ring

private lemma zpAdd_comm_eq (p : ℕ) (x y : ZP) : zpEq p (zpAdd p x y) (zpAdd p y x) := by
  simp only [zpEq, zpAdd, pow_add, Nat.cast_mul]
  ring

private lemma zpAdd_assoc_eq (p : ℕ) (x y z : ZP) :
    zpEq p (zpAdd p (zpAdd p x y) z) (zpAdd p x (zpAdd p y z)) := by
  simp only [zpEq, zpAdd, pow_add, Nat.cast_mul]
  ring

private lemma zpAdd_zero_left (p : ℕ) (x : ZP) : zpEq p (zpAdd p zpZero x) x := by
  simp [zpEq, zpAdd, zpZero]

private lemma zpAdd_congr {p : ℕ} {x₁ x₂ y₁ y₂ : ZP}
    (hx : zpEq p x₁ x₂) (hy : zpEq p y₁ y₂) :
    zpEq p (zpAdd p x₁ y₁) (zpAdd p x₂ y₂) := by
  simp only [zpEq, zpAdd, pow_add, Nat.cast_mul] at *
  linear_combination ((p ^ y₁.2 : ℕ) : ℤ) * ((p ^ y₂.2 : ℕ) : ℤ) * hx +
    ((p ^ x₁.2 : ℕ) : ℤ) * ((p ^ x₂.2 : ℕ) : ℤ) * hy

private lemma zpSub_congr {p : ℕ} {x₁ x₂ y₁ y₂ : ZP}
    (hx : zpEq p x₁ x₂) (hy : zpEq p y₁ y₂) :
    zpEq p (zpSub p x₁ y₁) (zpSub p x₂ y₂) := by
  apply zpAdd_congr hx
  simp only [zpEq, zpNeg] at *
  linarith

private lemma padicValGe_mono {p : ℕ} {x : ZP} {v₁ v₂ : ℤ}
    (hle : v₁ ≤ v₂) (h : PadicValGe p x v₂) : PadicValGe p x v₁ := by
  rcases h with h0 | ⟨m, hm, hdvd⟩
  · exact Or.inl h0
  · exact Or.inr ⟨m, by omega, hdvd⟩

private lemma padicValGe_zero (p : ℕ) (v : ℤ) : PadicValGe p zpZero v := Or.inl rfl

private lemma padicValGe_neg {p : ℕ} {x : ZP} {v : ℤ} (h : PadicValGe p x v) :
    PadicValGe p (zpNeg x) v := by
  rcases h with h0 | ⟨m, hm, hdvd⟩
  · exact Or.inl (by simp [zpNeg, h0])
  · exact Or.inr ⟨m, hm, by simpa [zpNeg] using dvd_neg.mpr hdvd⟩

private lemma padicValGe_add {p : ℕ} {x y : ZP} {v : ℤ}
    (hx : PadicValGe p x v) (hy : PadicValGe p y v) :
    PadicValGe p (zpAdd p x y) v := by
  rcases hx with hx0 | ⟨mx, hmx, hdx⟩
  · rcases hy with hy0 | ⟨my, hmy, hdy⟩
    · exact Or.inl (by simp [zpAdd, hx0, hy0])
    · refine Or.inr ⟨my + x.2, by simp [zpAdd]; omega, ?_⟩
      simp only [zpAdd, hx0, zero_mul, zero_add, pow_add, Nat.cast_mul]
      exact mul_dvd_mul_right hdy _
  · rcases hy with hy0 | ⟨my, hmy, hdy⟩
    · refine Or.inr ⟨mx + y.2, by simp [zpAdd]; omega, ?_⟩
      simp only [zpAdd, hy0, zero_mul, add_zero, pow_add, Nat.cast_mul]
      exact mul_dvd_mul_right hdx _
    · set m := min (mx + y.2) (my + x.2)
      refine Or.inr ⟨m, by simp [zpAdd]; omega, ?_⟩
      have h1 : ((p ^ m : ℕ) : ℤ) ∣ ((p ^ (mx + y.2) : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow p (Nat.min_le_left _ _)
      have h2 : ((p ^ m : ℕ) : ℤ) ∣ ((p ^ (my + x.2) : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow p (Nat.min_le_right _ _)
      have hd1 : ((p ^ (mx + y.2) : ℕ) : ℤ) ∣ x.1 * ((p ^ y.2 : ℕ) : ℤ) := by
        rw [pow_add, Nat.cast_mul]; exact mul_dvd_mul_right hdx _
      have hd2 : ((p ^ (my + x.2) : ℕ) : ℤ) ∣ y.1 * ((p ^ x.2 : ℕ) : ℤ) := by
        rw [pow_add, Nat.cast_mul]; exact mul_dvd_mul_right hdy _
      exact dvd_add (dvd_trans h1 hd1) (dvd_trans h2 hd2)

private lemma padicValGe_mul {p : ℕ} {x y : ZP} {v₁ v₂ : ℤ}
    (hx : PadicValGe p x v₁) (hy : PadicValGe p y v₂) :
    PadicValGe p (zpMul x y) (v₁ + v₂) := by
  rcases hx with hx0 | ⟨mx, hmx, hdx⟩
  · exact Or.inl (by simp [zpMul, hx0])
  · rcases hy with hy0 | ⟨my, hmy, hdy⟩
    · exact Or.inl (by simp [zpMul, hy0])
    · refine Or.inr ⟨mx + my, by simp [zpMul]; omega, ?_⟩
      simp only [zpMul, pow_add, Nat.cast_mul]
      exact mul_dvd_mul hdx hdy

private lemma padicValGe_sum {p : ℕ} {g : ℕ → ZP} {v : ℤ} :
    ∀ n : ℕ, (∀ i < n, PadicValGe p (g i) v) → PadicValGe p (zpSum p g n) v
  | 0, _ => padicValGe_zero p v
  | n + 1, h =>
    padicValGe_add (padicValGe_sum n (fun i hi => h i (by omega))) (h n (by omega))

private lemma padicValGe_self (p : ℕ) (x : ZP) : PadicValGe p x (-(x.2 : ℤ)) :=
  Or.inr ⟨0, by omega, by simp⟩

/-! ### Part 1: Subring closure of `IsTate` and `IsOpenDisk` -/

private lemma tate_bounded_below {p : ℕ} {F : FSeries} (hF : IsTate p F) :
    ∃ M : ℤ, ∀ n : ℕ, PadicValGe p (F n) M := by
  rcases hF 0 with ⟨N, hN⟩
  have hfin : ∀ k : ℕ, ∃ M : ℤ, M ≤ 0 ∧ ∀ n < k, PadicValGe p (F n) M := by
    intro k
    induction k with
    | zero => exact ⟨0, le_rfl, fun _ h => by omega⟩
    | succ k ih =>
      rcases ih with ⟨M, hM0, hM⟩
      refine ⟨min M (-(F k).2 : ℤ), le_trans (min_le_left _ _) hM0, fun n hn => ?_⟩
      by_cases hnk : n < k
      · exact padicValGe_mono (min_le_left _ _) (hM n hnk)
      · have : n = k := by omega
        subst this
        exact padicValGe_mono (min_le_right _ _) (padicValGe_self p (F n))
  rcases hfin N with ⟨M, hM0, hM⟩
  refine ⟨M, fun n => ?_⟩
  by_cases hn : n < N
  · exact hM n hn
  · exact padicValGe_mono hM0 (hN n (by omega))

private lemma tate_closure {p : ℕ} {F G : FSeries} (hF : IsTate p F) (hG : IsTate p G) :
    IsTate p (fsAdd p F G) ∧ IsTate p (fsNeg F) ∧ IsTate p (fsMul p F G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B
    rcases hF B with ⟨NF, hNF⟩
    rcases hG B with ⟨NG, hNG⟩
    exact ⟨max NF NG, fun n hn =>
      padicValGe_add (hNF n (le_trans (le_max_left _ _) hn)) (hNG n (le_trans (le_max_right _ _) hn))⟩
  · intro B
    rcases hF B with ⟨NF, hNF⟩
    exact ⟨NF, fun n hn => padicValGe_neg (hNF n hn)⟩
  · rcases tate_bounded_below hF with ⟨MF, hMF⟩
    rcases tate_bounded_below hG with ⟨MG, hMG⟩
    intro B
    rcases hF (B - MG) with ⟨NF, hNF⟩
    rcases hG (B - MF) with ⟨NG, hNG⟩
    refine ⟨NF + NG, fun n hn => ?_⟩
    apply padicValGe_sum
    intro i hi
    by_cases h1 : NF ≤ i
    · have := padicValGe_mul (hNF i h1) (hMG (n - i))
      exact padicValGe_mono (by omega) this
    · have h2 : NG ≤ n - i := by omega
      have := padicValGe_mul (hMF i) (hNG (n - i) h2)
      exact padicValGe_mono (by omega) this

private lemma openDisk_bounded_below {p : ℕ} {F : FSeries} (hF : IsOpenDisk p F)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ M : ℤ, ∀ n : ℕ, ∃ v : ℤ, PadicValGe p (F n) v ∧ M ≤ (k : ℤ) * v + (n : ℤ) := by
  rcases hF k hk 0 with ⟨N, hN⟩
  have hfin : ∀ j : ℕ, ∃ M : ℤ, M ≤ 0 ∧
      ∀ n < j, ∃ v : ℤ, PadicValGe p (F n) v ∧ M ≤ (k : ℤ) * v + (n : ℤ) := by
    intro j
    induction j with
    | zero => exact ⟨0, le_rfl, fun _ h => by omega⟩
    | succ j ih =>
      rcases ih with ⟨M, hM0, hM⟩
      refine ⟨min M ((k : ℤ) * (-(F j).2 : ℤ) + (j : ℤ)), le_trans (min_le_left _ _) hM0, fun n hn => ?_⟩
      by_cases hnj : n < j
      · rcases hM n hnj with ⟨v, hv, hle⟩
        exact ⟨v, hv, le_trans (min_le_left _ _) hle⟩
      · have : n = j := by omega
        subst this
        exact ⟨-(F n).2, padicValGe_self p (F n), min_le_right _ _⟩
  rcases hfin N with ⟨M, hM0, hM⟩
  refine ⟨M, fun n => ?_⟩
  by_cases hn : n < N
  · exact hM n hn
  · rcases hN n (by omega) with ⟨v, hv, hle⟩
    exact ⟨v, hv, le_trans hM0 hle⟩

private lemma exists_common_val_sum {p : ℕ} {g : ℕ → ZP} {k : ℕ} {B : ℤ} {m : ℕ}
    (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ i < n, ∃ v : ℤ, PadicValGe p (g i) v ∧ B ≤ (k : ℤ) * v + (m : ℤ)) :
    ∃ v : ℤ, PadicValGe p (zpSum p g n) v ∧ B ≤ (k : ℤ) * v + (m : ℤ) := by
  have hmin : ∀ r : ℕ, 1 ≤ r → r ≤ n →
      ∃ v : ℤ, (∀ i < r, PadicValGe p (g i) v) ∧ B ≤ (k : ℤ) * v + (m : ℤ) := by
    intro r hr hrn
    induction r with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        rcases h 0 (by omega) with ⟨v, hv, hle⟩
        exact ⟨v, fun i hi => (show i = 0 by omega) ▸ hv, hle⟩
      | succ r =>
        rcases ih (by omega) (by omega) with ⟨v1, hv1, hle1⟩
        rcases h (r + 1) (by omega) with ⟨v2, hv2, hle2⟩
        refine ⟨min v1 v2, fun i hi => ?_, ?_⟩
        · by_cases hir : i < r + 1
          · exact padicValGe_mono (min_le_left _ _) (hv1 i hir)
          · have : i = r + 1 := by omega
            subst this
            exact padicValGe_mono (min_le_right _ _) hv2
        · by_cases h12 : v1 ≤ v2
          · rw [min_eq_left h12]; exact hle1
          · rw [min_eq_right (le_of_not_ge h12)]; exact hle2
  rcases hmin n hn le_rfl with ⟨v, hv, hle⟩
  exact ⟨v, padicValGe_sum n hv, hle⟩

private lemma openDisk_closure {p : ℕ} {F G : FSeries}
    (hF : IsOpenDisk p F) (hG : IsOpenDisk p G) :
    IsOpenDisk p (fsAdd p F G) ∧ IsOpenDisk p (fsNeg F) ∧ IsOpenDisk p (fsMul p F G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk B
    rcases hF k hk B with ⟨NF, hNF⟩
    rcases hG k hk B with ⟨NG, hNG⟩
    refine ⟨max NF NG, fun n hn => ?_⟩
    rcases hNF n (le_trans (le_max_left _ _) hn) with ⟨v1, hv1, hle1⟩
    rcases hNG n (le_trans (le_max_right _ _) hn) with ⟨v2, hv2, hle2⟩
    refine ⟨min v1 v2, padicValGe_add (padicValGe_mono (min_le_left _ _) hv1)
      (padicValGe_mono (min_le_right _ _) hv2), ?_⟩
    by_cases h12 : v1 ≤ v2
    · rw [min_eq_left h12]; exact hle1
    · rw [min_eq_right (le_of_not_ge h12)]; exact hle2
  · intro k hk B
    rcases hF k hk B with ⟨NF, hNF⟩
    refine ⟨NF, fun n hn => ?_⟩
    rcases hNF n hn with ⟨v, hv, hle⟩
    exact ⟨v, padicValGe_neg hv, hle⟩
  · intro k hk B
    rcases openDisk_bounded_below hF hk with ⟨MF, hMF⟩
    rcases openDisk_bounded_below hG hk with ⟨MG, hMG⟩
    rcases hF k hk (B - MG) with ⟨NF, hNF⟩
    rcases hG k hk (B - MF) with ⟨NG, hNG⟩
    refine ⟨NF + NG, fun n hn => ?_⟩
    apply exists_common_val_sum (n + 1) (by omega)
    intro i hi
    by_cases h1 : NF ≤ i
    · rcases hNF i h1 with ⟨v1, hv1, hle1⟩
      rcases hMG (n - i) with ⟨v2, hv2, hle2⟩
      refine ⟨v1 + v2, padicValGe_mul hv1 hv2, ?_⟩
      have hni : ((n - i : ℕ) : ℤ) + (i : ℤ) = (n : ℤ) := by omega
      nlinarith
    · have h2 : NG ≤ n - i := by omega
      rcases hMF i with ⟨v1, hv1, hle1⟩
      rcases hNG (n - i) h2 with ⟨v2, hv2, hle2⟩
      refine ⟨v1 + v2, padicValGe_mul hv1 hv2, ?_⟩
      have hni : ((n - i : ℕ) : ℤ) + (i : ℤ) = (n : ℤ) := by omega
      nlinarith

/-! ### Part 2: Strict containment chain `A ⊊ A⟨f⟩ ⊊ 𝒪({|f| < 1}) ⊊ A^∧_f` -/

private lemma poly_to_tate {p : ℕ} (hp : 2 ≤ p) {F : FSeries} (hF : IsPoly p F) :
    IsTate p F := by
  rcases hF with ⟨N, hN⟩
  intro B
  refine ⟨N, fun n hn => Or.inl ((zpEq_zero_iff hp (F n)).mp (hN n hn))⟩

private lemma tate_to_openDisk {p : ℕ} {F : FSeries} (hF : IsTate p F) :
    IsOpenDisk p F := by
  intro k hk B
  rcases hF (max B 0) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ⟨max B 0, hN n hn, ?_⟩⟩
  have h1 : (1 : ℤ) ≤ (k : ℤ) := by omega
  have h2 : 0 ≤ max B 0 := le_max_right B 0
  have h3 : B ≤ max B 0 := le_max_left B 0
  nlinarith

private lemma exists_tate_not_poly {p : ℕ} (hp : 2 ≤ p) :
    ∃ F : FSeries, IsTate p F ∧ ¬ IsPoly p F := by
  refine ⟨fun n => (((p ^ n : ℕ) : ℤ), 0), ?_, ?_⟩
  · intro B
    refine ⟨B.toNat, fun n hn => Or.inr ⟨n, by dsimp; omega, dvd_rfl⟩⟩
  · rintro ⟨N, hN⟩
    have h0 := (zpEq_zero_iff hp _).mp (hN N le_rfl)
    have hpos : 0 < p ^ N := pow_pos (by omega : 0 < p) N
    have hne : ((p ^ N : ℕ) : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
    exact hne h0

private lemma exists_openDisk_not_tate {p : ℕ} (hp : 2 ≤ p) :
    ∃ F : FSeries, IsOpenDisk p F ∧ ¬ IsTate p F := by
  refine ⟨fun _ => (1, 0), ?_, ?_⟩
  · intro k _ B
    exact ⟨B.toNat, fun n hn => ⟨0, Or.inr ⟨0, by dsimp; omega, by simp⟩, by omega⟩⟩
  · intro hT
    rcases hT 1 with ⟨N, hN⟩
    rcases hN N le_rfl with h0 | ⟨m, hm, hdvd⟩
    · simp at h0
    · have hm1 : 1 ≤ m := by omega
      have hdvdN : p ^ m ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
      have hle : p ^ m ≤ 1 := Nat.le_of_dvd (by decide) hdvdN
      have hge : 2 ≤ p ^ m := le_trans hp (Nat.le_self_pow (by omega) p)
      omega

private lemma exists_not_openDisk {p : ℕ} (hp : 2 ≤ p) :
    ∃ F : FSeries, ¬ IsOpenDisk p F := by
  refine ⟨fun n => (1, n), ?_⟩
  intro hOD
  rcases hOD 1 le_rfl 1 with ⟨N, hN⟩
  rcases hN N le_rfl with ⟨v, hv, hle⟩
  rcases hv with h0 | ⟨m, hm, hdvd⟩
  · simp at h0
  · have hdvdN : p ^ m ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
    have hle1 : p ^ m ≤ 1 := Nat.le_of_dvd (by decide) hdvdN
    have hm0 : m = 0 := by
      by_contra hne
      have hge : 2 ≤ p ^ m := le_trans hp (Nat.le_self_pow hne p)
      omega
    have hm' : v + (N : ℤ) ≤ (m : ℤ) := hm
    omega

/-! ### Part 3 & 4: Shift operator `S_f` on `A^∧_f`, `𝒪({|f| < 1})`, and `LSeries` -/

private lemma shiftOp_ker_trivial {p : ℕ} (hp : 2 ≤ p) (y : ℕ → FSeries)
    (hker : ∀ n : ℕ, fsEq p (shiftOp p y n) (fun _ => zpZero)) :
    ∀ n : ℕ, fsEq p (y n) (fun _ => zpZero) := by
  have hind : ∀ m n : ℕ, zpEq p (y n m) zpZero := by
    intro m
    induction m with
    | zero =>
      intro n
      have h := (zpSub_eq_zero_iff hp _ _).mp (hker n 0)
      exact h
    | succ m ih =>
      intro n
      have h := (zpSub_eq_zero_iff hp _ _).mp (hker n (m + 1))
      exact zpEq_trans hp h (ih (n + 1))
  exact fun n m => hind m n

private def shiftPreimage (p : ℕ) (z : ℕ → FSeries) : ℕ → FSeries :=
  fun n m => zpSum p (fun j => z (n + j) (m - j)) (m + 1)

private lemma shiftOp_preimage {p : ℕ} (hp : 2 ≤ p) (z : ℕ → FSeries) (n : ℕ) :
    fsEq p (shiftOp p (shiftPreimage p z) n) (z n) := by
  intro m
  cases m with
  | zero =>
    simp only [shiftOp, shiftPreimage, fsShift, zpSum]
    have h1 : zpEq p (zpAdd p zpZero (z n 0)) (z n 0) := zpAdd_zero_left p (z n 0)
    have h2 : zpEq p (zpSub p (zpAdd p zpZero (z n 0)) zpZero) (zpAdd p zpZero (z n 0)) := by
      simp [zpEq, zpSub, zpAdd, zpNeg, zpZero]
    exact zpEq_trans hp h2 h1
  | succ m =>
    simp only [shiftOp, fsShift]
    -- Show shiftPreimage p z n (m + 1) ≈ zpAdd p (z n (m + 1)) (shiftPreimage p z (n + 1) m)
    have hsum_split : ∀ k : ℕ,
        zpEq p (zpSum p (fun j => z (n + j) (m + 1 - j)) (k + 1))
               (zpAdd p (z n (m + 1)) (zpSum p (fun j => z (n + 1 + j) (m - j)) k)) := by
      intro k
      induction k with
      | zero =>
        simp only [zpSum, Nat.add_zero, Nat.sub_zero]
        have h1 : zpEq p (zpAdd p zpZero (z n (m + 1))) (z n (m + 1)) := zpAdd_zero_left p _
        have h2 : zpEq p (z n (m + 1)) (zpAdd p (z n (m + 1)) zpZero) :=
          zpEq_symm (zpEq_trans hp (zpAdd_comm_eq p _ _) (zpAdd_zero_left p _))
        exact zpEq_trans hp h1 h2
      | succ k ih =>
        simp only [zpSum]
        have hterm : z (n + (k + 1)) (m + 1 - (k + 1)) = z (n + 1 + k) (m - k) := by
          congr 1 <;> omega
        rw [hterm]
        exact zpEq_trans hp (zpAdd_congr ih (zpEq_refl p _)) (zpAdd_assoc_eq p _ _ _)
    have h1 := hsum_split (m + 1)
    have h2 := zpSub_congr h1 (zpEq_refl p (shiftPreimage p z (n + 1) m))
    exact zpEq_trans hp h2 (zpSub_add_cancel _ _)

private lemma shiftPreimage_bounded {p : ℕ} {z : ℕ → FSeries}
    (hz : IsBoundedOpenDiskSeq p z) :
    IsBoundedOpenDiskSeq p (shiftPreimage p z) := by
  intro k hk
  rcases hz k hk with ⟨⟨M, hM⟩, hB⟩
  constructor
  · refine ⟨M, fun n m => ?_⟩
    apply exists_common_val_sum (m + 1) (by omega)
    intro j hj
    rcases hM (n + j) (m - j) with ⟨v, hv, hle⟩
    refine ⟨v, hv, ?_⟩
    have : ((m - j : ℕ) : ℤ) ≤ (m : ℤ) := by omega
    omega
  · intro B
    rcases hB B with ⟨N0, hN0⟩
    refine ⟨N0 + (B - M).toNat, fun n m hm => ?_⟩
    apply exists_common_val_sum (m + 1) (by omega)
    intro j hj
    by_cases h1 : N0 ≤ m - j
    · rcases hN0 (n + j) (m - j) h1 with ⟨v, hv, hle⟩
      refine ⟨v, hv, ?_⟩
      have : ((m - j : ℕ) : ℤ) ≤ (m : ℤ) := by omega
      omega
    · rcases hM (n + j) (m - j) with ⟨v, hv, hle⟩
      refine ⟨v, hv, ?_⟩
      have hj_ge : B - M ≤ (j : ℤ) := by omega
      have hmj : ((m - j : ℕ) : ℤ) + (j : ℤ) = (m : ℤ) := by omega
      omega

private lemma laurent_nontrivial_ker {p : ℕ} (hp : 2 ≤ p) :
    ∃ y : ℕ → LSeries,
      (∀ n : ℕ, ∀ i : ℤ, PadicValGe p (y n i) 0) ∧
      (∀ n : ℕ, ∀ i : ℤ, zpEq p (laurentShiftOp p y n i) zpZero) ∧
      ¬ zpEq p (y 0 0) zpZero := by
  let y : ℕ → LSeries := fun n i => if i = -(n : ℤ) then (1, 0) else zpZero
  refine ⟨y, ?_, ?_, ?_⟩
  · intro n i
    dsimp [y]
    split_ifs
    · exact Or.inr ⟨0, by omega, by simp⟩
    · exact padicValGe_zero p 0
  · intro n i
    simp only [laurentShiftOp, lsShift, y]
    have hiff : i = -(n : ℤ) ↔ i - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; omega
    by_cases h : i = -(n : ℤ)
    · rw [if_pos h, if_pos (hiff.mp h)]
      exact zpSub_self_eq_zero p _
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
      exact zpSub_self_eq_zero p _
  · intro h
    have h0 := (zpEq_zero_iff hp _).mp h
    simp [y] at h0

end OMA.S_mo_503448.Proof

theorem OMA.solution : type_of% @OMA.S_mo_503448.main := by
  intro p hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ hF hG => OMA.S_mo_503448.Proof.tate_closure hF hG
  · exact fun _ _ hF hG => OMA.S_mo_503448.Proof.openDisk_closure hF hG
  · exact fun _ hF => OMA.S_mo_503448.Proof.poly_to_tate hp hF
  · exact fun _ hF => OMA.S_mo_503448.Proof.tate_to_openDisk hF
  · exact OMA.S_mo_503448.Proof.exists_tate_not_poly hp
  · exact OMA.S_mo_503448.Proof.exists_openDisk_not_tate hp
  · exact OMA.S_mo_503448.Proof.exists_not_openDisk hp
  · exact OMA.S_mo_503448.Proof.shiftOp_ker_trivial hp
  · exact fun z => ⟨OMA.S_mo_503448.Proof.shiftPreimage p z,
      OMA.S_mo_503448.Proof.shiftOp_preimage hp z⟩
  · exact fun z hz => ⟨OMA.S_mo_503448.Proof.shiftPreimage p z,
      OMA.S_mo_503448.Proof.shiftPreimage_bounded hz,
      OMA.S_mo_503448.Proof.shiftOp_preimage hp z⟩
  · exact OMA.S_mo_503448.Proof.laurent_nontrivial_ker hp
