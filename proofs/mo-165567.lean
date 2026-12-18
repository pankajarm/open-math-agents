import OMAStatements.S_mo_165567

namespace OMA.S_mo_165567_Proof

open OMA.S_mo_165567

/-! ### Part 1: Arbitrary-rank Lorentzian Hodge Index uniqueness -/

private lemma int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact Int.mul_nonneg ha ha
  · have := Int.mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -a)
    grind

private lemma int_sq_eq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h <;> exact h

private lemma sumFin_sq_nonneg {r : Nat} (f : Fin r → Int) :
    0 ≤ sumFin (fun i => f i * f i) := by
  induction r with
  | zero => exact Int.le_refl 0
  | succ r ih =>
    unfold sumFin
    dsimp only
    have h0 := int_sq_nonneg (f ⟨0, Nat.zero_lt_succ r⟩)
    have h1 := ih (fun i => f i.succ)
    omega

private lemma sumFin_sq_eq_zero {r : Nat} (f : Fin r → Int)
    (h : sumFin (fun i => f i * f i) = 0) : ∀ i : Fin r, f i = 0 := by
  induction r with
  | zero => intro i; exact i.elim0
  | succ r ih =>
    unfold sumFin at h
    dsimp only at h
    have h0 := int_sq_nonneg (f ⟨0, Nat.zero_lt_succ r⟩)
    have h1 := sumFin_sq_nonneg (fun i : Fin r => f i.succ)
    have hf0 : f ⟨0, Nat.zero_lt_succ r⟩ = 0 := int_sq_eq_zero (by omega)
    have hrest : ∀ i : Fin r, f i.succ = 0 := ih (fun i => f i.succ) (by omega)
    intro i
    cases i using Fin.cases with
    | zero => exact hf0
    | succ j => exact hrest j

private lemma sumFin_mul_left {r : Nat} (c : Int) (f : Fin r → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction r with
  | zero => unfold sumFin; omega
  | succ r ih =>
    unfold sumFin
    dsimp only
    rw [ih (fun i => f i.succ)]
    grind

private lemma sumFin_lagrange {r : Nat} (a b : Int) (f g : Fin r → Int) :
    sumFin (fun i => (a * f i - b * g i) * (a * f i - b * g i)) =
      a * a * sumFin (fun i => f i * f i) -
      2 * a * b * sumFin (fun i => f i * g i) +
      b * b * sumFin (fun i => g i * g i) := by
  induction r with
  | zero => unfold sumFin; omega
  | succ r ih =>
    unfold sumFin
    dsimp only
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

private lemma lorentzDot_lSmul_left {r : Nat} (c : Int) (u v : VecLorentz r) :
    lorentzDot r (lSmul c u) v = c * lorentzDot r u v := by
  unfold lorentzDot lSmul
  dsimp only
  have h1 : sumFin (fun i => c * u.2 i * v.2 i) = c * sumFin (fun i => u.2 i * v.2 i) := by
    have h2 : (fun i => c * u.2 i * v.2 i) = (fun i => c * (u.2 i * v.2 i)) :=
      funext fun i => by grind
    rw [h2, sumFin_mul_left]
  rw [h1]
  grind

private lemma fst_ne_zero_of_isotropic {r : Nat} {v : VecLorentz r}
    (hne : v ≠ lZero r) (hiso : lorentzDot r v v = 0) : v.1 ≠ 0 := by
  intro hv0
  apply hne
  unfold lorentzDot at hiso
  rw [hv0, Int.zero_mul] at hiso
  have hsum : sumFin (fun i => v.2 i * v.2 i) = 0 := by omega
  have hzero := sumFin_sq_eq_zero v.2 hsum
  exact Prod.ext hv0 (funext hzero)

private lemma part1 (r : Nat) (K F F' : VecLorentz r) (m n : Int)
    (hm : 0 < m) (hn : 0 < n)
    (hprop : lSmul m K = lSmul n F)
    (hF_ne : F ≠ lZero r) (hF'_ne : F' ≠ lZero r)
    (hFF : lorentzDot r F F = 0)
    (hF'F' : lorentzDot r F' F' = 0)
    (hKF' : lorentzDot r K F' = 0) :
    lorentzDot r F F' = 0 ∧ 0 < K.1 * F.1 ∧ F.1 ≠ 0 ∧ F'.1 ≠ 0 ∧ lSmul F'.1 F = lSmul F.1 F' := by
  have hF0 : F.1 ≠ 0 := fst_ne_zero_of_isotropic hF_ne hFF
  have hF'0 : F'.1 ≠ 0 := fst_ne_zero_of_isotropic hF'_ne hF'F'
  have hFF' : lorentzDot r F F' = 0 := by
    have h1 : lorentzDot r (lSmul m K) F' = lorentzDot r (lSmul n F) F' := by rw [hprop]
    rw [lorentzDot_lSmul_left, lorentzDot_lSmul_left, hKF', Int.mul_zero] at h1
    exact (Int.mul_eq_zero.mp h1.symm).resolve_left (by omega)
  have hKF_pos : 0 < K.1 * F.1 := by
    have h1 : m * K.1 = n * F.1 := congrArg Prod.fst hprop
    have h2 : m * (K.1 * F.1) = n * (F.1 * F.1) := by grind
    have hF_sq_pos : 0 < F.1 * F.1 := by
      have hge := int_sq_nonneg F.1
      have hne : F.1 * F.1 ≠ 0 := fun h => hF0 (int_sq_eq_zero h)
      omega
    have hrhs : 0 < n * (F.1 * F.1) := Int.mul_pos hn hF_sq_pos
    by_cases hpos : 0 < K.1 * F.1
    · exact hpos
    · have hle : m * (-(K.1 * F.1)) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      grind
  have hsmul : lSmul F'.1 F = lSmul F.1 F' := by
    unfold lorentzDot at hFF hF'F' hFF'
    have hlag := sumFin_lagrange F'.1 F.1 F.2 F'.2
    have hsum0 : sumFin (fun i => (F'.1 * F.2 i - F.1 * F'.2 i) * (F'.1 * F.2 i - F.1 * F'.2 i)) = 0 := by
      rw [hlag]
      grind
    have hcoord := sumFin_sq_eq_zero (fun i => F'.1 * F.2 i - F.1 * F'.2 i) hsum0
    apply Prod.ext
    · unfold lSmul; dsimp only; grind
    · funext i; unfold lSmul; dsimp only; have := hcoord i; omega
  exact ⟨hFF', hKF_pos, hF0, hF'0, hsmul⟩

/-! ### Part 2: Kodaira fiber dichotomy and `κ(E) = 1` canonical threshold -/

private lemma prodList_pos (mults : List Nat) (h : ValidMults mults) : 0 < prodList mults := by
  induction mults with
  | nil => decide
  | cons m ms ih =>
    rcases h with ⟨hm, hms⟩
    unfold prodList
    exact Int.mul_pos (by omega) (ih hms)

private lemma multContrib_nonneg (mults : List Nat) (h : ValidMults mults) :
    0 ≤ multContrib mults := by
  induction mults with
  | nil => exact Int.le_refl 0
  | cons m ms ih =>
    rcases h with ⟨hm, hms⟩
    unfold multContrib
    have hp := prodList_pos ms hms
    have h1 : 0 ≤ ((m : Int) - 1) * prodList ms := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (m : Int) * multContrib ms := Int.mul_nonneg (by omega) (ih hms)
    omega

private lemma multContrib_pos_of_ne_nil (mults : List Nat) (h : ValidMults mults) (hne : mults ≠ []) :
    0 < multContrib mults := by
  cases mults with
  | nil => exact (hne rfl).elim
  | cons m ms =>
    rcases h with ⟨hm, hms⟩
    unfold multContrib
    have hp := prodList_pos ms hms
    have h1 : 0 < ((m : Int) - 1) * prodList ms := Int.mul_pos (by omega) hp
    have h2 : 0 ≤ (m : Int) * multContrib ms :=
      Int.mul_nonneg (by omega) (multContrib_nonneg ms hms)
    omega

private lemma part2 :
    (∀ f : KodairaFiber, isSemistable f ↔ ¬ isAdditive f) ∧
    (∀ f : KodairaFiber, f ≠ .I 0 → 1 ≤ fiberEuler f) ∧
    (∀ gC chi : Nat, ∀ mults : List Nat,
      ValidMults mults → 2 ≤ gC → 0 < kodairaCanonNum gC chi mults) ∧
    (∀ chi : Nat, ∀ mults : List Nat,
      ValidMults mults → (0 < kodairaCanonNum 1 chi mults ↔ 1 ≤ chi ∨ mults ≠ [])) ∧
    (∀ chi : Nat, ∀ mults : List Nat,
      ValidMults mults → 3 ≤ chi → 0 < kodairaCanonNum 0 chi mults) ∧
    (∀ mults : List Nat,
      ValidMults mults → (0 < kodairaCanonNum 0 2 mults ↔ mults ≠ [])) ∧
    (∀ m₁ m₂ : Nat, 2 ≤ m₁ → 2 ≤ m₂ →
      (0 < kodairaCanonNum 0 1 [m₁, m₂] ↔ ¬ (m₁ = 2 ∧ m₂ = 2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; cases f <;> simp [isSemistable, isAdditive]
  · intro f hf
    cases f with
    | I n =>
      cases n with
      | zero => exact (hf rfl).elim
      | succ k => simp [fiberEuler]
    | II | III | IV | Istar _ | IVstar | IIIstar | IIstar =>
      simp [fiberEuler]
  · intro gC chi mults hv hg
    unfold kodairaCanonNum
    have hp := prodList_pos mults hv
    have hm := multContrib_nonneg mults hv
    have h1 : 0 < (2 * (gC : Int) - 2 + (chi : Int)) * prodList mults :=
      Int.mul_pos (by omega) hp
    omega
  · intro chi mults hv
    unfold kodairaCanonNum
    have hp := prodList_pos mults hv
    have hm := multContrib_nonneg mults hv
    constructor
    · intro hpos
      by_cases hchi : 1 ≤ chi
      · exact Or.inl hchi
      · right
        intro hnil
        subst hnil
        simp [prodList, multContrib] at hpos
        omega
    · rintro (hchi | hne)
      · have h1 : 0 < (2 * ((1 : Nat) : Int) - 2 + (chi : Int)) * prodList mults :=
          Int.mul_pos (by omega) hp
        omega
      · have h1 : 0 ≤ (2 * ((1 : Nat) : Int) - 2 + (chi : Int)) * prodList mults :=
          Int.mul_nonneg (by omega) (by omega)
        have h2 := multContrib_pos_of_ne_nil mults hv hne
        omega
  · intro chi mults hv hchi
    unfold kodairaCanonNum
    have hp := prodList_pos mults hv
    have hm := multContrib_nonneg mults hv
    have h1 : 0 < (2 * ((0 : Nat) : Int) - 2 + (chi : Int)) * prodList mults :=
      Int.mul_pos (by omega) hp
    omega
  · intro mults hv
    unfold kodairaCanonNum
    have h0 : (2 * ((0 : Nat) : Int) - 2 + ((2 : Nat) : Int)) * prodList mults = 0 := by omega
    rw [h0, Int.zero_add]
    constructor
    · intro hpos hnil; subst hnil; simp [multContrib] at hpos
    · intro hne; exact multContrib_pos_of_ne_nil mults hv hne
  · intro m₁ m₂ hm1 hm2
    have heq : kodairaCanonNum 0 1 [m₁, m₂] =
        ((m₁ : Int) - 2) * ((m₂ : Int) - 2) + ((m₁ : Int) - 2) + ((m₂ : Int) - 2) := by
      simp only [kodairaCanonNum, prodList, multContrib]
      grind
    rw [heq]
    have hprod : 0 ≤ ((m₁ : Int) - 2) * ((m₂ : Int) - 2) := Int.mul_nonneg (by omega) (by omega)
    constructor
    · intro hpos h22; rcases h22 with ⟨rfl, rfl⟩; omega
    · intro hne
      by_cases h1 : m₁ = 2
      · subst h1; omega
      · omega

/-! ### Part 3: Sharpness at `κ(E) = 0` (K3 surfaces over `ℙ¹`) -/

private lemma part3 :
    (∃ F₁ F₂ : VecLorentz 2,
      lorentzDot 2 F₁ F₁ = 0 ∧ lorentzDot 2 F₂ F₂ = 0 ∧
      lorentzDot 2 (lZero 2) F₁ = 0 ∧ lorentzDot 2 (lZero 2) F₂ = 0 ∧
      lorentzDot 2 F₁ F₂ = 1) ∧
    (kodairaCanonNum 0 2 [] = 0 ∧
      totalEuler [.I 12, .I 6, .I 4, .I 2] = 24 ∧
      (∀ f, f ∈ [.I 12, .I 6, .I 4, .I 2] → isSemistable f) ∧
      totalEuler [.IIstar, .IIstar, .IV] = 24 ∧
      (∀ f, f ∈ [.IIstar, .IIstar, .IV] → isAdditive f)) ∧
    ((∀ u v : Int, ¬ (k3Poly u v = 0 ∧ k3PolyDv u v = 0 ∧ k3PolyDvv u v = 0)) ∧
      (∀ v : Int, (6 - 4 * v * v) * k3InfFiber v + (v * v * v - v) * k3InfFiberDv v = 6) ∧
      (k3Poly 0 0 = 0 ∧ k3PolyV0Du 0 = 0 ∧ k3PolyV0Duu 0 = 0 ∧ k3PolyV0Duuu 0 = -6)) := by
  refine ⟨?_, ?_, ?_⟩
  · let F₁ : VecLorentz 2 := (1, fun i => if i.val = 0 then 1 else 0)
    let F₂ : VecLorentz 2 := (1, fun i => if i.val = 1 then 1 else 0)
    exact ⟨F₁, F₂, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨rfl, rfl, ?_, rfl, ?_⟩
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> trivial
    · intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> trivial
  · refine ⟨?_, ?_, by decide⟩
    · intro u v ⟨_, _, hdvv⟩
      unfold k3PolyDvv at hdvv
      have hu2 : 0 ≤ u * u := int_sq_nonneg u
      have hu4 : 0 ≤ (u * u) * (u * u) := int_sq_nonneg (u * u)
      have hv2 : 0 ≤ v * v := int_sq_nonneg v
      have hterm : 0 ≤ 12 * (u * u * u * u + 1) * (v * v) := by
        have h1 : 0 ≤ u * u * u * u + 1 := by grind
        exact Int.mul_nonneg (by omega) hv2
      grind
    · intro v
      unfold k3InfFiber k3InfFiberDv
      grind

end OMA.S_mo_165567_Proof

theorem OMA.solution : type_of% @OMA.S_mo_165567.main :=
  ⟨OMA.S_mo_165567_Proof.part1, OMA.S_mo_165567_Proof.part2, OMA.S_mo_165567_Proof.part3⟩
