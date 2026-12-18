import OMAStatements.S_mo_193604

open OMA.S_mo_193604

/-! ### Basic `sumFin` helpers -/

private lemma sumFin_congr : ∀ (m : Nat) (f g : Fin m → Int),
    (∀ i, f i = g i) → sumFin m f = sumFin m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    simp only [sumFin]
    rw [sumFin_congr m _ _ (fun i => h i.castSucc), h (Fin.last m)]

private lemma sumFin_add : ∀ (m : Nat) (f g : Fin m → Int),
    sumFin m (fun i => f i + g i) = sumFin m f + sumFin m g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    simp only [sumFin, sumFin_add m]
    omega

private lemma sumFin_zero : ∀ (m : Nat), sumFin m (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by simp [sumFin, sumFin_zero m]

private lemma sumFin_const : ∀ (m : Nat) (c : Int), sumFin m (fun _ => c) = (m : Int) * c
  | 0, _ => by simp [sumFin]
  | m + 1, c => by
    simp only [sumFin, sumFin_const m c, Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]

private lemma sumFin_mod2_eq : ∀ (m : Nat) (f : Fin m → Int) (r : Int),
    (∀ i, f i % 2 = r) → sumFin m f % 2 = ((m : Int) * r) % 2
  | 0, _, _, _ => by simp [sumFin]
  | m + 1, f, r, h => by
    simp only [sumFin]
    have ih := sumFin_mod2_eq m (fun i => f i.castSucc) r (fun i => h i.castSucc)
    have hlast := h (Fin.last m)
    have hcast : ((m + 1 : Nat) : Int) * r = (m : Int) * r + r := by
      rw [Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]
    rw [hcast, Int.add_emod, ih, hlast]
    omega

private lemma sumFin_even_of_weight {n : Nat} {v : Fin (2 * n) → Int} (hv : InWeightLattice n v) :
    sumFin (2 * n) v % 2 = 0 := by
  by_cases hn : n = 0
  · subst hn; rfl
  · have h0 : 0 < 2 * n := by omega
    have hmod := sumFin_mod2_eq (2 * n) v (v ⟨0, h0⟩ % 2) (fun i => hv i ⟨0, h0⟩)
    rw [hmod]
    have h2 : ((2 * n : Nat) : Int) * (v ⟨0, h0⟩ % 2) = 2 * ((n : Int) * (v ⟨0, h0⟩ % 2)) := by
      rw [Int.natCast_mul, Int.mul_assoc]; rfl
    rw [h2]
    omega

private lemma sumFin_single : ∀ (m : Nat) (k : Fin m) (c : Int),
    sumFin m (fun i => if i = k then c else 0) = c
  | 0, k, _ => Fin.elim0 k
  | m + 1, k, c => by
    simp only [sumFin]
    by_cases hk : k = Fin.last m
    · subst hk
      have h0 : sumFin m (fun i : Fin m => if i.castSucc = Fin.last m then c else 0) = 0 := by
        calc sumFin m (fun i : Fin m => if i.castSucc = Fin.last m then c else 0)
            = sumFin m (fun _ => 0) := sumFin_congr m _ _ (fun i => by
              have hne : i.castSucc ≠ Fin.last m := by
                intro h; have := congrArg Fin.val h; dsimp [Fin.castSucc, Fin.last] at this; omega
              rw [if_neg hne])
          _ = 0 := sumFin_zero m
      rw [h0, if_pos rfl, Int.zero_add]
    · have hklt : k.val < m := by
        have := k.isLt
        have hne : k.val ≠ m := fun h => hk (Fin.ext h)
        omega
      let k' : Fin m := ⟨k.val, hklt⟩
      have hk_eq : k'.castSucc = k := Fin.ext rfl
      have h1 : sumFin m (fun i : Fin m => if i.castSucc = k then c else 0) =
          sumFin m (fun i : Fin m => if i = k' then c else 0) := by
        apply sumFin_congr
        intro i
        by_cases hi : i = k'
        · subst hi; rw [if_pos hk_eq, if_pos rfl]
        · have hne : i.castSucc ≠ k := fun h => hi (Fin.ext (by
            have hval := congrArg Fin.val h
            exact hval))
          rw [if_neg hne, if_neg hi]
      rw [h1, sumFin_single m k' c, if_neg (Ne.symm hk), Int.add_zero]

private lemma sumFin_nonneg : ∀ (m : Nat) (f : Fin m → Int),
    (∀ i, 0 ≤ f i) → 0 ≤ sumFin m f
  | 0, _, _ => Int.le_refl 0
  | m + 1, f, h => by
    simp only [sumFin]
    have h1 := sumFin_nonneg m (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    omega

private lemma sumFin_le_sumFin : ∀ (m : Nat) (f g : Fin m → Int),
    (∀ i, f i ≤ g i) → sumFin m f ≤ sumFin m g
  | 0, _, _, _ => Int.le_refl 0
  | m + 1, f, g, h => by
    simp only [sumFin]
    have h1 := sumFin_le_sumFin m (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    omega

/-! ### Part 1: Center quotient `P(2n) / Q(2n) ≅ (Z/2Z)^2` -/

private lemma part1 (n : Nat) (hn : 1 ≤ n) :
    (∀ v w, InWeightLattice n v → InWeightLattice n w →
      InWeightLattice n (vecAdd v w) ∧
      centerMap hn (vecAdd v w) = z2Add (centerMap hn v) (centerMap hn w)) ∧
    (∀ v, InWeightLattice n v → (centerMap hn v = (false, false) ↔ InRootLattice n v)) ∧
    (∀ c : Bool × Bool, ∃ v, InWeightLattice n v ∧ centerMap hn v = c) ∧
    (∀ S : Bool × Bool → Prop,
      S (false, false) → (∀ a b, S a → S b → S (z2Add a b)) →
      (∀ x, S x ↔ x = (false, false)) ∨
      (∀ x, S x ↔ x.1 = false) ∨
      (∀ x, S x ↔ x.2 = false) ∨
      (∀ x, S x ↔ x.1 = x.2) ∨
      (∀ x, S x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Homomorphism
    intro v w hv hw
    refine ⟨?_, ?_⟩
    · intro i j
      dsimp [vecAdd]
      rw [Int.add_emod, hv i j, hw i j, ← Int.add_emod]
    · have hsum : sumFin (2 * n) (vecAdd v w) = sumFin (2 * n) v + sumFin (2 * n) w :=
        sumFin_add (2 * n) v w
      have h0 : vecAdd v w ⟨0, by omega⟩ = v ⟨0, by omega⟩ + w ⟨0, by omega⟩ := rfl
      simp only [centerMap, z2Add, phi1, phi2, hsum, h0]
      have hve := sumFin_even_of_weight hv
      have hwe := sumFin_even_of_weight hw
      apply Prod.ext
      · dsimp only
        by_cases h1 : v ⟨0, by omega⟩ % 2 = 0 <;> by_cases h2 : w ⟨0, by omega⟩ % 2 = 0
        · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
        · rw [decide_eq_true (by omega), decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
        · rw [decide_eq_true (by omega), decide_eq_true (by omega), decide_eq_false (by omega)]; rfl
        · rw [decide_eq_false (by omega), decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
      · dsimp only
        by_cases h1 : sumFin (2 * n) v % 4 = 0 <;> by_cases h2 : sumFin (2 * n) w % 4 = 0
        · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
        · rw [decide_eq_true (by omega), decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
        · rw [decide_eq_true (by omega), decide_eq_true (by omega), decide_eq_false (by omega)]; rfl
        · rw [decide_eq_false (by omega), decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
  · -- Kernel = Q(2n)
    intro v hv
    simp only [centerMap, phi1, phi2, InRootLattice, Prod.mk.injEq, decide_eq_false_iff_not,
      Classical.not_not]
    constructor
    · rintro ⟨h0, hsum⟩
      exact ⟨fun i => by rw [hv i ⟨0, by omega⟩, h0], hsum⟩
    · rintro ⟨hall, hsum⟩
      exact ⟨hall ⟨0, by omega⟩, hsum⟩
  · -- Surjectivity
    rintro ⟨b1, b2⟩
    cases b1 <;> cases b2
    · -- (false, false): 0
      refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
      simp [centerMap, phi1, phi2, sumFin_zero]
    · -- (false, true): 2 at index 0, 0 elsewhere
      let v : Fin (2 * n) → Int := fun i => if i = ⟨0, by omega⟩ then 2 else 0
      refine ⟨v, fun i j => ?_, ?_⟩
      · dsimp [v]; split <;> split <;> omega
      · simp only [centerMap, phi1, phi2]
        have h0 : v ⟨0, by omega⟩ = 2 := if_pos rfl
        have hsum : sumFin (2 * n) v = 2 := sumFin_single (2 * n) ⟨0, by omega⟩ 2
        rw [h0, hsum]; decide
    · -- (true, false): all 1 if n even, else -1 at index 0 and 1 elsewhere
      by_cases hne : n % 2 = 0
      · refine ⟨fun _ => 1, fun _ _ => rfl, ?_⟩
        simp only [centerMap, phi1, phi2, sumFin_const]
        have hmod : ((2 * n : Nat) : Int) * 1 % 4 = 0 := by omega
        rw [hmod]; rfl
      · let v : Fin (2 * n) → Int := fun i => if i = ⟨0, by omega⟩ then -1 else 1
        refine ⟨v, fun i j => ?_, ?_⟩
        · dsimp [v]; split <;> split <;> omega
        · simp only [centerMap, phi1, phi2]
          have h0 : v ⟨0, by omega⟩ = -1 := if_pos rfl
          have hsum : sumFin (2 * n) v = (2 * n : Int) - 2 := by
            have hdecomp : v = fun i => (1 : Int) + (if i = ⟨0, by omega⟩ then (-2 : Int) else 0) := by
              funext i; dsimp [v]; split <;> omega
            rw [hdecomp, sumFin_add, sumFin_const, sumFin_single]
            omega
          rw [h0, hsum]
          have hmod : ((2 * n : Int) - 2) % 4 = 0 := by omega
          rw [hmod]; rfl
    · -- (true, true): all 1 if n odd, else -1 at index 0 and 1 elsewhere
      by_cases hne : n % 2 = 1
      · refine ⟨fun _ => 1, fun _ _ => rfl, ?_⟩
        simp only [centerMap, phi1, phi2, sumFin_const]
        have hmod : ((2 * n : Nat) : Int) * 1 % 4 = 2 := by omega
        rw [hmod]; rfl
      · let v : Fin (2 * n) → Int := fun i => if i = ⟨0, by omega⟩ then -1 else 1
        refine ⟨v, fun i j => ?_, ?_⟩
        · dsimp [v]; split <;> split <;> omega
        · simp only [centerMap, phi1, phi2]
          have h0 : v ⟨0, by omega⟩ = -1 := if_pos rfl
          have hsum : sumFin (2 * n) v = (2 * n : Int) - 2 := by
            have hdecomp : v = fun i => (1 : Int) + (if i = ⟨0, by omega⟩ then (-2 : Int) else 0) := by
              funext i; dsimp [v]; split <;> omega
            rw [hdecomp, sumFin_add, sumFin_const, sumFin_single]
            omega
          rw [h0, hsum]
          have hmod : ((2 * n : Int) - 2) % 4 = 2 := by omega
          rw [hmod]; rfl
  · -- Classification of the 5 subgroups of (Bool × Bool, z2Add)
    intro S h00 hclosed
    by_cases hft : S (false, true) <;>
    by_cases htf : S (true, false) <;>
    by_cases htt : S (true, true)
    · right; right; right; right
      rintro ⟨a, b⟩; cases a <;> cases b <;> assumption
    · exfalso; exact htt (hclosed _ _ hft htf)
    · exfalso; exact htf (hclosed _ _ hft htt)
    · right; left
      rintro ⟨a, b⟩; cases a <;> cases b <;> simp_all
    · exfalso; exact hft (hclosed _ _ htf htt)
    · right; right; left
      rintro ⟨a, b⟩; cases a <;> cases b <;> simp_all
    · right; right; right; left
      rintro ⟨a, b⟩; cases a <;> cases b <;> simp_all
    · left
      rintro ⟨a, b⟩; cases a <;> cases b <;> simp_all

/-! ### Part 2: Outer automorphism `outerFlip` -/

private lemma sumFin_outerFlip {n : Nat} (hn : 1 ≤ n) (v : Fin (2 * n) → Int) :
    sumFin (2 * n) (outerFlip v) = sumFin (2 * n) v - 2 * v ⟨2 * n - 1, by omega⟩ := by
  have hdecomp : outerFlip v = fun i => v i + (if i = ⟨2 * n - 1, by omega⟩ then -2 * v ⟨2 * n - 1, by omega⟩ else 0) := by
    funext i
    dsimp [outerFlip]
    by_cases hi : i.val + 1 = 2 * n
    · have hieq : i = ⟨2 * n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [if_pos hi, if_pos hieq, hieq]; omega
    · have hine : i ≠ ⟨2 * n - 1, by omega⟩ := fun h => by
        subst h; exact hi (Nat.sub_add_cancel (by omega))
      rw [if_neg hi, if_neg hine, Int.add_zero]
  rw [hdecomp, sumFin_add, sumFin_single]
  omega

private lemma part2 (n : Nat) (hn : 1 ≤ n) :
    (∀ v : Fin (2 * n) → Int, outerFlip (outerFlip v) = v) ∧
    (∀ v w : Fin (2 * n) → Int, dotInt (outerFlip v) (outerFlip w) = dotInt v w) ∧
    (∀ v, InWeightLattice n v ↔ InWeightLattice n (outerFlip v)) ∧
    (∀ v, InRootLattice n v ↔ InRootLattice n (outerFlip v)) ∧
    (∀ v, InSO n hn v ↔ InSO n hn (outerFlip v)) ∧
    (∀ v, InSemiSpinPlus n v ↔ InSemiSpinMinus n hn (outerFlip v)) := by
  have hinv : ∀ v : Fin (2 * n) → Int, outerFlip (outerFlip v) = v := by
    intro v; funext i; dsimp [outerFlip]; split <;> omega
  have hdot : ∀ v w : Fin (2 * n) → Int, dotInt (outerFlip v) (outerFlip w) = dotInt v w := by
    intro v w
    dsimp [dotInt]
    apply sumFin_congr
    intro i
    dsimp [outerFlip]
    split
    · exact Int.neg_mul_neg (v i) (w i)
    · rfl
  have hwt : ∀ v, InWeightLattice n v ↔ InWeightLattice n (outerFlip v) := by
    intro v
    have hmod : ∀ i, outerFlip v i % 2 = v i % 2 := fun i => by
      dsimp [outerFlip]; split <;> omega
    exact ⟨fun h i j => by rw [hmod, hmod]; exact h i j,
           fun h i j => by rw [← hmod i, ← hmod j]; exact h i j⟩
  have hphi1 : ∀ v, phi1 hn (outerFlip v) = phi1 hn v := by
    intro v
    simp only [phi1]
    have h0 : outerFlip v ⟨0, by omega⟩ = v ⟨0, by omega⟩ := by
      dsimp [outerFlip]; rw [if_neg (by omega)]
    rw [h0]
  refine ⟨hinv, hdot, hwt, ?_, ?_, ?_⟩
  · -- Preserves Q(2n)
    intro v
    simp only [InRootLattice, sumFin_outerFlip hn]
    have hmod : ∀ i, outerFlip v i % 2 = v i % 2 := fun i => by
      dsimp [outerFlip]; split <;> omega
    constructor
    · rintro ⟨hall, hsum⟩
      refine ⟨fun i => by rw [hmod]; exact hall i, ?_⟩
      have hlast := hall ⟨2 * n - 1, by omega⟩
      omega
    · rintro ⟨hall, hsum⟩
      refine ⟨fun i => by rw [← hmod]; exact hall i, ?_⟩
      have hlast : v ⟨2 * n - 1, by omega⟩ % 2 = 0 := by
        rw [← hmod]; exact hall ⟨2 * n - 1, by omega⟩
      omega
  · -- Preserves L_SO(2n)
    intro v
    dsimp only [InSO]
    rw [hwt, hphi1]
  · -- Swaps L_+(2n) <-> L_-(2n)
    intro v
    dsimp only [InSemiSpinPlus, InSemiSpinMinus]
    rw [hwt, hphi1]
    constructor
    · rintro ⟨hv, h2⟩
      refine ⟨hv, ?_⟩
      have hlast : v ⟨2 * n - 1, by omega⟩ % 2 = v ⟨0, by omega⟩ % 2 :=
        ((hwt v).mpr hv) ⟨2 * n - 1, by omega⟩ ⟨0, by omega⟩
      have hve := sumFin_even_of_weight ((hwt v).mpr hv)
      simp only [phi1, phi2, sumFin_outerFlip hn] at h2 ⊢
      have h2' : sumFin (2 * n) v % 4 = 0 := by
        simpa [decide_eq_false_iff_not] using h2
      by_cases h0 : v ⟨0, by omega⟩ % 2 = 0
      · have hd1 : decide (v ⟨0, by omega⟩ % 2 ≠ 0) = false := decide_eq_false (by omega)
        have hd2 : decide ((sumFin (2 * n) v - 2 * v ⟨2 * n - 1, by omega⟩) % 4 ≠ 0) = false :=
          decide_eq_false (by omega)
        rw [hd1, hd2]
      · have hd1 : decide (v ⟨0, by omega⟩ % 2 ≠ 0) = true := decide_eq_true (by omega)
        have hd2 : decide ((sumFin (2 * n) v - 2 * v ⟨2 * n - 1, by omega⟩) % 4 ≠ 0) = true :=
          decide_eq_true (by omega)
        rw [hd1, hd2]
    · rintro ⟨hv, h12⟩
      refine ⟨hv, ?_⟩
      have hlast : v ⟨2 * n - 1, by omega⟩ % 2 = v ⟨0, by omega⟩ % 2 :=
        ((hwt v).mpr hv) ⟨2 * n - 1, by omega⟩ ⟨0, by omega⟩
      have hve := sumFin_even_of_weight ((hwt v).mpr hv)
      simp only [phi1, phi2, sumFin_outerFlip hn] at h12 ⊢
      by_cases h0 : v ⟨0, by omega⟩ % 2 = 0
      · have hd1 : decide (v ⟨0, by omega⟩ % 2 ≠ 0) = false := decide_eq_false (by omega)
        rw [hd1] at h12
        have h2' : (sumFin (2 * n) v - 2 * v ⟨2 * n - 1, by omega⟩) % 4 = 0 := by
          simpa [decide_eq_false_iff_not] using h12.symm
        exact decide_eq_false (by omega)
      · have hd1 : decide (v ⟨0, by omega⟩ % 2 ≠ 0) = true := decide_eq_true (by omega)
        rw [hd1] at h12
        have h2' : (sumFin (2 * n) v - 2 * v ⟨2 * n - 1, by omega⟩) % 4 ≠ 0 := by
          simpa [decide_eq_true_iff] using h12.symm
        exact decide_eq_false (by omega)

/-! ### Part 3: Triality at `n = 2` (`D_4 = so(8, R)`) -/

private lemma sumFin4 (f : Fin 4 → Int) :
    sumFin 4 f = f 0 + f 1 + f 2 + f 3 := by
  simp only [sumFin, Fin.castSucc, Fin.last, Int.zero_add]
  rfl

private lemma sumFin22 (f : Fin (2 * 2) → Int) :
    sumFin (2 * 2) f = f 0 + f 1 + f 2 + f 3 :=
  sumFin4 f

private lemma triality4_weight (v : Fin 4 → Int) (hv : InWeightLattice 2 v) :
    InWeightLattice 2 (triality4 v) := by
  have h01 : v 0 % 2 = v 1 % 2 := hv 0 1
  have h02 : v 0 % 2 = v 2 % 2 := hv 0 2
  have h03 : v 0 % 2 = v 3 % 2 := hv 0 3
  have h01T : triality4 v 0 % 2 = triality4 v 1 % 2 := by
    change ((v 0 + v 1 + v 2 + v 3) / 2) % 2 = ((v 0 + v 1 - v 2 - v 3) / 2) % 2; omega
  have h02T : triality4 v 0 % 2 = triality4 v 2 % 2 := by
    change ((v 0 + v 1 + v 2 + v 3) / 2) % 2 = ((v 0 - v 1 + v 2 - v 3) / 2) % 2; omega
  have h03T : triality4 v 0 % 2 = triality4 v 3 % 2 := by
    change ((v 0 + v 1 + v 2 + v 3) / 2) % 2 = ((v 0 - v 1 - v 2 + v 3) / 2) % 2; omega
  have hpi : ∀ i : Fin 4, triality4 v i % 2 = triality4 v 0 % 2 := fun i => by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact h01T.symm
    | ⟨2, _⟩ => exact h02T.symm
    | ⟨3, _⟩ => exact h03T.symm
  intro i j; rw [hpi i, hpi j]

private lemma part3 :
    (∀ v, InWeightLattice 2 v → triality4 (triality4 v) = v) ∧
    (∀ v w, InWeightLattice 2 v → InWeightLattice 2 w →
      dotInt (triality4 v) (triality4 w) = dotInt v w) ∧
    (∀ v, InWeightLattice 2 v → InWeightLattice 2 (triality4 v)) ∧
    (∀ v, InRootLattice 2 v → InRootLattice 2 (triality4 v)) ∧
    (∀ v, InWeightLattice 2 v → (InSO 2 (by omega) v ↔ InSemiSpinPlus 2 (triality4 v))) := by
  have hwt4 : ∀ v, InWeightLattice 2 v →
      v 0 % 2 = v 1 % 2 ∧ v 0 % 2 = v 2 % 2 ∧ v 0 % 2 = v 3 % 2 := fun v hv =>
    ⟨hv 0 1, hv 0 2, hv 0 3⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Involution
    intro v hv
    rcases hwt4 v hv with ⟨h01, h02, h03⟩
    funext i
    match i with
    | ⟨0, _⟩ => dsimp [triality4]; omega
    | ⟨1, _⟩ => dsimp [triality4]; omega
    | ⟨2, _⟩ => dsimp [triality4]; omega
    | ⟨3, _⟩ => dsimp [triality4]; omega
  · -- Isometry
    intro v w hv hw
    rcases hwt4 v hv with ⟨hv01, hv02, hv03⟩
    rcases hwt4 w hw with ⟨hw01, hw02, hw03⟩
    dsimp [dotInt]
    rw [sumFin4, sumFin4]
    dsimp [triality4]
    let v0 := v 0; let v1 := v 1; let v2 := v 2; let v3 := v 3
    let w0 := w 0; let w1 := w 1; let w2 := w 2; let w3 := w 3
    have hmul4 : 4 * (((v0 + v1 + v2 + v3) / 2) * ((w0 + w1 + w2 + w3) / 2) +
                      ((v0 + v1 - v2 - v3) / 2) * ((w0 + w1 - w2 - w3) / 2) +
                      ((v0 - v1 + v2 - v3) / 2) * ((w0 - w1 + w2 - w3) / 2) +
                      ((v0 - v1 - v2 + v3) / 2) * ((w0 - w1 - w2 + w3) / 2)) =
                 4 * (v0 * w0 + v1 * w1 + v2 * w2 + v3 * w3) := by
      have ha : 2 * ((v0 + v1 + v2 + v3) / 2) = v0 + v1 + v2 + v3 := by omega
      have hb : 2 * ((v0 + v1 - v2 - v3) / 2) = v0 + v1 - v2 - v3 := by omega
      have hc : 2 * ((v0 - v1 + v2 - v3) / 2) = v0 - v1 + v2 - v3 := by omega
      have hd : 2 * ((v0 - v1 - v2 + v3) / 2) = v0 - v1 - v2 + v3 := by omega
      have he : 2 * ((w0 + w1 + w2 + w3) / 2) = w0 + w1 + w2 + w3 := by omega
      have hf : 2 * ((w0 + w1 - w2 - w3) / 2) = w0 + w1 - w2 - w3 := by omega
      have hg : 2 * ((w0 - w1 + w2 - w3) / 2) = w0 - w1 + w2 - w3 := by omega
      have hh : 2 * ((w0 - w1 - w2 + w3) / 2) = w0 - w1 - w2 + w3 := by omega
      have h4 : ∀ x y : Int, 4 * (x * y) = (2 * x) * (2 * y) := fun x y => by
        rw [show (4 : Int) = 2 * 2 from rfl, Int.mul_assoc, ← Int.mul_assoc 2 x,
            Int.mul_comm 2 x, Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm x 2]
      rw [Int.mul_add, Int.mul_add, Int.mul_add, h4, h4, h4, h4, ha, hb, hc, hd, he, hf, hg, hh]
      simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
      omega
    exact Int.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) hmul4
  · -- Preserves P(4)
    exact triality4_weight
  · -- Preserves Q(4)
    intro v ⟨hall, hsum⟩
    have h0 : v 0 % 2 = 0 := hall 0
    have h1 : v 1 % 2 = 0 := hall 1
    have h2 : v 2 % 2 = 0 := hall 2
    have h3 : v 3 % 2 = 0 := hall 3
    rw [sumFin22] at hsum
    refine ⟨?_, ?_⟩
    · intro i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => dsimp [triality4]; omega
    · rw [sumFin22]; dsimp [triality4]; omega
  · -- Swaps L_SO(4) <-> L_+(4)
    intro v hv
    rcases hwt4 v hv with ⟨h01, h02, h03⟩
    have hwtT : InWeightLattice 2 (triality4 v) := triality4_weight v hv
    have hsumT : sumFin (2 * 2) (triality4 v) = 2 * v 0 := by
      rw [sumFin22]
      change (v 0 + v 1 + v 2 + v 3) / 2 + (v 0 + v 1 - v 2 - v 3) / 2 +
             (v 0 - v 1 + v 2 - v 3) / 2 + (v 0 - v 1 - v 2 + v 3) / 2 = 2 * v 0
      omega
    simp only [InSO, InSemiSpinPlus, phi1, phi2, hsumT, decide_eq_false_iff_not, Classical.not_not]
    exact ⟨fun ⟨_, h0⟩ => ⟨hwtT, by change v 0 % 2 = 0 at h0; omega⟩,
           fun ⟨_, hsum⟩ => ⟨hv, by change v 0 % 2 = 0; omega⟩⟩

/-! ### Part 4: Norm obstruction for `n ≥ 3` -/

private lemma int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg h2 h2

private lemma normSq_even_sum4_mod4 : ∀ (m : Nat) (v : Fin m → Int),
    (∀ i, v i % 2 = 0) → sumFin m (fun i => v i * v i) = 4 → sumFin m v % 4 ≠ 0
  | 0, _, _, h4 => by simp [sumFin] at h4
  | m + 1, v, heven, h4 => by
    simp only [sumFin] at h4 ⊢
    have hlast_e := heven (Fin.last m)
    have hrest_nn : 0 ≤ sumFin m (fun i => v i.castSucc * v i.castSucc) :=
      sumFin_nonneg m _ (fun i => int_sq_nonneg (v i.castSucc))
    have hlast_nn : 0 ≤ v (Fin.last m) * v (Fin.last m) := int_sq_nonneg _
    have hlast_cases : v (Fin.last m) = 0 ∨ v (Fin.last m) = 2 ∨ v (Fin.last m) = -2 := by
      have hle : v (Fin.last m) * v (Fin.last m) ≤ 4 := by omega
      have habs : -2 ≤ v (Fin.last m) ∧ v (Fin.last m) ≤ 2 := by
        constructor
        · exact Classical.byContradiction fun hlt => by
            have h3 : 3 ≤ -v (Fin.last m) := by omega
            have := Int.mul_le_mul h3 h3 (by omega) (by omega)
            rw [Int.neg_mul_neg] at this; omega
        · exact Classical.byContradiction fun hgt => by
            have h3 : 3 ≤ v (Fin.last m) := by omega
            have := Int.mul_le_mul h3 h3 (by omega) (by omega)
            omega
      omega
    rcases hlast_cases with h0 | h2 | hm2
    · rw [h0] at h4 ⊢
      have h4' : sumFin m (fun i => v i.castSucc * v i.castSucc) = 4 := by omega
      have ih := normSq_even_sum4_mod4 m (fun i => v i.castSucc) (fun i => heven i.castSucc) h4'
      omega
    · have hrest0 : sumFin m (fun i => v i.castSucc * v i.castSucc) = 0 := by rw [h2] at h4; omega
      have hall0 : ∀ i : Fin m, v i.castSucc = 0 := by
        have hzero : ∀ (k : Nat) (f : Fin k → Int),
            sumFin k (fun i => f i * f i) = 0 → ∀ i, f i = 0 := by
          intro k
          induction k with
          | zero => intro _ _ i; exact Fin.elim0 i
          | succ k ih =>
            intro f hf i
            simp only [sumFin] at hf
            have h1 := sumFin_nonneg k (fun j => f j.castSucc * f j.castSucc) (fun j => int_sq_nonneg _)
            have h2 := int_sq_nonneg (f (Fin.last k))
            have hlast0 : f (Fin.last k) = 0 := by
              have hsq : f (Fin.last k) * f (Fin.last k) = 0 := by omega
              rcases Int.mul_eq_zero.mp hsq with h | h <;> exact h
            by_cases hi : i = Fin.last k
            · rw [hi]; exact hlast0
            · have hilt : i.val < k := by
                have := i.isLt; have hne : i.val ≠ k := fun h => hi (Fin.ext h); omega
              have hrest : sumFin k (fun j => f j.castSucc * f j.castSucc) = 0 := by omega
              exact ih (fun j => f j.castSucc) hrest ⟨i.val, hilt⟩
        exact hzero m (fun i => v i.castSucc) hrest0
      have hsum0 : sumFin m (fun i => v i.castSucc) = 0 := by
        rw [← sumFin_zero m]; exact sumFin_congr m _ _ hall0
      rw [hsum0, h2]; omega
    · have hrest0 : sumFin m (fun i => v i.castSucc * v i.castSucc) = 0 := by rw [hm2] at h4; omega
      have hall0 : ∀ i : Fin m, v i.castSucc = 0 := by
        have hzero : ∀ (k : Nat) (f : Fin k → Int),
            sumFin k (fun i => f i * f i) = 0 → ∀ i, f i = 0 := by
          intro k
          induction k with
          | zero => intro _ _ i; exact Fin.elim0 i
          | succ k ih =>
            intro f hf i
            simp only [sumFin] at hf
            have h1 := sumFin_nonneg k (fun j => f j.castSucc * f j.castSucc) (fun j => int_sq_nonneg _)
            have h2 := int_sq_nonneg (f (Fin.last k))
            have hlast0 : f (Fin.last k) = 0 := by
              have hsq : f (Fin.last k) * f (Fin.last k) = 0 := by omega
              rcases Int.mul_eq_zero.mp hsq with h | h <;> exact h
            by_cases hi : i = Fin.last k
            · rw [hi]; exact hlast0
            · have hilt : i.val < k := by
                have := i.isLt; have hne : i.val ≠ k := fun h => hi (Fin.ext h); omega
              have hrest : sumFin k (fun j => f j.castSucc * f j.castSucc) = 0 := by omega
              exact ih (fun j => f j.castSucc) hrest ⟨i.val, hilt⟩
        exact hzero m (fun i => v i.castSucc) hrest0
      have hsum0 : sumFin m (fun i => v i.castSucc) = 0 := by
        rw [← sumFin_zero m]; exact sumFin_congr m _ _ hall0
      rw [hsum0, hm2]; omega

private lemma normSq_ge_of_odd {n : Nat} {v : Fin (2 * n) → Int} (hodd : ∀ i, v i % 2 ≠ 0) :
    (2 * n : Int) ≤ normSq v := by
  dsimp [normSq, dotInt]
  have h1 : ∀ i : Fin (2 * n), (1 : Int) ≤ v i * v i := by
    intro i
    have hi := hodd i
    have hne : v i ≠ 0 := by omega
    by_cases hp : 1 ≤ v i
    · have := Int.mul_le_mul hp hp (by omega) (by omega); omega
    · have hm : 1 ≤ -v i := by omega
      have := Int.mul_le_mul hm hm (by omega) (by omega)
      rw [Int.neg_mul_neg] at this; omega
  have hle := sumFin_le_sumFin (2 * n) (fun _ => (1 : Int)) (fun i => v i * v i) h1
  rw [sumFin_const, Int.mul_one] at hle
  exact hle

private lemma part4 (n : Nat) (hn : 3 ≤ n) :
    (∃ v, InSO n (by omega) v ∧ normSq v = 4) ∧
    (∀ v, InSemiSpinPlus n v → normSq v ≠ 4) ∧
    (∀ v, InSemiSpinMinus n (by omega) v → normSq v ≠ 4) ∧
    (¬ ∃ f : (Fin (2 * n) → Int) → (Fin (2 * n) → Int),
      (∀ v, normSq (f v) = normSq v) ∧
      (∀ v, InSO n (by omega) v → InSemiSpinPlus n (f v))) ∧
    (¬ ∃ f : (Fin (2 * n) → Int) → (Fin (2 * n) → Int),
      (∀ v, normSq (f v) = normSq v) ∧
      (∀ v, InSO n (by omega) v → InSemiSpinMinus n (by omega) (f v))) := by
  have hSO4 : ∃ v, InSO n (by omega) v ∧ normSq v = 4 := by
    let v : Fin (2 * n) → Int := fun i => if i = ⟨0, by omega⟩ then 2 else 0
    refine ⟨v, ⟨fun i j => ?_, ?_⟩, ?_⟩
    · dsimp [v]; split <;> split <;> omega
    · simp only [phi1]; have h0 : v ⟨0, by omega⟩ = 2 := if_pos rfl; rw [h0]; decide
    · dsimp [normSq, dotInt]
      have hsq : (fun i => v i * v i) = fun i => if i = ⟨0, by omega⟩ then (4 : Int) else 0 := by
        funext i; dsimp [v]; split <;> rfl
      rw [hsq, sumFin_single]
  have hPlus : ∀ v, InSemiSpinPlus n v → normSq v ≠ 4 := by
    intro v ⟨hv, h2⟩ h4
    by_cases h0 : v ⟨0, by omega⟩ % 2 = 0
    · have heven : ∀ i, v i % 2 = 0 := fun i => by rw [hv i ⟨0, by omega⟩, h0]
      have hsum0 : sumFin (2 * n) v % 4 = 0 := by
        simp only [phi2, decide_eq_false_iff_not, Classical.not_not] at h2; exact h2
      exact normSq_even_sum4_mod4 (2 * n) v heven h4 hsum0
    · have hodd : ∀ i, v i % 2 ≠ 0 := fun i => by rw [hv i ⟨0, by omega⟩]; exact h0
      have hge := normSq_ge_of_odd hodd
      omega
  have hMinus : ∀ v, InSemiSpinMinus n (by omega) v → normSq v ≠ 4 := by
    intro v ⟨hv, h12⟩ h4
    by_cases h0 : v ⟨0, by omega⟩ % 2 = 0
    · have heven : ∀ i, v i % 2 = 0 := fun i => by rw [hv i ⟨0, by omega⟩, h0]
      have hsum0 : sumFin (2 * n) v % 4 = 0 := by
        simp only [phi1, phi2, h0] at h12
        simp_all
      exact normSq_even_sum4_mod4 (2 * n) v heven h4 hsum0
    · have hodd : ∀ i, v i % 2 ≠ 0 := fun i => by rw [hv i ⟨0, by omega⟩]; exact h0
      have hge := normSq_ge_of_odd hodd
      omega
  refine ⟨hSO4, hPlus, hMinus, ?_, ?_⟩
  · rintro ⟨f, hnorm, hmap⟩
    rcases hSO4 with ⟨v, hvSO, hv4⟩
    exact hPlus (f v) (hmap v hvSO) (by rw [hnorm, hv4])
  · rintro ⟨f, hnorm, hmap⟩
    rcases hSO4 with ⟨v, hvSO, hv4⟩
    exact hMinus (f v) (hmap v hvSO) (by rw [hnorm, hv4])

theorem OMA.solution : type_of% @OMA.S_mo_193604.main :=
  ⟨part1, part2, part3, part4⟩
