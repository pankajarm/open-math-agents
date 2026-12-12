import OMAStatements.S_mo_373040
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_373040

namespace OMA.X373040

/-! ## Basic conversions -/

lemma finSum_eq : ∀ (n : ℕ) (f : Fin n → ℤ), finSum n f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by rw [finSum, finSum_eq n, Fin.sum_univ_castSucc]

def snocEquiv (k : ℕ) : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) where
  toFun p := maskSnoc p.1 p.2
  invFun s := (fun i => s i.castSucc, s (Fin.last k))
  left_inv p := by
    obtain ⟨s, b⟩ := p
    ext i
    · simp [maskSnoc]
    · simp [maskSnoc]
  right_inv s := by
    funext i
    simp only [maskSnoc]
    split_ifs with h
    · rfl
    · have : i = Fin.last k := Fin.ext (by simp; omega)
      rw [this]

lemma maskSum_eq : ∀ (k : ℕ) (f : (Fin k → Bool) → ℤ), maskSum k f = ∑ s, f s
  | 0, f => by
    rw [maskSum, Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  | k + 1, f => by
    rw [maskSum, maskSum_eq k, maskSum_eq k, ← Fintype.sum_equiv (snocEquiv k) _ f (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [snocEquiv, add_comm]

lemma maskEq_iff : ∀ {k : ℕ} (s t : Fin k → Bool), maskEq s t = true ↔ s = t
  | 0, s, t => by
    simp only [maskEq, true_iff]
    funext i; exact i.elim0
  | k + 1, s, t => by
    rw [maskEq, Bool.and_eq_true, maskEq_iff, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      induction i using Fin.lastCases with
      | last => exact h1
      | cast j => exact congrFun h2 j
    · rintro rfl; exact ⟨rfl, rfl⟩

lemma maskEq_eq {k : ℕ} (s t : Fin k → Bool) : maskEq s t = decide (s = t) := by
  rw [Bool.eq_iff_iff, maskEq_iff, decide_eq_true_iff]

lemma basis_eq {k : ℕ} (s t : Fin k → Bool) : basis s t = if s = t then 1 else 0 := by
  simp [basis, maskEq_eq]

lemma allIn_iff : ∀ (n : ℕ) (p : Fin n → Bool),
    isOpenChain.allIn n p = true ↔ ∀ i, p i = true
  | 0, p => by simp [isOpenChain.allIn]
  | n + 1, p => by
    rw [isOpenChain.allIn, Bool.and_eq_true, allIn_iff n]
    constructor
    · rintro ⟨h1, h2⟩ i
      induction i using Fin.lastCases with
      | last => exact h1
      | cast j => exact h2 j
    · intro h; exact ⟨h _, fun j => h _⟩

/-! ## Koszul signs -/

lemma ks_add (a b : ℤ) : koszulSign (a + b) = koszulSign a * koszulSign b := by
  unfold koszulSign
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · have : (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 = 1 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 = 1 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]

lemma ks_two_mul (c : ℤ) : koszulSign (2 * c) = 1 := by
  unfold koszulSign
  have : 2 * c % 2 = 0 := by omega
  simp [this]

lemma ks_one : koszulSign 1 = -1 := by decide

lemma ks_add_two_mul (a c : ℤ) : koszulSign (a + 2 * c) = koszulSign a := by
  rw [ks_add, ks_two_mul, mul_one]

lemma ks_succ (a : ℤ) : koszulSign (a + 1) = - koszulSign a := by
  rw [ks_add, ks_one, mul_neg_one]

lemma ks_eq_of {a b : ℤ} (c : ℤ) (h : a = b + 2 * c) : koszulSign a = koszulSign b := by
  rw [h, ks_add_two_mul]

lemma ks_sq (a : ℤ) : koszulSign a * koszulSign a = 1 := by
  rw [← ks_add, ← two_mul, ks_two_mul]

/-! ## Finset / mask correspondence -/

def toMask {m : ℕ} (S : Finset (Fin m)) : Fin m → Bool := fun i => decide (i ∈ S)

def finsetMaskEquiv (m : ℕ) : Finset (Fin m) ≃ (Fin m → Bool) where
  toFun := toMask
  invFun s := Finset.univ.filter (fun i => s i = true)
  left_inv S := by ext i; simp [toMask]
  right_inv s := by funext i; simp [toMask]

lemma sum_masks {m : ℕ} (F : (Fin m → Bool) → ℤ) :
    ∑ s, F s = ∑ S : Finset (Fin m), F (toMask S) :=
  (Fintype.sum_equiv (finsetMaskEquiv m) _ _ (fun _ => rfl)).symm

lemma card_toMask {m : ℕ} (S : Finset (Fin m)) : (maskCard (toMask S) : ℤ) = S.card := by
  unfold maskCard
  rw [finSum_eq]
  have h : (∑ i, if toMask S i = true then (1 : ℤ) else 0) = S.card := by
    simp [toMask]
  rw [h]; simp

end OMA.X373040

namespace OMA.X373040

/-! ## Part I -/

section partI
variable {m : ℕ} (P : FinPoset m)

abbrev ltP (a b : Fin m) : Prop := P.le a b = true ∧ a ≠ b

abbrev chainP (a b : Fin m) (S : Finset (Fin m)) : Prop :=
  (∀ x ∈ S, ltP P a x ∧ ltP P x b) ∧ ∀ x ∈ S, ∀ y ∈ S, P.le x y = true ∨ P.le y x = true

def chiF (a b : Fin m) : ℤ :=
  ∑ S : Finset (Fin m), if chainP P a b S then koszulSign ((S.card : ℤ) + 1) else 0

lemma isOpenChain_iff (a b : Fin m) (S : Finset (Fin m)) :
    isOpenChain P.le a b (toMask S) = true ↔ chainP P a b S := by
  simp only [isOpenChain, Bool.and_eq_true, allIn_iff]
  simp [toMask, strictLt, chainP, ltP]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
    · have := h1 x; tauto
    · have := h2 x y; tauto
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => ?_, fun x y => ?_⟩
    · by_cases hx : x ∈ S
      · have := h1 x hx; tauto
      · tauto
    · by_cases hx : x ∈ S
      · by_cases hy : y ∈ S
        · have := h2 x hx y hy; tauto
        · tauto
      · tauto

lemma chi_eq (a b : Fin m) : orderComplexChi P.le a b = chiF P a b := by
  unfold orderComplexChi chiF
  rw [maskSum_eq, sum_masks]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [card_toMask]
  by_cases h : chainP P a b S
  · rw [if_pos ((isOpenChain_iff P a b S).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((isOpenChain_iff P a b S).mp h')), if_neg h]

lemma max_exists (S : Finset (Fin m)) :
    (∀ x ∈ S, ∀ y ∈ S, P.le x y = true ∨ P.le y x = true) → S.Nonempty →
      ∃ x ∈ S, ∀ y ∈ S, P.le y x = true := by
  induction S using Finset.induction_on with
  | empty => intro _ h; exact absurd h Finset.not_nonempty_empty
  | insert a S ha ih =>
    intro hc _
    by_cases hS : S.Nonempty
    · obtain ⟨x, hx, hmax⟩ := ih (fun x hx y hy =>
        hc x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)) hS
      rcases hc a (Finset.mem_insert_self a S) x (Finset.mem_insert_of_mem hx) with h | h
      · refine ⟨x, Finset.mem_insert_of_mem hx, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact h
        · exact hmax y hy
      · refine ⟨a, Finset.mem_insert_self a S, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact P.le_refl _
        · exact P.le_trans _ _ _ (hmax y hy) h
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      refine ⟨a, Finset.mem_insert_self a _, fun y hy => ?_⟩
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact P.le_refl _
      · simp at hy

lemma count_max (a b : Fin m) (S : Finset (Fin m)) (g : ℤ) :
    ∑ x : Fin m, (if chainP P a b S ∧ x ∈ S ∧ ∀ y ∈ S, P.le y x = true then g else 0) =
      if chainP P a b S ∧ S.Nonempty then g else 0 := by
  by_cases h : chainP P a b S ∧ S.Nonempty
  · rw [if_pos h]
    obtain ⟨x0, hx0, hmax⟩ := max_exists P S h.1.2 h.2
    rw [Finset.sum_eq_single x0]
    · rw [if_pos ⟨h.1, hx0, hmax⟩]
    · intro x _ hne
      rw [if_neg]
      rintro ⟨_, hx, hm⟩
      exact hne (P.le_antisymm _ _ (hmax x hx) (hm x0 hx0))
    · intro h'; exact absurd (Finset.mem_univ x0) h'
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg]
    rintro ⟨hc, hx, _⟩
    exact h ⟨hc, x, hx⟩

lemma ltP_trans {x y z : Fin m} (h1 : ltP P x y) (h2 : ltP P y z) : ltP P x z := by
  refine ⟨P.le_trans _ _ _ h1.1 h2.1, fun h => ?_⟩
  subst h
  exact h1.2 (P.le_antisymm _ _ h1.1 h2.1)

lemma fiber_sum (a b x : Fin m) (hx : ltP P a x ∧ ltP P x b) :
    (∑ T : Finset (Fin m), if chainP P a x T then koszulSign ((T.card : ℤ) + 1) else 0) =
      - ∑ S : Finset (Fin m), if chainP P a b S ∧ x ∈ S ∧ ∀ y ∈ S, P.le y x = true
        then koszulSign ((S.card : ℤ) + 1) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (insert x) (fun S => S.erase x) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    obtain ⟨h1, h2⟩ := hT
    refine ⟨⟨fun y hy => ?_, fun y hy z hz => ?_⟩, Finset.mem_insert_self x T, fun y hy => ?_⟩
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact ⟨(h1 y hy).1, ltP_trans P (h1 y hy).2 hx.2⟩
    · rcases Finset.mem_insert.mp hy with hyx | hy' <;>
        rcases Finset.mem_insert.mp hz with hzx | hz'
      · subst hyx; subst hzx; exact Or.inl (P.le_refl _)
      · subst hyx; exact Or.inr (h1 z hz').2.1
      · subst hzx; exact Or.inl (h1 y hy').2.1
      · exact h2 y hy' z hz'
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact P.le_refl _
      · exact (h1 y hy).2.1
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    obtain ⟨⟨h1, h2⟩, _, h3⟩ := hS
    refine ⟨fun y hy => ?_, fun y hy z hz => h2 y (Finset.mem_of_mem_erase hy) z
      (Finset.mem_of_mem_erase hz)⟩
    obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
    exact ⟨(h1 y hy).1, h3 y hy, hne⟩
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    refine Finset.erase_insert fun hxT => ?_
    exact (hT.1 x hxT).2.2 rfl
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.insert_erase hS.2.1
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    have hxT : x ∉ T := fun hxT => (hT.1 x hxT).2.2 rfl
    rw [Finset.card_insert_of_notMem hxT]
    push_cast
    rw [ks_succ ((T.card : ℤ) + 1), neg_neg]

lemma chi_rec (a b : Fin m) :
    chiF P a b = -1 - ∑ x : Fin m, if ltP P a x ∧ ltP P x b then chiF P a x else 0 := by
  have hsplit : chiF P a b = (if chainP P a b ∅ then koszulSign (((∅ : Finset (Fin m)).card : ℤ) + 1) else 0) +
      ∑ S : Finset (Fin m), if chainP P a b S ∧ S.Nonempty then koszulSign ((S.card : ℤ) + 1) else 0 := by
    unfold chiF
    have hpt : ∀ S : Finset (Fin m), (if chainP P a b S then koszulSign ((S.card : ℤ) + 1) else 0) =
        (if S = ∅ then (if chainP P a b ∅ then koszulSign (((∅ : Finset (Fin m)).card : ℤ) + 1) else 0) else 0) +
        (if chainP P a b S ∧ S.Nonempty then koszulSign ((S.card : ℤ) + 1) else 0) := by
      intro S
      by_cases hS : S = ∅
      · subst hS; simp
      · rw [if_neg hS, zero_add]
        have : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
        by_cases hc : chainP P a b S
        · rw [if_pos hc, if_pos ⟨hc, this⟩]
        · rw [if_neg hc, if_neg (fun h => hc h.1)]
    rw [Finset.sum_congr rfl fun S _ => hpt S, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hempty : chainP P a b ∅ := ⟨by simp, by simp⟩
  rw [hsplit, if_pos hempty, Finset.card_empty]
  have h2 : (∑ x : Fin m, if ltP P a x ∧ ltP P x b then chiF P a x else 0) =
      - ∑ S : Finset (Fin m), if chainP P a b S ∧ S.Nonempty then koszulSign ((S.card : ℤ) + 1) else 0 := by
    have e1 : ∀ x : Fin m, (if ltP P a x ∧ ltP P x b then chiF P a x else 0) =
        - ∑ S : Finset (Fin m), if chainP P a b S ∧ x ∈ S ∧ ∀ y ∈ S, P.le y x = true
          then koszulSign ((S.card : ℤ) + 1) else 0 := by
      intro x
      by_cases hx : ltP P a x ∧ ltP P x b
      · rw [if_pos hx]; exact fiber_sum P a b x hx
      · rw [if_neg hx, eq_comm, neg_eq_zero]
        refine Finset.sum_eq_zero fun S _ => ?_
        rw [if_neg]
        rintro ⟨hc, hxS, _⟩
        exact hx (hc.1 x hxS)
    rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_neg_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← count_max P a b S]
  rw [h2]
  simp [koszulSign]

lemma mob_rec (mu : Fin m → Fin m → ℤ) (hmu : IsMobius P mu) (a b : Fin m)
    (hab : strictLt P.le a b = true) :
    mu a b = -1 - ∑ x : Fin m, if ltP P a x ∧ ltP P x b then mu a x else 0 := by
  have h := hmu.2.1 a b hab
  rw [finSum_eq] at h
  have hab' : P.le a b = true ∧ a ≠ b := by
    simp [strictLt] at hab; exact hab
  have hpt : ∀ x, (if (P.le a x && P.le x b) = true then mu a x else 0) =
      (if x = a then 1 else 0) + (if x = b then mu a b else 0) +
        (if ltP P a x ∧ ltP P x b then mu a x else 0) := by
    intro x
    by_cases hxa : x = a
    · subst hxa
      simp [P.le_refl, hab'.1, hab'.2, hmu.1]
    · by_cases hxb : x = b
      · subst hxb
        simp [P.le_refl, hab'.1, hxa]
      · simp only [hxa, hxb, if_false, zero_add, Bool.and_eq_true]
        by_cases h1 : P.le a x = true ∧ P.le x b = true
        · rw [if_pos h1, if_pos ⟨⟨h1.1, Ne.symm hxa⟩, ⟨h1.2, hxb⟩⟩]
        · rw [if_neg h1, if_neg]
          rintro ⟨⟨h2, _⟩, ⟨h3, _⟩⟩
          exact h1 ⟨h2, h3⟩
  rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ a, Finset.sum_ite_eq' Finset.univ b] at h
  simp only [Finset.mem_univ, if_true] at h
  linarith

lemma hall (mu : Fin m → Fin m → ℤ) (hmu : IsMobius P mu) (a : Fin m) :
    ∀ b, strictLt P.le a b = true → mu a b = chiF P a b := by
  intro b
  induction hN : (Finset.univ.filter (fun x => ltP P x b)).card using Nat.strong_induction_on
    generalizing b with
  | _ N ih =>
    intro hab
    rw [mob_rec P mu hmu a b hab, chi_rec P a b]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ltP P a x ∧ ltP P x b
    · rw [if_pos hx, if_pos hx]
      refine ih _ ?_ x rfl ?_
      · rw [← hN]
        apply Finset.card_lt_card
        refine ⟨fun y hy => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact ltP_trans P hy hx.2
        · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩)
          exact (Finset.mem_filter.mp this).2.2 rfl
      · simp [strictLt, hx.1.1, hx.1.2]
    · rw [if_neg hx, if_neg hx]

end partI

end OMA.X373040

namespace OMA.X373040

/-! ## Part III -/

def mixL : SubspaceLattice where
  Elem := Fin 5
  beq x y := x == y
  beq_iff x y := beq_iff_eq
  le x y := mixLe x y = true
  join := mixJoin
  meet := mixMeet
  bot := 0
  cdim := mixCdim
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  bot_le := by decide
  le_join_left := by decide
  le_join_right := by decide
  join_le := by decide
  meet_le_left := by decide
  meet_le_right := by decide
  le_meet := by decide
  cdim_bot := rfl
  cdim_mono := by decide
  cdim_strict_mono := by decide
  cdim_submod := by decide

def mixP : FinPoset 5 where
  le := mixLe
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

def mixMu (a b : Fin 5) : ℤ :=
  if a = b then 1 else if mixLe a b = true then (if a = 0 ∧ b = 4 then 2 else -1) else 0

lemma mixMu_mob : IsMobius mixP mixMu := by
  refine ⟨by decide, ?_, by decide⟩
  unfold mixP
  decide

theorem part3 : ∃ (L : SubspaceLattice) (P : FinPoset 5) (mu : Fin 5 → Fin 5 → Int),
      (∃ (h : L.Elem = Fin 5),
        let cast : Fin 5 → L.Elem := fun x => h.symm.rec x
        let A : Fin 3 → L.Elem := fun i => cast (mixArr i)
        (∀ x, L.cdim (cast x) = mixCdim x) ∧
        (∀ x y, L.join (cast x) (cast y) = cast (mixJoin x y)) ∧
        (∀ x y, L.meet (cast x) (cast y) = cast (mixMeet x y)) ∧
        atomicDeg L A (mask3 true false false) = 1 ∧
        atomicDeg L A (mask3 false true false) = 3 ∧
        atomicDeg L A (mask3 false false true) = 3 ∧
        atomicDeg L A (mask3 true true false) = 4 ∧
        atomicDeg L A (mask3 true false true) = 4 ∧
        atomicDeg L A (mask3 false true true) = 4 ∧
        atomicDeg L A (mask3 true true true) = 3 ∧
        atomicDiff L A (basis (mask3 true false false)) = cochainZero 3 ∧
        atomicDiff L A (basis (mask3 false true false)) = cochainZero 3 ∧
        atomicDiff L A (basis (mask3 false false true)) = cochainZero 3 ∧
        atomicDiff L A (basis (mask3 true true false)) = cochainZero 3 ∧
        atomicDiff L A (basis (mask3 true false true)) = cochainZero 3 ∧
        atomicDiff L A (basis (mask3 false true true)) = cochainZero 3 ∧
        atomicMul L A (basis (mask3 true false false)) (basis (mask3 false true false)) =
          basis (mask3 true true false) ∧
        atomicMul L A (basis (mask3 true false false)) (basis (mask3 false false true)) =
          basis (mask3 true false true) ∧
        atomicMul L A (basis (mask3 false true false)) (basis (mask3 false false true)) =
          cochainZero 3 ∧
        atomicDiff L A (basis (mask3 true true true)) =
          cochainAdd (basis (mask3 false true true))
            (cochainAdd (cochainSmul (-1) (basis (mask3 true false true)))
              (basis (mask3 true true false)))) ∧
      P.le = mixLe ∧
      IsMobius P mu ∧
      mu 0 0 = 1 ∧ mu 0 1 = -1 ∧ mu 0 2 = -1 ∧ mu 0 3 = -1 ∧ mu 0 4 = 2 ∧
      gmEulerChar (fun x => 2 * mixCdim x) mu 0 = 0 := by
  refine ⟨mixL, mixP, mixMu, ⟨rfl, ?_⟩, rfl, mixMu_mob, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  intro cast A
  refine ⟨fun x => rfl, fun x y => rfl, fun x y => rfl, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · funext t
    revert t
    decide

end OMA.X373040

namespace OMA.X373040

/-! ## Part II infrastructure -/

section partII
variable (L : SubspaceLattice)

lemma join_le_iff (x y z : L.Elem) : L.le (L.join x y) z ↔ L.le x z ∧ L.le y z :=
  ⟨fun h => ⟨L.le_trans _ _ _ (L.le_join_left x y) h, L.le_trans _ _ _ (L.le_join_right x y) h⟩,
    fun h => L.join_le _ _ _ h.1 h.2⟩

lemma J_le_iff : ∀ {k : ℕ} (A : Fin k → L.Elem) (s : Fin k → Bool) (z : L.Elem),
    L.le (joinOf L A s) z ↔ ∀ i, s i = true → L.le (A i) z
  | 0, A, s, z => by
    simp only [joinOf]
    exact ⟨fun _ i => i.elim0, fun _ => L.bot_le z⟩
  | k + 1, A, s, z => by
    simp only [joinOf]
    have ih := J_le_iff (fun i => A i.castSucc) (fun i => s i.castSucc) z
    by_cases hl : s (Fin.last k) = true
    · rw [if_pos hl, join_le_iff, ih]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        induction i using Fin.lastCases with
        | last => exact h2
        | cast j => exact h1 j hi
      · intro h; exact ⟨fun j hj => h _ hj, h _ hl⟩
    · rw [if_neg hl, ih]
      constructor
      · intro h1 i hi
        induction i using Fin.lastCases with
        | last => exact absurd hi hl
        | cast j => exact h1 j hi
      · intro h j hj; exact h _ hj

variable {L} {k : ℕ} (A : Fin k → L.Elem)

lemma le_J {s : Fin k → Bool} {i : Fin k} (h : s i = true) : L.le (A i) (joinOf L A s) :=
  (J_le_iff L A s _).mp (L.le_refl _) i h

lemma J_mono {s t : Fin k → Bool} (h : ∀ i, s i = true → t i = true) :
    L.le (joinOf L A s) (joinOf L A t) :=
  (J_le_iff L A s _).mpr fun i hi => le_J A (h i hi)

lemma J_union (s t : Fin k → Bool) :
    joinOf L A (maskUnion s t) = L.join (joinOf L A s) (joinOf L A t) := by
  apply L.le_antisymm
  · refine (J_le_iff L A _ _).mpr fun i hi => ?_
    simp only [maskUnion, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact L.le_trans _ _ _ (le_J A hi) (L.le_join_left _ _)
    · exact L.le_trans _ _ _ (le_J A hi) (L.le_join_right _ _)
  · refine L.join_le _ _ _ (J_mono A fun i hi => ?_) (J_mono A fun i hi => ?_)
    · simp [maskUnion, hi]
    · simp [maskUnion, hi]

lemma J_empty : joinOf L A (fun _ => false) = L.bot :=
  L.le_antisymm _ _ ((J_le_iff L A _ _).mpr fun i hi => absurd hi (by simp)) (L.bot_le _)

omit A in
lemma cdim_join_le (x y : L.Elem) : L.cdim (L.join x y) ≤ L.cdim x + L.cdim y := by
  have := L.cdim_submod x y; omega

omit A in
lemma eq_of_le_cdim {x y : L.Elem} (h : L.le x y) (hc : L.cdim y ≤ L.cdim x) : x = y := by
  by_contra hne
  have := L.cdim_strict_mono x y h hne
  omega

abbrev cd (s : Fin k → Bool) : ℕ := L.cdim (joinOf L A s)

abbrev Tr (s t : Fin k → Bool) : Prop := cd A s + cd A t = cd A (maskUnion s t)

lemma cd_union_le (s t : Fin k → Bool) : cd A (maskUnion s t) ≤ cd A s + cd A t := by
  simp only [cd]; rw [J_union]; exact cdim_join_le _ _

lemma tr_disjoint (hpos : ∀ i, 0 < L.cdim (A i)) {s t : Fin k → Bool} (h : Tr A s t) (i : Fin k) :
    ¬ (s i = true ∧ t i = true) := by
  rintro ⟨hs, ht⟩
  have hsub := L.cdim_submod (joinOf L A s) (joinOf L A t)
  simp only [Tr, cd] at h
  rw [J_union] at h
  have hm0 : L.cdim (L.meet (joinOf L A s) (joinOf L A t)) = 0 := by omega
  have hmb : L.meet (joinOf L A s) (joinOf L A t) = L.bot := by
    by_contra hne
    have := L.cdim_strict_mono _ _ (L.bot_le _) (Ne.symm hne)
    rw [L.cdim_bot] at this; omega
  have hle : L.le (A i) L.bot := hmb ▸ L.le_meet _ _ _ (le_J A hs) (le_J A ht)
  have := L.le_antisymm _ _ hle (L.bot_le _)
  have h2 := hpos i
  rw [this, L.cdim_bot] at h2
  omega

/-! ### counting -/

lemma toNat_sum {n : ℕ} (f : Fin n → ℤ) (hf : ∀ i, 0 ≤ f i) :
    ((finSum n f).toNat : ℤ) = ∑ i, f i := by
  rw [finSum_eq, Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => hf i)]

omit A in
lemma card_eq (s : Fin k → Bool) : (maskCard s : ℤ) = ∑ j, if s j = true then 1 else 0 :=
  toNat_sum _ fun j => by split_ifs <;> norm_num

omit A in
lemma pos_eq (s : Fin k → Bool) (i : Fin k) : (maskPos s i : ℤ) =
    ∑ j, if (s j && decide (j.val < i.val)) = true then 1 else 0 :=
  toNat_sum _ fun j => by split_ifs <;> norm_num

omit A in
lemma inv_eq (s t : Fin k → Bool) : (maskInv s t : ℤ) =
    ∑ i, ∑ j, if (s i && t j && decide (j.val < i.val)) = true then 1 else 0 := by
  unfold maskInv
  rw [toNat_sum]
  · refine Finset.sum_congr rfl fun i _ => finSum_eq _ _
  · intro i
    rw [finSum_eq]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num

/-! ### coefficient normal forms -/

abbrev Mc (s t : Fin k → Bool) : ℤ := if Tr A s t then koszulSign (maskInv s t : ℤ) else 0

lemma mulc_eq (s t u : Fin k → Bool) :
    mulBasisCoeff L A s t u = if maskUnion s t = u then Mc A s t else 0 := by
  unfold mulBasisCoeff
  simp only [Bool.and_eq_true, beq_iff_eq, maskEq_iff]
  by_cases h1 : maskUnion s t = u
  · by_cases h2 : Tr A s t
    · rw [if_pos ⟨h2, h1⟩, if_pos h1]; exact (if_pos h2).symm
    · rw [if_neg (fun h => h2 h.1), if_pos h1]; exact (if_neg h2).symm
  · rw [if_neg (fun h => h1 h.2), if_neg h1]

def Gd (s : Fin k → Bool) (i : Fin k) : Prop :=
  s i = true ∧ joinOf L A (maskErase s i) = joinOf L A s

instance instDecGd (s : Fin k → Bool) (i : Fin k) : Decidable (Gd A s i) :=
  decidable_of_iff ((s i && L.beq (joinOf L A (maskErase s i)) (joinOf L A s)) = true)
    (by rw [Gd, Bool.and_eq_true, L.beq_iff])

lemma diffc_eq (s t : Fin k → Bool) : diffBasisCoeff L A s t =
    ∑ i, if Gd A s i ∧ maskErase s i = t then koszulSign (maskPos s i : ℤ) else 0 := by
  unfold diffBasisCoeff
  rw [finSum_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : Gd A s i ∧ maskErase s i = t
  · rw [if_pos h, if_pos]
    simp only [Bool.and_eq_true, L.beq_iff, maskEq_iff]
    exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩
  · rw [if_neg h, if_neg]
    simp only [Bool.and_eq_true, L.beq_iff, maskEq_iff]
    rintro ⟨⟨h1, h2⟩, h3⟩
    exact h ⟨⟨h1, h2⟩, h3⟩

lemma diff_apply (f : Cochain k) (u : Fin k → Bool) :
    atomicDiff L A f u = ∑ v, f v * diffBasisCoeff L A v u := by
  unfold atomicDiff; rw [maskSum_eq]

lemma mul_apply (f g : Cochain k) (u : Fin k → Bool) :
    atomicMul L A f g u = ∑ s, ∑ t, f s * g t * mulBasisCoeff L A s t u := by
  unfold atomicMul; rw [maskSum_eq]
  refine Finset.sum_congr rfl fun s _ => maskSum_eq _ _

omit A in
lemma sum_basis_left (s : Fin k → Bool) (X : (Fin k → Bool) → ℤ) :
    ∑ v, basis s v * X v = X s := by
  simp [basis_eq]

lemma diff_basis (s u : Fin k → Bool) : atomicDiff L A (basis s) u = diffBasisCoeff L A s u := by
  rw [diff_apply, sum_basis_left]

lemma mul_basis (s t u : Fin k → Bool) :
    atomicMul L A (basis s) (basis t) u = mulBasisCoeff L A s t u := by
  rw [mul_apply]
  simp only [basis_eq, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq]

lemma collapseM (s t : Fin k → Bool) (X : (Fin k → Bool) → ℤ) :
    ∑ v, mulBasisCoeff L A s t v * X v = Mc A s t * X (maskUnion s t) := by
  simp only [mulc_eq, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq]

lemma collapseD (s : Fin k → Bool) (X : (Fin k → Bool) → ℤ) :
    ∑ v, diffBasisCoeff L A s v * X v =
      ∑ i, if Gd A s i then koszulSign (maskPos s i : ℤ) * X (maskErase s i) else 0 := by
  simp only [diffc_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : Gd A s i
  · simp [h, Finset.sum_ite_eq]
  · simp [h]

end partII

end OMA.X373040

namespace OMA.X373040

section partII2
variable {L : SubspaceLattice} {k : ℕ} (A : Fin k → L.Elem)

omit A in
lemma erase_apply (s : Fin k → Bool) (i j : Fin k) :
    maskErase s i j = if j = i then false else s j := by
  simp [maskErase]

omit A in
lemma erase_comm (r : Fin k → Bool) (i j : Fin k) :
    maskErase (maskErase r i) j = maskErase (maskErase r j) i := by
  funext x; simp only [erase_apply]; split_ifs <;> rfl

omit A in
lemma pos_erase (r : Fin k → Bool) (i j : Fin k) (hri : r i = true) :
    (maskPos (maskErase r i) j : ℤ) = maskPos r j - (if i.val < j.val then 1 else 0) := by
  rw [pos_eq, pos_eq]
  have hpt : ∀ x : Fin k, (if (maskErase r i x && decide (x.val < j.val)) = true then (1 : ℤ) else 0) =
      (if (r x && decide (x.val < j.val)) = true then 1 else 0) -
        (if x = i then (if i.val < j.val then 1 else 0) else 0) := by
    intro x
    by_cases hx : x = i
    · subst hx; simp [erase_apply, hri]
    · simp [erase_apply, hx]
  rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

omit A in
lemma card_erase (r : Fin k → Bool) (i : Fin k) (hri : r i = true) :
    (maskCard (maskErase r i) : ℤ) = maskCard r - 1 := by
  rw [card_eq, card_eq]
  have hpt : ∀ x : Fin k, (if maskErase r i x = true then (1 : ℤ) else 0) =
      (if r x = true then 1 else 0) - (if x = i then 1 else 0) := by
    intro x
    by_cases hx : x = i
    · subst hx; simp [erase_apply, hri]
    · simp [erase_apply, hx]
  rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

lemma Gd_swap {r : Fin k → Bool} {i j : Fin k} (hi : Gd A r i) (hj : Gd A (maskErase r i) j) :
    Gd A r j ∧ Gd A (maskErase r j) i := by
  obtain ⟨hri, hJi⟩ := hi
  obtain ⟨hrj', hJj⟩ := hj
  have hji : j ≠ i := by
    intro h; subst h; simp [erase_apply] at hrj'
  have hrj : r j = true := by simpa [erase_apply, hji] using hrj'
  have hm1 : L.le (joinOf L A (maskErase (maskErase r i) j)) (joinOf L A (maskErase r j)) :=
    J_mono A fun x hx => by
      simp only [erase_apply] at hx ⊢
      split_ifs at hx ⊢ with h1 h2 <;> simp_all
  have hm2 : L.le (joinOf L A (maskErase r j)) (joinOf L A r) :=
    J_mono A fun x hx => by
      simp only [erase_apply] at hx; split_ifs at hx <;> simp_all
  have hJr : joinOf L A (maskErase (maskErase r i) j) = joinOf L A r := hJj.trans hJi
  have hJrj : joinOf L A (maskErase r j) = joinOf L A r :=
    L.le_antisymm _ _ hm2 (hJr ▸ hm1)
  refine ⟨⟨hrj, hJrj⟩, ?_, ?_⟩
  · simp [erase_apply, Ne.symm hji, hri]
  · rw [← erase_comm, hJr, hJrj]

lemma Gd_swap_iff (r : Fin k → Bool) (i j : Fin k) :
    (Gd A r i ∧ Gd A (maskErase r i) j) ↔ (Gd A r j ∧ Gd A (maskErase r j) i) :=
  ⟨fun h => Gd_swap A h.1 h.2, fun h => Gd_swap A h.1 h.2⟩

lemma Gd_ne {r : Fin k → Bool} {i j : Fin k} (hj : Gd A (maskErase r i) j) : i ≠ j := by
  intro h; subst h; exact absurd hj.1 (by simp [erase_apply])

lemma inner_dd (r t : Fin k → Bool) :
    ∑ s, diffBasisCoeff L A r s * diffBasisCoeff L A s t =
      ∑ i, ∑ j, if (Gd A r i ∧ Gd A (maskErase r i) j) ∧ maskErase (maskErase r i) j = t
        then koszulSign (maskPos r i : ℤ) * koszulSign (maskPos (maskErase r i) j : ℤ) else 0 := by
  rw [collapseD]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diffc_eq, Finset.mul_sum]
  by_cases hi : Gd A r i
  · rw [if_pos hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : Gd A (maskErase r i) j ∧ maskErase (maskErase r i) j = t
    · rw [if_pos hj, if_pos ⟨⟨hi, hj.1⟩, hj.2⟩]
    · rw [if_neg hj, if_neg (fun h => hj ⟨h.1.2, h.2⟩), mul_zero]
  · rw [if_neg hi]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [if_neg (fun h => hi h.1.1)]

lemma antisym_sum {n : ℕ} (F : Fin n → Fin n → ℤ) (h : ∀ i j, F j i = - F i j) :
    ∑ i, ∑ j, F i j = 0 := by
  have h1 : ∑ i, ∑ j, F i j = ∑ i, ∑ j, F j i := Finset.sum_comm
  have h2 : ∑ i, ∑ j, F j i = - ∑ i, ∑ j, F i j := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j]
    simp only [Finset.sum_neg_distrib]
  linarith

lemma dd_zero (r t : Fin k → Bool) :
    ∑ s, diffBasisCoeff L A r s * diffBasisCoeff L A s t = 0 := by
  rw [inner_dd]
  apply antisym_sum
  intro i j
  by_cases hC : (Gd A r i ∧ Gd A (maskErase r i) j) ∧ maskErase (maskErase r i) j = t
  · have hC' : (Gd A r j ∧ Gd A (maskErase r j) i) ∧ maskErase (maskErase r j) i = t :=
      ⟨(Gd_swap_iff A r i j).mp hC.1, by rw [← erase_comm]; exact hC.2⟩
    rw [if_pos hC, if_pos hC', ← ks_add, ← ks_add, pos_erase r i j hC.1.1.1,
      pos_erase r j i hC'.1.1.1]
    have hij := Gd_ne A hC.1.2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have h1 : ¬ (j.val < i.val) := by omega
      simp only [hlt, h1, if_true, if_false]
      rw [show (maskPos r j : ℤ) + ((maskPos r i : ℤ) - 0) = ((maskPos r i : ℤ) + ((maskPos r j : ℤ) - 1)) + 1
        by ring, ks_succ]
    · have h1 : ¬ (i.val < j.val) := by omega
      simp only [hlt, h1, if_true, if_false]
      rw [show (maskPos r i : ℤ) + ((maskPos r j : ℤ) - 0) = ((maskPos r j : ℤ) + ((maskPos r i : ℤ) - 1)) + 1
        by ring, ks_succ, neg_neg]
  · have hC' : ¬ ((Gd A r j ∧ Gd A (maskErase r j) i) ∧ maskErase (maskErase r j) i = t) := by
      rintro ⟨h1, h2⟩
      exact hC ⟨(Gd_swap_iff A r j i).mp h1, by rw [erase_comm]; exact h2⟩
    rw [if_neg hC, if_neg hC', neg_zero]

theorem prop1 (f : Cochain k) : atomicDiff L A (atomicDiff L A f) = cochainZero k := by
  funext t
  rw [diff_apply]
  show _ = (0 : ℤ)
  have e : ∀ s, atomicDiff L A f s * diffBasisCoeff L A s t =
      ∑ r, f r * (diffBasisCoeff L A r s * diffBasisCoeff L A s t) := by
    intro s; rw [diff_apply, Finset.sum_mul]; simp only [mul_assoc]
  rw [Finset.sum_congr rfl (fun s _ => e s), Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [← Finset.mul_sum, dd_zero, mul_zero]

theorem prop2 (s t : Fin k → Bool) (h : diffBasisCoeff L A s t ≠ 0) :
    joinOf L A t = joinOf L A s ∧ atomicDeg L A t = atomicDeg L A s + 1 := by
  rw [diffc_eq] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hc : Gd A s i ∧ maskErase s i = t := by
    by_contra hc; exact hi (if_neg hc)
  obtain ⟨⟨hsi, hJ⟩, rfl⟩ := hc
  refine ⟨hJ, ?_⟩
  unfold atomicDeg
  rw [hJ, card_erase s i hsi]
  ring

end partII2

end OMA.X373040

namespace OMA.X373040

section partII3
variable {L : SubspaceLattice} {k : ℕ} (A : Fin k → L.Elem)

omit A in
lemma union_empty_left (t : Fin k → Bool) : maskUnion (fun _ => false) t = t := by
  funext i; simp [maskUnion]

omit A in
lemma union_empty_right (t : Fin k → Bool) : maskUnion t (fun _ => false) = t := by
  funext i; simp [maskUnion]

omit A in
lemma union_comm (s t : Fin k → Bool) : maskUnion s t = maskUnion t s := by
  funext i; simp [maskUnion, Bool.or_comm]

omit A in
lemma union_assoc (s t w : Fin k → Bool) :
    maskUnion (maskUnion s t) w = maskUnion s (maskUnion t w) := by
  funext i; simp [maskUnion, Bool.or_assoc]

omit A in
lemma inv_empty_left (t : Fin k → Bool) : (maskInv (fun _ => false) t : ℤ) = 0 := by
  rw [inv_eq]; simp

omit A in
lemma inv_empty_right (t : Fin k → Bool) : (maskInv t (fun _ => false) : ℤ) = 0 := by
  rw [inv_eq]; simp

lemma cd_empty : cd A (fun _ => false) = 0 := by
  simp only [cd]; rw [J_empty, L.cdim_bot]

lemma M_empty_left (t u : Fin k → Bool) :
    mulBasisCoeff L A (fun _ => false) t u = if t = u then 1 else 0 := by
  rw [mulc_eq, union_empty_left]
  by_cases h : t = u
  · rw [if_pos h, if_pos h]
    have htr : Tr A (fun _ => false) t := by
      simp only [Tr]; rw [union_empty_left, cd_empty, zero_add]
    show (if Tr A (fun _ => false) t then _ else _) = _
    rw [if_pos htr, inv_empty_left]; decide
  · rw [if_neg h, if_neg h]

lemma M_empty_right (t u : Fin k → Bool) :
    mulBasisCoeff L A t (fun _ => false) u = if t = u then 1 else 0 := by
  rw [mulc_eq, union_empty_right]
  by_cases h : t = u
  · rw [if_pos h, if_pos h]
    have htr : Tr A t (fun _ => false) := by
      simp only [Tr]; rw [union_empty_right, cd_empty, add_zero]
    show (if Tr A t (fun _ => false) then _ else _) = _
    rw [if_pos htr, inv_empty_right]; decide
  · rw [if_neg h, if_neg h]

theorem prop3 (f : Cochain k) :
    atomicMul L A (unitCochain k) f = f ∧ atomicMul L A f (unitCochain k) = f := by
  constructor
  · funext u
    rw [mul_apply]
    have e : ∀ s, ∑ t, unitCochain k s * f t * mulBasisCoeff L A s t u =
        basis (fun _ => false) s * ∑ t, f t * mulBasisCoeff L A s t u := by
      intro s; rw [Finset.mul_sum]; simp only [unitCochain, mul_assoc]
    rw [Finset.sum_congr rfl fun s _ => e s, sum_basis_left]
    simp [M_empty_left]
  · funext u
    rw [mul_apply]
    have e : ∀ s, ∑ t, f s * unitCochain k t * mulBasisCoeff L A s t u =
        f s * ∑ t, basis (fun _ => false) t * mulBasisCoeff L A s t u := by
      intro s; rw [Finset.mul_sum]; simp only [unitCochain, mul_assoc]
    rw [Finset.sum_congr rfl fun s _ => e s]
    simp only [sum_basis_left, M_empty_right, mul_ite, mul_one, mul_zero]
    simp

/-! ### inversions -/

omit A in
lemma inv_add_inv (s t : Fin k → Bool) (hd : ∀ i, ¬ (s i = true ∧ t i = true)) :
    (maskInv s t : ℤ) + maskInv t s = maskCard s * maskCard t := by
  rw [inv_eq, inv_eq, card_eq, card_eq, Finset.sum_mul_sum]
  rw [Finset.sum_comm (f := fun i j => if (t i && s j && decide (j.val < i.val)) = true
    then (1 : ℤ) else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := hd i
  have hj := hd j
  by_cases hij : i = j
  · subst hij
    cases hs : s i <;> cases ht : t i <;> simp_all
  · have hv : i.val ≠ j.val := Fin.val_ne_of_ne hij
    cases hs : s i <;> cases ht : t j <;> simp only [hs, ht] at hi hj ⊢ <;>
      rcases lt_or_gt_of_ne hv with h | h <;> simp [h, not_lt_of_gt h] <;> omega

omit A in
lemma inv_union_left (s t w : Fin k → Bool) (hd : ∀ i, ¬ (s i = true ∧ t i = true)) :
    (maskInv (maskUnion s t) w : ℤ) = maskInv s w + maskInv t w := by
  rw [inv_eq, inv_eq, inv_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := hd i
  cases hs : s i <;> cases ht : t i <;> simp_all [maskUnion]

omit A in
lemma inv_union_right (s t w : Fin k → Bool) (hd : ∀ i, ¬ (t i = true ∧ w i = true)) :
    (maskInv s (maskUnion t w) : ℤ) = maskInv s t + maskInv s w := by
  rw [inv_eq, inv_eq, inv_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := hd j
  cases ht : t j <;> cases hw : w j <;> simp_all [maskUnion]

theorem prop5 (hpos : ∀ i, 0 < L.cdim (A i)) (s t : Fin k → Bool) :
    atomicMul L A (basis s) (basis t) =
      cochainSmul (koszulSign (atomicDeg L A s * atomicDeg L A t))
        (atomicMul L A (basis t) (basis s)) := by
  funext u
  show _ = _ * _
  rw [mul_basis, mul_basis, mulc_eq, mulc_eq, union_comm t s]
  by_cases hu : maskUnion s t = u
  · rw [if_pos hu, if_pos hu]
    by_cases htr : Tr A s t
    · have htr' : Tr A t s := by
        simp only [Tr] at htr ⊢; rw [union_comm]; omega
      show (if Tr A s t then _ else _) = _ * (if Tr A t s then _ else _)
      rw [if_pos htr, if_pos htr', ← ks_add]
      have hii := inv_add_inv s t (tr_disjoint A hpos htr)
      unfold atomicDeg
      apply ks_eq_of (-(2 * (cd A s : ℤ) * (cd A t) - (cd A s) * (maskCard t) - (cd A t) * (maskCard s)
        + maskInv t s))
      simp only [cd] at *
      linear_combination hii
    · have htr' : ¬ Tr A t s := by
        simp only [Tr] at htr ⊢; rw [union_comm]; omega
      show (if Tr A s t then _ else _) = _ * (if Tr A t s then _ else _)
      rw [if_neg htr, if_neg htr', mul_zero]
  · rw [if_neg hu, if_neg hu, mul_zero]

end partII3

end OMA.X373040

namespace OMA.X373040

section partII4
variable {L : SubspaceLattice} {k : ℕ} (A : Fin k → L.Elem)

lemma Mc_assoc (hpos : ∀ i, 0 < L.cdim (A i)) (s t w : Fin k → Bool) :
    Mc A s t * Mc A (maskUnion s t) w = Mc A t w * Mc A s (maskUnion t w) := by
  have h1 := cd_union_le A s t
  have h2 := cd_union_le A t w
  have h3 := cd_union_le A (maskUnion s t) w
  have h4 := cd_union_le A s (maskUnion t w)
  have ha := union_assoc s t w
  by_cases hA : Tr A s t ∧ Tr A (maskUnion s t) w
  · have hB : Tr A t w ∧ Tr A s (maskUnion t w) := by
      obtain ⟨hA1, hA2⟩ := hA
      simp only [Tr] at hA1 hA2 ⊢
      rw [ha] at hA2 h3
      constructor <;> omega
    simp only [Mc]
    rw [if_pos hA.1, if_pos hA.2, if_pos hB.1, if_pos hB.2, ← ks_add, ← ks_add]
    have dst := tr_disjoint A hpos hA.1
    have dtw := tr_disjoint A hpos hB.1
    rw [inv_union_left s t w dst, inv_union_right s t w dtw]
    ring_nf
  · have hB : ¬ (Tr A t w ∧ Tr A s (maskUnion t w)) := by
      rintro ⟨hB1, hB2⟩
      apply hA
      simp only [Tr] at hB1 hB2 ⊢
      rw [ha]; rw [ha] at h3
      constructor <;> omega
    have e1 : Mc A s t * Mc A (maskUnion s t) w = 0 := by
      simp only [Mc]
      by_cases hx : Tr A s t
      · rw [if_pos hx, if_neg (fun h => hA ⟨hx, h⟩), mul_zero]
      · rw [if_neg hx, zero_mul]
    have e2 : Mc A t w * Mc A s (maskUnion t w) = 0 := by
      simp only [Mc]
      by_cases hx : Tr A t w
      · rw [if_pos hx, if_neg (fun h => hB ⟨hx, h⟩), mul_zero]
      · rw [if_neg hx, zero_mul]
    rw [e1, e2]

lemma swap3 {X : Type*} [Fintype X] (a : X → X → X → ℤ) :
    ∑ v, ∑ s, ∑ t, a v s t = ∑ s, ∑ t, ∑ v, a v s t := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]

theorem prop4 (hpos : ∀ i, 0 < L.cdim (A i)) (f g h : Cochain k) :
    atomicMul L A (atomicMul L A f g) h = atomicMul L A f (atomicMul L A g h) := by
  funext u
  have lhs : atomicMul L A (atomicMul L A f g) h u = ∑ s, ∑ t, ∑ w,
      f s * g t * h w * (Mc A s t * mulBasisCoeff L A (maskUnion s t) w u) := by
    rw [mul_apply]
    have e1 : ∀ v, ∑ w, atomicMul L A f g v * h w * mulBasisCoeff L A v w u =
        ∑ s, ∑ t, f s * g t * (mulBasisCoeff L A s t v * ∑ w, h w * mulBasisCoeff L A v w u) := by
      intro v
      rw [mul_apply]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [swap3]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [Finset.sum_congr rfl fun v _ => e1 v, swap3]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, collapseM, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  have rhs : atomicMul L A f (atomicMul L A g h) u = ∑ s, ∑ t, ∑ w,
      f s * g t * h w * (Mc A t w * mulBasisCoeff L A s (maskUnion t w) u) := by
    rw [mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e1 : ∀ v, f s * atomicMul L A g h v * mulBasisCoeff L A s v u =
        ∑ t, ∑ w, f s * g t * h w * (mulBasisCoeff L A t w v * mulBasisCoeff L A s v u) := by
      intro v
      rw [mul_apply]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [Finset.sum_congr rfl fun v _ => e1 v, swap3]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum, collapseM]
  rw [lhs, rhs]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun w _ => ?_
  congr 1
  rw [mulc_eq, mulc_eq, union_assoc]
  by_cases hu : maskUnion s (maskUnion t w) = u
  · rw [if_pos hu, if_pos hu]; exact Mc_assoc A hpos s t w
  · rw [if_neg hu, if_neg hu, mul_zero, mul_zero]

/-! ### Orlik-Solomon specializations -/

lemma cd_le_card : ∀ {k : ℕ} (A : Fin k → L.Elem), (∀ i, L.cdim (A i) = 1) →
    ∀ s : Fin k → Bool, (L.cdim (joinOf L A s) : ℤ) ≤ maskCard s
  | 0, A, _, s => by
    simp only [joinOf, L.cdim_bot]; positivity
  | k + 1, A, hA, s => by
    have ih := cd_le_card (fun i => A i.castSucc) (fun i => hA _) (fun i => s i.castSucc)
    rw [card_eq, Fin.sum_univ_castSucc, ← card_eq]
    simp only [joinOf]
    by_cases hl : s (Fin.last k) = true
    · rw [if_pos hl, if_pos hl]
      have := cdim_join_le (joinOf L (fun i => A i.castSucc) fun i => s i.castSucc) (A (Fin.last k))
      rw [hA] at this
      omega
    · rw [if_neg hl, if_neg hl]; omega

theorem prop7a (s : Fin k → Bool) (hA : ∀ i, L.cdim (A i) = 1)
    (hs : L.cdim (joinOf L A s) = maskCard s) :
    atomicDiff L A (basis s) = cochainZero k := by
  funext t
  rw [diff_basis, diffc_eq]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  rintro ⟨⟨hsi, hJ⟩, _⟩
  have h1 := cd_le_card A hA (maskErase s i)
  rw [card_erase s i hsi, hJ, hs] at h1
  omega

theorem prop7b (s : Fin k → Bool)
    (hs : ∀ i, s i = true → joinOf L A (maskErase s i) = joinOf L A s) :
    atomicDiff L A (basis s) = osBoundary s := by
  funext t
  rw [diff_basis, diffc_eq]
  unfold osBoundary
  rw [finSum_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : s i = true ∧ maskErase s i = t
  · rw [if_pos ⟨⟨h.1, hs i h.1⟩, h.2⟩, if_pos]
    simp [h.1, maskEq_iff, h.2]
  · rw [if_neg (fun h' => h ⟨h'.1.1, h'.2⟩), if_neg]
    simp only [Bool.and_eq_true, maskEq_iff]
    exact h

end partII4

end OMA.X373040

namespace OMA.X373040

section partII5
variable {L : SubspaceLattice} {k : ℕ} (A : Fin k → L.Elem)

lemma Tr_erase_left {s : Fin k → Bool} {i : Fin k} (hG : Gd A s i) (t : Fin k → Bool) :
    Tr A (maskErase s i) t ↔ Tr A s t := by
  simp only [Tr, cd]; rw [J_union, J_union, hG.2]

lemma Tr_erase_right {t : Fin k → Bool} {i : Fin k} (hG : Gd A t i) (s : Fin k → Bool) :
    Tr A s (maskErase t i) ↔ Tr A s t := by
  simp only [Tr, cd]; rw [J_union, J_union, hG.2]

omit A in
lemma erase_union_left (s t : Fin k → Bool) {i : Fin k} (h : t i = false) :
    maskErase (maskUnion s t) i = maskUnion (maskErase s i) t := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [erase_apply, maskUnion, h]
  · simp [erase_apply, maskUnion, hj]

omit A in
lemma erase_union_right (s t : Fin k → Bool) {i : Fin k} (h : s i = false) :
    maskErase (maskUnion s t) i = maskUnion s (maskErase t i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [erase_apply, maskUnion, h]
  · simp [erase_apply, maskUnion, hj]

lemma Gd_union_left {s t : Fin k → Bool} {i : Fin k} (htr : Tr A s t) (hsi : s i = true)
    (hti : t i = false) : Gd A (maskUnion s t) i ↔ Gd A s i := by
  constructor
  · rintro ⟨_, hJ⟩
    refine ⟨hsi, ?_⟩
    rw [erase_union_left s t hti] at hJ
    have h1 := cd_union_le A (maskErase s i) t
    have h2 : cd A (maskUnion (maskErase s i) t) = cd A (maskUnion s t) := by
      simp only [cd]; rw [hJ]
    simp only [Tr] at htr
    apply eq_of_le_cdim (J_mono A fun j hj => ?_)
    · simp only [cd] at h1 h2 htr; omega
    · simp only [erase_apply] at hj; split_ifs at hj; exact hj
  · intro hG
    refine ⟨by simp [maskUnion, hsi], ?_⟩
    rw [erase_union_left s t hti, J_union, J_union, hG.2]

lemma Gd_union_right {s t : Fin k → Bool} {i : Fin k} (htr : Tr A s t) (hti : t i = true)
    (hsi : s i = false) : Gd A (maskUnion s t) i ↔ Gd A t i := by
  rw [union_comm]
  apply Gd_union_left A _ hti hsi
  simp only [Tr] at htr ⊢; rw [union_comm]; omega

omit A in
lemma sign1 (s t : Fin k → Bool) (i : Fin k) (hd : ∀ j, ¬ (s j = true ∧ t j = true))
    (hsi : s i = true) :
    (maskPos (maskUnion s t) i : ℤ) + maskInv s t =
      maskPos s i + maskInv (maskErase s i) t +
        2 * ∑ j, if (t j && decide (j.val < i.val)) = true then 1 else 0 := by
  have hp : (maskPos (maskUnion s t) i : ℤ) = maskPos s i +
      ∑ j, if (t j && decide (j.val < i.val)) = true then 1 else 0 := by
    rw [pos_eq, pos_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hd j
    cases hs : s j <;> cases ht : t j <;> simp_all [maskUnion]
  have hinv : (maskInv s t : ℤ) = maskInv (maskErase s i) t +
      ∑ j, if (t j && decide (j.val < i.val)) = true then 1 else 0 := by
    rw [inv_eq, inv_eq]
    have hpt : ∀ a : Fin k, (∑ j, if (s a && t j && decide (j.val < a.val)) = true then (1 : ℤ) else 0) =
        (∑ j, if (maskErase s i a && t j && decide (j.val < a.val)) = true then 1 else 0) +
        (if a = i then ∑ j, if (t j && decide (j.val < a.val)) = true then 1 else 0 else 0) := by
      intro a
      by_cases ha : a = i
      · subst ha; simp [erase_apply, hsi]
      · simp [erase_apply, ha]
    rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [hp, hinv]; ring

omit A in
lemma sign2 (s t : Fin k → Bool) (i : Fin k) (hd : ∀ j, ¬ (s j = true ∧ t j = true))
    (hti : t i = true) (hsi : s i = false) :
    (maskPos (maskUnion s t) i : ℤ) + maskInv s t =
      maskCard s + maskPos t i + maskInv s (maskErase t i) := by
  have hp : (maskPos (maskUnion s t) i : ℤ) = maskPos t i +
      ∑ j, if (s j && decide (j.val < i.val)) = true then 1 else 0 := by
    rw [pos_eq, pos_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp [maskUnion, hsi, hti]
    · have := hd j
      cases hs : s j <;> cases ht : t j <;> simp_all [maskUnion]
  have hinv : (maskInv s t : ℤ) = maskInv s (maskErase t i) +
      ∑ a, if (s a && decide (i.val < a.val)) = true then 1 else 0 := by
    rw [inv_eq, inv_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpt : ∀ j : Fin k, (if (s a && t j && decide (j.val < a.val)) = true then (1 : ℤ) else 0) =
        (if (s a && maskErase t i j && decide (j.val < a.val)) = true then 1 else 0) +
        (if j = i then (if (s a && decide (i.val < a.val)) = true then 1 else 0) else 0) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [erase_apply, hti]
      · simp [erase_apply, hj]
    rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hc : (maskCard s : ℤ) = (∑ j, if (s j && decide (j.val < i.val)) = true then (1 : ℤ) else 0) +
      ∑ a, if (s a && decide (i.val < a.val)) = true then 1 else 0 := by
    rw [card_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp [hsi]
    · have hv : j.val ≠ i.val := Fin.val_ne_of_ne hj
      cases hs : s j
      · simp
      · rcases lt_or_gt_of_ne hv with h | h
        · simp [h, not_lt_of_gt h]
        · simp [h, not_lt_of_gt h]
  rw [hp, hinv, hc]; ring

lemma leibniz_pt (hpos : ∀ j, 0 < L.cdim (A j)) (s t u : Fin k → Bool) (i : Fin k) :
    Mc A s t * (if Gd A (maskUnion s t) i ∧ maskErase (maskUnion s t) i = u
      then koszulSign (maskPos (maskUnion s t) i : ℤ) else 0) =
    (if Gd A s i then koszulSign (maskPos s i : ℤ) * mulBasisCoeff L A (maskErase s i) t u else 0) +
    koszulSign (atomicDeg L A s) *
      (if Gd A t i then koszulSign (maskPos t i : ℤ) * mulBasisCoeff L A s (maskErase t i) u
        else 0) := by
  by_cases htr : Tr A s t
  · have hd := tr_disjoint A hpos htr
    have hMc : Mc A s t = koszulSign (maskInv s t : ℤ) := if_pos htr
    rw [hMc]
    by_cases hsi : s i = true
    · have hti : t i = false := by
        cases h : t i
        · rfl
        · exact absurd ⟨hsi, h⟩ (hd i)
      have hGt : ¬ Gd A t i := fun h => by rw [h.1] at hti; exact Bool.noConfusion hti
      rw [if_neg hGt, mul_zero, add_zero, erase_union_left s t hti]
      by_cases hG : Gd A s i
      · rw [if_pos hG, mulc_eq]
        have hGu : Gd A (maskUnion s t) i := (Gd_union_left A htr hsi hti).mpr hG
        by_cases hu : maskUnion (maskErase s i) t = u
        · rw [if_pos ⟨hGu, hu⟩, if_pos hu]
          have hMc2 : Mc A (maskErase s i) t = koszulSign (maskInv (maskErase s i) t : ℤ) :=
            if_pos ((Tr_erase_left A hG t).mpr htr)
          rw [hMc2, ← ks_add, ← ks_add]
          apply ks_eq_of (∑ j, if (t j && decide (j.val < i.val)) = true then 1 else 0)
          have := sign1 s t i hd hsi
          linarith
        · rw [if_neg (fun h => hu h.2), if_neg hu, mul_zero, mul_zero]
      · rw [if_neg hG, if_neg (fun h => hG ((Gd_union_left A htr hsi hti).mp h.1)), mul_zero]
    · have hsi' : s i = false := by simpa using hsi
      have hGs : ¬ Gd A s i := fun h => hsi h.1
      rw [if_neg hGs, zero_add]
      by_cases hti : t i = true
      · rw [erase_union_right s t hsi']
        by_cases hG : Gd A t i
        · rw [if_pos hG, mulc_eq]
          have hGu : Gd A (maskUnion s t) i := (Gd_union_right A htr hti hsi').mpr hG
          by_cases hu : maskUnion s (maskErase t i) = u
          · rw [if_pos ⟨hGu, hu⟩, if_pos hu]
            have hMc2 : Mc A s (maskErase t i) = koszulSign (maskInv s (maskErase t i) : ℤ) :=
              if_pos ((Tr_erase_right A hG s).mpr htr)
            rw [hMc2, ← ks_add, ← ks_add, ← ks_add]
            apply ks_eq_of ((maskCard s : ℤ) - cd A s)
            have := sign2 s t i hd hti hsi'
            unfold atomicDeg
            simp only [cd]
            linarith
          · rw [if_neg (fun h => hu h.2), if_neg hu, mul_zero, mul_zero, mul_zero]
        · rw [if_neg hG, if_neg (fun h => hG ((Gd_union_right A htr hti hsi').mp h.1)),
            mul_zero, mul_zero]
      · have hGt : ¬ Gd A t i := fun h => hti h.1
        rw [if_neg hGt, mul_zero, if_neg, mul_zero]
        rintro ⟨⟨h1, _⟩, _⟩
        simp [maskUnion, hsi', hti] at h1
  · have hMc : Mc A s t = 0 := if_neg htr
    rw [hMc, zero_mul]
    have e1 : (if Gd A s i then koszulSign (maskPos s i : ℤ) *
        mulBasisCoeff L A (maskErase s i) t u else 0) = 0 := by
      by_cases hG : Gd A s i
      · rw [if_pos hG, mulc_eq]
        have : Mc A (maskErase s i) t = 0 := if_neg (fun h => htr ((Tr_erase_left A hG t).mp h))
        rw [this]; simp
      · rw [if_neg hG]
    have e2 : (if Gd A t i then koszulSign (maskPos t i : ℤ) *
        mulBasisCoeff L A s (maskErase t i) u else 0) = 0 := by
      by_cases hG : Gd A t i
      · rw [if_pos hG, mulc_eq]
        have : Mc A s (maskErase t i) = 0 := if_neg (fun h => htr ((Tr_erase_right A hG s).mp h))
        rw [this]; simp
      · rw [if_neg hG]
    rw [e1, e2, mul_zero, add_zero]

theorem prop6 (hpos : ∀ j, 0 < L.cdim (A j)) (s t : Fin k → Bool) :
    atomicDiff L A (atomicMul L A (basis s) (basis t)) =
      cochainAdd
        (atomicMul L A (atomicDiff L A (basis s)) (basis t))
        (cochainSmul (koszulSign (atomicDeg L A s))
          (atomicMul L A (basis s) (atomicDiff L A (basis t)))) := by
  funext u
  show _ = _ + _ * _
  have lhs : atomicDiff L A (atomicMul L A (basis s) (basis t)) u =
      ∑ i, Mc A s t * (if Gd A (maskUnion s t) i ∧ maskErase (maskUnion s t) i = u
        then koszulSign (maskPos (maskUnion s t) i : ℤ) else 0) := by
    rw [diff_apply]
    simp only [mul_basis]
    rw [collapseM, diffc_eq, Finset.mul_sum]
  have r1 : atomicMul L A (atomicDiff L A (basis s)) (basis t) u =
      ∑ i, if Gd A s i then koszulSign (maskPos s i : ℤ) * mulBasisCoeff L A (maskErase s i) t u
        else 0 := by
    rw [mul_apply, ← collapseD A s (fun v => mulBasisCoeff L A v t u)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [diff_basis]
    simp [basis_eq, Finset.sum_ite_eq]
  have r2 : atomicMul L A (basis s) (atomicDiff L A (basis t)) u =
      ∑ i, if Gd A t i then koszulSign (maskPos t i : ℤ) * mulBasisCoeff L A s (maskErase t i) u
        else 0 := by
    rw [mul_apply, ← collapseD A t (fun v => mulBasisCoeff L A s v u), Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [diff_basis, ← sum_basis_left s (fun v => diffBasisCoeff L A t w * mulBasisCoeff L A v w u)]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [lhs, r1, r2, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => leibniz_pt A hpos s t u i

end partII5

end OMA.X373040

namespace OMA.X373040

theorem gm_zero {m : ℕ} (P : FinPoset m) (mu : Fin m → Fin m → ℤ) (hmu : IsMobius P mu)
    (cdim : Fin m → ℕ) (bot top : Fin m) (hb : ∀ x, P.le bot x = true)
    (ht : ∀ x, P.le x top = true) (hbt : strictLt P.le bot top = true) :
    gmEulerChar (fun x => 2 * cdim x) mu bot = 0 := by
  have h := hmu.2.1 bot top hbt
  unfold gmEulerChar
  rw [finSum_eq] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hb x, ht x]
  simp only [Bool.and_self, if_true]
  push_cast
  rw [ks_two_mul, one_mul]

end OMA.X373040

open OMA.X373040 in
theorem OMA.solution : type_of% @OMA.S_mo_373040.main := by
  refine ⟨fun m P mu hmu => ⟨fun a b hab => ?_, fun cdim bot top hb ht hbt =>
    gm_zero P mu hmu cdim bot top hb ht hbt⟩, fun L k A hpos => ?_, part3⟩
  · rw [chi_eq]; exact hall P mu hmu a b hab
  · exact ⟨prop1 A, prop2 A, prop3 A, prop4 A hpos, prop5 A hpos, prop6 A hpos,
      fun s hA hs => prop7a A s hA hs, fun s hs => prop7b A s hs⟩
