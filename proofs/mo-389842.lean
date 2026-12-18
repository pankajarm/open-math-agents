import OMAStatements.S_mo_389842

namespace OMA_mo_389842

open OMA.S_mo_389842

/-! ### Part 1: Martin Filter Countable Completeness & Cone Stabilization -/

private theorem part1a (P : DegreePoset) (S : Nat → P.base.D → Prop)
    (h : ∀ n, InMartinFilter P (S n)) :
    InMartinFilter P (fun d => ∀ n, S n d) := by
  let f : Nat → P.base.D := fun n => Classical.choose (h n)
  have hf : ∀ n d, P.base.le (f n) d → S n d := fun n => Classical.choose_spec (h n)
  refine ⟨P.cbound f, fun d hd n => ?_⟩
  exact hf n d (P.base.le_trans (f n) (P.cbound f) d (P.le_cbound f n) hd)

private theorem part1b (P : DegreePoset) (A : Nat → PointedInfFormula)
    (h : ∀ n, HasConeProp P (fun a => PSat P.base a (fun _ => a) (A n))) :
    ∃ c : P.base.D, ∀ d : P.base.D, P.base.le c d →
      ∀ n, PSat P.base c (fun _ => c) (A n) ↔ PSat P.base d (fun _ => d) (A n) := by
  have hS : ∀ n, InMartinFilter P (fun d =>
      (∀ d', P.base.le d d' → PSat P.base d' (fun _ => d') (A n)) ∨
      (∀ d', P.base.le d d' → ¬ PSat P.base d' (fun _ => d') (A n))) := by
    intro n
    rcases h n with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact ⟨c, fun d hd => Or.inl (fun d' hd' => hc d' (P.base.le_trans c d d' hd hd'))⟩
    · exact ⟨c, fun d hd => Or.inr (fun d' hd' => hc d' (P.base.le_trans c d d' hd hd'))⟩
  rcases part1a P _ hS with ⟨c, hc⟩
  refine ⟨c, fun d hd n => ?_⟩
  rcases hc c (P.base.le_refl c) n with hpos | hneg
  · exact ⟨fun _ => hpos d hd, fun _ => hpos c (P.base.le_refl c)⟩
  · exact ⟨fun h1 => False.elim (hneg c (P.base.le_refl c) h1),
           fun h2 => False.elim (hneg d hd h2)⟩

/-! ### Part 2: Lower-Cone Relativization Bridge -/

private theorem relativize_bridge_aux (P : Poset) (a : P.D) (φ : PosetInfFormula) :
    ∀ (ρ : Nat → (lowerConePoset P a).D),
      Sat (lowerConePoset P a) ρ φ ↔ PSat P a (fun n => (ρ n).1) (relativize φ) := by
  induction φ with
  | eq i j =>
    intro ρ
    simp only [Sat, relativize, PSat, evalTerm]
    exact ⟨fun h => congrArg Subtype.val h, Subtype.ext⟩
  | le i j =>
    intro ρ; exact Iff.rfl
  | bot =>
    intro ρ; exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    intro ρ
    simp only [Sat, relativize, PSat]
    exact ⟨fun h h1 => (ih2 ρ).mp (h ((ih1 ρ).mpr h1)),
           fun h h1 => (ih2 ρ).mpr (h ((ih1 ρ).mp h1))⟩
  | bigConj f ih =>
    intro ρ
    simp only [Sat, relativize, PSat]
    exact ⟨fun h n => (ih n ρ).mp (h n), fun h n => (ih n ρ).mpr (h n)⟩
  | all φ ih =>
    intro ρ
    simp only [Sat, relativize, PSat, evalTerm]
    constructor
    · intro h x hx
      have heq : (fun n => (consEnv (⟨x, hx⟩ : (lowerConePoset P a).D) ρ n).1) =
          consEnv x (fun n => (ρ n).1) := by
        funext n; cases n <;> rfl
      rw [← heq]
      exact (ih (consEnv ⟨x, hx⟩ ρ)).mp (h ⟨x, hx⟩)
    · intro h x
      have heq : (fun n => (consEnv x ρ n).1) = consEnv x.1 (fun n => (ρ n).1) := by
        funext n; cases n <;> rfl
      have h1 := h x.1 x.2
      rw [← heq] at h1
      exact (ih (consEnv x ρ)).mpr h1

private theorem part2 (P : Poset) (a : P.D) (φ : PosetInfFormula) :
    Sat (lowerConePoset P a) (fun _ => ⟨a, P.le_refl a⟩) φ ↔
    PSat P a (fun _ => a) (relativize φ) :=
  relativize_bridge_aux P a φ (fun _ => ⟨a, P.le_refl a⟩)

/-! ### Part 3: Scott's Isomorphism Theorem for Countable Posets -/

private theorem sat_closed_irrel (M : Poset) (φ : PosetInfFormula) :
    ∀ (k : Nat) (ρ₁ ρ₂ : Nat → M.D),
      ClosedAt k φ → (∀ i, i < k → ρ₁ i = ρ₂ i) → (Sat M ρ₁ φ ↔ Sat M ρ₂ φ) := by
  induction φ with
  | eq i j =>
    intro k ρ₁ ρ₂ ⟨hi, hj⟩ h
    simp only [Sat, h i hi, h j hj]
  | le i j =>
    intro k ρ₁ ρ₂ ⟨hi, hj⟩ h
    simp only [Sat, h i hi, h j hj]
  | bot =>
    intro _ _ _ _ _; exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    intro k ρ₁ ρ₂ ⟨h1, h2⟩ h
    simp only [Sat]
    exact ⟨fun hf hp => (ih2 k ρ₁ ρ₂ h2 h).mp (hf ((ih1 k ρ₁ ρ₂ h1 h).mpr hp)),
           fun hf hp => (ih2 k ρ₁ ρ₂ h2 h).mpr (hf ((ih1 k ρ₁ ρ₂ h1 h).mp hp))⟩
  | bigConj f ih =>
    intro k ρ₁ ρ₂ hf h
    simp only [Sat]
    exact ⟨fun ha n => (ih n k ρ₁ ρ₂ (hf n) h).mp (ha n),
           fun ha n => (ih n k ρ₁ ρ₂ (hf n) h).mpr (ha n)⟩
  | all φ ih =>
    intro k ρ₁ ρ₂ hφ h
    simp only [Sat]
    have hcons : ∀ (a : M.D) (i : Nat), i < k + 1 → consEnv a ρ₁ i = consEnv a ρ₂ i := by
      intro a i hi
      cases i with
      | zero => rfl
      | succ i' => exact h i' (by omega)
    exact ⟨fun ha a => (ih (k + 1) (consEnv a ρ₁) (consEnv a ρ₂) hφ (hcons a)).mp (ha a),
           fun ha a => (ih (k + 1) (consEnv a ρ₁) (consEnv a ρ₂) hφ (hcons a)).mpr (ha a)⟩

private def EquivAt (M N : Poset) (k : Nat) (ρM : Nat → M.D) (ρN : Nat → N.D) : Prop :=
  ∀ φ : PosetInfFormula, ClosedAt k φ → (Sat M ρM φ ↔ Sat N ρN φ)

private theorem forth_step (M N : Poset) (eN : Nat → N.D) (heN : ∀ y, ∃ n, eN n = y)
    (k : Nat) (ρM : Nat → M.D) (ρN : Nat → N.D) (heq : EquivAt M N k ρM ρN) (a : M.D) :
    ∃ b : N.D, EquivAt M N (k + 1) (consEnv a ρM) (consEnv b ρN) := by
  apply Classical.byContradiction
  intro hno
  have hsep : ∀ n : Nat, ∃ φ : PosetInfFormula,
      ClosedAt (k + 1) φ ∧ Sat M (consEnv a ρM) φ ∧ ¬ Sat N (consEnv (eN n) ρN) φ := by
    intro n
    have hne : ¬ EquivAt M N (k + 1) (consEnv a ρM) (consEnv (eN n) ρN) :=
      fun h => hno ⟨eN n, h⟩
    have hex : ∃ φ : PosetInfFormula, ClosedAt (k + 1) φ ∧
        ¬ (Sat M (consEnv a ρM) φ ↔ Sat N (consEnv (eN n) ρN) φ) := by
      apply Classical.byContradiction
      intro hall
      apply hne
      intro φ hφ
      apply Classical.byContradiction
      intro hiff
      exact hall ⟨φ, hφ, hiff⟩
    rcases hex with ⟨φ, hφ, hiff⟩
    by_cases hm : Sat M (consEnv a ρM) φ
    · exact ⟨φ, hφ, hm, fun hn => hiff ⟨fun _ => hn, fun _ => hm⟩⟩
    · have hn : Sat N (consEnv (eN n) ρN) φ := by
        apply Classical.byContradiction
        intro hnn
        exact hiff ⟨fun h => False.elim (hm h), fun h => False.elim (hnn h)⟩
      exact ⟨PosetInfFormula.imp φ PosetInfFormula.bot, ⟨hφ, trivial⟩,
             fun h => hm h, fun h => h hn⟩
  let f : Nat → PosetInfFormula := fun n => Classical.choose (hsep n)
  have hf : ∀ n, ClosedAt (k + 1) (f n) ∧ Sat M (consEnv a ρM) (f n) ∧
      ¬ Sat N (consEnv (eN n) ρN) (f n) := fun n => Classical.choose_spec (hsep n)
  let ψ : PosetInfFormula := PosetInfFormula.all (PosetInfFormula.imp (PosetInfFormula.bigConj f) PosetInfFormula.bot)
  have hψc : ClosedAt k ψ := ⟨fun n => (hf n).1, trivial⟩
  have hNψ : Sat N ρN ψ := by
    intro b hb
    rcases heN b with ⟨n, rfl⟩
    exact (hf n).2.2 (hb n)
  have hMψ : Sat M ρM ψ := (heq ψ hψc).mpr hNψ
  exact hMψ a (fun n => (hf n).2.1)

private theorem back_step (M N : Poset) (eM : Nat → M.D) (heM : ∀ x, ∃ n, eM n = x)
    (k : Nat) (ρM : Nat → M.D) (ρN : Nat → N.D) (heq : EquivAt M N k ρM ρN) (b : N.D) :
    ∃ a : M.D, EquivAt M N (k + 1) (consEnv a ρM) (consEnv b ρN) := by
  have heq' : EquivAt N M k ρN ρM := fun φ hφ => (heq φ hφ).symm
  rcases forth_step N M eM heM k ρN ρM heq' b with ⟨a, ha⟩
  exact ⟨a, fun φ hφ => (ha φ hφ).symm⟩

/-- State of the zig-zag construction at stage `t`. -/
private structure ZigZagState (M N : Poset) (t : Nat) where
  ρM : Nat → M.D
  ρN : Nat → N.D
  equiv : EquivAt M N t ρM ρN

private noncomputable def zigZagStep (M N : Poset)
    (eM : Nat → M.D) (heM : ∀ x, ∃ n, eM n = x)
    (eN : Nat → N.D) (heN : ∀ y, ∃ n, eN n = y)
    (t : Nat) (st : ZigZagState M N t) : ZigZagState M N (t + 1) :=
  if t % 2 = 0 then
    let a := eM (t / 2)
    let hb := forth_step M N eN heN t st.ρM st.ρN st.equiv a
    ⟨consEnv a st.ρM, consEnv (Classical.choose hb) st.ρN, Classical.choose_spec hb⟩
  else
    let b := eN (t / 2)
    let ha := back_step M N eM heM t st.ρM st.ρN st.equiv b
    ⟨consEnv (Classical.choose ha) st.ρM, consEnv b st.ρN, Classical.choose_spec ha⟩

private noncomputable def zigZag (M N : Poset)
    (eM : Nat → M.D) (heM : ∀ x, ∃ n, eM n = x)
    (eN : Nat → N.D) (heN : ∀ y, ∃ n, eN n = y)
    (heq0 : PosetElemEquiv M N) : (t : Nat) → ZigZagState M N t
  | 0 => ⟨fun _ => eM 0, fun _ => eN 0, fun φ hφ => heq0 φ hφ _ _⟩
  | t + 1 => zigZagStep M N eM heM eN heN t (zigZag M N eM heM eN heN heq0 t)

/-- At stage `t`, `ρM t (t - 1 - s)` is the `s`-th element added (for `s < t`). -/
private theorem zigZag_shift (M N : Poset)
    (eM : Nat → M.D) (heM : ∀ x, ∃ n, eM n = x)
    (eN : Nat → N.D) (heN : ∀ y, ∃ n, eN n = y)
    (heq0 : PosetElemEquiv M N) (t i : Nat) :
    (zigZag M N eM heM eN heN heq0 (t + 1)).ρM (i + 1) = (zigZag M N eM heM eN heN heq0 t).ρM i ∧
    (zigZag M N eM heM eN heN heq0 (t + 1)).ρN (i + 1) = (zigZag M N eM heM eN heN heq0 t).ρN i := by
  dsimp only [zigZag, zigZagStep]
  split <;> exact ⟨rfl, rfl⟩

private theorem zigZag_elem (M N : Poset)
    (eM : Nat → M.D) (heM : ∀ x, ∃ n, eM n = x)
    (eN : Nat → N.D) (heN : ∀ y, ∃ n, eN n = y)
    (heq0 : PosetElemEquiv M N) (s t : Nat) (hst : s < t) :
    (zigZag M N eM heM eN heN heq0 t).ρM (t - 1 - s) = (zigZag M N eM heM eN heN heq0 (s + 1)).ρM 0 ∧
    (zigZag M N eM heM eN heN heq0 t).ρN (t - 1 - s) = (zigZag M N eM heM eN heN heq0 (s + 1)).ρN 0 := by
  induction t with
  | zero => omega
  | succ t' ih =>
    by_cases h : s = t'
    · subst h
      have h0 : s + 1 - 1 - s = 0 := by omega
      rw [h0]; exact ⟨rfl, rfl⟩
    · have hlt : s < t' := by omega
      have hidx : t' + 1 - 1 - s = (t' - 1 - s) + 1 := by omega
      rw [hidx]
      have hs := zigZag_shift M N eM heM eN heN heq0 t' (t' - 1 - s)
      have hi := ih hlt
      exact ⟨hs.1.trans hi.1, hs.2.trans hi.2⟩

private theorem part3a (M N : Poset) (hM : IsCountable M.D) (hN : IsCountable N.D)
    (heq0 : PosetElemEquiv M N) : Nonempty (PosetIso M N) := by
  rcases hM with ⟨eM, heM⟩
  rcases hN with ⟨eN, heN⟩
  let seq := zigZag M N eM heM eN heN heq0
  let pM : Nat → M.D := fun s => (seq (s + 1)).ρM 0
  let pN : Nat → N.D := fun s => (seq (s + 1)).ρN 0
  have hpM_surj : ∀ x : M.D, ∃ s : Nat, pM s = x := by
    intro x
    rcases heM x with ⟨m, rfl⟩
    refine ⟨2 * m, ?_⟩
    dsimp only [pM, seq, zigZag, zigZagStep]
    have hmod : (2 * m) % 2 = 0 := by omega
    have hdiv : (2 * m) / 2 = m := by omega
    rw [if_pos hmod]; dsimp only [consEnv]; rw [hdiv]
  have hpN_surj : ∀ y : N.D, ∃ s : Nat, pN s = y := by
    intro y
    rcases heN y with ⟨m, rfl⟩
    refine ⟨2 * m + 1, ?_⟩
    dsimp only [pN, seq, zigZag, zigZagStep]
    have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [if_neg hmod]; dsimp only [consEnv]; rw [hdiv]
  have hp_eq : ∀ s₁ s₂ : Nat, pM s₁ = pM s₂ ↔ pN s₁ = pN s₂ := by
    intro s₁ s₂
    let t := max s₁ s₂ + 1
    have hs1 : s₁ < t := by omega
    have hs2 : s₂ < t := by omega
    have h1 := zigZag_elem M N eM heM eN heN heq0 s₁ t hs1
    have h2 := zigZag_elem M N eM heM eN heN heq0 s₂ t hs2
    have hsat := (seq t).equiv (PosetInfFormula.eq (t - 1 - s₁) (t - 1 - s₂)) ⟨by omega, by omega⟩
    dsimp only [Sat] at hsat
    rw [h1.1, h2.1, h1.2, h2.2] at hsat
    exact hsat
  have hp_le : ∀ s₁ s₂ : Nat, M.le (pM s₁) (pM s₂) ↔ N.le (pN s₁) (pN s₂) := by
    intro s₁ s₂
    let t := max s₁ s₂ + 1
    have hs1 : s₁ < t := by omega
    have hs2 : s₂ < t := by omega
    have h1 := zigZag_elem M N eM heM eN heN heq0 s₁ t hs1
    have h2 := zigZag_elem M N eM heM eN heN heq0 s₂ t hs2
    have hsat := (seq t).equiv (PosetInfFormula.le (t - 1 - s₁) (t - 1 - s₂)) ⟨by omega, by omega⟩
    dsimp only [Sat] at hsat
    rw [h1.1, h2.1, h1.2, h2.2] at hsat
    exact hsat
  let toFun : M.D → N.D := fun x => pN (Classical.choose (hpM_surj x))
  let invFun : N.D → M.D := fun y => pM (Classical.choose (hpN_surj y))
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun x => by
      have hx : pM (Classical.choose (hpM_surj x)) = x := Classical.choose_spec (hpM_surj x)
      have hy : pN (Classical.choose (hpN_surj (toFun x))) = toFun x := Classical.choose_spec (hpN_surj (toFun x))
      exact ((hp_eq _ _).mpr hy).trans hx
    right_inv := fun y => by
      have hy : pN (Classical.choose (hpN_surj y)) = y := Classical.choose_spec (hpN_surj y)
      have hx : pM (Classical.choose (hpM_surj (invFun y))) = invFun y := Classical.choose_spec (hpM_surj (invFun y))
      exact ((hp_eq _ _).mp hx).trans hy
    map_le := fun x y => by
      have hx : pM (Classical.choose (hpM_surj x)) = x := Classical.choose_spec (hpM_surj x)
      have hy : pM (Classical.choose (hpM_surj y)) = y := Classical.choose_spec (hpM_surj y)
      have h := hp_le (Classical.choose (hpM_surj x)) (Classical.choose (hpM_surj y))
      rw [hx, hy] at h
      exact h
  }⟩

private theorem part3b (P : Poset) (c : P.D)
    (hcnt : ∀ a : P.D, IsCountable (lowerConePoset P a).D)
    (hstrong : IsStrongConeBase P c) (d : P.D) (hcd : P.le c d) :
    Nonempty (PosetIso (lowerConePoset P c) (lowerConePoset P d)) := by
  apply part3a (lowerConePoset P c) (lowerConePoset P d) (hcnt c) (hcnt d)
  intro φ hφ ρM ρN
  have h1 := sat_closed_irrel (lowerConePoset P c) φ 0 ρM (fun _ => ⟨c, P.le_refl c⟩) hφ (fun _ hi => by omega)
  have h2 := sat_closed_irrel (lowerConePoset P d) φ 0 ρN (fun _ => ⟨d, P.le_refl d⟩) hφ (fun _ hi => by omega)
  exact h1.trans ((part2 P c φ).trans ((hstrong d hcd (relativize φ)).trans ((part2 P d φ).symm.trans h2.symm)))

/-! ### Part 4: Strong-Cone Obstruction & Concrete Witnesses -/

private theorem part4a (P : Poset)
    (hcnt : ∀ a : P.D, IsCountable (lowerConePoset P a).D)
    (hobst : ∀ c : P.D, ∃ d : P.D, P.le c d ∧
      ¬ Nonempty (PosetIso (lowerConePoset P c) (lowerConePoset P d))) :
    ¬ ∃ c : P.D, IsStrongConeBase P c := by
  rintro ⟨c, hc⟩
  rcases hobst c with ⟨d, hcd, hno⟩
  exact hno (part3b P c hcnt hc d hcd)

private theorem part4b :
    powersetDegreePoset.base.le (fun _ => False) (fun n => n = 0) ∧
    ¬ powersetDegreePoset.base.le (fun n => n = 0) (fun _ => False) :=
  ⟨fun _ h => False.elim h, fun h => h 0 rfl⟩

private theorem part4c (a : natPoset.D) : IsCountable (lowerConePoset natPoset a).D := by
  let a' : Nat := a
  refine ⟨fun n => if h : n ≤ a' then ⟨n, h⟩ else ⟨a', Nat.le_refl a'⟩, ?_⟩
  intro x
  let n : Nat := x.1
  refine ⟨n, ?_⟩
  have hx : n ≤ a' := x.2
  simp [hx]; rfl

private theorem nat_lowerCone_iso_id (c : Nat)
    (iso : PosetIso (lowerConePoset natPoset c) (lowerConePoset natPoset (c + 1))) :
    ∀ (k : Nat) (hk : Nat.le k c), (iso.toFun ⟨k, hk⟩).1 = k := by
  intro k
  induction k with
  | zero =>
    intro hk
    let y : (lowerConePoset natPoset (c + 1)).D := ⟨(0 : Nat), Nat.zero_le (c + 1)⟩
    have hle : (lowerConePoset natPoset c).le ⟨(0 : Nat), hk⟩ (iso.invFun y) := Nat.zero_le _
    have hle2 : (lowerConePoset natPoset (c + 1)).le (iso.toFun ⟨(0 : Nat), hk⟩) (iso.toFun (iso.invFun y)) :=
      (iso.map_le _ _).mp hle
    rw [iso.right_inv] at hle2
    exact Nat.le_zero.mp hle2
  | succ k ih =>
    intro hk
    have hkc : Nat.le k c := Nat.le_of_succ_le hk
    have hlt : Nat.lt k (iso.toFun ⟨k + 1, hk⟩).1 := by
      have hle : (lowerConePoset natPoset (c + 1)).le (iso.toFun ⟨k, hkc⟩) (iso.toFun ⟨k + 1, hk⟩) :=
        (iso.map_le _ _).mp (Nat.le_succ k)
      have hne : iso.toFun ⟨k, hkc⟩ ≠ iso.toFun ⟨k + 1, hk⟩ := by
        intro heq
        have h1 : (⟨k, hkc⟩ : (lowerConePoset natPoset c).D) = ⟨k + 1, hk⟩ := by
          rw [← iso.left_inv ⟨k, hkc⟩, ← iso.left_inv ⟨k + 1, hk⟩, heq]
        have h2 : k = k + 1 := congrArg Subtype.val h1
        exact Nat.succ_ne_self k h2.symm
      have hk_eq : (iso.toFun ⟨k, hkc⟩).1 = k := ih hkc
      have hle' : Nat.le (iso.toFun ⟨k, hkc⟩).1 (iso.toFun ⟨k + 1, hk⟩).1 := hle
      rw [hk_eq] at hle'
      have hne' : (iso.toFun ⟨k, hkc⟩).1 ≠ (iso.toFun ⟨k + 1, hk⟩).1 :=
        fun h => hne (Subtype.ext h)
      rw [hk_eq] at hne'
      exact Nat.lt_of_le_of_ne hle' hne'
    have hle : Nat.le (iso.toFun ⟨k + 1, hk⟩).1 (k + 1) := by
      let y : (lowerConePoset natPoset (c + 1)).D := ⟨k + 1, Nat.le_succ_of_le hk⟩
      let x := iso.invFun y
      have hxk : Nat.le (k + 1) x.1 := by
        apply Classical.byContradiction
        intro hlt'
        have hxle : Nat.le x.1 k := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt')
        have hle_x : (lowerConePoset natPoset c).le x ⟨k, hkc⟩ := hxle
        have hle_fx := (iso.map_le x ⟨k, hkc⟩).mp hle_x
        have hle_fx' : Nat.le (iso.toFun x).1 (iso.toFun ⟨k, hkc⟩).1 := hle_fx
        rw [ih hkc, iso.right_inv] at hle_fx'
        exact Nat.not_succ_le_self k hle_fx'
      have hle2 := (iso.map_le ⟨k + 1, hk⟩ x).mp hxk
      rw [iso.right_inv] at hle2
      exact hle2
    exact Nat.le_antisymm hle hlt

private theorem part4d : ¬ ∃ c : natPoset.D, IsStrongConeBase natPoset c := by
  apply part4a natPoset part4c
  intro c
  let c' : Nat := c
  refine ⟨c' + 1, show Nat.le c' (c' + 1) from Nat.le_succ c', ?_⟩
  rintro ⟨iso⟩
  let x := iso.invFun ⟨c' + 1, Nat.le_refl (c' + 1)⟩
  have h1 := nat_lowerCone_iso_id c' iso x.1 x.2
  have h2 : iso.toFun ⟨x.1, x.2⟩ = ⟨c' + 1, Nat.le_refl (c' + 1)⟩ := iso.right_inv _
  rw [h2] at h1
  have hx : Nat.le x.1 c' := x.2
  dsimp only at h1
  rw [← h1] at hx
  exact Nat.not_succ_le_self c' hx

end OMA_mo_389842

theorem OMA.solution : type_of% @OMA.S_mo_389842.main :=
  ⟨OMA_mo_389842.part1a, OMA_mo_389842.part1b, OMA_mo_389842.part2,
   OMA_mo_389842.part3a, OMA_mo_389842.part3b,
   OMA_mo_389842.part4a, OMA_mo_389842.part4b, OMA_mo_389842.part4c, OMA_mo_389842.part4d⟩
