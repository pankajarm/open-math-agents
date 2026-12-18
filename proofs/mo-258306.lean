import OMAStatements.S_mo_258306

namespace OMA.S_mo_258306

-- ============================================================================
-- Section 1: Basic helpers for wrapEx, wrapAll, distinctAll, infAxiom
-- ============================================================================

section BasicLogic

private lemma sat_distinctFrom {sig : RelSig} {A : Type} (M : RelStruct sig A) {n : Nat}
    (env : Fin n → A) (i : Fin n) :
    ∀ (m : Nat) (hm : m ≤ n),
      Sat M env (distinctFrom sig i m hm) ↔ ∀ j : Fin n, j.val < m → env i ≠ env j := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [distinctFrom, Sat]
    constructor
    · intro _ j hj; omega
    · intro _ h; exact h
  | succ m ih =>
    intro hm
    simp only [distinctFrom, Sat, ih (Nat.le_of_lt hm)]
    constructor
    · rintro ⟨hne, hrest⟩ j hj
      by_cases hjm : j.val = m
      · have : j = ⟨m, hm⟩ := Fin.ext hjm
        rw [this]; exact hne
      · exact hrest j (by omega)
    · intro hall
      exact ⟨hall ⟨m, hm⟩ (Nat.lt_succ_self m), fun j hj => hall j (Nat.lt_succ_of_lt hj)⟩

private lemma sat_distinctAll {sig : RelSig} {A : Type} (M : RelStruct sig A) {n : Nat}
    (env : Fin n → A) :
    ∀ (m : Nat) (hm : m ≤ n),
      Sat M env (distinctAll sig m hm) ↔
        ∀ (i j : Fin n), j.val < i.val → i.val < m → env i ≠ env j := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [distinctAll, Sat]
    constructor
    · intro _ i j _ hi; omega
    · intro _ h; exact h
  | succ m ih =>
    intro hm
    simp only [distinctAll, Sat, sat_distinctFrom, ih (Nat.le_of_lt hm)]
    constructor
    · rintro ⟨hcurr, hrest⟩ i j hji hi
      by_cases him : i.val = m
      · have : i = ⟨m, hm⟩ := Fin.ext him
        rw [this]; exact hcurr j (by omega)
      · exact hrest i j hji (by omega)
    · intro hall
      exact ⟨fun j hj => hall ⟨m, hm⟩ j hj (Nat.lt_succ_self m),
             fun i j hji hi => hall i j hji (Nat.lt_succ_of_lt hi)⟩

private lemma sat_distinctAll_inj {sig : RelSig} {A : Type} (M : RelStruct sig A) {n : Nat}
    (env : Fin n → A) :
    Sat M env (distinctAll sig n (Nat.le_refl n)) ↔ ∀ i j : Fin n, i ≠ j → env i ≠ env j := by
  rw [sat_distinctAll]
  constructor
  · intro h i j hij
    by_cases hlt : j.val < i.val
    · exact h i j hlt i.isLt
    · have hgt : i.val < j.val := by
        have : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
        omega
      exact Ne.symm (h j i hgt j.isLt)
  · intro h i j hji _
    exact h i j (fun heq => by cases heq; omega)

private lemma sat_wrapEx {sig : RelSig} {A : Type} (M : RelStruct sig A) :
    ∀ {k : Nat} (φ : Formula sig k),
      Models M (wrapEx φ) ↔ ∃ env : Fin k → A, Sat M env φ := by
  intro k
  induction k with
  | zero =>
    intro φ
    simp only [wrapEx, Models]
    constructor
    · intro h; exact ⟨Fin.elim0, h⟩
    · rintro ⟨env, h⟩
      have : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [← this]; exact h
  | succ k ih =>
    intro φ
    simp only [wrapEx]
    rw [ih (Formula.ex φ)]
    constructor
    · rintro ⟨env, a, h⟩
      exact ⟨extEnv env a, h⟩
    · rintro ⟨env, h⟩
      refine ⟨fun i => env ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, env ⟨0, Nat.zero_lt_succ k⟩, ?_⟩
      have heq : extEnv (fun i => env ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (env ⟨0, Nat.zero_lt_succ k⟩) = env := by
        funext i
        cases i with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ w => rfl
      rw [heq]; exact h

private lemma sat_wrapAll {sig : RelSig} {A : Type} (M : RelStruct sig A) :
    ∀ {k : Nat} (φ : Formula sig k),
      Models M (wrapAll φ) ↔ ∀ env : Fin k → A, Sat M env φ := by
  intro k
  induction k with
  | zero =>
    intro φ
    simp only [wrapAll, Models]
    constructor
    · intro h env
      have : env = Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [this]; exact h
    · intro h; exact h Fin.elim0
  | succ k ih =>
    intro φ
    simp only [wrapAll]
    rw [ih (Formula.all φ)]
    constructor
    · intro h env
      have h1 := h (fun i => env ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (env ⟨0, Nat.zero_lt_succ k⟩)
      have heq : extEnv (fun i => env ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (env ⟨0, Nat.zero_lt_succ k⟩) = env := by
        funext i
        cases i with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ w => rfl
      rw [heq] at h1; exact h1
    · intro h env a
      exact h (extEnv env a)

private lemma models_infAxiom_iff {sig : RelSig} {A : Type} (M : RelStruct sig A) (n : Nat) :
    Models M (infAxiom sig n) ↔ ∃ f : Fin n → A, ∀ i j : Fin n, i ≠ j → f i ≠ f j := by
  unfold infAxiom
  rw [sat_wrapEx]
  constructor
  · rintro ⟨f, hf⟩; exact ⟨f, (sat_distinctAll_inj M f).mp hf⟩
  · rintro ⟨f, hf⟩; exact ⟨f, (sat_distinctAll_inj M f).mpr hf⟩

private lemma models_infAxiom_of_nat_inj {sig : RelSig} {A : Type} (M : RelStruct sig A)
    (ι : Nat → A) (hι : ∀ x y, ι x = ι y → x = y) (n : Nat) :
    Models M (infAxiom sig n) := by
  rw [models_infAxiom_iff]
  exact ⟨fun i => ι i.val, fun i j hij heq => hij (Fin.ext (hι i.val j.val heq))⟩

-- Pigeonhole: if f : Fin (n + 1) → A is injective and g : Fin n → A,
-- some f j is not in the image of g.
private lemma fin_pigeonhole_fresh_idx {A : Type} :
    ∀ {m : Nat} (F : Fin (m + 1) → A), (∀ i j, i ≠ j → F i ≠ F j) →
      ∀ (G : Fin m → A), ∃ j : Fin (m + 1), ∀ i : Fin m, F j ≠ G i := by
  intro m
  induction m with
  | zero => intro F _ _; exact ⟨⟨0, Nat.zero_lt_succ 0⟩, fun i => Fin.elim0 i⟩
  | succ m ihm =>
    intro F hF G
    by_cases h0 : ∃ j : Fin (m + 2), F j = G ⟨0, Nat.zero_lt_succ m⟩
    · rcases h0 with ⟨j1, hj1⟩
      let idx : Fin (m + 1) → Fin (m + 2) := fun i =>
        if i.val < j1.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
        else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      have hidx_inj : ∀ i j : Fin (m + 1), idx i = idx j → i = j := by
        intro i j heq
        dsimp [idx] at heq
        split at heq <;> split at heq
        · exact Fin.ext (by injection heq)
        · injection heq with h; omega
        · injection heq with h; omega
        · injection heq with h; exact Fin.ext (by omega)
      have hidx_ne : ∀ i : Fin (m + 1), idx i ≠ j1 := by
        intro i heq
        dsimp [idx] at heq
        split at heq <;> (have h := congrArg Fin.val heq; dsimp only at h; omega)
      obtain ⟨k, hk⟩ := ihm (fun i => F (idx i))
        (fun i j hij => hF _ _ (fun heq => hij (hidx_inj i j heq)))
        (fun i => G ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      refine ⟨idx k, fun i => ?_⟩
      cases i with
      | mk v hv =>
        cases v with
        | zero => rw [← hj1]; exact hF _ _ (hidx_ne k)
        | succ w => exact hk ⟨w, Nat.lt_of_succ_lt_succ hv⟩
    · obtain ⟨k, hk⟩ := ihm (fun i => F ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩)
        (fun i j hij => hF _ _ (fun heq => hij (Fin.ext (by injection heq))))
        (fun i => G ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      refine ⟨⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self _)⟩, fun i => ?_⟩
      cases i with
      | mk v hv =>
        cases v with
        | zero => intro heq; exact h0 ⟨_, heq⟩
        | succ w => exact hk ⟨w, Nat.lt_of_succ_lt_succ hv⟩

private lemma fin_pigeonhole_fresh {A : Type} {n : Nat}
    (f : Fin (n + 1) → A) (hf : ∀ i j, i ≠ j → f i ≠ f j) (g : Fin n → A) :
    ∃ a : A, ∀ i : Fin n, a ≠ g i := by
  obtain ⟨j, hj⟩ := fin_pigeonhole_fresh_idx f hf g
  exact ⟨f j, hj⟩

end BasicLogic

-- ============================================================================
-- Section 2: Part 1 — Unsatisfiability reduction `tcReduction`
-- ============================================================================

section Part1

private lemma sat_conjOverRels {sig : RelSig} {A : Type} (M : RelStruct (1 :: sig) A)
    (f : Fin sig.length → Sentence (1 :: sig)) :
    ∀ (m : Nat) (hm : m ≤ sig.length),
      Models M (conjOverRels f m hm) ↔ ∀ r : Fin sig.length, r.val < m → Models M (f r) := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [conjOverRels, Models, Sat]
    constructor
    · intro _ r hr; omega
    · intro _ h; exact h
  | succ m ih =>
    intro hm
    simp only [conjOverRels, Models, Sat]
    rw [show Sat M Fin.elim0 (conjOverRels f m (Nat.le_of_lt hm)) ↔
          Models M (conjOverRels f m (Nat.le_of_lt hm)) from Iff.rfl, ih (Nat.le_of_lt hm)]
    constructor
    · rintro ⟨hcurr, hrest⟩ r hr
      by_cases hrm : r.val = m
      · have : r = ⟨m, hm⟩ := Fin.ext hrm
        rw [this]; exact hcurr
      · exact hrest r (by omega)
    · intro hall
      exact ⟨hall ⟨m, hm⟩ (Nat.lt_succ_self m), fun r hr => hall r (Nat.lt_succ_of_lt hr)⟩

private lemma sat_emptyAll {sig : RelSig} {A : Type} (M : RelStruct (1 :: sig) A) :
    Models M (emptyAll sig) ↔
      (∀ a : A, ¬ M.interp ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => a)) ∧
      (∀ (r : Fin sig.length) (v : Fin (sig.get r) → A), ¬ M.interp r.succ v) := by
  unfold emptyAll
  simp only [Models, Sat, uAtom]
  rw [show Sat M Fin.elim0 (conjOverRels (emptyRel sig) sig.length (Nat.le_refl sig.length)) ↔
        Models M (conjOverRels (emptyRel sig) sig.length (Nat.le_refl sig.length)) from Iff.rfl,
      sat_conjOverRels]
  constructor
  · rintro ⟨hU, hR⟩
    refine ⟨fun a => hU a, fun r v => ?_⟩
    have hr := hR r r.isLt
    unfold emptyRel at hr
    rw [sat_wrapAll] at hr
    exact hr v
  · rintro ⟨hU, hR⟩
    refine ⟨fun a => hU a, fun r _ => ?_⟩
    unfold emptyRel
    rw [sat_wrapAll]
    intro v
    exact hR r v

private lemma sat_uAllConj {sig : RelSig} {A : Type} (M : RelStruct (1 :: sig) A) {n : Nat}
    (env : Fin n → A) :
    ∀ (m : Nat) (hm : m ≤ n),
      Sat M env (uAllConj sig m hm) ↔
        ∀ i : Fin n, i.val < m → M.interp ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => env i) := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [uAllConj, Sat]
    constructor
    · intro _ i hi; omega
    · intro _ h; exact h
  | succ m ih =>
    intro hm
    simp only [uAllConj, Sat, uAtom, ih (Nat.le_of_lt hm)]
    constructor
    · rintro ⟨hcurr, hrest⟩ i hi
      by_cases him : i.val = m
      · have : i = ⟨m, hm⟩ := Fin.ext him
        rw [this]; exact hcurr
      · exact hrest i (by omega)
    · intro hall
      exact ⟨hall ⟨m, hm⟩ (Nat.lt_succ_self m), fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

private lemma sat_onUOnly {sig : RelSig} {A : Type} (M : RelStruct (1 :: sig) A) :
    Models M (onUOnly sig) ↔
      ∀ (r : Fin sig.length) (v : Fin (sig.get r) → A),
        M.interp r.succ v → ∀ k, M.interp ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => v k) := by
  unfold onUOnly
  rw [sat_conjOverRels]
  constructor
  · intro h r v hv k
    have hr := h r r.isLt
    rw [sat_wrapAll] at hr
    have h1 := hr v
    simp only [Sat, sat_uAllConj] at h1
    exact h1 hv k k.isLt
  · intro h r _
    rw [sat_wrapAll]
    intro v
    simp only [Sat, sat_uAllConj]
    intro hv k _
    exact h r v hv k

private lemma sat_relativizeU {sig : RelSig} {A : Type} (M : RelStruct (1 :: sig) A)
    (U : A → Prop) (hU : ∀ a, U a ↔ M.interp ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => a))
    (Msub : RelStruct sig {a : A // U a})
    (hsub : ∀ (r : Fin sig.length) (v : Fin (sig.get r) → {a : A // U a}),
      Msub.interp r v ↔ M.interp r.succ (fun k => (v k).val)) :
    ∀ {n : Nat} (φ : Formula sig n) (env : Fin n → {a : A // U a}),
      Sat Msub env φ ↔ Sat M (fun i => (env i).val) (relativizeU φ) := by
  intro n φ
  induction φ with
  | eq i j =>
    intro env
    simp only [relativizeU, Sat]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  | rel r args =>
    intro env
    simp only [relativizeU, Sat]
    exact hsub r (fun k => env (args k))
  | bot => intro _; rfl
  | neg φ ih => intro env; simp only [relativizeU, Sat]; rw [ih env]
  | and φ ψ ih1 ih2 => intro env; simp only [relativizeU, Sat]; rw [ih1 env, ih2 env]
  | or φ ψ ih1 ih2 => intro env; simp only [relativizeU, Sat]; rw [ih1 env, ih2 env]
  | imp φ ψ ih1 ih2 => intro env; simp only [relativizeU, Sat]; rw [ih1 env, ih2 env]
  | all φ ih =>
    intro env
    simp only [relativizeU, Sat, uAtom]
    constructor
    · intro h a ha
      have haU : U a := (hU a).mpr ha
      have h1 := (ih (extEnv env ⟨a, haU⟩)).mp (h ⟨a, haU⟩)
      have heq : (fun i => (extEnv env ⟨a, haU⟩ i).val) = extEnv (fun i => (env i).val) a := by
        funext i; cases i with | mk v hv => cases v <;> rfl
      rw [heq] at h1; exact h1
    · intro h ⟨a, haU⟩
      have h1 := h a ((hU a).mp haU)
      have heq : (fun i => (extEnv env ⟨a, haU⟩ i).val) = extEnv (fun i => (env i).val) a := by
        funext i; cases i with | mk v hv => cases v <;> rfl
      rw [← heq] at h1
      exact (ih (extEnv env ⟨a, haU⟩)).mpr h1
  | ex φ ih =>
    intro env
    simp only [relativizeU, Sat, uAtom]
    constructor
    · rintro ⟨⟨a, haU⟩, h⟩
      refine ⟨a, (hU a).mp haU, ?_⟩
      have h1 := (ih (extEnv env ⟨a, haU⟩)).mp h
      have heq : (fun i => (extEnv env ⟨a, haU⟩ i).val) = extEnv (fun i => (env i).val) a := by
        funext i; cases i with | mk v hv => cases v <;> rfl
      rw [heq] at h1; exact h1
    · rintro ⟨a, ha, h⟩
      have haU : U a := (hU a).mpr ha
      refine ⟨⟨a, haU⟩, (ih (extEnv env ⟨a, haU⟩)).mpr ?_⟩
      have heq : (fun i => (extEnv env ⟨a, haU⟩ i).val) = extEnv (fun i => (env i).val) a := by
        funext i; cases i with | mk v hv => cases v <;> rfl
      rw [heq]; exact h

private lemma part1_proof (sig : RelSig) (φ : Sentence sig) :
    (∀ (A : Type), Nonempty A → ∀ (M : RelStruct sig A), ¬ Models M φ) ↔
      IsTotallyCategoricalQF (tcReduction sig φ) := by
  constructor
  · intro hunsat
    constructor
    · -- Consistency: empty structure on Nat
      refine ⟨Nat, { interp := fun _ _ => False }, ?_, ?_⟩
      · unfold tcReduction Models
        simp only [Sat]
        left
        exact (sat_emptyAll { interp := fun _ _ => False }).mpr ⟨fun _ h => h, fun _ _ h => h⟩
      · intro n
        exact models_infAxiom_of_nat_inj _ id (fun _ _ h => h) n
    · -- Categoricity: every model of tcReduction must satisfy emptyAll
      intro A B M N hM hN ⟨bij⟩
      have hMe : Models M (emptyAll sig) := by
        have h := hM.1
        unfold tcReduction Models at h
        simp only [Sat, uAtom] at h
        rcases h with he | ⟨⟨a0, ha0⟩, _, hrel⟩
        · exact he
        · exfalso
          let U : A → Prop := fun a => M.interp ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => a)
          let Msub : RelStruct sig {a : A // U a} :=
            { interp := fun r v => M.interp r.succ (fun k => (v k).val) }
          have hmod : Models Msub φ := by
            unfold Models
            rw [sat_relativizeU M U (fun _ => Iff.rfl) Msub (fun _ _ => Iff.rfl)]
            have : (fun i : Fin 0 => (Fin.elim0 i : {a : A // U a}).val) = Fin.elim0 :=
              funext (fun i => Fin.elim0 i)
            rw [this]; exact hrel
          exact hunsat {a : A // U a} ⟨⟨a0, ha0⟩⟩ Msub hmod
      have hNe : Models N (emptyAll sig) := by
        have h := hN.1
        unfold tcReduction Models at h
        simp only [Sat, uAtom] at h
        rcases h with he | ⟨⟨b0, hb0⟩, _, hrel⟩
        · exact he
        · exfalso
          let U : B → Prop := fun b => N.interp ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => b)
          let Nsub : RelStruct sig {b : B // U b} :=
            { interp := fun r v => N.interp r.succ (fun k => (v k).val) }
          have hmod : Models Nsub φ := by
            unfold Models
            rw [sat_relativizeU N U (fun _ => Iff.rfl) Nsub (fun _ _ => Iff.rfl)]
            have : (fun i : Fin 0 => (Fin.elim0 i : {b : B // U b}).val) = Fin.elim0 :=
              funext (fun i => Fin.elim0 i)
            rw [this]; exact hrel
          exact hunsat {b : B // U b} ⟨⟨b0, hb0⟩⟩ Nsub hmod
      obtain ⟨hMU, hMR⟩ := (sat_emptyAll M).mp hMe
      obtain ⟨hNU, hNR⟩ := (sat_emptyAll N).mp hNe
      refine ⟨{ bij with map_rel := fun r v => ?_ }⟩
      cases r with
      | mk idx hidx =>
        cases idx with
        | zero =>
          have hv1 : v = fun _ => v ⟨0, Nat.zero_lt_one⟩ := by
            funext k; cases k with | mk kv hkv => cases kv with | zero => rfl | succ _ => simp at hkv
          rw [hv1]
          exact ⟨fun h => False.elim (hMU _ h), fun h => False.elim (hNU _ h)⟩
        | succ r' =>
          have hr' : r' < sig.length := Nat.lt_of_succ_lt_succ hidx
          exact ⟨fun h => False.elim (hMR ⟨r', hr'⟩ v h), fun h => False.elim (hNR ⟨r', hr'⟩ _ h)⟩
  · intro htc A ⟨a0⟩ M0 hmod0
    -- Build two non-isomorphic models on Nat ⊕ A
    let C := Sum Nat A
    let M1 : RelStruct (1 :: sig) C := { interp := fun _ _ => False }
    let M2 : RelStruct (1 :: sig) C :=
      { interp := fun
          | ⟨0, _⟩, v => ∃ a : A, v ⟨0, Nat.zero_lt_one⟩ = Sum.inr a
          | ⟨r + 1, hr⟩, v =>
              ∃ w : Fin (sig.get ⟨r, Nat.lt_of_succ_lt_succ hr⟩) → A,
                (∀ k, v k = Sum.inr (w k)) ∧ M0.interp ⟨r, Nat.lt_of_succ_lt_succ hr⟩ w }
    have hM1 : SatisfiesQF M1 (tcReduction sig φ) := by
      refine ⟨?_, fun n => models_infAxiom_of_nat_inj M1 Sum.inl (fun _ _ h => by injection h) n⟩
      unfold tcReduction Models
      simp only [Sat]
      left
      exact (sat_emptyAll M1).mpr ⟨fun _ h => h, fun _ _ h => h⟩
    have hM2 : SatisfiesQF M2 (tcReduction sig φ) := by
      refine ⟨?_, fun n => models_infAxiom_of_nat_inj M2 Sum.inl (fun _ _ h => by injection h) n⟩
      unfold tcReduction Models
      simp only [Sat]
      right
      refine ⟨⟨Sum.inr a0, ⟨a0, rfl⟩⟩, ?_, ?_⟩
      · exact (sat_onUOnly M2).mpr (fun r v ⟨w, hw, _⟩ k => ⟨w k, hw k⟩)
      · let U : C → Prop := fun c => ∃ a : A, c = Sum.inr a
        let M2sub : RelStruct sig {c : C // U c} :=
          { interp := fun r v => M2.interp r.succ (fun k => (v k).val) }
        have hM2sub : Models M2sub φ := by
          -- M2sub is isomorphic to M0 via a ↦ ⟨Sum.inr a, ⟨a, rfl⟩⟩
          have hiso : ∀ {n : Nat} (ψ : Formula sig n) (env : Fin n → A),
              Sat M0 env ψ ↔ Sat M2sub (fun i => ⟨Sum.inr (env i), ⟨env i, rfl⟩⟩) ψ := by
            intro n ψ
            induction ψ with
            | eq i j =>
              intro env; simp only [Sat]
              exact ⟨fun h => by rw [h], fun h => by injection h with h1; injection h1⟩
            | rel r args =>
              intro env; simp only [Sat, M2sub, M2]
              constructor
              · intro h; exact ⟨fun k => env (args k), fun _ => rfl, h⟩
              · rintro ⟨w, hw, h⟩
                have : w = fun k => env (args k) := funext (fun k => by
                  have hk := hw k; injection hk with h'; exact h'.symm)
                rw [← this]; exact h
            | bot => intro _; rfl
            | neg ψ ih => intro env; simp only [Sat]; rw [ih env]
            | and ψ₁ ψ₂ ih1 ih2 => intro env; simp only [Sat]; rw [ih1 env, ih2 env]
            | or ψ₁ ψ₂ ih1 ih2 => intro env; simp only [Sat]; rw [ih1 env, ih2 env]
            | imp ψ₁ ψ₂ ih1 ih2 => intro env; simp only [Sat]; rw [ih1 env, ih2 env]
            | all ψ ih =>
              intro env; simp only [Sat]
              constructor
              · intro h ⟨c, ⟨a, ha⟩⟩
                subst ha
                have h1 := (ih (extEnv env a)).mp (h a)
                have heq : (fun i => (⟨Sum.inr (extEnv env a i), ⟨extEnv env a i, rfl⟩⟩ : {c : C // U c})) =
                    extEnv (fun i => ⟨Sum.inr (env i), ⟨env i, rfl⟩⟩) ⟨Sum.inr a, ⟨a, rfl⟩⟩ := by
                  funext i; cases i with | mk v hv => cases v <;> rfl
                rw [heq] at h1; exact h1
              · intro h a
                have h1 := h ⟨Sum.inr a, ⟨a, rfl⟩⟩
                have heq : (fun i => (⟨Sum.inr (extEnv env a i), ⟨extEnv env a i, rfl⟩⟩ : {c : C // U c})) =
                    extEnv (fun i => ⟨Sum.inr (env i), ⟨env i, rfl⟩⟩) ⟨Sum.inr a, ⟨a, rfl⟩⟩ := by
                  funext i; cases i with | mk v hv => cases v <;> rfl
                rw [← heq] at h1
                exact (ih (extEnv env a)).mpr h1
            | ex ψ ih =>
              intro env; simp only [Sat]
              constructor
              · rintro ⟨a, h⟩
                refine ⟨⟨Sum.inr a, ⟨a, rfl⟩⟩, ?_⟩
                have h1 := (ih (extEnv env a)).mp h
                have heq : (fun i => (⟨Sum.inr (extEnv env a i), ⟨extEnv env a i, rfl⟩⟩ : {c : C // U c})) =
                    extEnv (fun i => ⟨Sum.inr (env i), ⟨env i, rfl⟩⟩) ⟨Sum.inr a, ⟨a, rfl⟩⟩ := by
                  funext i; cases i with | mk v hv => cases v <;> rfl
                rw [heq] at h1; exact h1
              · rintro ⟨⟨c, ⟨a, ha⟩⟩, h⟩
                subst ha
                refine ⟨a, (ih (extEnv env a)).mpr ?_⟩
                have heq : (fun i => (⟨Sum.inr (extEnv env a i), ⟨extEnv env a i, rfl⟩⟩ : {c : C // U c})) =
                    extEnv (fun i => ⟨Sum.inr (env i), ⟨env i, rfl⟩⟩) ⟨Sum.inr a, ⟨a, rfl⟩⟩ := by
                  funext i; cases i with | mk v hv => cases v <;> rfl
                rw [heq]; exact h
          unfold Models
          have h1 := (hiso φ Fin.elim0).mp hmod0
          have heq : (fun i : Fin 0 => (⟨Sum.inr (Fin.elim0 i), ⟨Fin.elim0 i, rfl⟩⟩ : {c : C // U c})) = Fin.elim0 :=
            funext (fun i => Fin.elim0 i)
          rw [heq] at h1; exact h1
        have hrel := (sat_relativizeU M2 U (fun _ => Iff.rfl) M2sub (fun _ _ => Iff.rfl) φ Fin.elim0).mp hM2sub
        have heq : (fun i : Fin 0 => (Fin.elim0 i : {c : C // U c}).val) = Fin.elim0 :=
          funext (fun i => Fin.elim0 i)
        rw [heq] at hrel; exact hrel
    have hid : Nonempty (Bijection C C) := ⟨{ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }⟩
    obtain ⟨iso⟩ := htc.2 C C M2 M1 hM2 hM1 hid
    have hcontra := (iso.map_rel ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => Sum.inr a0)).mp ⟨a0, rfl⟩
    exact hcontra

end Part1

-- ============================================================================
-- Section 3: Part 2 — Quantifier elimination & `decidePureSet`
-- ============================================================================

section Part2

private def IsQFPure : {n : Nat} → Formula [] n → Prop
  | _, Formula.eq _ _ => True
  | _, Formula.rel r _ => Fin.elim0 r
  | _, Formula.bot => True
  | _, Formula.neg φ => IsQFPure φ
  | _, Formula.and φ ψ => IsQFPure φ ∧ IsQFPure ψ
  | _, Formula.or φ ψ => IsQFPure φ ∧ IsQFPure ψ
  | _, Formula.imp φ ψ => IsQFPure φ ∧ IsQFPure ψ
  | _, Formula.all _ => False
  | _, Formula.ex _ => False

private lemma isQF_substZero {n : Nat} (target : Fin n) :
    ∀ (φ : Formula [] (n + 1)), IsQFPure φ → IsQFPure (substZero target φ) := by
  intro φ h
  cases φ with
  | eq _ _ => unfold substZero; trivial
  | rel r _ => exact Fin.elim0 r
  | bot => unfold substZero; trivial
  | neg φ => unfold substZero; exact isQF_substZero target φ h
  | and φ ψ => unfold substZero; exact ⟨isQF_substZero target φ h.1, isQF_substZero target ψ h.2⟩
  | or φ ψ => unfold substZero; exact ⟨isQF_substZero target φ h.1, isQF_substZero target ψ h.2⟩
  | imp φ ψ => unfold substZero; exact ⟨isQF_substZero target φ h.1, isQF_substZero target ψ h.2⟩
  | all _ => exact False.elim h
  | ex _ => exact False.elim h

private lemma isQF_substFresh {n : Nat} :
    ∀ (φ : Formula [] (n + 1)), IsQFPure φ → IsQFPure (substFresh φ) := by
  intro φ h
  cases φ with
  | eq i j =>
    cases i with | mk iv hiv => cases j with | mk jv hjv =>
      cases iv <;> cases jv <;> (unfold substFresh; trivial)
  | rel r _ => exact Fin.elim0 r
  | bot => unfold substFresh; trivial
  | neg φ => unfold substFresh; exact isQF_substFresh φ h
  | and φ ψ => unfold substFresh; exact ⟨isQF_substFresh φ h.1, isQF_substFresh ψ h.2⟩
  | or φ ψ => unfold substFresh; exact ⟨isQF_substFresh φ h.1, isQF_substFresh ψ h.2⟩
  | imp φ ψ => unfold substFresh; exact ⟨isQF_substFresh φ h.1, isQF_substFresh ψ h.2⟩
  | all _ => exact False.elim h
  | ex _ => exact False.elim h

private lemma isQF_orSubsts {n : Nat} (φ : Formula [] (n + 1)) (h : IsQFPure φ) :
    ∀ (m : Nat) (hm : m ≤ n), IsQFPure (orSubsts φ m hm) := by
  intro m
  induction m with
  | zero => intro _; trivial
  | succ m ih => intro hm; exact ⟨isQF_substZero _ φ h, ih (Nat.le_of_lt hm)⟩

private lemma isQF_andSubsts {n : Nat} (φ : Formula [] (n + 1)) (h : IsQFPure φ) :
    ∀ (m : Nat) (hm : m ≤ n), IsQFPure (andSubsts φ m hm) := by
  intro m
  induction m with
  | zero => intro _; trivial
  | succ m ih => intro hm; exact ⟨isQF_substZero _ φ h, ih (Nat.le_of_lt hm)⟩

private lemma isQF_qePure : ∀ {n : Nat} (φ : Formula [] n), IsQFPure (qePure φ) := by
  intro n φ
  induction φ with
  | eq _ _ => trivial
  | rel r _ => exact Fin.elim0 r
  | bot => trivial
  | neg _ ih => exact ih
  | and _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | or _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | imp _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | all _ ih => exact ⟨isQF_substFresh _ ih, isQF_andSubsts _ ih _ _⟩
  | ex _ ih => exact ⟨isQF_substFresh _ ih, isQF_orSubsts _ ih _ _⟩

private lemma sat_substZero {A : Type} {n : Nat} (env : Fin n → A) (target : Fin n) :
    ∀ (φ : Formula [] (n + 1)), IsQFPure φ →
      (Sat (pureStruct A) env (substZero target φ) ↔ Sat (pureStruct A) (extEnv env (env target)) φ) := by
  intro φ h
  cases φ with
  | eq i j =>
    cases i with | mk iv hiv => cases j with | mk jv hjv =>
      cases iv <;> cases jv <;> simp only [substZero, Sat, extEnv]
  | rel r _ => exact Fin.elim0 r
  | bot => simp only [substZero, Sat]
  | neg φ => simp only [substZero, Sat]; rw [sat_substZero env target φ h]
  | and φ ψ => simp only [substZero, Sat]; rw [sat_substZero env target φ h.1, sat_substZero env target ψ h.2]
  | or φ ψ => simp only [substZero, Sat]; rw [sat_substZero env target φ h.1, sat_substZero env target ψ h.2]
  | imp φ ψ => simp only [substZero, Sat]; rw [sat_substZero env target φ h.1, sat_substZero env target ψ h.2]
  | all _ => exact False.elim h
  | ex _ => exact False.elim h

private lemma sat_substFresh {A : Type} {n : Nat} (env : Fin n → A) (a : A)
    (hfresh : ∀ i : Fin n, a ≠ env i) :
    ∀ (φ : Formula [] (n + 1)), IsQFPure φ →
      (Sat (pureStruct A) env (substFresh φ) ↔ Sat (pureStruct A) (extEnv env a) φ) := by
  intro φ h
  cases φ with
  | eq i j =>
    cases i with | mk iv hiv => cases j with | mk jv hjv =>
      cases iv with
      | zero =>
        cases jv with
        | zero => unfold substFresh; dsimp [Sat, extEnv]; exact ⟨fun _ => rfl, fun _ h => h⟩
        | succ j' =>
          unfold substFresh; dsimp [Sat, extEnv]
          exact ⟨fun h => False.elim h, fun heq => hfresh ⟨j', Nat.lt_of_succ_lt_succ hjv⟩ heq⟩
      | succ i' =>
        cases jv with
        | zero =>
          unfold substFresh; dsimp [Sat, extEnv]
          exact ⟨fun h => False.elim h, fun heq => hfresh ⟨i', Nat.lt_of_succ_lt_succ hiv⟩ heq.symm⟩
        | succ j' =>
          unfold substFresh; dsimp [Sat, extEnv]; exact Iff.rfl
  | rel r _ => exact Fin.elim0 r
  | bot => unfold substFresh; exact Iff.rfl
  | neg φ => simp only [substFresh, Sat]; rw [sat_substFresh env a hfresh φ h]
  | and φ ψ =>
    simp only [substFresh, Sat]
    rw [sat_substFresh env a hfresh φ h.1, sat_substFresh env a hfresh ψ h.2]
  | or φ ψ =>
    simp only [substFresh, Sat]
    rw [sat_substFresh env a hfresh φ h.1, sat_substFresh env a hfresh ψ h.2]
  | imp φ ψ =>
    simp only [substFresh, Sat]
    rw [sat_substFresh env a hfresh φ h.1, sat_substFresh env a hfresh ψ h.2]
  | all _ => exact False.elim h
  | ex _ => exact False.elim h

private lemma sat_orSubsts {A : Type} {n : Nat} (env : Fin n → A) (φ : Formula [] (n + 1)) (h : IsQFPure φ) :
    ∀ (m : Nat) (hm : m ≤ n),
      Sat (pureStruct A) env (orSubsts φ m hm) ↔
        ∃ i : Fin n, i.val < m ∧ Sat (pureStruct A) (extEnv env (env i)) φ := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [orSubsts, Sat]
    exact ⟨fun h => False.elim h, fun ⟨_, hi, _⟩ => by omega⟩
  | succ m ih =>
    intro hm
    simp only [orSubsts, Sat, sat_substZero env _ φ h, ih (Nat.le_of_lt hm)]
    constructor
    · rintro (hcurr | ⟨i, hi, hsat⟩)
      · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hcurr⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, hsat⟩
    · rintro ⟨i, hi, hsat⟩
      by_cases him : i.val = m
      · left; have : i = ⟨m, hm⟩ := Fin.ext him; rw [← this]; exact hsat
      · right; exact ⟨i, by omega, hsat⟩

private lemma sat_andSubsts {A : Type} {n : Nat} (env : Fin n → A) (φ : Formula [] (n + 1)) (h : IsQFPure φ) :
    ∀ (m : Nat) (hm : m ≤ n),
      Sat (pureStruct A) env (andSubsts φ m hm) ↔
        ∀ i : Fin n, i.val < m → Sat (pureStruct A) (extEnv env (env i)) φ := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [andSubsts, Sat]
    exact ⟨fun _ _ hi => by omega, fun _ h => h⟩
  | succ m ih =>
    intro hm
    simp only [andSubsts, Sat, sat_substZero env _ φ h, ih (Nat.le_of_lt hm)]
    constructor
    · rintro ⟨hcurr, hrest⟩ i hi
      by_cases him : i.val = m
      · have : i = ⟨m, hm⟩ := Fin.ext him; rw [this]; exact hcurr
      · exact hrest i (by omega)
    · intro hall
      exact ⟨hall ⟨m, hm⟩ (Nat.lt_succ_self m), fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

private lemma sat_qePure {A : Type} (hinf : ∀ n : Nat, Models (pureStruct A) (infAxiom [] n)) :
    ∀ {n : Nat} (φ : Formula [] n) (env : Fin n → A),
      Sat (pureStruct A) env (qePure φ) ↔ Sat (pureStruct A) env φ := by
  intro n φ
  induction φ with
  | eq i j => intro _; rfl
  | rel r _ => exact Fin.elim0 r
  | bot => intro _; rfl
  | neg φ ih => intro env; simp only [qePure, Sat]; rw [ih env]
  | and φ ψ ih1 ih2 => intro env; simp only [qePure, Sat]; rw [ih1 env, ih2 env]
  | or φ ψ ih1 ih2 => intro env; simp only [qePure, Sat]; rw [ih1 env, ih2 env]
  | imp φ ψ ih1 ih2 => intro env; simp only [qePure, Sat]; rw [ih1 env, ih2 env]
  | @all n φ ih =>
    intro env
    simp only [qePure, Sat]
    have hqf := isQF_qePure φ
    obtain ⟨f, hf⟩ := (models_infAxiom_iff (pureStruct A) (n + 1)).mp (hinf (n + 1))
    obtain ⟨a0, ha0⟩ := fin_pigeonhole_fresh f hf env
    rw [sat_substFresh env a0 ha0 (qePure φ) hqf, sat_andSubsts env (qePure φ) hqf n (Nat.le_refl n)]
    constructor
    · rintro ⟨hfresh, hmem⟩ a
      rw [← ih (extEnv env a)]
      by_cases hex : ∃ i : Fin n, a = env i
      · rcases hex with ⟨i, rfl⟩; exact hmem i i.isLt
      · have haf : ∀ i : Fin n, a ≠ env i := fun i heq => hex ⟨i, heq⟩
        have h1 := (sat_substFresh env a0 ha0 (qePure φ) hqf).mpr hfresh
        exact (sat_substFresh env a haf (qePure φ) hqf).mp h1
    · intro hall
      exact ⟨(ih (extEnv env a0)).mpr (hall a0),
             fun i _ => (ih (extEnv env (env i))).mpr (hall (env i))⟩
  | @ex n φ ih =>
    intro env
    simp only [qePure, Sat]
    have hqf := isQF_qePure φ
    obtain ⟨f, hf⟩ := (models_infAxiom_iff (pureStruct A) (n + 1)).mp (hinf (n + 1))
    obtain ⟨a0, ha0⟩ := fin_pigeonhole_fresh f hf env
    rw [sat_substFresh env a0 ha0 (qePure φ) hqf, sat_orSubsts env (qePure φ) hqf n (Nat.le_refl n)]
    constructor
    · rintro (hfresh | ⟨i, _, hsat⟩)
      · exact ⟨a0, (ih (extEnv env a0)).mp hfresh⟩
      · exact ⟨env i, (ih (extEnv env (env i))).mp hsat⟩
    · rintro ⟨a, ha⟩
      have ha' := (ih (extEnv env a)).mpr ha
      by_cases hex : ∃ i : Fin n, a = env i
      · rcases hex with ⟨i, rfl⟩; right; exact ⟨i, i.isLt, ha'⟩
      · left
        have haf : ∀ i : Fin n, a ≠ env i := fun i heq => hex ⟨i, heq⟩
        have h1 := (sat_substFresh env a haf (qePure φ) hqf).mpr ha'
        exact (sat_substFresh env a0 ha0 (qePure φ) hqf).mp h1

private lemma evalClosedQF_iff {A : Type} (φ : Formula [] 0) (hqf : IsQFPure φ) :
    evalClosedQF φ = true ↔ Sat (pureStruct A) Fin.elim0 φ := by
  cases φ with
  | eq i _ => exact Fin.elim0 i
  | rel r _ => exact Fin.elim0 r
  | bot => simp only [evalClosedQF, Sat]; exact ⟨fun h => Bool.noConfusion h, fun h => False.elim h⟩
  | neg φ =>
    simp only [evalClosedQF, Sat, Bool.not_eq_true']
    rw [← evalClosedQF_iff (A := A) φ hqf]
    cases evalClosedQF φ <;> simp
  | and φ ψ =>
    simp only [evalClosedQF, Sat, Bool.and_eq_true]
    rw [evalClosedQF_iff (A := A) φ hqf.1, evalClosedQF_iff (A := A) ψ hqf.2]
  | or φ ψ =>
    simp only [evalClosedQF, Sat, Bool.or_eq_true]
    rw [evalClosedQF_iff (A := A) φ hqf.1, evalClosedQF_iff (A := A) ψ hqf.2]
  | imp φ ψ =>
    simp only [evalClosedQF, Sat, Bool.or_eq_true, Bool.not_eq_true']
    rw [← evalClosedQF_iff (A := A) φ hqf.1, ← evalClosedQF_iff (A := A) ψ hqf.2]
    cases evalClosedQF φ <;> cases evalClosedQF ψ <;> simp
  | all _ => exact False.elim hqf
  | ex _ => exact False.elim hqf

private lemma part2_proof (A : Type) (hinf : ∀ n : Nat, Models (pureStruct A) (infAxiom [] n))
    (φ : Sentence []) :
    decidePureSet φ = true ↔ Models (pureStruct A) φ := by
  unfold decidePureSet Models
  rw [evalClosedQF_iff (A := A) (qePure φ) (isQF_qePure φ)]
  exact sat_qePure hinf φ Fin.elim0

-- Pattern invariance of pure-equality formulas over infinite sets
private lemma sat_qf_pattern_inv {A B : Type} :
    ∀ {n : Nat} (φ : Formula [] n), IsQFPure φ →
      ∀ (u : Fin n → A) (v : Fin n → B),
        (∀ i j : Fin n, u i = u j ↔ v i = v j) →
        (Sat (pureStruct A) u φ ↔ Sat (pureStruct B) v φ) := by
  intro n φ hqf u v hpat
  cases φ with
  | eq i j => exact hpat i j
  | rel r _ => exact Fin.elim0 r
  | bot => rfl
  | neg φ => simp only [Sat]; rw [sat_qf_pattern_inv φ hqf u v hpat]
  | and φ ψ => simp only [Sat]; rw [sat_qf_pattern_inv φ hqf.1 u v hpat, sat_qf_pattern_inv ψ hqf.2 u v hpat]
  | or φ ψ => simp only [Sat]; rw [sat_qf_pattern_inv φ hqf.1 u v hpat, sat_qf_pattern_inv ψ hqf.2 u v hpat]
  | imp φ ψ => simp only [Sat]; rw [sat_qf_pattern_inv φ hqf.1 u v hpat, sat_qf_pattern_inv ψ hqf.2 u v hpat]
  | all _ => exact False.elim hqf
  | ex _ => exact False.elim hqf

private lemma sat_pure_pattern_inv {A B : Type}
    (hA : ∀ n, Models (pureStruct A) (infAxiom [] n))
    (hB : ∀ n, Models (pureStruct B) (infAxiom [] n))
    {n : Nat} (φ : Formula [] n) (u : Fin n → A) (v : Fin n → B)
    (hpat : ∀ i j : Fin n, u i = u j ↔ v i = v j) :
    Sat (pureStruct A) u φ ↔ Sat (pureStruct B) v φ := by
  rw [← sat_qePure hA φ u, ← sat_qePure hB φ v]
  exact sat_qf_pattern_inv (qePure φ) (isQF_qePure φ) u v hpat

end Part2

-- ============================================================================
-- Section 4: Part 3 — `isValidPureInterp I = true ↔ IsValidInfiniteInterp I`
-- ============================================================================

section Part3

private lemma sat_mapVarsPure {A : Type} :
    ∀ {m n : Nat} (f : Fin m → Fin n) (φ : Formula [] m) (env : Fin n → A),
      Sat (pureStruct A) env (mapVarsPure f φ) ↔ Sat (pureStruct A) (fun i => env (f i)) φ := by
  intro m n f φ
  induction φ generalizing n with
  | eq i j => intro env; rfl
  | rel r _ => exact Fin.elim0 r
  | bot => intro _; rfl
  | neg φ ih => intro env; simp only [mapVarsPure, Sat]; rw [ih f env]
  | and φ ψ ih1 ih2 => intro env; simp only [mapVarsPure, Sat]; rw [ih1 f env, ih2 f env]
  | or φ ψ ih1 ih2 => intro env; simp only [mapVarsPure, Sat]; rw [ih1 f env, ih2 f env]
  | imp φ ψ ih1 ih2 => intro env; simp only [mapVarsPure, Sat]; rw [ih1 f env, ih2 f env]
  | all φ ih =>
    intro env
    simp only [mapVarsPure, Sat]
    have hcongr : ∀ a : A,
        Sat (pureStruct A) (fun i => extEnv env a (match i with | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩ | ⟨j + 1, hj⟩ => (f ⟨j, Nat.lt_of_succ_lt_succ hj⟩).succ)) φ ↔
        Sat (pureStruct A) (extEnv (fun i => env (f i)) a) φ := by
      intro a
      have h : (fun i => extEnv env a (match i with | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩ | ⟨j + 1, hj⟩ => (f ⟨j, Nat.lt_of_succ_lt_succ hj⟩).succ)) =
          extEnv (fun i => env (f i)) a :=
        funext (fun i => by cases i with | mk v hv => cases v <;> rfl)
      exact congrArg (fun e => Sat (pureStruct A) e φ) h ▸ Iff.rfl
    constructor
    · intro h a
      exact (hcongr a).mp ((ih _ (extEnv env a)).mp (h a))
    · intro h a
      exact (ih _ (extEnv env a)).mpr ((hcongr a).mpr (h a))
  | ex φ ih =>
    intro env
    simp only [mapVarsPure, Sat]
    have hcongr : ∀ a : A,
        Sat (pureStruct A) (fun i => extEnv env a (match i with | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩ | ⟨j + 1, hj⟩ => (f ⟨j, Nat.lt_of_succ_lt_succ hj⟩).succ)) φ ↔
        Sat (pureStruct A) (extEnv (fun i => env (f i)) a) φ := by
      intro a
      have h : (fun i => extEnv env a (match i with | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩ | ⟨j + 1, hj⟩ => (f ⟨j, Nat.lt_of_succ_lt_succ hj⟩).succ)) =
          extEnv (fun i => env (f i)) a :=
        funext (fun i => by cases i with | mk v hv => cases v <;> rfl)
      exact congrArg (fun e => Sat (pureStruct A) e φ) h ▸ Iff.rfl
    constructor
    · rintro ⟨a, h⟩
      exact ⟨a, (hcongr a).mp ((ih _ (extEnv env a)).mp h)⟩
    · rintro ⟨a, h⟩
      exact ⟨a, (ih _ (extEnv env a)).mpr ((hcongr a).mpr h)⟩

private lemma sat_disjointBlocks {A : Type} {k : Nat} (env : Fin (2 * k) → A) :
    ∀ (i : Nat) (hi : i ≤ k) (j : Nat) (hj : j ≤ k),
      Sat (pureStruct A) env (disjointBlocks k i hi j hj) ↔
        (∀ (a b : Fin k), (a.val + 1 < i ∨ (a.val + 1 = i ∧ b.val < j)) →
          env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ a) ≠
          env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ b)) := by
  intro i
  induction i with
  | zero =>
    intro hi j hj
    simp only [disjointBlocks, Sat]
    exact ⟨fun _ a b h => by omega, fun _ h => h⟩
  | succ i ihi =>
    intro hi j
    induction j with
    | zero =>
      intro hj
      simp only [disjointBlocks]
      rw [ihi (Nat.le_of_lt hi) k (Nat.le_refl k)]
      constructor
      · intro h a b hab
        apply h a b
        rcases hab with h1 | ⟨h1, h2⟩
        · by_cases hlt : a.val + 1 < i
          · left; exact hlt
          · right; exact ⟨by omega, b.isLt⟩
        · omega
      · intro h a b hab
        apply h a b
        left; rcases hab with h1 | ⟨h1, _⟩ <;> omega
    | succ j ihj =>
      intro hj
      simp only [disjointBlocks, Sat, ihj (Nat.le_of_lt hj)]
      constructor
      · rintro ⟨hcurr, hrest⟩ a b hab
        rcases hab with h1 | ⟨h1, h2⟩
        · exact hrest a b (Or.inl h1)
        · by_cases hbj : b.val = j
          · have ha : a = ⟨i, hi⟩ := Fin.ext (Nat.add_right_cancel h1)
            have hb : b = ⟨j, hj⟩ := Fin.ext hbj
            rw [ha, hb]; exact hcurr
          · exact hrest a b (Or.inr ⟨h1, by omega⟩)
      · intro hall
        exact ⟨hall ⟨i, hi⟩ ⟨j, hj⟩ (Or.inr ⟨rfl, Nat.lt_succ_self j⟩),
               fun a b hab => hall a b (match hab with
                 | Or.inl h1 => Or.inl h1
                 | Or.inr ⟨h1, h2⟩ => Or.inr ⟨h1, Nat.lt_succ_of_lt h2⟩)⟩

private lemma sat_disjointBlocks_full {A : Type} {k : Nat} (env : Fin (2 * k) → A) :
    Sat (pureStruct A) env (disjointBlocks k k (Nat.le_refl k) k (Nat.le_refl k)) ↔
      ∀ a b : Fin k,
        env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ a) ≠
        env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ b) := by
  rw [sat_disjointBlocks]
  constructor
  · intro h a b
    apply h a b
    by_cases hlt : a.val + 1 < k
    · exact Or.inl hlt
    · exact Or.inr ⟨by omega, b.isLt⟩
  · intro h a b _; exact h a b

private lemma sat_samePatternBlocks {A : Type} {k : Nat} (env : Fin (2 * k) → A) :
    ∀ (i : Nat) (hi : i ≤ k) (j : Nat) (hj : j ≤ k),
      Sat (pureStruct A) env (samePatternBlocks k i hi j hj) ↔
        (∀ (a b : Fin k), (a.val + 1 < i ∨ (a.val + 1 = i ∧ b.val < j)) →
          (env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ a) = env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ b) ↔
           env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ a) = env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ b))) := by
  intro i
  induction i with
  | zero =>
    intro hi j hj
    simp only [samePatternBlocks, Sat]
    exact ⟨fun _ a b h => by omega, fun _ h => h⟩
  | succ i ihi =>
    intro hi j
    induction j with
    | zero =>
      intro hj
      simp only [samePatternBlocks]
      rw [ihi (Nat.le_of_lt hi) k (Nat.le_refl k)]
      constructor
      · intro h a b hab
        apply h a b
        rcases hab with h1 | ⟨h1, h2⟩
        · by_cases hlt : a.val + 1 < i
          · left; exact hlt
          · right; exact ⟨by omega, b.isLt⟩
        · omega
      · intro h a b hab
        apply h a b
        left; rcases hab with h1 | ⟨h1, _⟩ <;> omega
    | succ j ihj =>
      intro hj
      simp only [samePatternBlocks, Sat, ihj (Nat.le_of_lt hj)]
      constructor
      · rintro ⟨⟨h1, h2⟩, hrest⟩ a b hab
        rcases hab with ha | ⟨ha, hb⟩
        · exact hrest a b (Or.inl ha)
        · by_cases hbj : b.val = j
          · have ha' : a = ⟨i, hi⟩ := Fin.ext (Nat.add_right_cancel ha)
            have hb' : b = ⟨j, hj⟩ := Fin.ext hbj
            rw [ha', hb']; exact ⟨h1, h2⟩
          · exact hrest a b (Or.inr ⟨ha, by omega⟩)
      · intro hall
        have hcurr := hall ⟨i, hi⟩ ⟨j, hj⟩ (Or.inr ⟨rfl, Nat.lt_succ_self j⟩)
        exact ⟨⟨hcurr.mp, hcurr.mpr⟩,
               fun a b hab => hall a b (match hab with
                 | Or.inl h1 => Or.inl h1
                 | Or.inr ⟨h1, h2⟩ => Or.inr ⟨h1, Nat.lt_succ_of_lt h2⟩)⟩

private lemma sat_samePatternBlocks_full {A : Type} {k : Nat} (env : Fin (2 * k) → A) :
    Sat (pureStruct A) env (samePatternBlocks k k (Nat.le_refl k) k (Nat.le_refl k)) ↔
      ∀ a b : Fin k,
        (env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ a) = env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ b) ↔
         env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ a) = env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ b)) := by
  rw [sat_samePatternBlocks]
  constructor
  · intro h a b
    apply h a b
    by_cases hlt : a.val + 1 < k
    · exact Or.inl hlt
    · exact Or.inr ⟨by omega, b.isLt⟩
  · intro h a b _; exact h a b

-- Sum of a tuple `Fin k → Nat` for computing a strict upper bound
private def natTupleSum : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | _ + 1, u => u ⟨0, Nat.zero_lt_succ _⟩ + natTupleSum (fun i => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private lemma natTupleSum_ge : ∀ {k : Nat} (u : Fin k → Nat) (i : Fin k), u i ≤ natTupleSum u := by
  intro k
  induction k with
  | zero => intro _ i; exact Fin.elim0 i
  | succ k ih =>
    intro u i
    cases i with
    | mk v hv =>
      cases v with
      | zero => exact Nat.le_add_right _ _
      | succ w =>
        have h := ih (fun j => u ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ⟨w, Nat.lt_of_succ_lt_succ hv⟩
        exact Nat.le_trans h (Nat.le_add_left _ _)

-- Pigeonhole for `Fin (N + 1) → Fin N`
private lemma fin_pigeonhole_dup :
    ∀ {N : Nat} (g : Fin (N + 1) → Fin N), ∃ i j : Fin (N + 1), i ≠ j ∧ g i = g j := by
  intro N
  induction N with
  | zero => intro g; exact Fin.elim0 (g ⟨0, Nat.zero_lt_succ 0⟩)
  | succ N ih =>
    intro g
    by_cases hlast : ∃ i j : Fin (N + 2), i ≠ j ∧ g i = ⟨N, Nat.lt_succ_self N⟩ ∧ g j = ⟨N, Nat.lt_succ_self N⟩
    · rcases hlast with ⟨i, j, hij, hi, hj⟩
      exact ⟨i, j, hij, by rw [hi, hj]⟩
    · by_cases hone : ∃ i0 : Fin (N + 2), g i0 = ⟨N, Nat.lt_succ_self N⟩
      · rcases hone with ⟨i0, hi0⟩
        let idx : Fin (N + 1) → Fin (N + 2) := fun i =>
          if i.val < i0.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
          else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        have hidx_inj : ∀ i j : Fin (N + 1), idx i = idx j → i = j := by
          intro i j heq; dsimp [idx] at heq
          split at heq <;> split at heq
          · exact Fin.ext (by injection heq)
          · injection heq with h; omega
          · injection heq with h; omega
          · injection heq with h; exact Fin.ext (by omega)
        have hidx_ne : ∀ i : Fin (N + 1), idx i ≠ i0 := by
          intro i heq; dsimp [idx] at heq
          split at heq <;> (have h := congrArg Fin.val heq; dsimp only at h; omega)
        have hlt : ∀ i : Fin (N + 1), (g (idx i)).val < N := by
          intro i
          have hne : g (idx i) ≠ ⟨N, Nat.lt_succ_self N⟩ := fun heq =>
            hlast ⟨idx i, i0, hidx_ne i, heq, hi0⟩
          have : (g (idx i)).val ≠ N := fun hv => hne (Fin.ext hv)
          have := (g (idx i)).isLt; omega
        obtain ⟨a, b, hab, heq⟩ := ih (fun i => ⟨(g (idx i)).val, hlt i⟩)
        refine ⟨idx a, idx b, fun h => hab (hidx_inj a b h), Fin.ext (by injection heq)⟩
      · have hlt : ∀ i : Fin (N + 1), (g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩).val < N := by
          intro i
          have hne : g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ ≠ ⟨N, Nat.lt_succ_self N⟩ :=
            fun heq => hone ⟨_, heq⟩
          have : (g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩).val ≠ N := fun hv => hne (Fin.ext hv)
          have := (g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩).isLt; omega
        obtain ⟨a, b, hab, heq⟩ := ih (fun i => ⟨(g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩).val, hlt i⟩)
        exact ⟨⟨a.val, Nat.lt_trans a.isLt (Nat.lt_succ_self _)⟩,
               ⟨b.val, Nat.lt_trans b.isLt (Nat.lt_succ_self _)⟩,
               fun h => hab (Fin.ext (by injection h)), Fin.ext (by injection heq)⟩

-- Encode a Bool vector of length m into Fin (2 ^ m)
private def boolVecToNat : {m : Nat} → (Fin m → Bool) → Nat
  | 0, _ => 0
  | _ + 1, v => (if v ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) +
      2 * boolVecToNat (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private lemma boolVecToNat_lt : ∀ {m : Nat} (v : Fin m → Bool), boolVecToNat v < 2 ^ m := by
  intro m
  induction m with
  | zero => intro _; exact Nat.zero_lt_one
  | succ m ih =>
    intro v
    dsimp [boolVecToNat]
    have h := ih (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    change (if v 0 = true then 1 else 0) + 2 * boolVecToNat (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) < 2 * 2 ^ m
    by_cases hv : v 0 = true
    · rw [if_pos hv]; omega
    · rw [if_neg hv]; omega

private lemma boolVecToNat_inj :
    ∀ {m : Nat} (u v : Fin m → Bool), boolVecToNat u = boolVecToNat v → u = v := by
  intro m
  induction m with
  | zero => intro u v _; funext i; exact Fin.elim0 i
  | succ m ih =>
    intro u v heq
    dsimp [boolVecToNat] at heq
    have h0 : u 0 = v 0 := by
      cases hu : u 0 <;> cases hv : v 0 <;> simp_all <;> omega
    have htail : boolVecToNat (fun i : Fin m => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
        boolVecToNat (fun i : Fin m => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      cases hu : u 0 <;> cases hv : v 0 <;> simp_all <;> omega
    have hrest := ih _ _ htail
    funext i
    cases i with
    | mk w hw =>
      cases w with
      | zero => exact h0
      | succ w' => exact congrFun hrest ⟨w', Nat.lt_of_succ_lt_succ hw⟩

private lemma pair_tuple_eq {k : Nat} (u v : Fin k → Nat) :
    let env : Fin (2 * k) → Nat := fun j =>
      if h : j.val < k then u ⟨j.val, h⟩
      else v ⟨j.val - k, by omega⟩
    (∀ i : Fin k, env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ i) = u i) ∧
    (∀ i : Fin k, env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ i) = v i) ∧
    (∀ j : Fin (k + k), env (pairBlockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.lt_succ_self 1⟩ j) =
      if h : j.val < k then u ⟨j.val, h⟩
      else v ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) := by
  intro env
  refine ⟨?_, ?_, ?_⟩
  · intro i
    dsimp [env, blockIdx]
    rw [dif_pos (by omega)]
    congr; omega
  · intro i
    dsimp [env, blockIdx]
    rw [dif_neg (by omega)]
    congr; omega
  · intro j
    dsimp [pairBlockIdx]
    by_cases h : j.val < k
    · rw [dif_pos h, dif_pos h]
      dsimp [env, blockIdx]
      rw [dif_pos (by omega)]
      congr; omega
    · rw [dif_neg h, dif_neg h]
      dsimp [env, blockIdx]
      rw [dif_neg (by omega)]
      congr; omega

private lemma sat_invPremise {sig : RelSig} {k : Nat} (I : PureInterp sig k) (a : Nat)
    (env : Fin ((a + a) * k) → Nat) :
    ∀ (m : Nat) (hm : m ≤ a),
      Sat (pureStruct Nat) env (invPremise I a m hm) ↔
        ∀ t : Fin a, t.val < m →
          let b1 : Fin (a + a) := ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right a a)⟩
          let b2 : Fin (a + a) := ⟨a + t.val, Nat.add_lt_add_left t.isLt a⟩
          Sat (pureStruct Nat) (fun i => env (blockIdx b1 i)) I.dom ∧
          Sat (pureStruct Nat) (fun i => env (blockIdx b2 i)) I.dom ∧
          Sat (pureStruct Nat) (fun j => env (pairBlockIdx b1 b2 j)) I.equiv := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [invPremise, Sat]
    exact ⟨fun _ t ht => by omega, fun _ h => h⟩
  | succ m ih =>
    intro hm
    simp only [invPremise, Sat, sat_mapVarsPure, ih (Nat.le_of_lt hm)]
    constructor
    · rintro ⟨hcurr, hrest⟩ t ht
      by_cases htm : t.val = m
      · have : t = ⟨m, hm⟩ := Fin.ext htm
        rw [this]; exact hcurr
      · exact hrest t (by omega)
    · intro hall
      exact ⟨hall ⟨m, hm⟩ (Nat.lt_succ_self m), fun t ht => hall t (Nat.lt_succ_of_lt ht)⟩

private lemma sat_allInvSent {sig : RelSig} {k : Nat} (I : PureInterp sig k) :
    ∀ (m : Nat) (hm : m ≤ sig.length),
      Models (pureStruct Nat) (allInvSent I m hm) ↔
        ∀ r : Fin sig.length, r.val < m → Models (pureStruct Nat) (invRelSent I r) := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [allInvSent, Models, Sat]
    exact ⟨fun _ r hr => by omega, fun _ h => h⟩
  | succ m ih =>
    intro hm
    simp only [allInvSent, Models, Sat]
    rw [show Sat (pureStruct Nat) Fin.elim0 (allInvSent I m (Nat.le_of_lt hm)) ↔
          Models (pureStruct Nat) (allInvSent I m (Nat.le_of_lt hm)) from Iff.rfl, ih (Nat.le_of_lt hm)]
    constructor
    · rintro ⟨hcurr, hrest⟩ r hr
      by_cases hrm : r.val = m
      · have : r = ⟨m, hm⟩ := Fin.ext hrm
        rw [this]; exact hcurr
      · exact hrest r (by omega)
    · intro hall
      exact ⟨hall ⟨m, hm⟩ (Nat.lt_succ_self m), fun r hr => hall r (Nat.lt_succ_of_lt hr)⟩

private lemma part3_proof (sig : RelSig) (k : Nat) (I : PureInterp sig k) :
    isValidPureInterp I = true ↔ IsValidInfiniteInterp I := by
  have hinfNat : ∀ n, Models (pureStruct Nat) (infAxiom [] n) :=
    fun n => models_infAxiom_of_nat_inj (pureStruct Nat) id (fun _ _ h => h) n
  unfold isValidPureInterp
  rw [part2_proof Nat hinfNat (validInterpSent I)]
  unfold validInterpSent IsValidInfiniteInterp Models
  simp only [Sat]
  -- Match each of the 5 conjuncts
  have h1 : Sat (pureStruct Nat) Fin.elim0 (reflSent I) ↔
      ∀ u : Fin k → Nat, Sat (pureStruct Nat) u I.dom →
        Sat (pureStruct Nat) (fun j => if h : j.val < k then u ⟨j.val, h⟩
          else u ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) I.equiv := by
    change Models (pureStruct Nat) (reflSent I) ↔ _
    unfold reflSent
    rw [sat_wrapAll]
    constructor
    · intro h u hu
      have h1 := h u; simp only [Sat, sat_mapVarsPure] at h1
      have heq : (fun i : Fin (k + k) => u (if h : i.val < k then ⟨i.val, h⟩
          else ⟨i.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩)) =
          (fun j : Fin (k + k) => if h : j.val < k then u ⟨j.val, h⟩
            else u ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) :=
        funext (fun j => by split <;> rfl)
      rw [heq] at h1
      exact h1 hu
    · intro h u
      simp only [Sat, sat_mapVarsPure]
      have heq : (fun i : Fin (k + k) => u (if h : i.val < k then ⟨i.val, h⟩
          else ⟨i.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩)) =
          (fun j : Fin (k + k) => if h : j.val < k then u ⟨j.val, h⟩
            else u ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) :=
        funext (fun j => by split <;> rfl)
      rw [heq]
      exact h u
  have h2 : Sat (pureStruct Nat) Fin.elim0 (symmSent I) ↔
      ∀ u v : Fin k → Nat, Sat (pureStruct Nat) u I.dom → Sat (pureStruct Nat) v I.dom →
        Sat (pureStruct Nat) (fun j => if h : j.val < k then u ⟨j.val, h⟩
          else v ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) I.equiv →
        Sat (pureStruct Nat) (fun j => if h : j.val < k then v ⟨j.val, h⟩
          else u ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) I.equiv := by
    change Models (pureStruct Nat) (symmSent I) ↔ _
    unfold symmSent
    rw [sat_wrapAll]
    constructor
    · intro h u v hu hv huv
      let env : Fin (2 * k) → Nat := fun j =>
        if hj : j.val < k then u ⟨j.val, hj⟩ else v ⟨j.val - k, by omega⟩
      have h1 := h env
      simp only [Sat, sat_mapVarsPure] at h1
      have hp := pair_tuple_eq u v
      have heq0 : (fun i => env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ i)) = u := funext hp.1
      have heq1 : (fun i => env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ i)) = v := funext hp.2.1
      have heq01 : (fun j => env (pairBlockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.lt_succ_self 1⟩ j)) =
          (fun j => if h : j.val < k then u ⟨j.val, h⟩
            else v ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) := funext hp.2.2
      have heq10 : (fun j => env (pairBlockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_two⟩ j)) =
          (fun j => if h : j.val < k then v ⟨j.val, h⟩
            else u ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) := by
        funext j; dsimp [pairBlockIdx]
        by_cases hj : j.val < k
        · rw [dif_pos hj, dif_pos hj]; exact congrFun heq1 _
        · rw [dif_neg hj, dif_neg hj]; exact congrFun heq0 _
      rw [heq0, heq1, heq01, heq10] at h1
      exact h1 ⟨hu, hv⟩ huv
    · intro h env
      simp only [Sat, sat_mapVarsPure]
      rintro ⟨h0, h1⟩ h01
      let u := fun i => env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ i)
      let v := fun i => env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ i)
      have heq01 : (fun j => env (pairBlockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.lt_succ_self 1⟩ j)) =
          (fun j => if hj : j.val < k then u ⟨j.val, hj⟩
            else v ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩) := by
        funext j; dsimp [pairBlockIdx, u, v]; split <;> rfl
      have heq10 : (fun j => env (pairBlockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_two⟩ j)) =
          (fun j => if hj : j.val < k then v ⟨j.val, hj⟩
            else u ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩) := by
        funext j; dsimp [pairBlockIdx, u, v]; split <;> rfl
      rw [heq01] at h01; rw [heq10]
      exact h u v h0 h1 h01
  have h3 : Sat (pureStruct Nat) Fin.elim0 (transSent I) ↔
      ∀ u v w : Fin k → Nat, Sat (pureStruct Nat) u I.dom → Sat (pureStruct Nat) v I.dom →
        Sat (pureStruct Nat) w I.dom →
        Sat (pureStruct Nat) (fun j => if h : j.val < k then u ⟨j.val, h⟩
          else v ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) I.equiv →
        Sat (pureStruct Nat) (fun j => if h : j.val < k then v ⟨j.val, h⟩
          else w ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) I.equiv →
        Sat (pureStruct Nat) (fun j => if h : j.val < k then u ⟨j.val, h⟩
          else w ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) I.equiv := by
    change Models (pureStruct Nat) (transSent I) ↔ _
    unfold transSent
    rw [sat_wrapAll]
    constructor
    · intro h u v w hu hv hw huv hvw
      let env : Fin (3 * k) → Nat := fun j =>
        if h1 : j.val < k then u ⟨j.val, h1⟩
        else if h2 : j.val < 2 * k then v ⟨j.val - k, by omega⟩
        else w ⟨j.val - 2 * k, by omega⟩
      have h0 : ∀ i : Fin k, env (blockIdx (m := 3) ⟨0, by decide⟩ i) = u i := fun i => by
        dsimp [env, blockIdx]; rw [dif_pos (by omega)]; congr; omega
      have h1 : ∀ i : Fin k, env (blockIdx (m := 3) ⟨1, by decide⟩ i) = v i := fun i => by
        dsimp [env, blockIdx]; rw [dif_neg (by omega), dif_pos (by omega)]; congr; omega
      have h2 : ∀ i : Fin k, env (blockIdx (m := 3) ⟨2, by decide⟩ i) = w i := fun i => by
        dsimp [env, blockIdx]; rw [dif_neg (by omega), dif_neg (by omega)]; congr; omega
      have hall := h env
      simp only [Sat, sat_mapVarsPure] at hall
      have hd0 : (fun i => env (blockIdx (m := 3) ⟨0, by decide⟩ i)) = u := funext h0
      have hd1 : (fun i => env (blockIdx (m := 3) ⟨1, by decide⟩ i)) = v := funext h1
      have hd2 : (fun i => env (blockIdx (m := 3) ⟨2, by decide⟩ i)) = w := funext h2
      have he01 : (fun j => env (pairBlockIdx (m := 3) ⟨0, by decide⟩ ⟨1, by decide⟩ j)) =
          (fun j => if hj : j.val < k then u ⟨j.val, hj⟩
            else v ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩) := by
        funext j; dsimp [pairBlockIdx]
        by_cases hj : j.val < k
        · rw [dif_pos hj, dif_pos hj]; exact h0 _
        · rw [dif_neg hj, dif_neg hj]; exact h1 _
      have he12 : (fun j => env (pairBlockIdx (m := 3) ⟨1, by decide⟩ ⟨2, by decide⟩ j)) =
          (fun j => if hj : j.val < k then v ⟨j.val, hj⟩
            else w ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩) := by
        funext j; dsimp [pairBlockIdx]
        by_cases hj : j.val < k
        · rw [dif_pos hj, dif_pos hj]; exact h1 _
        · rw [dif_neg hj, dif_neg hj]; exact h2 _
      have he02 : (fun j => env (pairBlockIdx (m := 3) ⟨0, by decide⟩ ⟨2, by decide⟩ j)) =
          (fun j => if hj : j.val < k then u ⟨j.val, hj⟩
            else w ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩) := by
        funext j; dsimp [pairBlockIdx]
        by_cases hj : j.val < k
        · rw [dif_pos hj, dif_pos hj]; exact h0 _
        · rw [dif_neg hj, dif_neg hj]; exact h2 _
      rw [hd0, hd1, hd2, he01, he12, he02] at hall
      exact hall ⟨hu, hv, hw⟩ ⟨huv, hvw⟩
    · intro h env
      simp only [Sat, sat_mapVarsPure]
      rintro ⟨hd0, hd1, hd2⟩ ⟨h01, h12⟩
      let u := fun i => env (blockIdx (m := 3) ⟨0, by decide⟩ i)
      let v := fun i => env (blockIdx (m := 3) ⟨1, by decide⟩ i)
      let w := fun i => env (blockIdx (m := 3) ⟨2, by decide⟩ i)
      have he01 : (fun j => env (pairBlockIdx (m := 3) ⟨0, by decide⟩ ⟨1, by decide⟩ j)) =
          (fun j => if hj : j.val < k then u ⟨j.val, hj⟩
            else v ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩) := by
        funext j; dsimp [pairBlockIdx, u, v]; split <;> rfl
      have he12 : (fun j => env (pairBlockIdx (m := 3) ⟨1, by decide⟩ ⟨2, by decide⟩ j)) =
          (fun j => if hj : j.val < k then v ⟨j.val, hj⟩
            else w ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩) := by
        funext j; dsimp [pairBlockIdx, v, w]; split <;> rfl
      have he02 : (fun j => env (pairBlockIdx (m := 3) ⟨0, by decide⟩ ⟨2, by decide⟩ j)) =
          (fun j => if hj : j.val < k then u ⟨j.val, hj⟩
            else w ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩) := by
        funext j; dsimp [pairBlockIdx, u, w]; split <;> rfl
      rw [he01] at h01; rw [he12] at h12; rw [he02]
      exact h u v w hd0 hd1 hd2 h01 h12
  have h4 : Sat (pureStruct Nat) Fin.elim0 (allInvSent I sig.length (Nat.le_refl sig.length)) ↔
      ∀ (r : Fin sig.length) (us vs : Fin (sig.get r) → Fin k → Nat),
        (∀ t, Sat (pureStruct Nat) (us t) I.dom ∧ Sat (pureStruct Nat) (vs t) I.dom ∧
          Sat (pureStruct Nat) (fun j => if h : j.val < k then us t ⟨j.val, h⟩
            else vs t ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) I.equiv) →
        Sat (pureStruct Nat) (fun j => us ⟨j.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
          ⟨j.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk => by subst hk; exact Nat.not_lt_zero _ j.isLt))⟩) (I.rels r) →
        Sat (pureStruct Nat) (fun j => vs ⟨j.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
          ⟨j.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk => by subst hk; exact Nat.not_lt_zero _ j.isLt))⟩) (I.rels r) := by
    change Models (pureStruct Nat) (allInvSent I sig.length (Nat.le_refl sig.length)) ↔ _
    rw [sat_allInvSent]
    constructor
    · intro h r us vs hprem hlhs
      have hr := h r r.isLt
      unfold invRelSent at hr
      rw [sat_wrapAll] at hr
      let a := sig.get r
      let env : Fin ((a + a) * k) → Nat := fun j =>
        if hj : j.val < a * k then
          us ⟨j.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hj (Nat.mul_comm _ _))⟩
             ⟨j.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk => by subst hk; exact Nat.not_lt_zero _ hj))⟩
        else
          let j' := j.val - a * k
          have hj' : j' < a * k := by
            have hmul : (a + a) * k = a * k + a * k := Nat.add_mul a a k
            have hlt : j.val < (a + a) * k := j.isLt
            omega
          vs ⟨j' / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hj' (Nat.mul_comm _ _))⟩
             ⟨j' % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk => by subst hk; exact Nat.not_lt_zero _ hj'))⟩
      have hb1 : ∀ (t : Fin a) (i : Fin k),
          env (blockIdx ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right a a)⟩ i) = us t i := by
        intro t i
        dsimp [env, blockIdx]
        have hlt : t.val * k + i.val < a * k := by
          have h1 : t.val * k + i.val < (t.val + 1) * k := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left i.isLt _
          exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right k t.isLt)
        rw [dif_pos hlt]
        have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
        have hdiv : (t.val * k + i.val) / k = t.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hkpos, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
        have hmod : (t.val * k + i.val) % k = i.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
        exact congr (congrArg us (Fin.ext hdiv)) (Fin.ext hmod)
      have hb2 : ∀ (t : Fin a) (i : Fin k),
          env (blockIdx ⟨a + t.val, Nat.add_lt_add_left t.isLt a⟩ i) = vs t i := by
        intro t i
        dsimp [env, blockIdx]
        have hge : ¬ ((a + t.val) * k + i.val < a * k) := by
          rw [Nat.add_mul]; omega
        rw [dif_neg hge]
        have hsub : (a + t.val) * k + i.val - a * k = t.val * k + i.val := by
          rw [Nat.add_mul]; omega
        have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
        have hdiv : ((a + t.val) * k + i.val - a * k) / k = t.val := by
          rw [hsub, Nat.add_comm, Nat.add_mul_div_right _ _ hkpos, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
        have hmod : ((a + t.val) * k + i.val - a * k) % k = i.val := by
          rw [hsub, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
        exact congr (congrArg vs (Fin.ext hdiv)) (Fin.ext hmod)
      have hspec := hr env
      simp only [Sat, sat_mapVarsPure] at hspec
      have hprem' : ∀ t : Fin a, t.val < a →
          Sat (pureStruct Nat) (fun i => env (blockIdx ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right a a)⟩ i)) I.dom ∧
          Sat (pureStruct Nat) (fun i => env (blockIdx ⟨a + t.val, Nat.add_lt_add_left t.isLt a⟩ i)) I.dom ∧
          Sat (pureStruct Nat) (fun j => env (pairBlockIdx ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right a a)⟩
            ⟨a + t.val, Nat.add_lt_add_left t.isLt a⟩ j)) I.equiv := by
        intro t _
        have h1 : (fun i => env (blockIdx ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right a a)⟩ i)) = us t :=
          funext (hb1 t)
        have h2 : (fun i => env (blockIdx ⟨a + t.val, Nat.add_lt_add_left t.isLt a⟩ i)) = vs t :=
          funext (hb2 t)
        have h3 : (fun j => env (pairBlockIdx ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right a a)⟩
            ⟨a + t.val, Nat.add_lt_add_left t.isLt a⟩ j)) =
            (fun j => if hj : j.val < k then us t ⟨j.val, hj⟩
              else vs t ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩) := by
          funext j; dsimp [pairBlockIdx]
          by_cases hj : j.val < k
          · rw [dif_pos hj, dif_pos hj]; exact hb1 t _
          · rw [dif_neg hj, dif_neg hj]; exact hb2 t _
        rw [h1, h2, h3]
        exact hprem t
      have hlhs' : Sat (pureStruct Nat) (fun j : Fin (a * k) => env ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.mul_le_mul_right k (Nat.le_add_right a a))⟩) (I.rels r) := by
        have heq : (fun j : Fin (a * k) => env ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.mul_le_mul_right k (Nat.le_add_right a a))⟩) =
            (fun j : Fin (a * k) => us ⟨j.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
              ⟨j.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk => by subst hk; exact Nat.not_lt_zero _ j.isLt))⟩) := by
          funext j; dsimp [env]; rw [dif_pos j.isLt]
        rw [heq]; exact hlhs
      have hrhs' := hspec ((sat_invPremise I a env a (Nat.le_refl a)).mpr hprem') hlhs'
      have heq_rhs : (fun j : Fin (a * k) => env ⟨a * k + j.val, by
            have h1 : a * k + j.val < a * k + a * k := Nat.add_lt_add_left j.isLt _
            have h2 : a * k + a * k = (a + a) * k := (Nat.add_mul a a k).symm
            exact h2 ▸ h1⟩) =
          (fun j : Fin (a * k) => vs ⟨j.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
            ⟨j.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk => by subst hk; exact Nat.not_lt_zero _ j.isLt))⟩) := by
        funext j; dsimp [env]
        rw [dif_neg (by omega)]
        simp only [Nat.add_sub_cancel_left]
      rw [heq_rhs] at hrhs'
      exact hrhs'
    · intro h r _
      unfold invRelSent
      rw [sat_wrapAll]
      intro env
      simp only [Sat, sat_invPremise, sat_mapVarsPure]
      intro hprem hlhs
      let a := sig.get r
      let us : Fin a → Fin k → Nat := fun t i =>
        env (blockIdx ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right a a)⟩ i)
      let vs : Fin a → Fin k → Nat := fun t i =>
        env (blockIdx ⟨a + t.val, Nat.add_lt_add_left t.isLt a⟩ i)
      have hprem' : ∀ t : Fin a, Sat (pureStruct Nat) (us t) I.dom ∧ Sat (pureStruct Nat) (vs t) I.dom ∧
          Sat (pureStruct Nat) (fun j => if hj : j.val < k then us t ⟨j.val, hj⟩
            else vs t ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩) I.equiv := by
        intro t
        have ht := hprem t t.isLt
        have h3 : (fun j => env (pairBlockIdx ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right a a)⟩
            ⟨a + t.val, Nat.add_lt_add_left t.isLt a⟩ j)) =
            (fun j => if hj : j.val < k then us t ⟨j.val, hj⟩
              else vs t ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩) := by
          funext j; dsimp [pairBlockIdx, us, vs]; split <;> rfl
        rw [h3] at ht
        exact ht
      have hlhs' : Sat (pureStruct Nat) (fun j : Fin (a * k) => us ⟨j.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
          ⟨j.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk => by subst hk; exact Nat.not_lt_zero _ j.isLt))⟩) (I.rels r) := by
        have heq : (fun j : Fin (a * k) => us ⟨j.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
            ⟨j.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk => by subst hk; exact Nat.not_lt_zero _ j.isLt))⟩) =
            (fun j : Fin (a * k) => env ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.mul_le_mul_right k (Nat.le_add_right a a))⟩) := by
          funext j; dsimp [us, blockIdx]
          congr 1; apply Fin.ext; dsimp
          rw [Nat.mul_comm, Nat.div_add_mod]
        rw [heq]; exact hlhs
      have hrhs' := h r us vs hprem' hlhs'
      have heq_rhs : (fun j : Fin (a * k) => vs ⟨j.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
          ⟨j.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk => by subst hk; exact Nat.not_lt_zero _ j.isLt))⟩) =
          (fun j : Fin (a * k) => env ⟨a * k + j.val, by
            have h1 : a * k + j.val < a * k + a * k := Nat.add_lt_add_left j.isLt _
            have h2 : a * k + a * k = (a + a) * k := (Nat.add_mul a a k).symm
            exact h2 ▸ h1⟩) := by
        funext j; dsimp [vs, blockIdx]
        congr 1; apply Fin.ext; dsimp
        rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (j.val / k) k, Nat.div_add_mod]
      rw [heq_rhs] at hrhs'
      exact hrhs'
  -- Now prove the full equivalence, using h2 and h3 (symmetry and transitivity) for the 5th conjunct!
  constructor
  · rintro ⟨hr1, hs1, ht1, hi1, hq1⟩
    refine ⟨h1.mp hr1, h2.mp hs1, h3.mp ht1, h4.mp hi1, ?_⟩
    -- 5th conjunct (→): from infQuotSent, build n pairwise E-inequivalent tuples by shifting
    change Models (pureStruct Nat) (infQuotSent I) at hq1
    unfold infQuotSent at hq1
    rw [sat_wrapEx] at hq1
    rcases hq1 with ⟨env, hd0, hd1, hdisj, hsame, hneqE⟩
    simp only [Sat, sat_mapVarsPure, sat_disjointBlocks_full, sat_samePatternBlocks_full] at hd0 hd1 hdisj hsame hneqE
    let u : Fin k → Nat := fun i => env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ i)
    let v : Fin k → Nat := fun i => env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ i)
    let M : Nat := natTupleSum u + 1
    intro n
    refine ⟨fun t i => t.val * M + u i, ?_, ?_⟩
    · intro t
      refine (sat_pure_pattern_inv hinfNat hinfNat I.dom u (fun i => t.val * M + u i) ?_).mp hd0
      intro i j; constructor <;> intro heq <;> omega
    · intro t1 t2 ht12 heqE
      apply hneqE
      refine (sat_pure_pattern_inv hinfNat hinfNat I.equiv
        (fun j => if h : j.val < k then t1.val * M + u ⟨j.val, h⟩
          else t2.val * M + u ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩)
        (fun j => env (pairBlockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.lt_succ_self 1⟩ j)) ?_).mp heqE
      intro j1 j2
      dsimp [pairBlockIdx]
      have hne_val : t1.val ≠ t2.val := fun h => ht12 (Fin.ext h)
      by_cases h1 : j1.val < k <;> by_cases h2 : j2.val < k
      · rw [dif_pos h1, dif_pos h2, dif_pos h1, dif_pos h2]
        exact Nat.add_left_cancel_iff
      · rw [dif_pos h1, dif_neg h2, dif_pos h1, dif_neg h2]
        have hj2 : j2.val - k < k := by have := j2.isLt; omega
        have hu1 : u ⟨j1.val, h1⟩ < M := Nat.lt_succ_of_le (natTupleSum_ge u _)
        have hu2 : u ⟨j2.val - k, hj2⟩ < M := Nat.lt_succ_of_le (natTupleSum_ge u _)
        have hL : t1.val * M + u ⟨j1.val, h1⟩ ≠ t2.val * M + u ⟨j2.val - k, hj2⟩ := by
          intro heq
          have hdiv1 : (t1.val * M + u ⟨j1.val, h1⟩) / M = t1.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_succ _), Nat.div_eq_of_lt hu1, Nat.zero_add]
          have hdiv2 : (t2.val * M + u ⟨j2.val - k, hj2⟩) / M = t2.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_succ _), Nat.div_eq_of_lt hu2, Nat.zero_add]
          exact hne_val (by rw [← hdiv1, ← hdiv2, heq])
        have hR := hdisj ⟨j1.val, h1⟩ ⟨j2.val - k, hj2⟩
        exact ⟨fun h => False.elim (hL h), fun h => False.elim (hR h)⟩
      · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
        have hj1 : j1.val - k < k := by have := j1.isLt; omega
        have hu1 : u ⟨j1.val - k, hj1⟩ < M := Nat.lt_succ_of_le (natTupleSum_ge u _)
        have hu2 : u ⟨j2.val, h2⟩ < M := Nat.lt_succ_of_le (natTupleSum_ge u _)
        have hL : t2.val * M + u ⟨j1.val - k, hj1⟩ ≠ t1.val * M + u ⟨j2.val, h2⟩ := by
          intro heq
          have hdiv1 : (t2.val * M + u ⟨j1.val - k, hj1⟩) / M = t2.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_succ _), Nat.div_eq_of_lt hu1, Nat.zero_add]
          have hdiv2 : (t1.val * M + u ⟨j2.val, h2⟩) / M = t1.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_succ _), Nat.div_eq_of_lt hu2, Nat.zero_add]
          exact hne_val (by rw [← hdiv1, ← hdiv2, heq])
        have hR : env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ ⟨j1.val - k, hj1⟩) ≠
            env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ ⟨j2.val, h2⟩) :=
          Ne.symm (hdisj ⟨j2.val, h2⟩ ⟨j1.val - k, hj1⟩)
        exact ⟨fun h => False.elim (hL h), fun h => False.elim (hR h)⟩
      · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
        have hj1 : j1.val - k < k := by have := j1.isLt; omega
        have hj2 : j2.val - k < k := by have := j2.isLt; omega
        have hp := hsame ⟨j1.val - k, hj1⟩ ⟨j2.val - k, hj2⟩
        exact ⟨fun heq => hp.mp (Nat.add_left_cancel heq), fun heq => congrArg (t2.val * M + ·) (hp.mpr heq)⟩
  · rintro ⟨hr1, hs1, ht1, hi1, hinfQ⟩
    refine ⟨h1.mpr hr1, h2.mpr hs1, h3.mpr ht1, h4.mpr hi1, ?_⟩
    -- 5th conjunct (←): pigeonhole on equality patterns + shift to disjoint w
    change Models (pureStruct Nat) (infQuotSent I)
    unfold infQuotSent
    rw [sat_wrapEx]
    let N := 2 ^ (k * k)
    obtain ⟨f, hfD, hfNE⟩ := hinfQ (N + 1)
    -- Map each t : Fin (N + 1) to its equality pattern in Fin N
    let patBool (t : Fin (N + 1)) : Fin (k * k) → Bool := fun p =>
      let a : Fin k := ⟨p.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.isLt (Nat.mul_comm _ _))⟩
      let b : Fin k := ⟨p.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk => by subst hk; exact Nat.not_lt_zero _ p.isLt))⟩
      decide (f t a = f t b)
    obtain ⟨t1, t2, ht12, hpatEq⟩ := fin_pigeonhole_dup (fun t => ⟨boolVecToNat (patBool t), boolVecToNat_lt _⟩)
    have hpatBool : patBool t1 = patBool t2 := boolVecToNat_inj _ _ (by injection hpatEq)
    have hsame_uv : ∀ a b : Fin k, f t1 a = f t1 b ↔ f t2 a = f t2 b := by
      intro a b
      have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
      have hp_lt : a.val * k + b.val < k * k := by
        have h1 : a.val * k + b.val < (a.val + 1) * k := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left b.isLt _
        exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right k a.isLt)
      have hcon := congrFun hpatBool ⟨a.val * k + b.val, hp_lt⟩
      dsimp [patBool] at hcon
      have hdiv : (a.val * k + b.val) / k = a.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hkpos, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
      have hmod : (a.val * k + b.val) % k = b.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
      have ha : (⟨(a.val * k + b.val) / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hp_lt (Nat.mul_comm _ _))⟩ : Fin k) = a := Fin.ext hdiv
      have hb : (⟨(a.val * k + b.val) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk => by subst hk; exact Nat.not_lt_zero _ hp_lt))⟩ : Fin k) = b := Fin.ext hmod
      rw [ha, hb] at hcon
      by_cases hL : f t1 a = f t1 b <;> by_cases hR : f t2 a = f t2 b <;> simp_all
    let u := f t1
    let v := f t2
    let M := natTupleSum u + natTupleSum v + 1
    let w : Fin k → Nat := fun i => M + u i
    have hwD : Sat (pureStruct Nat) w I.dom := by
      refine (sat_pure_pattern_inv hinfNat hinfNat I.dom u w ?_).mp (hfD t1)
      intro i j; dsimp [w]; omega
    -- Either ¬ E u w or ¬ E v w
    have hdisj_or : (∃ x y : Fin k → Nat,
        Sat (pureStruct Nat) x I.dom ∧ Sat (pureStruct Nat) y I.dom ∧
        (∀ a b : Fin k, x a ≠ y b) ∧ (∀ a b : Fin k, x a = x b ↔ y a = y b) ∧
        ¬ Sat (pureStruct Nat) (fun j => if h : j.val < k then x ⟨j.val, h⟩
          else y ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) I.equiv) := by
      by_cases huw : Sat (pureStruct Nat) (fun j => if h : j.val < k then u ⟨j.val, h⟩
          else w ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) I.equiv
      · refine ⟨v, w, hfD t2, hwD, ?_, ?_, ?_⟩
        · intro a b; dsimp [w, M]; have := natTupleSum_ge v a; omega
        · intro a b; dsimp only [w, u]; rw [← hsame_uv a b]; omega
        · intro hvw
          exact hfNE t1 t2 ht12 (ht1 u w v (hfD t1) hwD (hfD t2) huw (hs1 v w (hfD t2) hwD hvw))
      · refine ⟨u, w, hfD t1, hwD, ?_, ?_, huw⟩
        · intro a b; dsimp [w, M]; have := natTupleSum_ge u a; omega
        · intro a b; dsimp [w]; omega
    rcases hdisj_or with ⟨x, y, hxD, hyD, hxyDisj, hxySame, hxyNE⟩
    let env : Fin (2 * k) → Nat := fun j =>
      if hj : j.val < k then x ⟨j.val, hj⟩ else y ⟨j.val - k, by omega⟩
    have hp := pair_tuple_eq x y
    refine ⟨env, ?_⟩
    simp only [Sat, sat_mapVarsPure, sat_disjointBlocks_full, sat_samePatternBlocks_full]
    have h0 : (fun i => env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ i)) = x := funext hp.1
    have h1 : (fun i => env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ i)) = y := funext hp.2.1
    have h01 : (fun j => env (pairBlockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.lt_succ_self 1⟩ j)) =
        (fun j => if hj : j.val < k then x ⟨j.val, hj⟩
          else y ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩) := funext hp.2.2
    rw [h0, h1, h01]
    refine ⟨hxD, hyD, ?_, ?_, hxyNE⟩
    · intro a b; rw [congrFun h0 a, congrFun h1 b]; exact hxyDisj a b
    · intro a b; rw [congrFun h0 a, congrFun h0 b, congrFun h1 a, congrFun h1 b]; exact hxySame a b

end Part3

-- ============================================================================
-- Section 5: Parts 4 & 5 — `qfAxiom1D` and `kInfInterp`
-- ============================================================================

section Parts45

private lemma sat_embedPure {sig : RelSig} {A : Type} (M : RelStruct sig A) :
    ∀ {n : Nat} (φ : Formula [] n) (env : Fin n → A),
      Sat M env (embedPure sig φ) ↔ Sat (pureStruct A) env φ := by
  intro n φ
  induction φ with
  | eq i j => intro _; rfl
  | rel r _ => exact Fin.elim0 r
  | bot => intro _; rfl
  | neg φ ih => intro env; simp only [embedPure, Sat]; rw [ih env]
  | and φ ψ ih1 ih2 => intro env; simp only [embedPure, Sat]; rw [ih1 env, ih2 env]
  | or φ ψ ih1 ih2 => intro env; simp only [embedPure, Sat]; rw [ih1 env, ih2 env]
  | imp φ ψ ih1 ih2 => intro env; simp only [embedPure, Sat]; rw [ih1 env, ih2 env]
  | all φ ih => intro env; simp only [embedPure, Sat]; exact ⟨fun h a => (ih _).mp (h a), fun h a => (ih _).mpr (h a)⟩
  | ex φ ih => intro env; simp only [embedPure, Sat]; exact ⟨fun ⟨a, h⟩ => ⟨a, (ih _).mp h⟩, fun ⟨a, h⟩ => ⟨a, (ih _).mpr h⟩⟩

private lemma sat_qfAxiom1DAux {sig : RelSig} {A : Type} (M : RelStruct sig A) (I : PureInterp1D sig) :
    ∀ (m : Nat) (hm : m ≤ sig.length),
      Models M (qfAxiom1DAux I m hm) ↔
        ∀ (r : Fin sig.length), r.val < m → ∀ (v : Fin (sig.get r) → A),
          M.interp r v ↔ Sat (pureStruct A) v (qePure (I.rels r)) := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [qfAxiom1DAux, Models, Sat]
    exact ⟨fun _ r hr => by omega, fun _ h => h⟩
  | succ m ih =>
    intro hm
    simp only [qfAxiom1DAux, Models, Sat]
    rw [show Sat M Fin.elim0 (qfAxiom1DAux I m (Nat.le_of_lt hm)) ↔
          Models M (qfAxiom1DAux I m (Nat.le_of_lt hm)) from Iff.rfl, ih (Nat.le_of_lt hm)]
    rw [show Sat M Fin.elim0 (wrapAll _) ↔ Models M (wrapAll _) from Iff.rfl, sat_wrapAll]
    constructor
    · rintro ⟨hcurr, hrest⟩ r hr v
      by_cases hrm : r.val = m
      · have : r = ⟨m, hm⟩ := Fin.ext hrm
        subst this
        have hv := hcurr v
        simp only [Sat, sat_embedPure] at hv
        exact ⟨hv.1, hv.2⟩
      · exact hrest r (by omega) v
    · intro hall
      refine ⟨fun v => ?_, fun r hr => hall r (Nat.lt_succ_of_lt hr)⟩
      simp only [Sat, sat_embedPure]
      have hv := hall ⟨m, hm⟩ (Nat.lt_succ_self m) v
      exact ⟨hv.mp, hv.mpr⟩

private lemma part4_proof (sig : RelSig) (I : PureInterp1D sig) :
    IsTotallyCategoricalQF (qfAxiom1D I) ∧ SatisfiesQF (interpStruct1D I Nat) (qfAxiom1D I) := by
  have hinfNat : ∀ n, Models (pureStruct Nat) (infAxiom [] n) :=
    fun n => models_infAxiom_of_nat_inj (pureStruct Nat) id (fun _ _ h => h) n
  have hsatNat : SatisfiesQF (interpStruct1D I Nat) (qfAxiom1D I) := by
    refine ⟨?_, fun n => models_infAxiom_of_nat_inj (interpStruct1D I Nat) id (fun _ _ h => h) n⟩
    unfold qfAxiom1D
    rw [sat_qfAxiom1DAux]
    intro r _ v
    dsimp [interpStruct1D]
    exact (sat_qePure hinfNat (I.rels r) v).symm
  refine ⟨⟨⟨Nat, interpStruct1D I Nat, hsatNat⟩, ?_⟩, hsatNat⟩
  intro A B M N hM hN ⟨bij⟩
  have hMr := (sat_qfAxiom1DAux M I sig.length (Nat.le_refl sig.length)).mp hM.1
  have hNr := (sat_qfAxiom1DAux N I sig.length (Nat.le_refl sig.length)).mp hN.1
  refine ⟨{ bij with map_rel := fun r v => ?_ }⟩
  rw [hMr r r.isLt v, hNr r r.isLt (fun k => bij.toFun (v k))]
  refine sat_qf_pattern_inv (qePure (I.rels r)) (isQF_qePure (I.rels r)) v (fun k => bij.toFun (v k)) ?_
  intro i j
  constructor
  · intro heq; rw [heq]
  · intro heq
    have := congrArg bij.invFun heq
    rw [bij.left_inv, bij.left_inv] at this
    exact this

end Parts45

end OMA.S_mo_258306

theorem OMA.solution : type_of% @OMA.S_mo_258306.main := by
  refine ⟨OMA.S_mo_258306.part1_proof,
          OMA.S_mo_258306.part2_proof,
          OMA.S_mo_258306.part3_proof,
          OMA.S_mo_258306.part4_proof, ?_⟩
  have h4 := OMA.S_mo_258306.part4_proof [2] OMA.S_mo_258306.kInfInterp
  refine ⟨h4.1, h4.2, ?_, ?_⟩
  · simp [OMA.S_mo_258306.interpStruct1D, OMA.S_mo_258306.kInfInterp, OMA.S_mo_258306.Sat]
  · simp [OMA.S_mo_258306.interpStruct1D, OMA.S_mo_258306.kInfInterp, OMA.S_mo_258306.Sat]
