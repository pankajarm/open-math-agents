import OMAStatements.S_mo_179065
import Mathlib.Tactic

namespace OMA.S_mo_179065

/-! ### Part 1: Universal properties of `Hereditary` -/

private lemma inTC_trans {S : MemStruct} {a b c : S.U}
    (h1 : InTC S a b) (h2 : InTC S b c) : InTC S a c := by
  induction h1 with
  | base h => exact InTC.step h h2
  | step h _ ih => exact InTC.step h (ih h2)

private lemma inTCRefl_mem {S : MemStruct} {x y z : S.U}
    (hxy : S.mem x y) (hzx : InTCRefl S z x) : InTCRefl S z y := by
  rcases hzx with rfl | htc
  · exact Or.inr (InTC.base hxy)
  · exact Or.inr (inTC_trans htc (InTC.base hxy))

private lemma inTCRefl_of_trans {S : MemStruct} {T : S.U → Prop}
    (hT : IsTransitive S T) {x y : S.U} (hy : T y) (hxy : InTCRefl S x y) : T x := by
  rcases hxy with rfl | htc
  · exact hy
  · induction htc with
    | base h => exact hT _ _ hy h
    | step h _ ih => exact hT _ _ (ih hy) h

private lemma part1 (S : MemStruct) (C : S.U → Prop) :
    (∀ x, Hereditary S C x → C x) ∧
    IsTransitive S (Hereditary S C) ∧
    (∀ T : S.U → Prop, IsTransitive S T →
      ((∀ x, T x → C x) ↔ (∀ x, T x → Hereditary S C x))) ∧
    (∀ x, Hereditary S (Hereditary S C) x ↔ Hereditary S C x) ∧
    (∀ C2 : S.U → Prop, (∀ x, C x → C2 x) →
      ∀ x, Hereditary S C x → Hereditary S C2 x) ∧
    (∀ T : S.U → Prop, IsTransitive S T →
      ((∀ x, Hereditary S C x ↔ T x) ↔
        (∀ x, T x → C x) ∧
        (∀ R : S.U → Prop, IsTransitive S R → (∀ x, R x → C x) → ∀ x, R x → T x))) := by
  have h1 : ∀ x, Hereditary S C x → C x := fun x hx => hx x (Or.inl rfl)
  have h2 : IsTransitive S (Hereditary S C) := fun x y hy hxy z hzx =>
    hy z (inTCRefl_mem hxy hzx)
  have h3 : ∀ T : S.U → Prop, IsTransitive S T →
      ((∀ x, T x → C x) ↔ (∀ x, T x → Hereditary S C x)) := by
    intro T hT
    constructor
    · intro hTC y hy x hxy
      exact hTC x (inTCRefl_of_trans hT hy hxy)
    · intro hTH x hx
      exact h1 x (hTH x hx)
  have h4 : ∀ x, Hereditary S (Hereditary S C) x ↔ Hereditary S C x := by
    intro x
    constructor
    · exact fun hx => hx x (Or.inl rfl)
    · exact fun hx z hzx => inTCRefl_of_trans h2 hx hzx
  have h5 : ∀ C2 : S.U → Prop, (∀ x, C x → C2 x) →
      ∀ x, Hereditary S C x → Hereditary S C2 x :=
    fun _ hsub _ hx z hzx => hsub z (hx z hzx)
  have h6 : ∀ T : S.U → Prop, IsTransitive S T →
      ((∀ x, Hereditary S C x ↔ T x) ↔
        (∀ x, T x → C x) ∧
        (∀ R : S.U → Prop, IsTransitive S R → (∀ x, R x → C x) → ∀ x, R x → T x)) := by
    intro T hT
    constructor
    · intro hiff
      refine ⟨fun x hx => h1 x ((hiff x).mpr hx), fun R hR hRC x hx => ?_⟩
      exact (hiff x).mp ((h3 R hR).mp hRC x hx)
    · rintro ⟨hTC, hmax⟩ x
      exact ⟨fun hx => hmax (Hereditary S C) h2 h1 x hx,
             fun hx => (h3 T hT).mp hTC x hx⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### Part 2: `Def1`, `LStage`, `LOmega`, `GlobalOD`, and `MemAut` -/

private lemma def1_of_trans {S : MemStruct} {M : S.U → Prop} (hM : IsTransitive S M) :
    (∀ x, M x → Def1 S M x) ∧ IsTransitive S (Def1 S M) := by
  have hsub : ∀ x, M x → Def1 S M x := by
    intro x hx
    refine ⟨fun z hzx => hM z x hx hzx, 1, fun _ => x,
      FOFormula.mem ⟨0, by omega⟩ ⟨1, by omega⟩, fun _ => hx, fun z _ => ?_⟩
    simp [Satisfies, envCons]
  exact ⟨hsub, fun x y hy hxy => hsub x (hy.1 x hxy)⟩

private lemma lStage_trans (S : MemStruct) (n : Nat) : IsTransitive S (LStage S n) := by
  induction n with
  | zero => intro _ _ hy; exact False.elim hy
  | succ n ih => exact (def1_of_trans ih).2

private lemma lStage_mono (S : MemStruct) {m n : Nat} (hmn : m ≤ n) :
    ∀ x, LStage S m x → LStage S n x := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact fun _ h => h
  | succ n ih =>
    by_cases hle : m ≤ n
    · intro x hx
      exact (def1_of_trans (lStage_trans S n)).1 x (ih hle x hx)
    · have hm : m = n + 1 := by omega
      subst hm; exact fun _ h => h

private lemma lOmega_trans (S : MemStruct) : IsTransitive S (LOmega S) := by
  rintro x y ⟨n, hy⟩ hxy
  exact ⟨n, lStage_trans S n x y hy hxy⟩

private lemma satisfies_aut {S : MemStruct} (σ : MemAut S) :
    ∀ {n : Nat} (φ : FOFormula n) (env : Fin n → S.U),
      Satisfies S (fun _ => True) (fun i => σ.toFun (env i)) φ ↔
      Satisfies S (fun _ => True) env φ
  | _, .eq i j, env => by
    simp only [Satisfies]
    constructor
    · intro h; have := congr_arg σ.invFun h; rwa [σ.left_inv, σ.left_inv] at this
    · intro h; rw [h]
  | _, .mem i j, env => by
    simp only [Satisfies, σ.map_mem]
  | _, .bot, _ => Iff.rfl
  | _, .imp φ ψ, env => by
    simp only [Satisfies, satisfies_aut σ φ env, satisfies_aut σ ψ env]
  | _, .all φ, env => by
    simp only [Satisfies]
    constructor
    · intro h a _
      have ha := h (σ.toFun a) trivial
      rw [← satisfies_aut σ φ (envCons a env)]
      convert ha using 1
      funext i; rcases i with ⟨i, hi⟩
      cases i <;> rfl
    · intro h a _
      have ha := h (σ.invFun a) trivial
      have ha' := (satisfies_aut σ φ (envCons (σ.invFun a) env)).mpr ha
      convert ha' using 1
      funext i; rcases i with ⟨i, hi⟩
      cases i with
      | zero => simp [envCons, σ.right_inv]
      | succ k => rfl

private lemma part2 (S : MemStruct) :
    (∀ M : S.U → Prop, IsTransitive S M →
      (∀ x, M x → Def1 S M x) ∧ IsTransitive S (Def1 S M)) ∧
    (∀ n : Nat, IsTransitive S (LStage S n)) ∧
    (∀ m n : Nat, m ≤ n → ∀ x, LStage S m x → LStage S n x) ∧
    IsTransitive S (LOmega S) ∧
    (∀ x, Hereditary S (LOmega S) x ↔ LOmega S x) ∧
    (∀ T : S.U → Prop,
      (∀ M : S.U → Prop, (∀ y, M y → T y) → ∀ x, Def1 S M x → T x) →
      ∀ x, LOmega S x → T x) ∧
    (∀ (σ : MemAut S),
      (∀ x, LOmega S x → σ.toFun x = x) ∧
      (∀ x, GlobalOD S x → σ.toFun x = x)) := by
  refine ⟨fun _ hM => def1_of_trans hM, lStage_trans S, fun _ _ h => lStage_mono S h,
    lOmega_trans S, ?_, ?_, ?_⟩
  · intro x
    exact ⟨fun hx => (part1 S (LOmega S)).1 x hx,
           fun hx => ((part1 S (LOmega S)).2.2.1 (LOmega S) (lOmega_trans S)).mp (fun _ h => h) x hx⟩
  · intro T hclosed x ⟨n, hx⟩
    revert x
    induction n with
    | zero => intro _ hx; exact False.elim hx
    | succ n ih => exact hclosed (LStage S n) ih
  · intro σ
    constructor
    · rintro x ⟨n, hx⟩
      revert x
      induction n with
      | zero => intro _ hx; exact False.elim hx
      | succ n ih =>
        intro x hx
        apply S.ext
        intro z
        constructor
        · intro hz
          have hz' : S.mem (σ.invFun z) x := by
            rw [← σ.map_mem, σ.right_inv]; exact hz
          have hln : LStage S n (σ.invFun z) := hx.1 _ hz'
          have hfix : σ.toFun (σ.invFun z) = σ.invFun z := ih _ hln
          rw [σ.right_inv] at hfix
          rwa [hfix]
        · intro hz
          have hfix : σ.toFun z = z := ih z (hx.1 z hz)
          rw [← hfix, σ.map_mem]
          exact hz
    · rintro x ⟨φ, hsat, huniq⟩
      apply huniq (σ.toFun x)
      exact (satisfies_aut σ φ (fun _ => x)).mpr hsat

/-! ### Helper formulas for finite disjunctions and Ackermann coding -/

private def notF {n : Nat} (φ : FOFormula n) : FOFormula n :=
  FOFormula.imp φ FOFormula.bot

private def orF {n : Nat} (φ ψ : FOFormula n) : FOFormula n :=
  FOFormula.imp (notF φ) ψ

private def trueF {n : Nat} : FOFormula n :=
  FOFormula.imp FOFormula.bot FOFormula.bot

private def eqDisjFrom (k : Nat) : Nat → FOFormula (k + 1)
  | 0 => FOFormula.bot
  | m + 1 =>
    if h : m < k then
      orF (FOFormula.eq ⟨0, Nat.succ_pos k⟩ ⟨m + 1, by omega⟩) (eqDisjFrom k m)
    else eqDisjFrom k m

private lemma sat_eqDisjFrom {S : MemStruct} (M : S.U → Prop) (k : Nat) (p : Fin k → S.U) (z : S.U) :
    ∀ m ≤ k, Satisfies S M (envCons z p) (eqDisjFrom k m) ↔ ∃ i : Fin k, i.val < m ∧ z = p i
  | 0, _ => by simp [eqDisjFrom, Satisfies]
  | m + 1, hm => by
    have hlt : m < k := by omega
    simp only [eqDisjFrom, hlt, ↓reduceDIte, orF, notF, Satisfies, envCons]
    rw [sat_eqDisjFrom M k p z m (by omega)]
    constructor
    · intro h
      by_cases hz : z = p ⟨m, hlt⟩
      · exact ⟨⟨m, hlt⟩, Nat.lt_succ_self m, hz⟩
      · rcases h hz with ⟨i, hi, hzi⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hzi⟩
    · rintro ⟨i, hi, hzi⟩ hne
      by_cases him : i.val = m
      · have : i = ⟨m, hlt⟩ := Fin.ext him
        subst this; exact absurd hzi hne
      · exact ⟨i, by omega, hzi⟩

private lemma def1_of_finite_list {S : MemStruct} {M : S.U → Prop} {x : S.U}
    (l : List S.U) (hlM : ∀ z ∈ l, M z) (hlx : ∀ z, S.mem z x ↔ z ∈ l) :
    Def1 S M x := by
  refine ⟨fun z hz => hlM z ((hlx z).mp hz), l.length, fun i => l.get i,
    eqDisjFrom l.length l.length, fun i => hlM _ (List.get_mem l i), fun z _ => ?_⟩
  rw [sat_eqDisjFrom M l.length (fun i => l.get i) z l.length (le_refl _), hlx z]
  constructor
  · intro hz
    rcases List.mem_iff_get.mp hz with ⟨i, hi⟩
    exact ⟨i, i.isLt, hi.symm⟩
  · rintro ⟨i, _, rfl⟩
    exact List.get_mem l i

private lemma ackMem_lt {a b : Nat} (h : ackMem a b) : a < b := by
  have hpow : a < 2 ^ a := Nat.lt_two_pow_self
  have hge : 2 ^ a ≤ b := by
    by_contra hlt
    push Not at hlt
    unfold ackMem at h
    rw [Nat.div_eq_of_lt hlt] at h
    simp at h
  omega

private lemma ackMem_list (x : Nat) :
    ∃ l : List Nat, (∀ z ∈ l, z < x) ∧ ∀ z, ackMem z x ↔ z ∈ l := by
  classical
  let l := (List.range x).filter (fun z => decide (ackMem z x))
  refine ⟨l, fun z hz => List.mem_range.mp (List.mem_filter.mp hz).1, fun z => ?_⟩
  simp only [l, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => ⟨ackMem_lt h, h⟩, fun h => h.2⟩

/-! ### Part 3: Concrete hereditarily finite universe `hfModel = V_ω` -/

private lemma part3 :
    (∀ x : hfModel.U, Acc hfModel.mem x) ∧
    (¬ LStage hfModel 0 (0 : Nat) ∧ LStage hfModel 1 (0 : Nat)) ∧
    (¬ LStage hfModel 1 (1 : Nat) ∧ LStage hfModel 2 (1 : Nat)) ∧
    (¬ LStage hfModel 2 (2 : Nat) ∧ LStage hfModel 3 (2 : Nat)) ∧
    (∀ x : hfModel.U, LOmega hfModel x) := by
  have hAcc : ∀ x : Nat, Acc hfModel.mem x := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      exact Acc.intro x (fun y hy => ih y (ackMem_lt hy))
  have h01 : ¬ LStage hfModel 0 (0 : Nat) ∧ LStage hfModel 1 (0 : Nat) := by
    refine ⟨id, fun z hz => ?_, 0, Fin.elim0, FOFormula.bot, fun i => Fin.elim0 i, fun _ h => False.elim h⟩
    have := ackMem_lt hz; omega
  have h12 : ¬ LStage hfModel 1 (1 : Nat) ∧ LStage hfModel 2 (1 : Nat) := by
    constructor
    · intro h
      have h0 : ackMem 0 1 := by simp [ackMem]
      exact h.1 (0 : Nat) h0
    · refine def1_of_finite_list (S := hfModel) [(0 : Nat)]
        (fun z hz => by rcases List.mem_singleton.mp hz with rfl; exact h01.2) (fun (z : Nat) => ?_)
      constructor
      · intro h
        have hlt : z < 1 := ackMem_lt h
        have hz : z = 0 := by omega
        exact List.mem_singleton.mpr hz
      · intro h; rcases List.mem_singleton.mp h with rfl; simp [hfModel, ackMem]
  have h23 : ¬ LStage hfModel 2 (2 : Nat) ∧ LStage hfModel 3 (2 : Nat) := by
    constructor
    · intro h
      have h1 : ackMem 1 2 := by simp [ackMem]
      exact h12.1 (h.1 (1 : Nat) h1)
    · refine def1_of_finite_list (S := hfModel) [(1 : Nat)]
        (fun z hz => by rcases List.mem_singleton.mp hz with rfl; exact h12.2) (fun (z : Nat) => ?_)
      constructor
      · intro h
        have hlt : z < 2 := ackMem_lt h
        by_cases hz0 : z = 0
        · subst hz0; simp [hfModel, ackMem] at h
        · have hz1 : z = 1 := by omega
          exact List.mem_singleton.mpr hz1
      · intro h; rcases List.mem_singleton.mp h with rfl; simp [hfModel, ackMem]
  have hAll : ∀ x : Nat, LOmega hfModel x := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      rcases ackMem_list x with ⟨l, hlt, hmem⟩
      have hstage_list : ∀ ls : List Nat, (∀ z ∈ ls, z < x) →
          ∃ N : Nat, ∀ z ∈ ls, LStage hfModel N z := by
        intro ls
        induction ls with
        | nil => intro _; exact ⟨0, fun _ h => by simp at h⟩
        | cons a rest ihls =>
          intro hls
          rcases ih a (hls a (List.mem_cons_self ..)) with ⟨Na, hNa⟩
          rcases ihls (fun z hz => hls z (List.mem_cons_of_mem a hz)) with ⟨Nr, hNr⟩
          refine ⟨max Na Nr, fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hrest
          · exact lStage_mono hfModel (le_max_left Na Nr) z hNa
          · exact lStage_mono hfModel (le_max_right Na Nr) z (hNr z hrest)
      rcases hstage_list l hlt with ⟨N, hN⟩
      exact ⟨N + 1, def1_of_finite_list l hN hmem⟩
  exact ⟨hAcc, h01, h12, h23, hAll⟩

/-! ### Part 4: Concrete universe `omegaModel = V_ω ∪ {ω, {ω}}` -/

private lemma vnOrd_strictMono : ∀ k : Nat, vnOrd k < vnOrd (k + 1) := by
  intro k
  dsimp only [vnOrd]
  have := Nat.two_pow_pos (vnOrd k)
  omega

private lemma vnOrd_inj : Function.Injective vnOrd :=
  (strictMono_nat_of_lt_succ vnOrd_strictMono).injective

private def allBools : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBools k).map (false :: ·) ++ (allBools k).map (true :: ·)

private lemma def1_finite_bound {S : MemStruct} {M : S.U → Prop}
    (L : List S.U) (hL : ∀ x, M x → x ∈ L) :
    ∃ L' : List S.U, ∀ x, Def1 S M x → x ∈ L' := by
  classical
  -- Every x ∈ Def1 S M is uniquely determined by { z ∈ L | S.mem z x } ⊆ L (by S.ext)
  let sub : S.U → List Bool := fun x => L.map (fun z => decide (S.mem z x))
  have hsub_inj : ∀ x y, Def1 S M x → Def1 S M y → sub x = sub y → x = y := by
    intro x y hx hy heq
    apply S.ext
    intro z
    by_cases hz : z ∈ L
    · rcases List.mem_iff_get.mp hz with ⟨i, rfl⟩
      have hi := congr_arg (fun bs : List Bool => bs[i.val]?) heq
      simp only [sub, List.getElem?_map, i.isLt, getElem?_pos,
        Option.map_some, Option.some.injEq, decide_eq_decide] at hi
      exact hi
    · exact ⟨fun h => False.elim (hz (hL z (hx.1 z h))),
             fun h => False.elim (hz (hL z (hy.1 z h)))⟩
  -- Enumerate all boolean lists of length L.length
  have hallBools : ∀ (k : Nat) (bs : List Bool), bs.length = k → bs ∈ allBools k := by
    intro k
    induction k with
    | zero => intro bs hbs; rw [List.eq_nil_of_length_eq_zero hbs]; simp [allBools]
    | succ k ih =>
      intro bs hbs
      cases bs with
      | nil => simp at hbs
      | cons b rest =>
        simp only [List.length_cons] at hbs
        have hrest := ih rest (by omega)
        cases b
        · simp only [allBools]; exact List.mem_append_left _ (List.mem_map.mpr ⟨rest, hrest, rfl⟩)
        · simp only [allBools]; exact List.mem_append_right _ (List.mem_map.mpr ⟨rest, hrest, rfl⟩)
  let pick : List Bool → List S.U := fun bs =>
    if h : ∃ x, Def1 S M x ∧ sub x = bs then [Classical.choose h] else []
  refine ⟨(allBools L.length).flatMap pick, fun x hx => ?_⟩
  rw [List.mem_flatMap]
  have hmem_bs : sub x ∈ allBools L.length := hallBools L.length (sub x) (by simp [sub])
  refine ⟨sub x, hmem_bs, ?_⟩
  dsimp only [pick]
  have hex : ∃ y, Def1 S M y ∧ sub y = sub x := ⟨x, hx, rfl⟩
  rw [dif_pos hex, List.mem_singleton]
  have hspec := Classical.choose_spec hex
  exact hsub_inj x (Classical.choose hex) hx hspec.1 hspec.2.symm

private lemma lStage_finite (S : MemStruct) (n : Nat) :
    ∃ L : List S.U, ∀ x, LStage S n x → x ∈ L := by
  induction n with
  | zero => exact ⟨[], fun _ h => False.elim h⟩
  | succ n ih =>
    rcases ih with ⟨L, hL⟩
    exact def1_finite_bound L hL

private lemma not_finDef_omega : ¬ FinDef omegaModel (Sum.inr false) := by
  rintro ⟨l, hl⟩
  -- Find k such that Sum.inl (vnOrd k) ∉ l
  have hex : ∃ k : Nat, (Sum.inl (vnOrd k) : omegaModel.U) ∉ l := by
    by_contra hall
    push Not at hall
    classical
    let f : Fin (l.length + 1) → omegaModel.U := fun i => Sum.inl (vnOrd i.val)
    have hsub : Finset.univ.image f ⊆ l.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact List.mem_toFinset.mpr (hall i.val)
    have hinj : Function.Injective f := fun i j hij => by
      have := Sum.inl.inj hij
      exact Fin.ext (vnOrd_inj this)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
    have hle := List.toFinset_card_le l
    omega
  rcases hex with ⟨k, hk⟩
  exact hk (hl.1 (Sum.inl (vnOrd k)) ⟨k, rfl⟩)

private lemma omegaModel_lOmega_iff (x : omegaModel.U) :
    LOmega omegaModel x ↔ ∃ n : Nat, x = Sum.inl n := by
  constructor
  · rintro ⟨m, hm⟩
    cases x with
    | inl n => exact ⟨n, rfl⟩
    | inr flag =>
      exfalso
      cases m with
      | zero => exact hm
      | succ m' =>
        rcases lStage_finite omegaModel m' with ⟨L, hL⟩
        cases flag with
        | false =>
          apply not_finDef_omega
          -- Every member of Sum.inr false is in LStage m' ⊆ L
          have hmem : ∀ k : Nat, (Sum.inl (vnOrd k) : omegaModel.U) ∈ L :=
            fun k => hL _ (hm.1 _ ⟨k, rfl⟩)
          exfalso
          classical
          let f : Fin (L.length + 1) → omegaModel.U := fun i => Sum.inl (vnOrd i.val)
          have hsub : Finset.univ.image f ⊆ L.toFinset := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
            exact List.mem_toFinset.mpr (hmem i.val)
          have hinj : Function.Injective f := fun i j hij =>
            Fin.ext (vnOrd_inj (Sum.inl.inj hij))
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
          have hle := List.toFinset_card_le L
          omega
        | true =>
          have hω : LStage omegaModel m' (Sum.inr false) := hm.1 (Sum.inr false) trivial
          cases m' with
          | zero => exact hω
          | succ m'' =>
            rcases lStage_finite omegaModel m'' with ⟨L2, hL2⟩
            have hmem : ∀ k : Nat, (Sum.inl (vnOrd k) : omegaModel.U) ∈ L2 :=
              fun k => hL2 _ (hω.1 _ ⟨k, rfl⟩)
            classical
            let f : Fin (L2.length + 1) → omegaModel.U := fun i => Sum.inl (vnOrd i.val)
            have hsub : Finset.univ.image f ⊆ L2.toFinset := by
              intro y hy
              rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
              exact List.mem_toFinset.mpr (hmem i.val)
            have hinj : Function.Injective f := fun i j hij =>
              Fin.ext (vnOrd_inj (Sum.inl.inj hij))
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
            have hle := List.toFinset_card_le L2
            omega
  · rintro ⟨n, rfl⟩
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases ackMem_list n with ⟨l, hlt, hmem⟩
      have hstage_list : ∀ ls : List Nat, (∀ z ∈ ls, z < n) →
          ∃ N : Nat, ∀ z ∈ ls, LStage omegaModel N (Sum.inl z) := by
        intro ls
        induction ls with
        | nil => intro _; exact ⟨0, fun _ h => by simp at h⟩
        | cons a rest ihls =>
          intro hls
          rcases ih a (hls a (List.mem_cons_self ..)) with ⟨Na, hNa⟩
          rcases ihls (fun z hz => hls z (List.mem_cons_of_mem a hz)) with ⟨Nr, hNr⟩
          refine ⟨max Na Nr, fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hrest
          · exact lStage_mono omegaModel (le_max_left Na Nr) _ hNa
          · exact lStage_mono omegaModel (le_max_right Na Nr) _ (hNr z hrest)
      rcases hstage_list l hlt with ⟨N, hN⟩
      refine ⟨N + 1, def1_of_finite_list (l.map Sum.inl) ?_ ?_⟩
      · intro z hz
        rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
        exact hN a ha
      · intro z
        cases z with
        | inl a =>
          simp only [omegaModel, omegaMem, hmem a]
          constructor
          · intro ha; exact List.mem_map.mpr ⟨a, ha, rfl⟩
          · intro ha; rcases List.mem_map.mp ha with ⟨b, hb, hba⟩; exact Sum.inl.inj hba ▸ hb
        | inr _ =>
          simp only [omegaModel, omegaMem]
          exact ⟨False.elim, fun h => by rcases List.mem_map.mp h with ⟨_, _, h'⟩; cases h'⟩

private def liftRen {n m : Nat} (f : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1)
  | ⟨0, _⟩ => ⟨0, Nat.succ_pos m⟩
  | ⟨k + 1, hk⟩ => ⟨(f ⟨k, Nat.lt_of_succ_lt_succ hk⟩).val + 1,
      Nat.succ_lt_succ (f ⟨k, Nat.lt_of_succ_lt_succ hk⟩).isLt⟩

private def renameFO : ∀ {n m : Nat}, (Fin n → Fin m) → FOFormula n → FOFormula m
  | _, _, f, .eq i j => .eq (f i) (f j)
  | _, _, f, .mem i j => .mem (f i) (f j)
  | _, _, _, .bot => .bot
  | _, _, f, .imp φ ψ => .imp (renameFO f φ) (renameFO f ψ)
  | _, _, f, .all φ => .all (renameFO (liftRen f) φ)

private lemma sat_renameFO {S : MemStruct} (M : S.U → Prop) :
    ∀ {n m : Nat} (f : Fin n → Fin m) (φ : FOFormula n) (env : Fin m → S.U),
      Satisfies S M env (renameFO f φ) ↔ Satisfies S M (fun i => env (f i)) φ
  | _, _, _, .eq _ _, _ => Iff.rfl
  | _, _, _, .mem _ _, _ => Iff.rfl
  | _, _, _, .bot, _ => Iff.rfl
  | _, _, f, .imp φ ψ, env => by
    simp only [renameFO, Satisfies, sat_renameFO M f φ env, sat_renameFO M f ψ env]
  | _, _, f, .all φ, env => by
    simp only [renameFO, Satisfies]
    constructor <;> intro h a ha <;> have h1 := h a ha
    · rw [sat_renameFO] at h1
      convert h1 using 1
      funext i; rcases i with ⟨i, hi⟩; cases i <;> rfl
    · rw [sat_renameFO]
      convert h1 using 1
      funext i; rcases i with ⟨i, hi⟩; cases i <;> rfl

private lemma omegaModel_globalOD_all (x : omegaModel.U) : GlobalOD omegaModel x := by
  -- {ω} = Sum.inr true is the unique element not contained in any element
  let φ_sing : FOFormula 1 :=
    FOFormula.all (notF (FOFormula.mem ⟨1, by omega⟩ ⟨0, by omega⟩))
  have hφ_sing : ∀ y : omegaModel.U,
      Satisfies omegaModel (fun _ => True) (fun _ => y) φ_sing ↔ y = Sum.inr true := by
    intro y
    simp only [φ_sing, notF, Satisfies, envCons]
    constructor
    · intro h
      cases y with
      | inl n =>
        exfalso
        apply h (Sum.inl (2 ^ n)) trivial
        change ackMem n (2 ^ n)
        simp [ackMem]
      | inr flag =>
        cases flag with
        | false =>
          exfalso
          exact h (Sum.inr true) trivial trivial
        | true => rfl
    · rintro rfl a _ ha
      cases a <;> exact ha
  cases x with
  | inr flag =>
    cases flag with
    | true =>
      exact ⟨φ_sing, (hφ_sing _).mpr rfl, fun y hy => (hφ_sing y).mp hy⟩
    | false =>
      -- ω is the unique element contained in {ω}
      let φ_omega : FOFormula 1 :=
        notF (FOFormula.all (notF (FOFormula.imp
          (FOFormula.imp (renameFO (fun _ => ⟨0, by omega⟩) φ_sing)
            (notF (FOFormula.mem ⟨1, by omega⟩ ⟨0, by omega⟩)))
          FOFormula.bot)))
      -- Simpler: ¬ ∀ w, (φ_sing(w) → ¬ (v₀ ∈ w))
      let φ_om : FOFormula 1 :=
        notF (FOFormula.all (FOFormula.imp
          (renameFO (fun _ => ⟨0, by omega⟩) φ_sing)
          (notF (FOFormula.mem ⟨1, by omega⟩ ⟨0, by omega⟩))))
      refine ⟨φ_om, ?_, ?_⟩
      · intro h
        have h1 := h (Sum.inr true) trivial
        simp only [Satisfies, notF, sat_renameFO, envCons] at h1
        have h2 : Satisfies omegaModel (fun _ => True) (fun _ => Sum.inr true) φ_sing :=
          (hφ_sing _).mpr rfl
        exact h1 h2 trivial
      · intro y hy
        by_contra hne
        apply hy
        intro w _ hw
        rw [sat_renameFO] at hw
        have hwt : w = Sum.inr true := (hφ_sing w).mp hw
        subst hwt
        intro hmem
        cases y with
        | inl _ => exact hmem
        | inr f =>
          cases f
          · exact hne rfl
          · exact hmem
  | inl n =>
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases ackMem_list n with ⟨l, hlt, hmem⟩
      -- Build a list of defining formulas for all a ∈ l
      have hdefs : ∀ ls : List Nat, (∀ a ∈ ls, a < n) →
          ∃ ψ : FOFormula 1, ∀ z : omegaModel.U,
            Satisfies omegaModel (fun _ => True) (fun _ => z) ψ ↔ ∃ a ∈ ls, z = Sum.inl a := by
        intro ls
        induction ls with
        | nil =>
          intro _
          exact ⟨FOFormula.bot, fun _ => by simp [Satisfies]⟩
        | cons a rest ihls =>
          intro hls
          rcases ih a (hls a (List.mem_cons_self ..)) with ⟨φa, hφa_sat, hφa_uniq⟩
          rcases ihls (fun b hb => hls b (List.mem_cons_of_mem a hb)) with ⟨ψr, hψr⟩
          refine ⟨orF φa ψr, fun z => ?_⟩
          simp only [orF, notF, Satisfies, hψr z]
          constructor
          · intro h
            by_cases hza : z = Sum.inl a
            · exact ⟨a, List.mem_cons_self .., hza⟩
            · have hna : ¬ Satisfies omegaModel (fun _ => True) (fun _ => z) φa :=
                fun hs => hza (hφa_uniq z hs)
              rcases h hna with ⟨b, hb, hzb⟩
              exact ⟨b, List.mem_cons_of_mem a hb, hzb⟩
          · rintro ⟨b, hb, hzb⟩ hna
            rcases List.mem_cons.mp hb with rfl | hrest
            · exact absurd (hzb ▸ hφa_sat) hna
            · exact ⟨b, hrest, hzb⟩
      rcases hdefs l hlt with ⟨ψ, hψ⟩
      -- x = Sum.inl n iff ∀ z, (z ∈ x ↔ ψ(z))
      let iffF : FOFormula 2 → FOFormula 2 → FOFormula 2 := fun A B =>
        notF (FOFormula.imp (FOFormula.imp A B) (notF (FOFormula.imp B A)))
      let φn : FOFormula 1 :=
        FOFormula.all (iffF
          (FOFormula.mem ⟨0, by omega⟩ ⟨1, by omega⟩)
          (renameFO (fun _ => ⟨0, by omega⟩) ψ))
      refine ⟨φn, ?_, ?_⟩
      · intro z _
        simp only [iffF, notF, Satisfies, sat_renameFO, envCons]
        have hψz : Satisfies omegaModel (fun _ => True) (fun _ => z) ψ ↔ ∃ a ∈ l, z = Sum.inl a :=
          hψ z
        intro h
        apply h
        · intro hmz
          rw [hψz]
          cases z with
          | inl a => exact ⟨a, (hmem a).mp hmz, rfl⟩
          | inr _ => simp [omegaModel, omegaMem] at hmz
        · intro hsz
          rw [hψz] at hsz
          rcases hsz with ⟨a, ha, rfl⟩
          exact (hmem a).mpr ha
      · intro y hy
        apply omegaModel.ext
        intro z
        have hz := hy z trivial
        simp only [iffF, notF, Satisfies, sat_renameFO, envCons] at hz
        have hiff : omegaModel.mem z y ↔ Satisfies omegaModel (fun _ => True) (fun _ => z) ψ := by
          constructor
          · intro h1; by_contra h2; exact hz (fun h12 h21 => h2 (h12 h1))
          · intro h2; by_contra h1; exact hz (fun h12 h21 => h1 (h21 h2))
        rw [hiff, hψ z]
        cases z with
        | inl a =>
          simp only [omegaModel, omegaMem, hmem a, Sum.inl.injEq]
          exact ⟨fun ⟨b, hb, hab⟩ => hab ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
        | inr _ => simp [omegaModel, omegaMem]

private lemma part4 :
    (∀ x : omegaModel.U, Acc omegaModel.mem x) ∧
    (∀ x : omegaModel.U, LOmega omegaModel x ↔ ∃ n : Nat, x = Sum.inl n) ∧
    Hereditary omegaModel (GlobalOD omegaModel) (Sum.inr false) ∧
    Hereditary omegaModel (GlobalOD omegaModel) (Sum.inr true) ∧
    ¬ LOmega omegaModel (Sum.inr false) ∧
    ¬ LOmega omegaModel (Sum.inr true) ∧
    FinDef omegaModel (Sum.inr true) ∧
    (∀ x : omegaModel.U, Hereditary omegaModel (FinDef omegaModel) x ↔ LOmega omegaModel x) := by
  have hAcc_inl : ∀ n : Nat, Acc omegaModel.mem (Sum.inl n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      refine Acc.intro (Sum.inl n) (fun y hy => ?_)
      cases y with
      | inl a => exact ih a (ackMem_lt hy)
      | inr _ => simp [omegaModel, omegaMem] at hy
  have hAcc_false : Acc omegaModel.mem (Sum.inr false) := by
    refine Acc.intro (Sum.inr false) (fun y hy => ?_)
    cases y with
    | inl a => exact hAcc_inl a
    | inr _ => simp [omegaModel, omegaMem] at hy
  have hAcc : ∀ x : omegaModel.U, Acc omegaModel.mem x := by
    intro x
    cases x with
    | inl n => exact hAcc_inl n
    | inr flag =>
      cases flag with
      | false => exact hAcc_false
      | true =>
        refine Acc.intro (Sum.inr true) (fun y hy => ?_)
        cases y with
        | inl _ => exact False.elim hy
        | inr f =>
          cases f
          · exact hAcc_false
          · exact False.elim hy
  have hfin_true : FinDef omegaModel (Sum.inr true) := by
    refine ⟨[Sum.inr false], ?_⟩
    refine def1_of_finite_list [Sum.inr false] (fun _ h => h) (fun z => ?_)
    cases z with
    | inl _ =>
      simp only [omegaModel, omegaMem]
      exact ⟨False.elim, fun h => by cases h with | tail _ h' => cases h'⟩
    | inr f =>
      cases f
      · simp only [omegaModel, omegaMem]; exact ⟨fun _ => List.mem_singleton.mpr rfl, fun _ => trivial⟩
      · simp only [omegaModel, omegaMem]
        exact ⟨False.elim, fun h => Bool.noConfusion (Sum.inr.inj (List.mem_singleton.mp h))⟩
  have hhered_finDef : ∀ x : omegaModel.U,
      Hereditary omegaModel (FinDef omegaModel) x ↔ LOmega omegaModel x := by
    intro x
    constructor
    · intro hx
      rw [omegaModel_lOmega_iff]
      cases x with
      | inl n => exact ⟨n, rfl⟩
      | inr flag =>
        exfalso
        cases flag with
        | false => exact not_finDef_omega (hx _ (Or.inl rfl))
        | true =>
          exact not_finDef_omega (hx (Sum.inr false) (Or.inr (InTC.base trivial)))
    · intro hx
      have hsub : ∀ y, LOmega omegaModel y → FinDef omegaModel y := by
        intro y hy
        rcases (omegaModel_lOmega_iff y).mp hy with ⟨n, rfl⟩
        rcases ackMem_list n with ⟨l, _, hmem⟩
        refine ⟨l.map Sum.inl, def1_of_finite_list (l.map Sum.inl) (fun _ h => h) (fun z => ?_)⟩
        cases z with
        | inl a =>
          simp only [omegaModel, omegaMem, hmem a]
          constructor
          · intro ha; exact List.mem_map.mpr ⟨a, ha, rfl⟩
          · intro ha; rcases List.mem_map.mp ha with ⟨b, hb, hba⟩; exact Sum.inl.inj hba ▸ hb
        | inr _ =>
          simp only [omegaModel, omegaMem]
          exact ⟨False.elim, fun h => by rcases List.mem_map.mp h with ⟨_, _, h'⟩; cases h'⟩
      exact ((part1 omegaModel (FinDef omegaModel)).2.2.1 (LOmega omegaModel) (lOmega_trans omegaModel)).mp hsub x hx
  refine ⟨hAcc, omegaModel_lOmega_iff,
    fun z _ => omegaModel_globalOD_all z,
    fun z _ => omegaModel_globalOD_all z,
    fun h => by rcases (omegaModel_lOmega_iff _).mp h with ⟨_, h'⟩; simp at h',
    fun h => by rcases (omegaModel_lOmega_iff _).mp h with ⟨_, h'⟩; simp at h',
    hfin_true, hhered_finDef⟩

end OMA.S_mo_179065

theorem OMA.solution : type_of% @OMA.S_mo_179065.main :=
  ⟨OMA.S_mo_179065.part1,
   OMA.S_mo_179065.part2,
   OMA.S_mo_179065.part3,
   OMA.S_mo_179065.part4⟩
