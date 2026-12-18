import OMAStatements.S_mo_331068
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

namespace OMA.S_mo_331068

/-! ### Core formula manipulation: renaming, existential blocks, conjunctions -/

private def liftRename {n m : Nat} (f : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1)
  | ⟨0, _⟩ => ⟨0, Nat.succ_pos m⟩
  | ⟨j + 1, hj⟩ => ⟨(f ⟨j, Nat.lt_of_succ_lt_succ hj⟩).val + 1,
      Nat.succ_lt_succ (f ⟨j, Nat.lt_of_succ_lt_succ hj⟩).isLt⟩

private def renameTerm {L : Lang} {n m : Nat} (f : Fin n → Fin m) : Term L n → Term L m
  | Term.var i => Term.var (f i)
  | Term.const c => Term.const c

private def renameForm {L : Lang} : ∀ {n m : Nat}, (Fin n → Fin m) → Formula L n → Formula L m
  | _, _, f, Formula.eq t1 t2 => Formula.eq (renameTerm f t1) (renameTerm f t2)
  | _, _, f, Formula.rel r ts => Formula.rel r (fun i => renameTerm f (ts i))
  | _, _, f, Formula.not φ => Formula.not (renameForm f φ)
  | _, _, f, Formula.and φ ψ => Formula.and (renameForm f φ) (renameForm f ψ)
  | _, _, f, Formula.ex φ => Formula.ex (renameForm (liftRename f) φ)

private lemma evalTerm_rename {L : Lang} (M : Struct L) {n m : Nat}
    (f : Fin n → Fin m) (env : Fin m → M.Dom) (t : Term L n) :
    evalTerm M env (renameTerm f t) = evalTerm M (fun i => env (f i)) t := by
  cases t <;> rfl

private lemma envCons_comp_liftRename {α : Type} {n m : Nat}
    (f : Fin n → Fin m) (x : α) (env : Fin m → α) :
    (fun i => envCons x env (liftRename f i)) = envCons x (fun i => env (f i)) := by
  funext i
  rcases i with ⟨⟨_ | j⟩, hj⟩ <;> rfl

private lemma sat_renameForm {L : Lang} (M : Struct L) :
    ∀ {n m : Nat} (f : Fin n → Fin m) (φ : Formula L n) (env : Fin m → M.Dom),
      Sat M (renameForm f φ) env ↔ Sat M φ (fun i => env (f i))
  | _, _, f, Formula.eq t1 t2, env => by
    simp only [renameForm, Sat, evalTerm_rename]
  | _, _, f, Formula.rel r ts, env => by
    simp only [renameForm, Sat, evalTerm_rename]
  | _, _, f, Formula.not φ, env => by
    simp only [renameForm, Sat, sat_renameForm M f φ env]
  | _, _, f, Formula.and φ ψ, env => by
    simp only [renameForm, Sat, sat_renameForm M f φ env, sat_renameForm M f ψ env]
  | _, _, f, Formula.ex φ, env => by
    simp only [renameForm, Sat]
    constructor <;> rintro ⟨x, hx⟩ <;> refine ⟨x, ?_⟩
    · rwa [sat_renameForm, envCons_comp_liftRename] at hx
    · rwa [sat_renameForm, envCons_comp_liftRename]

private def envAppend {α : Type} {k n : Nat} (ys : Fin k → α) (env : Fin n → α) : Fin (k + n) → α :=
  fun i =>
    if h : i.val < k then ys ⟨i.val, h⟩
    else env ⟨i.val - k, by omega⟩

private def exN {L : Lang} : ∀ (k : Nat) {n : Nat}, Formula L (k + n) → Formula L n
  | 0, _, φ => renameForm (fun i => ⟨i.val, by omega⟩) φ
  | k + 1, _, φ =>
    Formula.ex (exN k (renameForm (fun i => ⟨i.val, by omega⟩) φ))

private lemma sat_exN {L : Lang} (M : Struct L) :
    ∀ (k : Nat) {n : Nat} (φ : Formula L (k + n)) (env : Fin n → M.Dom),
      Sat M (exN k φ) env ↔ ∃ ys : Fin k → M.Dom, Sat M φ (envAppend ys env)
  | 0, n, φ, env => by
    simp only [exN, sat_renameForm]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      convert h using 1
      funext i; simp [envAppend]
    · rintro ⟨_, h⟩
      convert h using 1
      funext i; simp [envAppend]
  | k + 1, n, φ, env => by
    simp only [exN, Sat, sat_exN]
    constructor
    · rintro ⟨y0, ys, hsat⟩
      rw [sat_renameForm] at hsat
      let ys' : Fin (k + 1) → M.Dom := fun j =>
        if h : j.val < k then ys ⟨j.val, h⟩ else y0
      refine ⟨ys', ?_⟩
      convert hsat using 1
      funext i
      by_cases h1 : i.val < k
      · simp [envAppend, ys', h1, show i.val < k + 1 by omega]
      · by_cases h2 : i.val = k
        · simp [envAppend, ys', h2, envCons]; rfl
        · have h3 : ¬ i.val < k + 1 := by omega
          have hsub : i.val - k = (i.val - (k + 1)) + 1 := by omega
          simp only [envAppend, h1, h3, ↓reduceDIte]
          change env ⟨i.val - (k + 1), _⟩ = envCons y0 env ⟨i.val - k, _⟩
          have heq : (⟨i.val - k, by omega⟩ : Fin (n + 1)) = ⟨(i.val - (k + 1)) + 1, by omega⟩ :=
            Fin.ext hsub
          rw [heq]; rfl
    · rintro ⟨ys', hsat⟩
      refine ⟨ys' ⟨k, Nat.lt_succ_self k⟩, fun j => ys' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
      rw [sat_renameForm]
      convert hsat using 1
      funext i
      by_cases h1 : i.val < k
      · simp [envAppend, h1, show i.val < k + 1 by omega]
      · by_cases h2 : i.val = k
        · have hsub : i.val - k = 0 := by omega
          simp only [envAppend, h1, show i.val < k + 1 by omega, ↓reduceDIte]
          have heq : (⟨i.val - k, by omega⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ := Fin.ext hsub
          rw [heq]; simp only [envCons]; congr 1; exact Fin.ext h2.symm
        · have h3 : ¬ i.val < k + 1 := by omega
          have hsub : i.val - k = (i.val - (k + 1)) + 1 := by omega
          simp only [envAppend, h1, h3, ↓reduceDIte]
          have heq : (⟨i.val - k, by omega⟩ : Fin (n + 1)) = ⟨(i.val - (k + 1)) + 1, by omega⟩ :=
            Fin.ext hsub
          rw [heq]; rfl

private def trueForm {L : Lang} {n : Nat} : Formula L n :=
  Formula.ex (Formula.eq (Term.var ⟨0, Nat.succ_pos n⟩) (Term.var ⟨0, Nat.succ_pos n⟩))

private lemma sat_trueForm {L : Lang} (M : Struct L) {n : Nat} (env : Fin n → M.Dom)
    (hne : Nonempty M.Dom) : Sat M trueForm env := by
  rcases hne with ⟨x⟩
  exact ⟨x, rfl⟩

private def bigAnd {L : Lang} {n : Nat} : ∀ (k : Nat), (Fin k → Formula L n) → Formula L n
  | 0, _ => trueForm
  | k + 1, fs =>
    Formula.and (bigAnd k (fun i => fs i.castSucc)) (fs (Fin.last k))

private lemma sat_bigAnd {L : Lang} (M : Struct L) {n : Nat} (hne : Nonempty M.Dom) :
    ∀ (k : Nat) (fs : Fin k → Formula L n) (env : Fin n → M.Dom),
      Sat M (bigAnd k fs) env ↔ ∀ i : Fin k, Sat M (fs i) env
  | 0, _, env => by
    simp only [bigAnd, sat_trueForm M env hne, true_iff]
    exact fun i => Fin.elim0 i
  | k + 1, fs, env => by
    simp only [bigAnd, Sat, sat_bigAnd M hne k]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine Fin.lastCases h2 (fun j => h1 j) i
    · intro h
      exact ⟨fun j => h j.castSucc, h (Fin.last k)⟩

/-! ### Part 1: Tarski-Vaught Test (`ElemSub M S ↔ TVTest M S`) -/

private lemma part1 (L : Lang) (M : Struct L) (S : M.Dom → Prop) :
    ElemSub M S ↔ TVTest M S := by
  constructor
  · rintro ⟨hC, hSat⟩
    refine ⟨hC, fun {n} φ env henv ⟨x, hx⟩ => ?_⟩
    let envS : Fin n → { y : M.Dom // S y } := fun i => ⟨env i, henv i⟩
    have h1 : Sat (subStruct M S hC) (Formula.ex φ) envS :=
      (hSat (Formula.ex φ) envS).mpr ⟨x, hx⟩
    rcases h1 with ⟨⟨y, hyS⟩, hy⟩
    refine ⟨y, hyS, ?_⟩
    have h2 := (hSat φ (envCons ⟨y, hyS⟩ envS)).mp hy
    convert h2 using 1
    funext i
    rcases i with ⟨⟨_ | j⟩, hj⟩ <;> rfl
  · rintro ⟨hC, hTV⟩
    refine ⟨hC, fun {n} φ => ?_⟩
    induction φ with
    | eq t1 t2 =>
      intro env
      have hev : ∀ t : Term L _, (evalTerm (subStruct M S hC) env t).val =
          evalTerm M (fun i => (env i).val) t := by
        intro t; cases t <;> rfl
      simp only [Sat]
      rw [← hev t1, ← hev t2]
      exact Subtype.ext_iff
    | rel r ts =>
      intro env
      have hev : ∀ t : Term L _, (evalTerm (subStruct M S hC) env t).val =
          evalTerm M (fun i => (env i).val) t := by
        intro t; cases t <;> rfl
      simp only [Sat]
      change M.relInterp r (fun i => (evalTerm (subStruct M S hC) env (ts i)).val) ↔ _
      simp only [hev]
    | not φ ih =>
      intro env
      simp only [Sat, ih env]
    | and φ ψ ihφ ihψ =>
      intro env
      simp only [Sat, ihφ env, ihψ env]
    | ex φ ih =>
      intro env
      simp only [Sat]
      constructor
      · rintro ⟨⟨x, hxS⟩, hx⟩
        refine ⟨x, ?_⟩
        have h1 := (ih (envCons ⟨x, hxS⟩ env)).mp hx
        convert h1 using 1
        funext i
        rcases i with ⟨⟨_ | j⟩, hj⟩ <;> rfl
      · rintro ⟨x, hx⟩
        rcases hTV φ (fun i => (env i).val) (fun i => (env i).property) ⟨x, hx⟩ with ⟨y, hyS, hy⟩
        refine ⟨⟨y, hyS⟩, (ih (envCons ⟨y, hyS⟩ env)).mpr ?_⟩
        convert hy using 1
        funext i
        rcases i with ⟨⟨_ | j⟩, hj⟩ <;> rfl

/-! ### Part 2: Closure properties of `InDcl` and `InAcl` -/

private lemma inDcl_mono {L : Lang} {M : Struct L} {A B : M.Dom → Prop}
    (hAB : ∀ x, A x → B x) {b : M.Dom} (hb : InDcl M A b) : InDcl M B b := by
  rcases hb with ⟨k, φ, a, ha, hsat, huniq⟩
  exact ⟨k, φ, a, fun i => hAB _ (ha i), hsat, huniq⟩

private lemma inAcl_mono {L : Lang} {M : Struct L} {A B : M.Dom → Prop}
    (hAB : ∀ x, A x → B x) {b : M.Dom} (hb : InAcl M A b) : InAcl M B b := by
  rcases hb with ⟨k, φ, a, Blist, ha, hsat, hfin⟩
  exact ⟨k, φ, a, Blist, fun i => hAB _ (ha i), hsat, hfin⟩

private lemma subset_inDcl {L : Lang} (M : Struct L) (A : M.Dom → Prop) (x : M.Dom)
    (hx : A x) : InDcl M A x :=
  ⟨1, Formula.eq (Term.var ⟨0, by omega⟩) (Term.var ⟨1, by omega⟩), fun _ => x,
   fun _ => hx, by simp [Sat, evalTerm, envCons], fun _ h => by simpa [Sat, evalTerm, envCons] using h⟩

private lemma inDcl_subset_inAcl {L : Lang} (M : Struct L) (A : M.Dom → Prop) (x : M.Dom)
    (hx : InDcl M A x) : InAcl M A x := by
  rcases hx with ⟨k, φ, a, ha, hsat, huniq⟩
  exact ⟨k, φ, a, [x], ha, hsat, fun y hy => by rw [huniq y hy]; exact List.mem_cons_self ..⟩

private lemma inDcl_idemp {L : Lang} (M : Struct L) (A : M.Dom → Prop) (x : M.Dom) :
    InDcl M (InDcl M A) x ↔ InDcl M A x := by
  constructor
  · rintro ⟨k, φ, a, ha, hsat, huniq⟩
    have hne : Nonempty M.Dom := ⟨x⟩
    -- For each i : Fin k, choose (m i, ψ i, c i) witnessing InDcl M A (a i)
    choose m ψ c hc hψsat hψuniq using ha
    -- Total number of parameters Mtot = ∑ i : Fin k, m i
    let offset : Nat → Nat := fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), m i
    let Mtot : Nat := offset k
    have hoff_le : ∀ (i : Fin k) (r : Fin (m i)), offset i.val + r.val < Mtot := by
      intro i r
      have hsub : insert i (Finset.univ.filter (fun j : Fin k => j.val < i.val)) ⊆
          Finset.univ.filter (fun j : Fin k => j.val < k) := by
        intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
      have hnot : i ∉ Finset.univ.filter (fun j : Fin k => j.val < i.val) := by simp
      have hle := Finset.sum_le_sum_of_subset hsub (f := m)
      rw [Finset.sum_insert hnot] at hle
      dsimp only [Mtot, offset]
      have := r.isLt
      omega
    -- Pack all parameters c i r into a single tuple cAll : Fin Mtot → M.Dom
    have hex_param : ∃ cAll : Fin Mtot → M.Dom,
        (∀ p, A (cAll p)) ∧ ∀ (i : Fin k) (r : Fin (m i)),
          cAll ⟨offset i.val + r.val, hoff_le i r⟩ = c i r := by
      classical
      have hinj : ∀ (i1 i2 : Fin k) (r1 : Fin (m i1)) (r2 : Fin (m i2)),
          offset i1.val + r1.val = offset i2.val + r2.val →
          i1 = i2 ∧ r1.val = r2.val := by
        intro i1 i2 r1 r2 heq
        have hmono : ∀ (a b : Fin k), a.val < b.val → offset a.val + m a ≤ offset b.val := by
          intro a b hab
          have hsub : insert a (Finset.univ.filter (fun j : Fin k => j.val < a.val)) ⊆
              Finset.univ.filter (fun j : Fin k => j.val < b.val) := by
            intro j hj
            rw [Finset.mem_insert, Finset.mem_filter] at hj
            rw [Finset.mem_filter]
            rcases hj with rfl | hj
            · exact ⟨Finset.mem_univ _, hab⟩
            · exact ⟨Finset.mem_univ _, lt_trans hj.2 hab⟩
          have hnot : a ∉ Finset.univ.filter (fun j : Fin k => j.val < a.val) := by simp
          have hle := Finset.sum_le_sum_of_subset hsub (f := m)
          rw [Finset.sum_insert hnot] at hle
          dsimp only [offset]; omega
        by_cases h12 : i1.val < i2.val
        · have := hmono i1 i2 h12; have := r1.isLt; omega
        · by_cases h21 : i2.val < i1.val
          · have := hmono i2 i1 h21; have := r2.isLt; omega
          · have hi : i1 = i2 := Fin.ext (by omega)
            subst hi; exact ⟨rfl, by omega⟩
      let cAll : Fin Mtot → M.Dom := fun p =>
        if h : ∃ (i : Fin k) (r : Fin (m i)), offset i.val + r.val = p.val then
          let i := Classical.choose h
          let r := Classical.choose (Classical.choose_spec h)
          c i r
        else x
      -- Wait: if p is not hit, we need A (cAll p). Actually every p < Mtot IS hit!
      have hhit : ∀ p : Fin Mtot, ∃ (i : Fin k) (r : Fin (m i)), offset i.val + r.val = p.val := by
        intro p
        have hstep : ∀ j ≤ k, p.val < offset j →
            ∃ (i : Fin k) (r : Fin (m i)), offset i.val + r.val = p.val := by
          intro j
          induction j with
          | zero => intro _ hlt; simp [offset] at hlt
          | succ j ih =>
            intro hjk hlt
            have hoff_succ : offset (j + 1) = offset j + m ⟨j, by omega⟩ := by
              dsimp only [offset]
              have hfilt : Finset.univ.filter (fun i : Fin k => i.val < j + 1) =
                  insert ⟨j, by omega⟩ (Finset.univ.filter (fun i : Fin k => i.val < j)) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · intro h; by_cases h' : i.val = j
                  · left; exact Fin.ext h'
                  · right; omega
                · rintro (rfl | h)
                  · exact Nat.lt_succ_self j
                  · exact Nat.lt_succ_of_lt h
              rw [hfilt, Finset.sum_insert (by simp), add_comm]
            by_cases hlt' : p.val < offset j
            · exact ih (by omega) hlt'
            · refine ⟨⟨j, by omega⟩, ⟨p.val - offset j, by omega⟩, by dsimp only; omega⟩
        exact hstep k (le_refl k) p.isLt
      refine ⟨cAll, ?_, ?_⟩
      · intro p
        dsimp only [cAll]
        rw [dif_pos (hhit p)]
        exact hc _ _
      · intro i r
        dsimp only [cAll]
        have h := hhit ⟨offset i.val + r.val, hoff_le i r⟩
        rw [dif_pos h]
        have hspec := Classical.choose_spec (Classical.choose_spec h)
        rcases hinj _ i _ r hspec with ⟨hi, hr⟩
        have hc_eq : ∀ (i1 i2 : Fin k) (r1 : Fin (m i1)) (r2 : Fin (m i2)),
            i1 = i2 → r1.val = r2.val → c i1 r1 = c i2 r2 := by
          rintro i1 _ r1 r2 rfl hr'; congr 1; exact Fin.ext hr'
        exact hc_eq _ _ _ _ hi hr
    rcases hex_param with ⟨cAll, hcAll, hcAll_eq⟩
    -- Build Φ(z, cAll) := exN k (φ(z, y) ∧ ⋀_i ψ_i(y_i, cAll))
    let φ' : Formula L (k + (Mtot + 1)) :=
      renameForm (fun j =>
        match j with
        | ⟨0, _⟩ => ⟨k, by omega⟩
        | ⟨r + 1, hr⟩ => ⟨r, by omega⟩) φ
    let ψs : Fin k → Formula L (k + (Mtot + 1)) := fun i =>
      renameForm (fun j =>
        match j with
        | ⟨0, _⟩ => ⟨i.val, by omega⟩
        | ⟨r + 1, hr⟩ => ⟨k + 1 + (offset i.val + r), by
            have := hoff_le i ⟨r, Nat.lt_of_succ_lt_succ hr⟩; dsimp only at this; omega⟩) (ψ i)
    let Φ : Formula L (Mtot + 1) := exN k (Formula.and φ' (bigAnd k ψs))
    refine ⟨Mtot, Φ, cAll, hcAll, ?_, ?_⟩
    · rw [sat_exN]
      refine ⟨a, ?_, ?_⟩
      · rw [sat_renameForm]
        convert hsat using 1
        funext j; rcases j with ⟨j, hr⟩
        cases j with
        | zero => simp [envAppend, envCons]; rfl
        | succ r => simp [envAppend, envCons, Nat.lt_of_succ_lt_succ hr]
      · rw [sat_bigAnd M hne]
        intro i
        rw [sat_renameForm]
        convert hψsat i using 1
        funext j; rcases j with ⟨j, hr⟩
        cases j with
        | zero => simp [envAppend, envCons, i.isLt]
        | succ r =>
          have h1 : ¬ (k + 1 + (offset i.val + r) < k) := by omega
          have hsub : k + 1 + (offset i.val + r) - k = (offset i.val + r) + 1 := by omega
          simp only [envAppend, h1, ↓reduceDIte, hsub, envCons]
          exact hcAll_eq i ⟨r, Nat.lt_of_succ_lt_succ hr⟩
    · intro z hz
      rw [sat_exN] at hz
      rcases hz with ⟨ys, hφz, hψz⟩
      rw [sat_bigAnd M hne] at hψz
      have hya : ys = a := by
        funext i
        have hi := hψz i
        rw [sat_renameForm] at hi
        apply hψuniq i (ys i)
        convert hi using 1
        funext j; rcases j with ⟨j, hr⟩
        cases j with
        | zero => simp [envAppend, envCons, i.isLt]
        | succ r =>
          have h1 : ¬ (k + 1 + (offset i.val + r) < k) := by omega
          have hsub : k + 1 + (offset i.val + r) - k = (offset i.val + r) + 1 := by omega
          simp only [envAppend, h1, ↓reduceDIte, hsub, envCons]
          exact (hcAll_eq i ⟨r, Nat.lt_of_succ_lt_succ hr⟩).symm
      rw [sat_renameForm] at hφz
      apply huniq z
      convert hφz using 1
      funext j; rcases j with ⟨j, hr⟩
      cases j with
      | zero => simp [envAppend, envCons]; rfl
      | succ r => simp [envAppend, envCons, Nat.lt_of_succ_lt_succ hr, hya]
  · exact inDcl_mono (subset_inDcl M A)

/-- Formula stating that `φ(x, a)` has at most `N` solutions `x`. -/
private def atMostN {L : Lang} {k : Nat} (N : Nat) (φ : Formula L (k + 1)) : Formula L k :=
  let pairNeq : Fin ((N + 1) * (N + 1)) → Formula L ((N + 1) + k) := fun p =>
    let p' := finProdFinEquiv.symm p
    if p'.1.val < p'.2.val then
      Formula.not (Formula.eq
        (Term.var ⟨p'.1.val, by omega⟩)
        (Term.var ⟨p'.2.val, by omega⟩))
    else trueForm
  let allSat : Fin (N + 1) → Formula L ((N + 1) + k) := fun i =>
    renameForm (fun j =>
      match j with
      | ⟨0, _⟩ => ⟨i.val, by omega⟩
      | ⟨r + 1, hr⟩ => ⟨(N + 1) + r, by omega⟩) φ
  Formula.not (exN (N + 1) (Formula.and (bigAnd _ pairNeq) (bigAnd _ allSat)))

private lemma sat_atMostN_of_list {L : Lang} (M : Struct L) {k : Nat}
    (φ : Formula L (k + 1)) (a : Fin k → M.Dom) (B : List M.Dom)
    (hB : ∀ x, Sat M φ (envCons x a) → x ∈ B) :
    Sat M (atMostN B.length φ) a := by
  intro hex
  rw [sat_exN] at hex
  rcases hex with ⟨xs, hneq, hsat⟩
  have hne : Nonempty M.Dom := ⟨xs ⟨0, Nat.succ_pos _⟩⟩
  rw [sat_bigAnd M hne] at hneq hsat
  have hinj : Function.Injective xs := by
    intro i j hij
    by_contra hne_ij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hlt
    · have h := hneq (finProdFinEquiv (i, j))
      simp only [Equiv.symm_apply_apply, hlt, ↓reduceIte, Sat, evalTerm, envAppend, i.isLt, j.isLt,
        ↓reduceDIte] at h
      exact h hij
    · have h := hneq (finProdFinEquiv (j, i))
      simp only [Equiv.symm_apply_apply, hlt, ↓reduceIte, Sat, evalTerm, envAppend, i.isLt, j.isLt,
        ↓reduceDIte] at h
      exact h hij.symm
  have hmem : ∀ i : Fin (B.length + 1), xs i ∈ B := by
    intro i
    apply hB
    have hi := hsat i
    rw [sat_renameForm] at hi
    convert hi using 1
    funext j; rcases j with ⟨j, hr⟩
    cases j with
    | zero => simp [envAppend, envCons, i.isLt]
    | succ r =>
      have h1 : ¬ (B.length + 1 + r < B.length + 1) := by omega
      simp only [envAppend, h1, ↓reduceDIte, envCons]
      congr 1; ext; dsimp only; omega
  classical
  have hcard : B.length + 1 ≤ B.toFinset.card := by
    have hsub : (Finset.univ.image xs) ⊆ B.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact List.mem_toFinset.mpr (hmem i)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hle : B.toFinset.card ≤ B.length := List.toFinset_card_le B
  omega

private lemma list_of_sat_atMostN {L : Lang} (M : Struct L) {k : Nat}
    (N : Nat) (φ : Formula L (k + 1)) (a : Fin k → M.Dom)
    (h : Sat M (atMostN N φ) a) :
    ∃ B : List M.Dom, ∀ x, Sat M φ (envCons x a) → x ∈ B := by
  by_contra hinf
  push Not at hinf
  -- Construct N + 1 distinct witnesses by recursion
  have hbuild : ∀ m : Nat, ∃ L : List M.Dom,
      L.length = m ∧ L.Nodup ∧ ∀ x ∈ L, Sat M φ (envCons x a) := by
    intro m
    induction m with
    | zero => exact ⟨[], rfl, List.nodup_nil, fun _ h => by simp at h⟩
    | succ m ih =>
      rcases ih with ⟨L, hlen, hnodup, hsat⟩
      rcases hinf L with ⟨x, hx, hxnot⟩
      exact ⟨x :: L, by simp [hlen], List.nodup_cons.mpr ⟨hxnot, hnodup⟩,
        fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact hx; exact hsat y hy'⟩
  rcases hbuild (N + 1) with ⟨L, hlen, hnodup, hsat⟩
  apply h
  rw [sat_exN]
  let xs : Fin (N + 1) → M.Dom := fun i => L.get ⟨i.val, by omega⟩
  have hne : Nonempty M.Dom := ⟨xs ⟨0, Nat.succ_pos _⟩⟩
  refine ⟨xs, ?_, ?_⟩
  · rw [sat_bigAnd M hne]
    intro p
    dsimp only
    split
    · rename_i hlt
      simp only [Sat, evalTerm, envAppend, (finProdFinEquiv.symm p).1.isLt,
        (finProdFinEquiv.symm p).2.isLt, ↓reduceDIte]
      intro heq
      have hinj := (List.nodup_iff_injective_get.mp hnodup) heq
      have hval := congr_arg Fin.val hinj
      dsimp only at hval; omega
    · exact sat_trueForm M _ hne
  · rw [sat_bigAnd M hne]
    intro i
    rw [sat_renameForm]
    have hi := hsat (xs i) (List.get_mem L ⟨i.val, by omega⟩)
    convert hi using 1
    funext j; rcases j with ⟨j, hr⟩
    cases j with
    | zero => simp [envAppend, envCons, i.isLt]
    | succ r =>
      have h1 : ¬ (N + 1 + r < N + 1) := by omega
      simp only [envAppend, h1, ↓reduceDIte, envCons]
      congr 1; ext; dsimp only; omega

private lemma inAcl_idemp {L : Lang} (M : Struct L) (A : M.Dom → Prop) (x : M.Dom) :
    InAcl M (InAcl M A) x ↔ InAcl M A x := by
  constructor
  · rintro ⟨k, φ, a, B0, ha, hsat, hfin0⟩
    have hne : Nonempty M.Dom := ⟨x⟩
    choose m ψ c B hc hψsat hψfin using ha
    let offset : Nat → Nat := fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), m i
    let Mtot : Nat := offset k
    have hoff_le : ∀ (i : Fin k) (r : Fin (m i)), offset i.val + r.val < Mtot := by
      intro i r
      have hsub : insert i (Finset.univ.filter (fun j : Fin k => j.val < i.val)) ⊆
          Finset.univ.filter (fun j : Fin k => j.val < k) := by
        intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
      have hnot : i ∉ Finset.univ.filter (fun j : Fin k => j.val < i.val) := by simp
      have hle := Finset.sum_le_sum_of_subset hsub (f := m)
      rw [Finset.sum_insert hnot] at hle
      dsimp only [Mtot, offset]; have := r.isLt; omega
    have hex_param : ∃ cAll : Fin Mtot → M.Dom,
        (∀ p, A (cAll p)) ∧ ∀ (i : Fin k) (r : Fin (m i)),
          cAll ⟨offset i.val + r.val, hoff_le i r⟩ = c i r := by
      classical
      have hinj : ∀ (i1 i2 : Fin k) (r1 : Fin (m i1)) (r2 : Fin (m i2)),
          offset i1.val + r1.val = offset i2.val + r2.val →
          i1 = i2 ∧ r1.val = r2.val := by
        intro i1 i2 r1 r2 heq
        have hmono : ∀ (a b : Fin k), a.val < b.val → offset a.val + m a ≤ offset b.val := by
          intro a b hab
          have hsub : insert a (Finset.univ.filter (fun j : Fin k => j.val < a.val)) ⊆
              Finset.univ.filter (fun j : Fin k => j.val < b.val) := by
            intro j hj
            rw [Finset.mem_insert, Finset.mem_filter] at hj
            rw [Finset.mem_filter]
            rcases hj with rfl | hj
            · exact ⟨Finset.mem_univ _, hab⟩
            · exact ⟨Finset.mem_univ _, lt_trans hj.2 hab⟩
          have hnot : a ∉ Finset.univ.filter (fun j : Fin k => j.val < a.val) := by simp
          have hle := Finset.sum_le_sum_of_subset hsub (f := m)
          rw [Finset.sum_insert hnot] at hle
          dsimp only [offset]; omega
        by_cases h12 : i1.val < i2.val
        · have := hmono i1 i2 h12; have := r1.isLt; omega
        · by_cases h21 : i2.val < i1.val
          · have := hmono i2 i1 h21; have := r2.isLt; omega
          · have hi : i1 = i2 := Fin.ext (by omega)
            subst hi; exact ⟨rfl, by omega⟩
      let cAll : Fin Mtot → M.Dom := fun p =>
        if h : ∃ (i : Fin k) (r : Fin (m i)), offset i.val + r.val = p.val then
          let i := Classical.choose h
          let r := Classical.choose (Classical.choose_spec h)
          c i r
        else x
      have hhit : ∀ p : Fin Mtot, ∃ (i : Fin k) (r : Fin (m i)), offset i.val + r.val = p.val := by
        intro p
        have hstep : ∀ j ≤ k, p.val < offset j →
            ∃ (i : Fin k) (r : Fin (m i)), offset i.val + r.val = p.val := by
          intro j
          induction j with
          | zero => intro _ hlt; simp [offset] at hlt
          | succ j ih =>
            intro hjk hlt
            have hoff_succ : offset (j + 1) = offset j + m ⟨j, by omega⟩ := by
              dsimp only [offset]
              have hfilt : Finset.univ.filter (fun i : Fin k => i.val < j + 1) =
                  insert ⟨j, by omega⟩ (Finset.univ.filter (fun i : Fin k => i.val < j)) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · intro h; by_cases h' : i.val = j
                  · left; exact Fin.ext h'
                  · right; omega
                · rintro (rfl | h)
                  · exact Nat.lt_succ_self j
                  · exact Nat.lt_succ_of_lt h
              rw [hfilt, Finset.sum_insert (by simp), add_comm]
            by_cases hlt' : p.val < offset j
            · exact ih (by omega) hlt'
            · refine ⟨⟨j, by omega⟩, ⟨p.val - offset j, by omega⟩, by dsimp only; omega⟩
        exact hstep k (le_refl k) p.isLt
      refine ⟨cAll, ?_, ?_⟩
      · intro p; dsimp only [cAll]; rw [dif_pos (hhit p)]; exact hc _ _
      · intro i r
        dsimp only [cAll]
        have h := hhit ⟨offset i.val + r.val, hoff_le i r⟩
        rw [dif_pos h]
        have hspec := Classical.choose_spec (Classical.choose_spec h)
        rcases hinj _ i _ r hspec with ⟨hi, hr⟩
        have hc_eq : ∀ (i1 i2 : Fin k) (r1 : Fin (m i1)) (r2 : Fin (m i2)),
            i1 = i2 → r1.val = r2.val → c i1 r1 = c i2 r2 := by
          rintro i1 _ r1 r2 rfl hr'; congr 1; exact Fin.ext hr'
        exact hc_eq _ _ _ _ hi hr
    rcases hex_param with ⟨cAll, hcAll, hcAll_eq⟩
    let φ' : Formula L (k + (Mtot + 1)) :=
      renameForm (fun j =>
        match j with
        | ⟨0, _⟩ => ⟨k, by omega⟩
        | ⟨r + 1, hr⟩ => ⟨r, by omega⟩) φ
    let boundF : Formula L (k + (Mtot + 1)) :=
      renameForm (fun r : Fin k => ⟨r.val, by omega⟩) (atMostN B0.length φ)
    let ψs : Fin k → Formula L (k + (Mtot + 1)) := fun i =>
      renameForm (fun j =>
        match j with
        | ⟨0, _⟩ => ⟨i.val, by omega⟩
        | ⟨r + 1, hr⟩ => ⟨k + 1 + (offset i.val + r), by
            have := hoff_le i ⟨r, Nat.lt_of_succ_lt_succ hr⟩; dsimp only at this; omega⟩) (ψ i)
    let Φ : Formula L (Mtot + 1) :=
      exN k (Formula.and (Formula.and φ' boundF) (bigAnd k ψs))
    -- Build the finite covering list over all tuples ys ∈ ∏_i B i
    have htuples : ∃ T : List (Fin k → M.Dom), ∀ ys : Fin k → M.Dom,
        (∀ i, ys i ∈ B i) → ys ∈ T := by
      have hgen : ∀ (r : Nat) (Bs : Fin r → List M.Dom),
          ∃ T : List (Fin r → M.Dom), ∀ ys, (∀ i, ys i ∈ Bs i) → ys ∈ T := by
        intro r
        induction r with
        | zero =>
          intro _
          exact ⟨[Fin.elim0], fun ys _ => by
            have : ys = Fin.elim0 := funext (fun i => Fin.elim0 i)
            rw [this]; exact List.mem_cons_self ..⟩
        | succ r ih =>
          intro Bs
          rcases ih (fun i => Bs i.castSucc) with ⟨T, hT⟩
          refine ⟨(Bs (Fin.last r)).flatMap (fun y =>
            T.map (fun ys i => Fin.lastCases y ys i)), ?_⟩
          intro ys hys
          rw [List.mem_flatMap]
          refine ⟨ys (Fin.last r), hys (Fin.last r), List.mem_map.mpr ?_⟩
          refine ⟨fun i => ys i.castSucc, hT _ (fun i => hys i.castSucc), ?_⟩
          funext i
          refine Fin.lastCases (by simp) (fun j => by simp) i
      exact hgen k B
    rcases htuples with ⟨T, hT⟩
    classical
    let coverFor : (Fin k → M.Dom) → List M.Dom := fun ys =>
      if h : Sat M (atMostN B0.length φ) ys then
        Classical.choose (list_of_sat_atMostN M B0.length φ ys h)
      else []
    let Btotal : List M.Dom := T.flatMap coverFor
    refine ⟨Mtot, Φ, cAll, Btotal, hcAll, ?_, ?_⟩
    · rw [sat_exN]
      refine ⟨a, ⟨?_, ?_⟩, ?_⟩
      · rw [sat_renameForm]
        convert hsat using 1
        funext j; rcases j with ⟨j, hr⟩
        cases j with
        | zero => simp [envAppend, envCons]; rfl
        | succ r => simp [envAppend, envCons, Nat.lt_of_succ_lt_succ hr]
      · rw [sat_renameForm]
        convert sat_atMostN_of_list M φ a B0 hfin0 using 1
        funext r; simp [envAppend, r.isLt]
      · rw [sat_bigAnd M hne]
        intro i
        rw [sat_renameForm]
        convert hψsat i using 1
        funext j; rcases j with ⟨j, hr⟩
        cases j with
        | zero => simp [envAppend, envCons, i.isLt]
        | succ r =>
          have h1 : ¬ (k + 1 + (offset i.val + r) < k) := by omega
          have hsub : k + 1 + (offset i.val + r) - k = (offset i.val + r) + 1 := by omega
          simp only [envAppend, h1, ↓reduceDIte, hsub, envCons]
          exact hcAll_eq i ⟨r, Nat.lt_of_succ_lt_succ hr⟩
    · intro z hz
      rw [sat_exN] at hz
      rcases hz with ⟨ys, ⟨hφz, hbd⟩, hψz⟩
      rw [sat_bigAnd M hne] at hψz
      have hys_mem : ys ∈ T := by
        apply hT
        intro i
        apply hψfin i (ys i)
        have hi := hψz i
        rw [sat_renameForm] at hi
        convert hi using 1
        funext j; rcases j with ⟨j, hr⟩
        cases j with
        | zero => simp [envAppend, envCons, i.isLt]
        | succ r =>
          have h1 : ¬ (k + 1 + (offset i.val + r) < k) := by omega
          have hsub : k + 1 + (offset i.val + r) - k = (offset i.val + r) + 1 := by omega
          simp only [envAppend, h1, ↓reduceDIte, hsub, envCons]
          exact (hcAll_eq i ⟨r, Nat.lt_of_succ_lt_succ hr⟩).symm
      have hbd' : Sat M (atMostN B0.length φ) ys := by
        rw [sat_renameForm] at hbd
        convert hbd using 1
        funext r; simp [envAppend, r.isLt]
      have hφz' : Sat M φ (envCons z ys) := by
        rw [sat_renameForm] at hφz
        convert hφz using 1
        funext j; rcases j with ⟨j, hr⟩
        cases j with
        | zero => simp [envAppend, envCons]; rfl
        | succ r => simp [envAppend, envCons, Nat.lt_of_succ_lt_succ hr]
      rw [List.mem_flatMap]
      refine ⟨ys, hys_mem, ?_⟩
      dsimp only [coverFor]
      rw [dif_pos hbd']
      exact Classical.choose_spec (list_of_sat_atMostN M B0.length φ ys hbd') z hφz'
  · exact inAcl_mono (fun y hy => inDcl_subset_inAcl M A y (subset_inDcl M A y hy))

/-! ### Part 3: Elementary substructures are algebraically closed -/

private lemma part3 (L : Lang) (M : Struct L) (S : M.Dom → Prop)
    (hElem : ElemSub M S) (x : M.Dom) : InAcl M S x ↔ S x := by
  constructor
  · intro hx
    by_contra hxS
    rcases hx with ⟨k, φ, a, B, ha, hsat, hfin⟩
    have hTV := (part1 L M S).mp hElem
    have hne : Nonempty M.Dom := ⟨x⟩
    classical
    let B' : List M.Dom := B.filter (fun y => decide (S y))
    let m := B'.length
    let envAll : Fin (k + m) → M.Dom := fun i =>
      if h : i.val < k then a ⟨i.val, h⟩
      else B'.get ⟨i.val - k, by omega⟩
    have henvAll : ∀ i, S (envAll i) := by
      intro i
      dsimp only [envAll]
      split
      · exact ha _
      · have hmem : B'.get ⟨i.val - k, by omega⟩ ∈ B' := List.get_mem B' _
        have hfilt := (List.mem_filter.mp hmem).2
        simpa using hfilt
    let φ' : Formula L ((k + m) + 1) :=
      renameForm (fun j =>
        match j with
        | ⟨0, _⟩ => ⟨0, Nat.succ_pos _⟩
        | ⟨r + 1, hr⟩ => ⟨r + 1, by omega⟩) φ
    let neqs : Fin m → Formula L ((k + m) + 1) := fun j =>
      Formula.not (Formula.eq
        (Term.var ⟨0, Nat.succ_pos _⟩)
        (Term.var ⟨k + j.val + 1, by omega⟩))
    let ψ : Formula L ((k + m) + 1) := Formula.and φ' (bigAnd m neqs)
    have hx_sat : Sat M ψ (envCons x envAll) := by
      constructor
      · rw [sat_renameForm]
        convert hsat using 1
        funext j; rcases j with ⟨⟨_ | r⟩, hr⟩
        · rfl
        · simp [envCons, envAll, Nat.lt_of_succ_lt_succ hr]
      · rw [sat_bigAnd M hne]
        intro j
        simp only [neqs, Sat, evalTerm, envCons, envAll, show ¬ (k + j.val < k) by omega, ↓reduceDIte]
        intro heq
        have hmem : B'.get ⟨k + j.val - k, by omega⟩ ∈ B' := List.get_mem B' _
        have hS : S (B'.get ⟨k + j.val - k, by omega⟩) := by
          simpa using (List.mem_filter.mp hmem).2
        exact hxS (heq ▸ hS)
    rcases hTV.2 ψ envAll henvAll ⟨x, hx_sat⟩ with ⟨y, hyS, hy_sat⟩
    rcases hy_sat with ⟨hyφ, hyneq⟩
    have hyφ' : Sat M φ (envCons y a) := by
      rw [sat_renameForm] at hyφ
      convert hyφ using 1
      funext j; rcases j with ⟨⟨_ | r⟩, hr⟩
      · rfl
      · simp [envCons, envAll, Nat.lt_of_succ_lt_succ hr]
    have hyB' : y ∈ B' := List.mem_filter.mpr ⟨hfin y hyφ', by simpa using hyS⟩
    rcases List.mem_iff_get.mp hyB' with ⟨j, hj⟩
    rw [sat_bigAnd M hne] at hyneq
    have hcontra := hyneq j
    simp only [neqs, Sat, evalTerm, envCons, envAll, show ¬ (k + j.val < k) by omega, ↓reduceDIte] at hcontra
    apply hcontra
    convert hj.symm using 2
    ext; dsimp only; omega
  · intro hx
    exact inDcl_subset_inAcl M S x (subset_inDcl M S x hx)

/-! ### Part 4: Automorphism invariance of `InDcl` -/

private lemma sat_aut {L : Lang} (M : Struct L) (σ : Aut M) :
    ∀ {n : Nat} (φ : Formula L n) (env : Fin n → M.Dom),
      Sat M φ (fun i => σ.toFun (env i)) ↔ Sat M φ env
  | _, Formula.eq t1 t2, env => by
    have hev : ∀ t : Term L _, evalTerm M (fun i => σ.toFun (env i)) t = σ.toFun (evalTerm M env t) := by
      intro t; cases t with
      | var _ => rfl
      | const c => exact (σ.map_const c).symm
    simp only [Sat, hev]
    constructor
    · intro h; have := congr_arg σ.invFun h; rwa [σ.left_inv, σ.left_inv] at this
    · intro h; rw [h]
  | _, Formula.rel r ts, env => by
    have hev : ∀ t : Term L _, evalTerm M (fun i => σ.toFun (env i)) t = σ.toFun (evalTerm M env t) := by
      intro t; cases t with
      | var _ => rfl
      | const c => exact (σ.map_const c).symm
    simp only [Sat, hev, σ.map_rel]
  | _, Formula.not φ, env => by
    simp only [Sat, sat_aut M σ φ env]
  | _, Formula.and φ ψ, env => by
    simp only [Sat, sat_aut M σ φ env, sat_aut M σ ψ env]
  | _, Formula.ex φ, env => by
    simp only [Sat]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨σ.invFun x, (sat_aut M σ φ _).mp ?_⟩
      convert hx using 1
      funext i; rcases i with ⟨⟨_ | j⟩, hj⟩
      · simp [envCons, σ.right_inv]
      · rfl
    · rintro ⟨x, hx⟩
      refine ⟨σ.toFun x, ?_⟩
      have h := (sat_aut M σ φ (envCons x env)).mpr hx
      convert h using 1
      funext i; rcases i with ⟨⟨_ | j⟩, hj⟩ <;> rfl

private lemma part4 (L : Lang) (M : Struct L) (A : M.Dom → Prop) (σ : Aut M)
    (hfix : ∀ a, A a → σ.toFun a = a) (b : M.Dom) (hb : InDcl M A b) :
    σ.toFun b = b := by
  rcases hb with ⟨k, φ, a, ha, hsat, huniq⟩
  apply huniq (σ.toFun b)
  have h := (sat_aut M σ φ (envCons b a)).mpr hsat
  convert h using 1
  funext i; rcases i with ⟨⟨_ | j⟩, hj⟩
  · rfl
  · simp [envCons, hfix _ (ha _)]

/-! ### Parts 5 & 6: Skolemization vs Property `(*)` -/

private lemma part5 (L : Lang) (M : Struct L) (hSk : HasSkolem M) :
    HasAlgSkolem M ∧ ∀ A x, InDcl M A x ↔ InAcl M A x := by
  have heq : ∀ A x, InDcl M A x ↔ InAcl M A x := by
    intro A x
    constructor
    · exact inDcl_subset_inAcl M A x
    · intro hx
      have h1 : InAcl M (InDcl M A) x := inAcl_mono (subset_inDcl M A) hx
      exact (part3 L M (InDcl M A) (hSk A) x).mp h1
  refine ⟨fun A => ?_, heq⟩
  have hfun : InAcl M A = InDcl M A := funext (fun x => propext (heq A x).symm)
  rw [hfun]
  exact hSk A

private lemma part6 (L : Lang) (M : Struct L) :
    HasAlgSkolem M ↔
      ∀ A : M.Dom → Prop,
        ElemSub M (InAcl M A) ∧
        ∀ N : M.Dom → Prop, ElemSub M N → (∀ a, A a → N a) → ∀ x, InAcl M A x → N x := by
  constructor
  · intro hAS A
    refine ⟨hAS A, fun N hElem hAN x hx => ?_⟩
    exact (part3 L M N hElem x).mp (inAcl_mono hAN hx)
  · intro h A
    exact (h A).1

/-! ### Parts 7 & 8: Strongly Minimal Algebraic-Skolemization Theorem -/

private lemma part7 (L : Lang) (M : Struct L)
    (hSM : IsStronglyMinimal M) (hInf : IsInfinite (InAcl M (fun _ => False))) :
    HasAlgSkolem M := by
  intro A
  rw [part1]
  refine ⟨fun c => ?_, fun {n} φ env henv ⟨x, hx⟩ => ?_⟩
  · apply inDcl_subset_inAcl
    exact ⟨0, Formula.eq (Term.var ⟨0, Nat.succ_pos 0⟩) (Term.const c), Fin.elim0,
      fun i => Fin.elim0 i, rfl, fun _ h => h⟩
  · rcases hSM.2 φ env with ⟨B, hfin⟩ | ⟨B, hcofin⟩
    · refine ⟨x, ?_, hx⟩
      rw [← inAcl_idemp M A x]
      exact ⟨n, φ, env, B, henv, hx, hfin⟩
    · rcases hInf B with ⟨y, hy0, hyB⟩
      have hysat : Sat M φ (envCons y env) := by
        by_contra hnot
        exact hyB (hcofin y hnot)
      exact ⟨y, inAcl_mono (fun _ h => False.elim h) hy0, hysat⟩

/-- Translate a formula in `expandLang L` to a formula in `L` by replacing new constants
    with extra free variables. -/
private def collectConstsTerm {L : Lang} {n : Nat} : Term (expandLang L) n → List Nat
  | Term.var _ => []
  | Term.const (Sum.inl _) => []
  | Term.const (Sum.inr k) => [k]

private def collectConstsForm {L : Lang} : ∀ {n : Nat}, Formula (expandLang L) n → List Nat
  | _, Formula.eq t1 t2 => collectConstsTerm t1 ++ collectConstsTerm t2
  | _, Formula.rel _ ts => (List.finRange _).flatMap (fun i => collectConstsTerm (ts i))
  | _, Formula.not φ => collectConstsForm φ
  | _, Formula.and φ ψ => collectConstsForm φ ++ collectConstsForm ψ
  | _, Formula.ex φ => collectConstsForm φ

private def idxOf (cs : List Nat) (k : Nat) : Nat :=
  match cs with
  | [] => 0
  | a :: rest => if a = k then 0 else idxOf rest k + 1

private lemma idxOf_lt {cs : List Nat} {k : Nat} (h : k ∈ cs) : idxOf cs k < cs.length := by
  induction cs with
  | nil => simp at h
  | cons a rest ih =>
    simp only [idxOf, List.length_cons]
    rcases List.mem_cons.mp h with rfl | hrest
    · simp
    · split
      · omega
      · have := ih hrest; omega

private lemma get_idxOf {cs : List Nat} {k : Nat} (h : k ∈ cs) :
    cs.get ⟨idxOf cs k, idxOf_lt h⟩ = k := by
  induction cs with
  | nil => simp at h
  | cons a rest ih =>
    simp only [idxOf]
    by_cases hak : a = k
    · subst hak; simp
    · simp only [hak, ↓reduceIte]
      have hrest : k ∈ rest := by
        rcases List.mem_cons.mp h with rfl | h'
        · exact absurd rfl hak
        · exact h'
      exact ih hrest

private def transTerm' {L : Lang} (cs : List Nat) {n : Nat} :
    (t : Term (expandLang L) n) → (∀ k ∈ collectConstsTerm t, k ∈ cs) → Term L (n + cs.length)
  | Term.var i, _ => Term.var ⟨i.val, by omega⟩
  | Term.const (Sum.inl k), _ => Term.const k
  | Term.const (Sum.inr k), h =>
    Term.var ⟨n + idxOf cs k, by
      have hk : k ∈ cs := h k (List.mem_cons_self ..)
      have := idxOf_lt hk; omega⟩

private def transForm {L : Lang} (cs : List Nat) :
    ∀ {n : Nat} (φ : Formula (expandLang L) n),
      (∀ k ∈ collectConstsForm φ, k ∈ cs) → Formula L (n + cs.length)
  | _, Formula.eq t1 t2, h =>
    Formula.eq
      (transTerm' cs t1 (fun k hk => h k (List.mem_append_left _ hk)))
      (transTerm' cs t2 (fun k hk => h k (List.mem_append_right _ hk)))
  | _, Formula.rel r ts, h =>
    Formula.rel r (fun i => transTerm' cs (ts i) (fun k hk =>
      h k (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hk⟩)))
  | _, Formula.not φ, h => Formula.not (transForm cs φ h)
  | _, Formula.and φ ψ, h =>
    Formula.and
      (transForm cs φ (fun k hk => h k (List.mem_append_left _ hk)))
      (transForm cs ψ (fun k hk => h k (List.mem_append_right _ hk)))
  | n, Formula.ex φ, h =>
    Formula.ex (renameForm (fun i => ⟨i.val, by omega⟩) (transForm cs φ h))

private lemma evalTerm_transTerm' {L : Lang} (M : Struct L) (c : Nat → M.Dom)
    (cs : List Nat) {n : Nat} (env : Fin n → M.Dom)
    (t : Term (expandLang L) n) (h : ∀ k ∈ collectConstsTerm t, k ∈ cs) :
    evalTerm M (envAppend env (fun j => c (cs.get j))) (transTerm' cs t h) =
    evalTerm (expandStruct M c) env t := by
  cases t with
  | var i => simp [transTerm', evalTerm, envAppend, i.isLt]
  | const s =>
    cases s with
    | inl k => rfl
    | inr k =>
      have hk : k ∈ cs := h k (List.mem_cons_self ..)
      have hnot : ¬ (n + idxOf cs k < n) := by omega
      simp only [transTerm', evalTerm, envAppend, hnot, ↓reduceDIte, expandStruct]
      congr 1
      have hsub : n + idxOf cs k - n = idxOf cs k := by omega
      convert get_idxOf hk using 2
      ext; exact hsub

private lemma sat_transForm {L : Lang} (M : Struct L) (c : Nat → M.Dom)
    (cs : List Nat) :
    ∀ {n : Nat} (φ : Formula (expandLang L) n) (h : ∀ k ∈ collectConstsForm φ, k ∈ cs)
      (env : Fin n → M.Dom),
      Sat M (transForm cs φ h) (envAppend env (fun j => c (cs.get j))) ↔
      Sat (expandStruct M c) φ env
  | _, Formula.eq t1 t2, h, env => by
    simp only [transForm, Sat, evalTerm_transTerm']; rfl
  | _, Formula.rel r ts, h, env => by
    simp only [transForm, Sat, expandStruct, evalTerm_transTerm']
  | _, Formula.not φ, h, env => by
    simp only [transForm, Sat, sat_transForm M c cs φ h env]
  | _, Formula.and φ ψ, h, env => by
    simp only [transForm, Sat, sat_transForm M c cs φ _ env, sat_transForm M c cs ψ _ env]
  | n, Formula.ex φ, h, env => by
    simp only [transForm, Sat]
    constructor <;> rintro ⟨x, hx⟩ <;> refine ⟨x, ?_⟩
    · rw [sat_renameForm] at hx
      apply (sat_transForm M c cs φ h (envCons x env)).mp
      convert hx using 1
      funext i
      rcases i with ⟨i, hj⟩
      cases i with
      | zero => simp [envAppend, envCons]
      | succ j =>
        by_cases hjn : j < n
        · simp [envAppend, envCons, hjn, show j + 1 < n + 1 by omega]
        · have h1 : ¬ (j + 1 < n + 1) := by omega
          simp only [envAppend, hjn, h1, ↓reduceDIte, envCons]
          congr 2; ext; dsimp only; omega
    · rw [sat_renameForm]
      have hx' := (sat_transForm M c cs φ h (envCons x env)).mpr hx
      convert hx' using 1
      funext i
      rcases i with ⟨i, hj⟩
      cases i with
      | zero => simp [envAppend, envCons]; rfl
      | succ j =>
        by_cases hjn : j < n
        · simp [envAppend, envCons, hjn, show j + 1 < n + 1 by omega]
        · have h1 : ¬ (j + 1 < n + 1) := by omega
          simp only [envAppend, hjn, h1, ↓reduceDIte, envCons]
          congr 2; ext; dsimp only; omega

private lemma part8 (L : Lang) (M : Struct L) (c : Nat → M.Dom)
    (hSM : IsStronglyMinimal M) (hinj : ∀ i j, c i = c j → i = j) :
    IsStronglyMinimal (expandStruct M c) ∧ HasAlgSkolem (expandStruct M c) := by
  have hSM' : IsStronglyMinimal (expandStruct M c) := by
    refine ⟨hSM.1, fun {k} φ a => ?_⟩
    let cs := collectConstsForm φ
    let φL : Formula L ((k + cs.length) + 1) :=
      renameForm (fun i =>
        match i with
        | ⟨0, _⟩ => ⟨0, Nat.succ_pos _⟩
        | ⟨j + 1, hj⟩ => ⟨j + 1, by omega⟩) (transForm cs φ (fun _ h => h))
    let aL : Fin (k + cs.length) → M.Dom := envAppend a (fun j => c (cs.get j))
    have heqv : ∀ x : M.Dom, Sat (expandStruct M c) φ (envCons x a) ↔ Sat M φL (envCons x aL) := by
      intro x
      refine (sat_transForm M c cs φ (fun _ h => h) (envCons x a)).symm.trans ?_
      rw [sat_renameForm]
      have hfun : (envAppend (envCons x a) (fun j => c (cs.get j))) =
          (fun i => envCons x aL (match i with
            | ⟨0, _⟩ => ⟨0, Nat.succ_pos _⟩
            | ⟨j + 1, hj⟩ => ⟨j + 1, by omega⟩)) := by
        funext i
        rcases i with ⟨i, hj⟩
        cases i with
        | zero => simp [envAppend, envCons]
        | succ j =>
          by_cases hjk : j < k
          · simp [envAppend, envCons, aL, hjk, show j + 1 < k + 1 by omega]; rfl
          · have h1 : ¬ (j + 1 < k + 1) := by omega
            simp only [envAppend, envCons, aL, hjk, h1, ↓reduceDIte]
            congr 2; ext; dsimp only; omega
      rw [hfun]
    rcases hSM.2 φL aL with ⟨B, hfin⟩ | ⟨B, hcofin⟩
    · exact Or.inl ⟨B, fun x hx => hfin x ((heqv x).mp hx)⟩
    · exact Or.inr ⟨B, fun x hx => hcofin x (fun h => hx ((heqv x).mpr h))⟩
  have hInf : IsInfinite (InAcl (expandStruct M c) (fun _ => False)) := by
    intro B
    -- Pick n : Nat such that c n ∉ B (by pigeonhole on Fin (B.length + 1))
    have hex : ∃ n : Nat, c n ∉ B := by
      by_contra hall
      push Not at hall
      classical
      let f : Fin (B.length + 1) → M.Dom := fun i => c i.val
      have hsub : (Finset.univ.image f) ⊆ B.toFinset := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact List.mem_toFinset.mpr (hall i.val)
      have hcard : (Finset.univ.image f).card ≤ B.toFinset.card := Finset.card_le_card hsub
      have hinj' : Function.Injective f := fun i j hij => Fin.ext (hinj i.val j.val hij)
      rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin] at hcard
      have hle : B.toFinset.card ≤ B.length := List.toFinset_card_le B
      omega
    rcases hex with ⟨n, hnB⟩
    refine ⟨c n, ?_, hnB⟩
    apply inDcl_subset_inAcl
    exact ⟨0, Formula.eq (Term.var ⟨0, Nat.succ_pos 0⟩) (Term.const (Sum.inr n)), Fin.elim0,
      fun i => Fin.elim0 i, rfl, fun _ h => h⟩
  exact ⟨hSM', part7 (expandLang L) (expandStruct M c) hSM' hInf⟩

/-! ### Part 9: Pure infinite equality `(ℕ, =)` -/

private abbrev emptyLang : Lang where
  Rel _ := Empty
  Const := Empty

private abbrev natEqStruct : Struct emptyLang where
  Dom := Nat
  relInterp r _ := Empty.elim r
  constInterp c := Empty.elim c

private def swapAut (x y : Nat) : Aut natEqStruct where
  toFun := Equiv.swap x y
  invFun := Equiv.swap x y
  left_inv := Equiv.swap_apply_self x y
  right_inv := Equiv.swap_apply_self x y
  map_const c := Empty.elim c
  map_rel r _ := Empty.elim r

private lemma nat_le_foldr_max : ∀ (L : List Nat) (x : Nat), x ∈ L → x ≤ L.foldr max 0
  | [], _, hx => by simp at hx
  | u :: rest, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact le_max_left _ _
    · exact le_trans (nat_le_foldr_max rest x hrest) (le_max_right _ _)

private lemma part9 :
    ∃ (L : Lang) (M : Struct L) (c : Nat → M.Dom),
      IsStronglyMinimal M ∧
      ¬ HasAlgSkolem M ∧
      IsStronglyMinimal (expandStruct M c) ∧
      HasAlgSkolem (expandStruct M c) := by
  have hSM : IsStronglyMinimal natEqStruct := by
    refine ⟨fun B => ?_, fun {k} φ a => ?_⟩
    · refine ⟨B.foldr max 0 + 1, trivial, fun hmem => ?_⟩
      have := nat_le_foldr_max B _ hmem; omega
    · let P : List Nat := (List.finRange k).map a
      let y0 : Nat := P.foldr max 0 + 1
      have hy0_not : y0 ∉ P := fun hmem => by
        have := nat_le_foldr_max P _ hmem; omega
      have hswap_eq : ∀ x, x ∉ P →
          (Sat natEqStruct φ (envCons x a) ↔ Sat natEqStruct φ (envCons y0 a)) := by
        intro x hx
        have h := sat_aut natEqStruct (swapAut x y0) φ (envCons x a)
        have hfun : (fun i => (swapAut x y0).toFun (envCons x a i)) = envCons y0 a := by
          funext i
          rcases i with ⟨i, hj⟩
          cases i with
          | zero => simp [envCons, swapAut]
          | succ j =>
            have haj_ne_x : a ⟨j, Nat.lt_of_succ_lt_succ hj⟩ ≠ x := fun heq =>
              hx (List.mem_map.mpr ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, List.mem_finRange _, heq⟩)
            have haj_ne_y0 : a ⟨j, Nat.lt_of_succ_lt_succ hj⟩ ≠ y0 := fun heq =>
              hy0_not (List.mem_map.mpr ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, List.mem_finRange _, heq⟩)
            simp [envCons, swapAut, Equiv.swap_apply_of_ne_of_ne haj_ne_x haj_ne_y0]
        rw [hfun] at h
        exact h.symm
      by_cases hy0 : Sat natEqStruct φ (envCons y0 a)
      · exact Or.inr ⟨P, fun x hnot => by
          by_contra hxP; exact hnot ((hswap_eq x hxP).mpr hy0)⟩
      · exact Or.inl ⟨P, fun x hsat => by
          by_contra hxP; exact hy0 ((hswap_eq x hxP).mp hsat)⟩
  have hNoAS : ¬ HasAlgSkolem natEqStruct := by
    intro hAS
    have hTV := (part1 emptyLang natEqStruct (InAcl natEqStruct (fun _ => False))).mp (hAS (fun _ => False))
    have hEmpty : ∀ b : Nat, ¬ InAcl natEqStruct (fun _ => False) b := by
      rintro b ⟨k, φ, a, B, ha, hsat, hfin⟩
      let y : Nat := B.foldr max 0 + 1
      have hy_not : y ∉ B := fun hmem => by
        have := nat_le_foldr_max B _ hmem; omega
      have hysat : Sat natEqStruct φ (envCons y a) := by
        have h := (sat_aut natEqStruct (swapAut b y) φ (envCons b a)).mpr hsat
        have hfun : (fun i => (swapAut b y).toFun (envCons b a i)) = envCons y a := by
          funext i
          rcases i with ⟨i, hj⟩
          cases i with
          | zero => simp [envCons, swapAut]
          | succ j => exact False.elim (ha ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
        rwa [hfun] at h
      exact hy_not (hfin y hysat)
    have hwit := hTV.2 (Formula.eq (Term.var ⟨0, Nat.succ_pos 0⟩) (Term.var ⟨0, Nat.succ_pos 0⟩))
      Fin.elim0 (fun i => Fin.elim0 i) ⟨(0 : Nat), rfl⟩
    rcases hwit with ⟨x, hx, _⟩
    exact hEmpty x hx
  have h8 := part8 emptyLang natEqStruct id hSM (fun _ _ h => h)
  exact ⟨emptyLang, natEqStruct, id, hSM, hNoAS, h8.1, h8.2⟩

/-! ### Part 10: Paired-universe `(ℕ, {P_n})` separating `HasAlgSkolem` from `HasSkolem` -/

private abbrev pairLang : Lang where
  Rel k := match k with | 1 => Nat | _ => Empty
  Const := Empty

private abbrev pairStruct : Struct pairLang where
  Dom := Nat
  relInterp {k} r v :=
    match k, r, v with
    | 1, n, v => v ⟨0, Nat.zero_lt_one⟩ = 2 * n ∨ v ⟨0, Nat.zero_lt_one⟩ = 2 * n + 1
    | 0, r, _ => Empty.elim r
    | _ + 2, r, _ => Empty.elim r
  constInterp c := Empty.elim c

private def flipNat (x : Nat) : Nat :=
  if x % 2 = 0 then x + 1 else x - 1

private lemma flipNat_flipNat (x : Nat) : flipNat (flipNat x) = x := by
  unfold flipNat
  by_cases h : x % 2 = 0
  · simp [h, show (x + 1) % 2 ≠ 0 by omega]
  · simp [h, show (x - 1) % 2 = 0 by omega]; omega

private lemma flipNat_ne (x : Nat) : flipNat x ≠ x := by
  unfold flipNat
  by_cases h : x % 2 = 0
  · simp [h]
  · simp [h]; omega

private lemma flipNat_pair_iff (m n : Nat) :
    (flipNat m = 2 * n ∨ flipNat m = 2 * n + 1) ↔ (m = 2 * n ∨ m = 2 * n + 1) := by
  unfold flipNat
  by_cases h : m % 2 = 0
  · simp only [h, ↓reduceIte]
    constructor
    · rintro (h1 | h1)
      · omega
      · left; omega
    · rintro (h1 | h1)
      · right; omega
      · omega
  · simp only [h, ↓reduceIte]
    constructor
    · rintro (h1 | h1)
      · right; omega
      · omega
    · rintro (h1 | h1)
      · omega
      · left; omega

private def flipAut : Aut pairStruct where
  toFun := flipNat
  invFun := flipNat
  left_inv := flipNat_flipNat
  right_inv := flipNat_flipNat
  map_const c := Empty.elim c
  map_rel {k} r v := by
    match k, r, v with
    | 1, n, v => exact flipNat_pair_iff (v ⟨0, Nat.zero_lt_one⟩) n
    | 0, r, _ => exact Empty.elim r
    | _ + 2, r, _ => exact Empty.elim r

private lemma part10 :
    ∃ (L : Lang) (M : Struct L), HasAlgSkolem M ∧ ¬ HasSkolem M := by
  refine ⟨pairLang, pairStruct, ?_, ?_⟩
  · intro A
    rw [part1]
    have hall : ∀ x : Nat, InAcl pairStruct A x := by
      intro x
      refine ⟨0, Formula.rel (k := 1) (x / 2) (fun _ => Term.var ⟨0, Nat.succ_pos 0⟩),
        Fin.elim0, [2 * (x / 2), 2 * (x / 2) + 1], fun i => Fin.elim0 i, ?_, ?_⟩
      · simp only [Sat, evalTerm, envCons]
        omega
      · intro y hy
        simp only [Sat, evalTerm, envCons] at hy
        rcases hy with h | h <;> simp [h]
    exact ⟨fun c => Empty.elim c, fun _ _ _ ⟨x, hx⟩ => ⟨x, hall x, hx⟩⟩
  · intro hSk
    have hTV := (part1 pairLang pairStruct (InDcl pairStruct (fun _ => False))).mp (hSk (fun _ => False))
    have hEmpty : ∀ b : Nat, ¬ InDcl pairStruct (fun _ => False) b := by
      intro b hb
      have hfix := part4 pairLang pairStruct (fun _ => False) flipAut (fun _ h => False.elim h) b hb
      exact flipNat_ne b hfix
    have hwit := hTV.2 (Formula.eq (Term.var ⟨0, Nat.succ_pos 0⟩) (Term.var ⟨0, Nat.succ_pos 0⟩))
      Fin.elim0 (fun i => Fin.elim0 i) ⟨0, rfl⟩
    rcases hwit with ⟨x, hx, _⟩
    exact hEmpty x hx

end OMA.S_mo_331068

theorem OMA.solution : type_of% @OMA.S_mo_331068.main :=
  ⟨OMA.S_mo_331068.part1,
   fun _ M A =>
     ⟨OMA.S_mo_331068.subset_inDcl M A,
      OMA.S_mo_331068.inDcl_subset_inAcl M A,
      OMA.S_mo_331068.inDcl_idemp M A,
      OMA.S_mo_331068.inAcl_idemp M A⟩,
   OMA.S_mo_331068.part3,
   OMA.S_mo_331068.part4,
   OMA.S_mo_331068.part5,
   OMA.S_mo_331068.part6,
   OMA.S_mo_331068.part7,
   OMA.S_mo_331068.part8,
   OMA.S_mo_331068.part9,
   OMA.S_mo_331068.part10⟩
