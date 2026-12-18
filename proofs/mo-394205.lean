import OMAStatements.S_mo_394205

namespace OMA.P_mo_394205

open OMA.S_mo_394205

-- ============================================================================
-- Formula Helpers: Reindexing, Connectives, Isomorphism Invariance
-- ============================================================================

private def liftRen {m n : Nat} (g : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  fun i => if h : i.val < m then ⟨(g ⟨i.val, h⟩).val, Nat.lt_succ_of_lt (g ⟨i.val, h⟩).isLt⟩
           else ⟨n, Nat.lt_succ_self n⟩

private def reindexForm {Sg : RelSig} : {m n : Nat} → (Fin m → Fin n) → Form Sg m → Form Sg n
  | _, _, g, Form.eq i j => Form.eq (g i) (g j)
  | _, _, g, Form.rel r args => Form.rel r (fun k => g (args k))
  | _, _, _, Form.bot => Form.bot
  | _, _, g, Form.imp φ ψ => Form.imp (reindexForm g φ) (reindexForm g ψ)
  | _, _, g, Form.ex φ => Form.ex (reindexForm (liftRen g) φ)

private lemma evalForm_reindex {Sg : RelSig} (M : RelStruct Sg) :
    ∀ {m n : Nat} (g : Fin m → Fin n) (φ : Form Sg m) (v : Fin n → M.Carrier),
      evalForm M (reindexForm g φ) v ↔ evalForm M φ (fun i => v (g i))
  | _, _, _, Form.eq _ _, _ => Iff.rfl
  | _, _, _, Form.rel _ _, _ => Iff.rfl
  | _, _, _, Form.bot, _ => Iff.rfl
  | _, _, g, Form.imp φ ψ, v => by
    simp only [reindexForm, evalForm]
    rw [evalForm_reindex M g φ v, evalForm_reindex M g ψ v]
  | m, _, g, Form.ex φ, v => by
    simp only [reindexForm, evalForm]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      have h := (evalForm_reindex M (liftRen g) φ (snocVal v a)).mp ha
      have hfun : (fun i => snocVal v a (liftRen g i)) = snocVal (fun i => v (g i)) a := by
        funext i
        unfold snocVal liftRen
        by_cases hi : i.val < m
        · simp only [hi, ↓reduceDIte, Fin.isLt]
        · simp only [hi, ↓reduceDIte, Nat.lt_irrefl]
      rwa [hfun] at h
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      apply (evalForm_reindex M (liftRen g) φ (snocVal v a)).mpr
      have hfun : (fun i => snocVal v a (liftRen g i)) = snocVal (fun i => v (g i)) a := by
        funext i
        unfold snocVal liftRen
        by_cases hi : i.val < m
        · simp only [hi, ↓reduceDIte, Fin.isLt]
        · simp only [hi, ↓reduceDIte, Nat.lt_irrefl]
      rwa [hfun]

private lemma evalForm_iso {Sg : RelSig} {M N : RelStruct Sg} (e : StructIso M N) :
    ∀ {n : Nat} (φ : Form Sg n) (v : Fin n → M.Carrier),
      evalForm M φ v ↔ evalForm N φ (fun i => e.toFun (v i))
  | _, Form.eq i j, v => by
    simp only [evalForm]
    constructor
    · intro h; rw [h]
    · intro h; have := congrArg e.invFun h; rwa [e.left_inv, e.left_inv] at this
  | _, Form.rel r args, v => e.map_rel r (fun k => v (args k))
  | _, Form.bot, _ => Iff.rfl
  | _, Form.imp φ ψ, v => by
    simp only [evalForm]
    rw [evalForm_iso e φ v, evalForm_iso e ψ v]
  | _, Form.ex φ, v => by
    simp only [evalForm]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨e.toFun a, ?_⟩
      have h := (evalForm_iso e φ (snocVal v a)).mp ha
      have hfun : (fun i => e.toFun (snocVal v a i)) = snocVal (fun i => e.toFun (v i)) (e.toFun a) := by
        funext i; unfold snocVal; split <;> rfl
      rwa [hfun] at h
    · rintro ⟨b, hb⟩
      refine ⟨e.invFun b, ?_⟩
      apply (evalForm_iso e φ (snocVal v (e.invFun b))).mpr
      have hfun : (fun i => e.toFun (snocVal v (e.invFun b) i)) = snocVal (fun i => e.toFun (v i)) b := by
        funext i; unfold snocVal; split
        · rfl
        · exact e.right_inv b
      rwa [hfun]

private def fNot {Sg : RelSig} {n : Nat} (φ : Form Sg n) : Form Sg n :=
  Form.imp φ Form.bot

private def fTop {Sg : RelSig} {n : Nat} : Form Sg n :=
  fNot Form.bot

private def fOr {Sg : RelSig} {n : Nat} (φ ψ : Form Sg n) : Form Sg n :=
  Form.imp (fNot φ) ψ

private def fAnd {Sg : RelSig} {n : Nat} (φ ψ : Form Sg n) : Form Sg n :=
  fNot (Form.imp φ (fNot ψ))

private lemma eval_fNot {Sg : RelSig} (M : RelStruct Sg) {n : Nat} (φ : Form Sg n) (v : Fin n → M.Carrier) :
    evalForm M (fNot φ) v ↔ ¬ evalForm M φ v := Iff.rfl

private lemma eval_fTop {Sg : RelSig} (M : RelStruct Sg) {n : Nat} (v : Fin n → M.Carrier) :
    evalForm M (fTop : Form Sg n) v ↔ True := by
  unfold fTop fNot evalForm; exact ⟨fun _ => trivial, fun _ h => h⟩

private lemma eval_fOr {Sg : RelSig} (M : RelStruct Sg) {n : Nat} (φ ψ : Form Sg n) (v : Fin n → M.Carrier) :
    evalForm M (fOr φ ψ) v ↔ evalForm M φ v ∨ evalForm M ψ v := by
  dsimp only [fOr, fNot, evalForm]
  constructor
  · intro h
    by_cases hφ : evalForm M φ v
    · exact Or.inl hφ
    · exact Or.inr (h hφ)
  · rintro (hφ | hψ) hnot
    · exact False.elim (hnot hφ)
    · exact hψ

private lemma eval_fAnd {Sg : RelSig} (M : RelStruct Sg) {n : Nat} (φ ψ : Form Sg n) (v : Fin n → M.Carrier) :
    evalForm M (fAnd φ ψ) v ↔ evalForm M φ v ∧ evalForm M ψ v := by
  dsimp only [fAnd, fNot, evalForm]
  constructor
  · intro h
    constructor
    · by_cases hφ : evalForm M φ v
      · exact hφ
      · exact False.elim (h (fun h1 => False.elim (hφ h1)))
    · by_cases hψ : evalForm M ψ v
      · exact hψ
      · exact False.elim (h (fun _ => hψ))
  · rintro ⟨hφ, hψ⟩ h
    exact h hφ hψ

-- ============================================================================
-- Part 1: Structural Properties
-- ============================================================================

private lemma traceDefines_imp_wtiParam {SgM SgN : RelSig} (M : RelStruct SgM) (N : RelStruct SgN)
    (h : TraceDefines M N) : WeaklyTraceInterpretsParam M N := by
  rcases h with ⟨n, hn, f, hfinj, hdef⟩
  refine ⟨n, hn, f, hfinj, fun r => ?_⟩
  let ψ : Form SgN (SgN.arity r + 0) := Form.rel r (fun i => ⟨i.val, by omega⟩)
  rcases hdef (SgN.arity r) 0 Fin.elim0 ψ with ⟨pM, cM, φ, hφ⟩
  refine ⟨pM, cM, φ, fun t => ?_⟩
  have h1 := hφ t
  have hrel : evalForm N ψ (appendVal t Fin.elim0) ↔ N.interp r t := by
    simp only [ψ, evalForm]
    have hfun : (fun k => appendVal t Fin.elim0 ⟨k.val, by omega⟩) = t := by
      funext k; unfold appendVal; simp [k.isLt]
    rw [hfun]
  exact hrel.symm.trans h1

private lemma wti_imp_wtiParam {SgM SgN : RelSig} (M : RelStruct SgM) (N : RelStruct SgN)
    (h : WeaklyTraceInterprets M N) : WeaklyTraceInterpretsParam M N := by
  rcases h with ⟨n, hn, f, hfinj, hwti⟩
  refine ⟨n, hn, f, hfinj, fun r => ?_⟩
  rcases hwti r with ⟨φ, hφ⟩
  let φ' : Form SgM (SgN.arity r * n + 0) := reindexForm (fun i => ⟨i.val, by omega⟩) φ
  refine ⟨0, Fin.elim0, φ', fun t => ?_⟩
  rw [hφ t]
  symm
  have h1 := evalForm_reindex M (fun i : Fin (SgN.arity r * n) => (⟨i.val, by omega⟩ : Fin (SgN.arity r * n + 0)))
    φ (appendVal (flattenTuple hn (fun i => f (t i))) Fin.elim0)
  have hfun : (fun i : Fin (SgN.arity r * n) =>
      appendVal (flattenTuple hn (fun i => f (t i))) Fin.elim0 ⟨i.val, by omega⟩) =
      flattenTuple hn (fun i => f (t i)) := by
    funext i; unfold appendVal; simp [i.isLt]
  rwa [hfun] at h1

private lemma iso_imp_traceDefines_and_wti {Sg : RelSig} {M N : RelStruct Sg}
    (he : Nonempty (StructIso M N)) : TraceDefines M N ∧ WeaklyTraceInterprets M N := by
  rcases he with ⟨e⟩
  have hfinj : ∀ a b : N.Carrier, (fun _ : Fin 1 => e.invFun a) = (fun _ : Fin 1 => e.invFun b) → a = b := by
    intro a b h
    have h1 := congrFun h ⟨0, Nat.zero_lt_one⟩
    have h2 := congrArg e.toFun h1
    rwa [e.right_inv, e.right_inv] at h2
  constructor
  · refine ⟨1, Nat.zero_lt_one, fun a _ => e.invFun a, hfinj, ?_⟩
    intro k pN cN ψ
    let cM : Fin pN → M.Carrier := fun i => e.invFun (cN i)
    let g : Fin (k + pN) → Fin (k * 1 + pN) := fun i => ⟨i.val, by omega⟩
    refine ⟨pN, cM, reindexForm g ψ, fun t => ?_⟩
    rw [evalForm_reindex]
    have hiso := evalForm_iso e ψ (fun i => appendVal (flattenTuple Nat.zero_lt_one (fun j _ => e.invFun (t j))) cM (g i))
    have hfun : (fun i => e.toFun (appendVal (flattenTuple Nat.zero_lt_one (fun j _ => e.invFun (t j))) cM (g i))) =
        appendVal t cN := by
      funext i
      unfold appendVal flattenTuple g cM
      by_cases hi : i.val < k
      · have hi1 : i.val < k * 1 := by omega
        simp only [hi, hi1, ↓reduceDIte, e.right_inv]
        congr 1; ext; dsimp only; omega
      · have hi1 : ¬ (i.val < k * 1) := by omega
        simp only [hi, hi1, ↓reduceDIte, e.right_inv]
        congr 1; ext; dsimp only; omega
    rw [hfun] at hiso
    exact hiso.symm
  · refine ⟨1, Nat.zero_lt_one, fun a _ => e.invFun a, hfinj, fun r => ?_⟩
    let φ : Form Sg (Sg.arity r * 1) := Form.rel r (fun k => ⟨k.val, by omega⟩)
    refine ⟨φ, fun t => ?_⟩
    simp only [φ, evalForm]
    have hiso := e.map_rel r (fun k => flattenTuple Nat.zero_lt_one (fun i _ => e.invFun (t i)) ⟨k.val, by omega⟩)
    have hfun : (fun k => e.toFun (flattenTuple Nat.zero_lt_one (fun i _ => e.invFun (t i)) ⟨k.val, by omega⟩)) = t := by
      funext k; unfold flattenTuple; simp only [e.right_inv]; congr 1; ext; dsimp only; omega
    rw [hfun] at hiso
    exact hiso.symm

private lemma refl_traceDefines_and_wti {Sg : RelSig} (M : RelStruct Sg) :
    TraceDefines M M ∧ WeaklyTraceInterprets M M :=
  iso_imp_traceDefines_and_wti ⟨{
    toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
    map_rel := fun _ _ => Iff.rfl
  }⟩

private lemma div_mul_eq (x a b : Nat) : x / (a * b) = (x / b) / a := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm]

private lemma mod_mul_div_eq (x a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (x % (a * b)) / b = (x / b) % a := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have h0 : x = a * b * (x / (a * b)) + x % (a * b) := (Nat.div_add_mod x (a * b)).symm
  have h1 : x = b * (a * (x / (a * b))) + x % (a * b) := by
    have hmul : a * b * (x / (a * b)) = b * (a * (x / (a * b))) := by
      rw [Nat.mul_comm a b, Nat.mul_assoc]
    rw [← hmul]; exact h0
  have h2 : x / b = a * (x / (a * b)) + (x % (a * b)) / b := by
    calc x / b
        = (b * (a * (x / (a * b))) + x % (a * b)) / b := congrArg (· / b) h1
      _ = a * (x / (a * b)) + (x % (a * b)) / b := Nat.mul_add_div hb _ _
  have hlt : (x % (a * b)) / b < a := by
    rw [Nat.div_lt_iff_lt_mul hb]
    exact Nat.mod_lt x hab
  rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma traceDefines_trans {Sg1 Sg2 Sg3 : RelSig}
    (M1 : RelStruct Sg1) (M2 : RelStruct Sg2) (M3 : RelStruct Sg3)
    (h12 : TraceDefines M1 M2) (h23 : TraceDefines M2 M3) : TraceDefines M1 M3 := by
  rcases h12 with ⟨n1, hn1, f1, hf1, hd12⟩
  rcases h23 with ⟨n2, hn2, f2, hf2, hd23⟩
  have hn12 : 0 < n2 * n1 := Nat.mul_pos hn2 hn1
  let f : M3.Carrier → Fin (n2 * n1) → M1.Carrier :=
    fun a => flattenTuple hn1 (fun i => f1 (f2 a i))
  have hfinj : ∀ a b, f a = f b → a = b := by
    intro a b hab
    apply hf2
    funext i
    apply hf1
    funext j
    have hidx : i.val * n1 + j.val < n2 * n1 := by
      have hi := i.isLt; have hj := j.isLt
      have : (i.val + 1) * n1 ≤ n2 * n1 := Nat.mul_le_mul_right n1 hi
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have h := congrFun hab ⟨i.val * n1 + j.val, hidx⟩
    unfold f flattenTuple at h
    have hdiv : (i.val * n1 + j.val) / n1 = i.val := by
      rw [Nat.mul_comm i.val n1, Nat.mul_add_div hn1, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * n1 + j.val) % n1 = j.val := by
      rw [Nat.mul_comm i.val n1, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    simp only [hdiv, hmod] at h
    exact h
  refine ⟨n2 * n1, hn12, f, hfinj, ?_⟩
  intro k p3 c3 ψ
  rcases hd23 k p3 c3 ψ with ⟨p2, c2, φ2, hφ2⟩
  rcases hd12 (k * n2) p2 c2 φ2 with ⟨p1, c1, φ1, hφ1⟩
  let g : Fin (k * n2 * n1 + p1) → Fin (k * (n2 * n1) + p1) :=
    fun i => ⟨i.val, by rw [← Nat.mul_assoc]; exact i.isLt⟩
  refine ⟨p1, c1, reindexForm g φ1, fun t => ?_⟩
  rw [hφ2 t, hφ1 (flattenTuple hn2 (fun i => f2 (t i))), evalForm_reindex]
  have hfun : (fun i => appendVal (flattenTuple hn12 (fun j => f (t j))) c1 (g i)) =
      appendVal (flattenTuple hn1 (fun i => f1 (flattenTuple hn2 (fun j => f2 (t j)) i))) c1 := by
    funext i
    unfold appendVal g
    by_cases hi : i.val < k * n2 * n1
    · have hi' : i.val < k * (n2 * n1) := by rw [← Nat.mul_assoc]; exact hi
      simp only [hi, hi', ↓reduceDIte]
      unfold flattenTuple f
      have hdiv1 : i.val / (n2 * n1) = (i.val / n1) / n2 := div_mul_eq i.val n2 n1
      have hdiv2 : (i.val % (n2 * n1)) / n1 = (i.val / n1) % n2 := mod_mul_div_eq i.val n2 n1 hn2 hn1
      have hmod2 : (i.val % (n2 * n1)) % n1 = i.val % n1 :=
        Nat.mod_mod_of_dvd i.val (Nat.dvd_mul_left n1 n2)
      simp only [flattenTuple, hdiv1, hdiv2, hmod2]
    · have hi' : ¬ (i.val < k * (n2 * n1)) := by rw [← Nat.mul_assoc]; exact hi
      rw [dif_neg hi, dif_neg hi']
      congr 1; ext; simp only [Nat.mul_assoc]
  rw [hfun]

-- ============================================================================
-- Part 2: Stability Transfer and Order Property Characterization
-- ============================================================================

private lemma stability_transfer {SgM SgN : RelSig} (M : RelStruct SgM) (N : RelStruct SgN)
    (htd : TraceDefines M N) (hM : IsStable M) : IsStable N := by
  intro hN
  apply hM
  rcases htd with ⟨nM, hnM, f, _, hdef⟩
  rcases hN with ⟨nN, hnN, pN, cN, φN, aN, haN⟩
  rcases hdef (2 * nN) pN cN φN with ⟨pM, cM, φM, hφM⟩
  have hnMN : 0 < nN * nM := Nat.mul_pos hnN hnM
  let aM : Nat → Fin (nN * nM) → M.Carrier :=
    fun i => flattenTuple hnM (fun j => f (aN i j))
  let g : Fin (2 * nN * nM + pM) → Fin (2 * (nN * nM) + pM) :=
    fun i => ⟨i.val, by rw [← Nat.mul_assoc]; exact i.isLt⟩
  refine ⟨nN * nM, hnMN, pM, cM, reindexForm g φM, aM, fun i j => ?_⟩
  rw [haN i j, hφM (flattenTuple hnN (fun k : Fin 2 => if k.val = 0 then aN i else aN j)), evalForm_reindex]
  have hfun : (fun idx => appendVal (flattenTuple hnMN (fun k : Fin 2 => if k.val = 0 then aM i else aM j)) cM (g idx)) =
      appendVal (flattenTuple hnM (fun idx => f (flattenTuple hnN (fun k : Fin 2 => if k.val = 0 then aN i else aN j) idx))) cM := by
    funext idx
    dsimp only [appendVal, g]
    by_cases hi : idx.val < 2 * nN * nM
    · have hi' : idx.val < 2 * (nN * nM) := by rw [← Nat.mul_assoc]; exact hi
      simp only [hi, hi', ↓reduceDIte]
      dsimp only [flattenTuple, aM]
      have hdiv1 : idx.val / (nN * nM) = (idx.val / nM) / nN := div_mul_eq idx.val nN nM
      have hdiv2 : (idx.val % (nN * nM)) / nM = (idx.val / nM) % nN := mod_mul_div_eq idx.val nN nM hnN hnM
      have hmod2 : (idx.val % (nN * nM)) % nM = idx.val % nM :=
        Nat.mod_mod_of_dvd idx.val (Nat.dvd_mul_left nM nN)
      by_cases h0 : (idx.val / nM) / nN = 0
      · simp only [hdiv1, h0, ↓reduceIte, flattenTuple, hdiv2, hmod2]
      · simp only [hdiv1, h0, ↓reduceIte, flattenTuple, hdiv2, hmod2]
    · have hi' : ¬ (idx.val < 2 * (nN * nM)) := by rw [← Nat.mul_assoc]; exact hi
      rw [dif_neg hi, dif_neg hi']
      congr 1; ext; simp only [Nat.mul_assoc]
  rw [hfun]

private lemma hasOrderProperty_iff_wtiParam_nat {Sg : RelSig} (M : RelStruct Sg) :
    HasOrderProperty M ↔ WeaklyTraceInterpretsParam M NatOrderStruct := by
  constructor
  · rintro ⟨n, hn, p, c, φ, a, ha⟩
    have hainj : ∀ i j, a i = a j → i = j := by
      intro i j hij
      by_cases hlt : i < j
      · have h1 := (ha i j).mp hlt
        rw [hij] at h1
        have h2 := (ha j j).mpr h1
        omega
      · by_cases hgt : j < i
        · have h1 := (ha j i).mp hgt
          rw [hij] at h1
          have h2 := (ha j j).mpr h1
          omega
        · omega
    refine ⟨n, hn, a, hainj, fun _ => ⟨p, c, φ, fun t => ?_⟩⟩
    have h1 := ha (t ⟨0, Nat.zero_lt_succ 1⟩) (t ⟨1, Nat.lt_succ_self 1⟩)
    have hfun : (fun k : Fin 2 => if k.val = 0 then a (t ⟨0, Nat.zero_lt_succ 1⟩) else a (t ⟨1, Nat.lt_succ_self 1⟩)) =
        (fun k : Fin 2 => a (t k)) := by
      funext k
      rcases k with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl <;> rfl
    rw [hfun] at h1
    exact h1
  · rintro ⟨n, hn, f, _, hrel⟩
    rcases hrel () with ⟨p, c, φ, hφ⟩
    refine ⟨n, hn, p, c, φ, f, fun i j => ?_⟩
    have h := hφ (fun k : Fin 2 => if k.val = 0 then i else j)
    have hfun : (fun k : Fin 2 => f (if k.val = 0 then i else j)) =
        (fun k : Fin 2 => if k.val = 0 then f i else f j) := by
      funext k; by_cases hk : k.val = 0 <;> simp [hk]
    rw [← hfun]
    exact h

-- ============================================================================
-- Part 3: QE, Strong Minimality, and Stability of PureInfSet
-- ============================================================================

private def substVar {n : Nat} (k : Fin n) : Form EmptySig (n + 1) → Form EmptySig n
  | Form.eq i j =>
    let i' : Fin n := if hi : i.val < n then ⟨i.val, hi⟩ else k
    let j' : Fin n := if hj : j.val < n then ⟨j.val, hj⟩ else k
    Form.eq i' j'
  | Form.rel r _ => Empty.elim r
  | Form.bot => Form.bot
  | Form.imp φ ψ => Form.imp (substVar k φ) (substVar k ψ)
  | Form.ex _ => Form.bot

private lemma substVar_isQF {n : Nat} (k : Fin n) : ∀ (φ : Form EmptySig (n + 1)), IsQF φ → IsQF (substVar k φ)
  | Form.eq _ _, _ => by unfold substVar; exact trivial
  | Form.rel r _, _ => Empty.elim r
  | Form.bot, _ => by unfold substVar; exact trivial
  | Form.imp φ ψ, ⟨h1, h2⟩ => by unfold substVar; exact ⟨substVar_isQF k φ h1, substVar_isQF k ψ h2⟩
  | Form.ex _, h => False.elim h

private lemma eval_substVar {n : Nat} (k : Fin n) :
    ∀ (φ : Form EmptySig (n + 1)), IsQF φ → ∀ (v : Fin n → Nat),
      evalForm PureInfSet (substVar k φ) v ↔ evalForm PureInfSet φ (snocVal v (v k))
  | Form.eq i j, _, v => by
    unfold substVar
    simp only [evalForm, snocVal]
    by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp only [hi, hj, ↓reduceDIte]
  | Form.rel r _, _, _ => Empty.elim r
  | Form.bot, _, _ => by unfold substVar; exact Iff.rfl
  | Form.imp φ ψ, ⟨h1, h2⟩, v => by
    unfold substVar; simp only [evalForm]
    rw [eval_substVar k φ h1 v, eval_substVar k ψ h2 v]
  | Form.ex _, h, _ => False.elim h

private def substFresh {n : Nat} : Form EmptySig (n + 1) → Form EmptySig n
  | Form.eq i j =>
    if hi : i.val < n then
      if hj : j.val < n then Form.eq ⟨i.val, hi⟩ ⟨j.val, hj⟩ else Form.bot
    else
      if j.val < n then Form.bot else fTop
  | Form.rel r _ => Empty.elim r
  | Form.bot => Form.bot
  | Form.imp φ ψ => Form.imp (substFresh φ) (substFresh ψ)
  | Form.ex _ => Form.bot

private lemma substFresh_isQF {n : Nat} : ∀ (φ : Form EmptySig (n + 1)), IsQF φ → IsQF (substFresh φ)
  | Form.eq i j, _ => by
    unfold substFresh
    by_cases hi : i.val < n <;> by_cases hj : j.val < n <;>
      simp only [hi, hj, ↓reduceDIte, ↓reduceIte, IsQF, fTop, fNot] <;>
      first | exact trivial | exact ⟨trivial, trivial⟩
  | Form.rel r _, _ => Empty.elim r
  | Form.bot, _ => by unfold substFresh; exact trivial
  | Form.imp φ ψ, ⟨h1, h2⟩ => by unfold substFresh; exact ⟨substFresh_isQF φ h1, substFresh_isQF ψ h2⟩
  | Form.ex _, h => False.elim h

private lemma eval_substFresh {n : Nat} :
    ∀ (φ : Form EmptySig (n + 1)), IsQF φ → ∀ (v : Fin n → Nat) (a : Nat),
      (∀ i : Fin n, a ≠ v i) →
      (evalForm PureInfSet (substFresh φ) v ↔ evalForm PureInfSet φ (snocVal v a))
  | Form.eq i j, _, v, a, hfresh => by
    unfold substFresh
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · simp only [hi, hj, ↓reduceDIte, evalForm, snocVal]
    · simp only [hi, hj, ↓reduceDIte, evalForm, snocVal]
      exact ⟨False.elim, fun h => hfresh ⟨i.val, hi⟩ h.symm⟩
    · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, evalForm, snocVal]
      exact ⟨False.elim, fun h => hfresh ⟨j.val, hj⟩ h⟩
    · simp only [hi, hj, ↓reduceDIte, ↓reduceIte, evalForm, snocVal]
      exact ⟨fun _ => rfl, fun _ h => h⟩
  | Form.rel r _, _, _, _, _ => Empty.elim r
  | Form.bot, _, _, _, _ => by unfold substFresh; exact Iff.rfl
  | Form.imp φ ψ, ⟨h1, h2⟩, v, a, hfresh => by
    simp only [substFresh, evalForm]
    rw [eval_substFresh φ h1 v a hfresh, eval_substFresh ψ h2 v a hfresh]
  | Form.ex _, h, _, _, _ => False.elim h

private def freshNat (L : List Nat) : Nat :=
  L.foldl max 0 + 1

private lemma freshNat_not_mem (L : List Nat) : freshNat L ∉ L := by
  have hle : ∀ (L : List Nat) (acc : Nat), ∀ x ∈ L, x ≤ L.foldl max acc := by
    intro L
    induction L with
    | nil => intro _ _ hx; cases hx
    | cons y ys ih =>
      intro acc x hx
      dsimp only [List.foldl]
      rcases List.mem_cons.mp hx with rfl | hys
      · have hacc : ∀ (M : List Nat) (a : Nat), a ≤ M.foldl max a := by
          intro M
          induction M with
          | nil => intro a; exact Nat.le_refl a
          | cons z zs ihz =>
            intro a; dsimp only [List.foldl]
            exact Nat.le_trans (Nat.le_max_left a z) (ihz (max a z))
        exact Nat.le_trans (Nat.le_max_right acc x) (hacc ys (max acc x))
      · exact ih (max acc y) x hys
  intro hmem
  have := hle L 0 (freshNat L) hmem
  unfold freshNat at this
  omega

private def bigOr {n : Nat} : List (Form EmptySig n) → Form EmptySig n
  | [] => Form.bot
  | φ :: rest => fOr φ (bigOr rest)

private lemma bigOr_isQF {n : Nat} (L : List (Form EmptySig n)) (hL : ∀ φ ∈ L, IsQF φ) :
    IsQF (bigOr L) := by
  induction L with
  | nil => trivial
  | cons φ rest ih =>
    exact ⟨⟨hL φ (List.mem_cons_self ..), trivial⟩,
           ih (fun ψ hψ => hL ψ (List.mem_cons_of_mem φ hψ))⟩

private lemma eval_bigOr {n : Nat} (L : List (Form EmptySig n)) (v : Fin n → PureInfSet.Carrier) :
    evalForm PureInfSet (bigOr L) v ↔ ∃ φ ∈ L, evalForm PureInfSet φ v := by
  induction L with
  | nil =>
    simp only [bigOr, evalForm]
    exact ⟨False.elim, fun ⟨_, h, _⟩ => nomatch h⟩
  | cons φ rest ih =>
    dsimp only [bigOr]
    rw [eval_fOr, ih]
    constructor
    · rintro (h | ⟨ψ, hψ, hev⟩)
      · exact ⟨φ, List.mem_cons_self .., h⟩
      · exact ⟨ψ, List.mem_cons_of_mem φ hψ, hev⟩
    · rintro ⟨ψ, hψ, hev⟩
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact Or.inl hev
      · exact Or.inr ⟨ψ, hrest, hev⟩

private lemma pureInfSet_qe :
    ∀ {n : Nat} (φ : Form EmptySig n),
      ∃ ψ : Form EmptySig n, IsQF ψ ∧
        ∀ v, evalForm PureInfSet φ v ↔ evalForm PureInfSet ψ v
  | _, Form.eq i j => ⟨Form.eq i j, trivial, fun _ => Iff.rfl⟩
  | _, Form.rel r _ => Empty.elim r
  | _, Form.bot => ⟨Form.bot, trivial, fun _ => Iff.rfl⟩
  | _, Form.imp φ1 φ2 => by
    rcases pureInfSet_qe φ1 with ⟨ψ1, hq1, he1⟩
    rcases pureInfSet_qe φ2 with ⟨ψ2, hq2, he2⟩
    exact ⟨Form.imp ψ1 ψ2, ⟨hq1, hq2⟩, fun v => by simp only [evalForm, he1 v, he2 v]⟩
  | n, Form.ex φ => by
    rcases pureInfSet_qe φ with ⟨ψ, hq, he⟩
    let disj : Form EmptySig n := fOr (substFresh ψ) (bigOr (List.ofFn (fun k : Fin n => substVar k ψ)))
    refine ⟨disj, ⟨⟨substFresh_isQF ψ hq, trivial⟩, bigOr_isQF _ (by
      intro χ hχ
      rcases List.mem_ofFn.mp hχ with ⟨k, rfl⟩
      exact substVar_isQF k ψ hq)⟩, fun v => ?_⟩
    simp only [evalForm, disj, eval_fOr, eval_bigOr]
    constructor
    · rintro ⟨a, ha⟩
      have ha' := (he (snocVal v a)).mp ha
      by_cases hex : ∃ k : Fin n, a = v k
      · rcases hex with ⟨k, rfl⟩
        right
        exact ⟨substVar k ψ, List.mem_ofFn.mpr ⟨k, rfl⟩, (eval_substVar k ψ hq v).mpr ha'⟩
      · left
        have hfresh : ∀ k : Fin n, a ≠ v k := fun k h => hex ⟨k, h⟩
        exact (eval_substFresh ψ hq v a hfresh).mpr ha'
    · rintro (hf | ⟨χ, hχ, hev⟩)
      · let vN : Fin n → Nat := v
        let a := freshNat (List.ofFn vN)
        have hfresh : ∀ k : Fin n, a ≠ vN k := fun k h => by
          have hmem : a ∈ List.ofFn vN := by rw [h]; exact List.mem_ofFn.mpr ⟨k, rfl⟩
          exact freshNat_not_mem (List.ofFn vN) hmem
        exact ⟨a, (he (snocVal v a)).mpr ((eval_substFresh ψ hq vN a hfresh).mp hf)⟩
      · rcases List.mem_ofFn.mp hχ with ⟨k, rfl⟩
        exact ⟨v k, (he (snocVal v (v k))).mpr ((eval_substVar k ψ hq v).mp hev)⟩

private lemma pureInfSet_stronglyMinimal : IsStronglyMinimal PureInfSet := by
  refine ⟨⟨(0 : Nat)⟩, fun L => ⟨freshNat L, freshNat_not_mem L⟩, fun p c φ => ?_⟩
  rcases pureInfSet_qe φ with ⟨ψ, hq, he⟩
  -- Swap variable 0 to the end so we can use eval_substFresh
  let g : Fin (1 + p) → Fin (p + 1) := fun i =>
    if h : i.val = 0 then ⟨p, Nat.lt_succ_self p⟩ else ⟨i.val - 1, by omega⟩
  let ψ' : Form EmptySig (p + 1) := reindexForm g ψ
  have hq' : IsQF ψ' := by
    have hre : ∀ {m k : Nat} (f : Fin m → Fin k) (χ : Form EmptySig m), IsQF χ → IsQF (reindexForm f χ) := by
      intro m k f χ hχ
      induction χ with
      | eq _ _ => trivial
      | rel r _ => exact Empty.elim r
      | bot => trivial
      | imp _ _ ih1 ih2 => exact ⟨ih1 f hχ.1, ih2 f hχ.2⟩
      | ex _ => exact False.elim hχ
    exact hre g ψ hq
  have hrel : ∀ x : PureInfSet.Carrier, evalForm PureInfSet φ (appendVal (fun _ => x) c) ↔
      evalForm PureInfSet ψ' (snocVal c x) := by
    intro x
    rw [he, evalForm_reindex]
    have hfun : (fun i => snocVal c x (g i)) = appendVal (fun _ => x) c := by
      funext i
      unfold snocVal g appendVal
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceDIte, Nat.lt_irrefl]
        rfl
      · have hi1 : ¬ (i.val < 1) := by omega
        have hip : i.val - 1 < p := by omega
        simp only [hi, hi1, hip, ↓reduceDIte]
    rw [hfun]
  refine ⟨List.ofFn c, ?_⟩
  by_cases h : evalForm PureInfSet (substFresh ψ') c
  · right
    intro x hx
    rw [hrel x]
    have hfresh : ∀ k : Fin p, x ≠ c k := fun k heq => hx (heq ▸ List.mem_ofFn.mpr ⟨k, rfl⟩)
    exact (eval_substFresh ψ' hq' c x hfresh).mp h
  · left
    intro x hx
    rw [hrel x] at hx
    by_cases hmem : x ∈ List.ofFn c
    · exact hmem
    · exfalso
      have hfresh : ∀ k : Fin p, x ≠ c k := fun k heq => hmem (heq ▸ List.mem_ofFn.mpr ⟨k, rfl⟩)
      exact h ((eval_substFresh ψ' hq' c x hfresh).mpr hx)

-- Stability of PureInfSet:
-- Given a : Nat → Fin n → Nat and c : Fin p → Nat, extract a subsequence b : Nat → Fin n → Nat
-- such that for each coordinate r, b i r is either constant or strictly increasing above all
-- constants and c, with disjoint ranges across distinct non-constant coordinates?
-- Even simpler: for any QF formula ψ on (b 0, b 1, c), if there exist i < j such that
-- swapping (b i, b j) preserves all pairwise equalities with c and between b i and b j,
-- then evalForm ψ (b i, b j, c) ↔ evalForm ψ (b j, b i, c), contradiction!
private lemma evalForm_eq_pattern {n : Nat} :
    ∀ (ψ : Form EmptySig n), IsQF ψ → ∀ (v w : Fin n → Nat),
      (∀ i j : Fin n, v i = v j ↔ w i = w j) →
      (evalForm PureInfSet ψ v ↔ evalForm PureInfSet ψ w)
  | Form.eq i j, _, _, _, h => h i j
  | Form.rel r _, _, _, _, _ => Empty.elim r
  | Form.bot, _, _, _, _ => Iff.rfl
  | Form.imp φ1 φ2, ⟨h1, h2⟩, v, w, h => by
    simp only [evalForm]
    rw [evalForm_eq_pattern φ1 h1 v w h, evalForm_eq_pattern φ2 h2 v w h]
  | Form.ex _, h, _, _, _ => False.elim h

-- Extract a subsequence along which coordinate r is either constant or takes each value finitely often
-- (hence we can pass to a strictly increasing subsequence on that coordinate)
private noncomputable def nextWitness (P : Nat → Prop) (hinf : ∀ N, ∃ i ≥ N, P i) : Nat → Nat
  | 0 => Classical.choose (hinf 0)
  | n + 1 => Classical.choose (hinf (nextWitness P hinf n + 1))

private lemma nextWitness_strictMono (P : Nat → Prop) (hinf : ∀ N, ∃ i ≥ N, P i) :
    ∀ i j, i < j → nextWitness P hinf i < nextWitness P hinf j := by
  have hstep : ∀ n, nextWitness P hinf n < nextWitness P hinf (n + 1) := by
    intro n
    have h := (Classical.choose_spec (hinf (nextWitness P hinf n + 1))).1
    dsimp only [nextWitness]; omega
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst h; exact hstep i
    · exact Nat.lt_trans (ih (by omega)) (hstep j)

private lemma nextWitness_spec (P : Nat → Prop) (hinf : ∀ N, ∃ i ≥ N, P i) (n : Nat) :
    P (nextWitness P hinf n) := by
  cases n with
  | zero => exact (Classical.choose_spec (hinf 0)).2
  | succ n => exact (Classical.choose_spec (hinf (nextWitness P hinf n + 1))).2

private lemma stabilize_prop (P : Nat → Prop) :
    ∃ g : Nat → Nat, (∀ i j, i < j → g i < g j) ∧
      ((∀ i, P (g i)) ∨ (∀ i, ¬ P (g i))) := by
  by_cases hinf : ∀ N, ∃ i ≥ N, P i
  · exact ⟨nextWitness P hinf, nextWitness_strictMono P hinf, Or.inl (nextWitness_spec P hinf)⟩
  · have hfin : ∃ N0, ∀ i ≥ N0, ¬ P i := by
      by_cases hex : ∃ N0, ∀ i ≥ N0, ¬ P i
      · exact hex
      · exfalso; apply hinf; intro N
        by_cases h1 : ∃ i ≥ N, P i
        · exact h1
        · exfalso; apply hex; exact ⟨N, fun i hi hp => h1 ⟨i, hi, hp⟩⟩
    rcases hfin with ⟨N0, hN0⟩
    exact ⟨fun i => N0 + i, fun i j hij => by dsimp only; omega, Or.inr (fun i => hN0 (N0 + i) (by omega))⟩

private noncomputable def strictIncSeq (f : Nat → Nat) (hunb : ∀ M N, ∃ i ≥ N, M < f i) : Nat → Nat
  | 0 => 0
  | n + 1 => Classical.choose (hunb (f (strictIncSeq f hunb n)) (strictIncSeq f hunb n + 1))

private lemma stabilize_coord (f : Nat → Nat) :
    ∃ g : Nat → Nat, (∀ i j, i < j → g i < g j) ∧
      ((∃ v : Nat, ∀ i, f (g i) = v) ∨ (∀ i j, i < j → f (g i) < f (g j))) := by
  by_cases hbd : ∃ M : Nat, ∀ i, f i ≤ M
  · rcases hbd with ⟨M, hM⟩
    have hpig : ∀ k : Nat, ∀ h : Nat → Nat, (∀ i, h i ≤ k) → ∃ v : Nat, ∀ N : Nat, ∃ i ≥ N, h i = v := by
      intro k
      induction k with
      | zero =>
        intro h hk
        exact ⟨0, fun N => ⟨N, Nat.le_refl N, by have := hk N; omega⟩⟩
      | succ k ih =>
        intro h hk
        by_cases hinf : ∀ N : Nat, ∃ i ≥ N, h i = k + 1
        · exact ⟨k + 1, hinf⟩
        · have hfin : ∃ N0 : Nat, ∀ i ≥ N0, h i ≠ k + 1 := by
            by_cases hex : ∃ N0 : Nat, ∀ i ≥ N0, h i ≠ k + 1
            · exact hex
            · exfalso; apply hinf; intro N
              by_cases h1 : ∃ i ≥ N, h i = k + 1
              · exact h1
              · exfalso; apply hex; exact ⟨N, fun i hi heq => h1 ⟨i, hi, heq⟩⟩
          rcases hfin with ⟨N0, hN0⟩
          have hsh : ∀ i, h (N0 + i) ≤ k := fun i => by
            have h1 := hk (N0 + i); have h2 := hN0 (N0 + i) (by omega); omega
          rcases ih (fun i => h (N0 + i)) hsh with ⟨v, hv⟩
          refine ⟨v, fun N => ?_⟩
          rcases hv N with ⟨i, hi, heq⟩
          exact ⟨N0 + i, by omega, heq⟩
    rcases hpig M f hM with ⟨v, hv⟩
    exact ⟨nextWitness (fun i => f i = v) hv, nextWitness_strictMono _ hv,
           Or.inl ⟨v, nextWitness_spec _ hv⟩⟩
  · -- Unbounded: for every M and N, ∃ i ≥ N with M < f i
    have hunb : ∀ M N : Nat, ∃ i ≥ N, M < f i := by
      intro M N
      by_cases hex : ∃ i ≥ N, M < f i
      · exact hex
      · exfalso; apply hbd
        let L := List.ofFn (fun k : Fin N => f k.val)
        refine ⟨max M (L.foldl max 0), fun i => ?_⟩
        by_cases hi : i < N
        · have hmem : f i ∈ L := List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩
          have hle : f i ≤ L.foldl max 0 := by
            have h1 := freshNat_not_mem L
            -- Use direct foldl max bound
            have hfold : ∀ (K : List Nat) (acc : Nat), ∀ x ∈ K, x ≤ K.foldl max acc := by
              intro K; induction K with
              | nil => intro _ _ hx; cases hx
              | cons y ys ihy =>
                intro acc x hx; dsimp only [List.foldl]
                rcases List.mem_cons.mp hx with rfl | hys
                · have hacc : ∀ (Q : List Nat) (a : Nat), a ≤ Q.foldl max a := by
                    intro Q; induction Q with
                    | nil => intro a; exact Nat.le_refl a
                    | cons z zs ihz => intro a; dsimp only [List.foldl]; exact Nat.le_trans (Nat.le_max_left a z) (ihz _)
                  exact Nat.le_trans (Nat.le_max_right acc x) (hacc ys _)
                · exact ihy _ x hys
            exact hfold L 0 (f i) hmem
          exact Nat.le_trans hle (Nat.le_max_right M _)
        · have hle : f i ≤ M := by
            by_cases hlt : M < f i
            · exact False.elim (hex ⟨i, by omega, hlt⟩)
            · omega
          exact Nat.le_trans hle (Nat.le_max_left M _)
    let g := strictIncSeq f hunb
    have hg_step : ∀ n, g n < g (n + 1) ∧ f (g n) < f (g (n + 1)) := by
      intro n
      have h := Classical.choose_spec (hunb (f (g n)) (g n + 1))
      have h1 : g n + 1 ≤ g (n + 1) := h.1
      exact ⟨by omega, h.2⟩
    have hg_mono : ∀ i j, i < j → g i < g j := by
      intro i j hij
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases h : i = j
        · subst h; exact (hg_step i).1
        · exact Nat.lt_trans (ih (by omega)) (hg_step j).1
    have hf_mono : ∀ i j, i < j → f (g i) < f (g j) := by
      intro i j hij
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases h : i = j
        · subst h; exact (hg_step i).2
        · exact Nat.lt_trans (ih (by omega)) (hg_step j).2
    exact ⟨g, hg_mono, Or.inr hf_mono⟩

private lemma stabilize_all_coords {n : Nat} (a : Nat → Fin n → Nat) :
    ∀ m : Nat, m ≤ n →
      ∃ g : Nat → Nat, (∀ i j, i < j → g i < g j) ∧
        ∀ r : Fin n, r.val < m →
          (∃ v : Nat, ∀ i, a (g i) r = v) ∨ (∀ i j, i < j → a (g i) r < a (g j) r) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨id, fun _ _ h => h, fun r hr => by omega⟩
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨g1, hg1, hstab1⟩
    rcases stabilize_coord (fun i => a (g1 i) ⟨m, hm⟩) with ⟨g2, hg2, hstab2⟩
    refine ⟨fun i => g1 (g2 i), fun i j hij => hg1 _ _ (hg2 i j hij), fun r hr => ?_⟩
    by_cases hrm : r.val < m
    · rcases hstab1 r hrm with ⟨v, hv⟩ | hinc
      · exact Or.inl ⟨v, fun i => hv (g2 i)⟩
      · exact Or.inr (fun i j hij => hinc _ _ (hg2 i j hij))
    · have hreq : r = ⟨m, hm⟩ := Fin.ext (by dsimp only; omega)
      subst hreq
      exact hstab2

private lemma stabilize_all_pairs {n : Nat} (b : Nat → Fin n → Nat) :
    ∀ m : Nat, m ≤ n * n →
      ∃ g : Nat → Nat, (∀ i j, i < j → g i < g j) ∧
        ∀ r1 r2 : Fin n, r1.val * n + r2.val < m →
          ∀ i j : Nat, b (g i) r1 = b (g i) r2 ↔ b (g j) r1 = b (g j) r2 := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨id, fun _ _ h => h, fun _ _ hr => by omega⟩
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨g1, hg1, hstab1⟩
    have hn : 0 < n := by
      cases n with
      | zero => omega
      | succ k => exact Nat.zero_lt_succ k
    let r1₀ : Fin n := ⟨m / n, by rw [Nat.div_lt_iff_lt_mul hn]; omega⟩
    let r2₀ : Fin n := ⟨m % n, Nat.mod_lt m hn⟩
    rcases stabilize_prop (fun i => b (g1 i) r1₀ = b (g1 i) r2₀) with ⟨g2, hg2, hstab2⟩
    refine ⟨fun i => g1 (g2 i), fun i j hij => hg1 _ _ (hg2 i j hij), fun r1 r2 hr i j => ?_⟩
    by_cases hlt : r1.val * n + r2.val < m
    · exact hstab1 r1 r2 hlt (g2 i) (g2 j)
    · have heq : r1.val * n + r2.val = m := by omega
      have h1 : r1 = r1₀ := Fin.ext (by
        dsimp only [r1₀]; rw [← heq, Nat.mul_comm r1.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt r2.isLt, Nat.add_zero])
      have h2 : r2 = r2₀ := Fin.ext (by
        dsimp only [r2₀]; rw [← heq, Nat.mul_comm r1.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt r2.isLt])
      subst h1; subst h2
      rcases hstab2 with hall | hnone
      · exact ⟨fun _ => hall j, fun _ => hall i⟩
      · exact ⟨fun h => False.elim (hnone i h), fun h => False.elim (hnone j h)⟩

private lemma pureInfSet_stable : IsStable PureInfSet := by
  rintro ⟨n, hn, p, c, φ, a, ha⟩
  rcases pureInfSet_qe φ with ⟨ψ, hq, he⟩
  rcases stabilize_all_coords a n (Nat.le_refl n) with ⟨g1, hg1, hcoords⟩
  let b1 : Nat → Fin n → Nat := fun i => a (g1 i)
  rcases stabilize_all_pairs b1 (n * n) (Nat.le_refl (n * n)) with ⟨g2, hg2, hpairs⟩
  let g : Nat → Nat := fun i => g1 (g2 i)
  let b : Nat → Fin n → Nat := fun i => a (g i)
  have hg_mono : ∀ i j, i < j → g i < g j := fun i j hij => hg1 _ _ (hg2 i j hij)
  have hb_coords : ∀ r : Fin n, (∃ v : Nat, ∀ i, b i r = v) ∨ (∀ i j, i < j → b i r < b j r) := by
    intro r
    rcases hcoords r r.isLt with ⟨v, hv⟩ | hinc
    · exact Or.inl ⟨v, fun i => hv (g2 i)⟩
    · exact Or.inr (fun i j hij => hinc _ _ (hg2 i j hij))
  have hb_pairs : ∀ r1 r2 : Fin n, ∀ i j : Nat, b i r1 = b i r2 ↔ b j r1 = b j r2 := by
    intro r1 r2 i j
    have hlt : r1.val * n + r2.val < n * n := by
      have : (r1.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n r1.isLt
      rw [Nat.add_mul, Nat.one_mul] at this
      have := r2.isLt; omega
    exact hpairs r1 r2 hlt i j
  -- Bound all parameters c and all values of b 0 (which includes all constant coordinates)
  let cN : Fin p → Nat := c
  let M := freshNat (List.ofFn cN ++ List.ofFn (b 0))
  have hM_c : ∀ k : Fin p, cN k < M := by
    intro k
    have hmem : cN k ∈ List.ofFn cN ++ List.ofFn (b 0) :=
      List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
    -- freshNat L = L.foldl max 0 + 1, so every x ∈ L satisfies x < freshNat L
    have hfold : ∀ (K : List Nat) (acc : Nat), ∀ x ∈ K, x ≤ K.foldl max acc := by
      intro K; induction K with
      | nil => intro _ _ hx; cases hx
      | cons y ys ihy =>
        intro acc x hx; dsimp only [List.foldl]
        rcases List.mem_cons.mp hx with rfl | hys
        · have hacc : ∀ (Q : List Nat) (a : Nat), a ≤ Q.foldl max a := by
            intro Q; induction Q with
            | nil => intro a; exact Nat.le_refl a
            | cons z zs ihz => intro a; dsimp only [List.foldl]; exact Nat.le_trans (Nat.le_max_left a z) (ihz _)
          exact Nat.le_trans (Nat.le_max_right acc x) (hacc ys _)
        · exact ihy _ x hys
    have := hfold _ 0 (cN k) hmem
    unfold M freshNat; omega
  have hM_b0 : ∀ r : Fin n, b 0 r < M := by
    intro r
    have hmem : b 0 r ∈ List.ofFn cN ++ List.ofFn (b 0) :=
      List.mem_append_right _ (List.mem_ofFn.mpr ⟨r, rfl⟩)
    have hfold : ∀ (K : List Nat) (acc : Nat), ∀ x ∈ K, x ≤ K.foldl max acc := by
      intro K; induction K with
      | nil => intro _ _ hx; cases hx
      | cons y ys ihy =>
        intro acc x hx; dsimp only [List.foldl]
        rcases List.mem_cons.mp hx with rfl | hys
        · have hacc : ∀ (Q : List Nat) (a : Nat), a ≤ Q.foldl max a := by
            intro Q; induction Q with
            | nil => intro a; exact Nat.le_refl a
            | cons z zs ihz => intro a; dsimp only [List.foldl]; exact Nat.le_trans (Nat.le_max_left a z) (ihz _)
          exact Nat.le_trans (Nat.le_max_right acc x) (hacc ys _)
        · exact ihy _ x hys
    have := hfold _ 0 (b 0 r) hmem
    unfold M freshNat; omega
  have hinc_ge : ∀ f : Nat → Nat, (∀ i j, i < j → f i < f j) → ∀ i, i ≤ f i := by
    intro f hf i
    induction i with
    | zero => omega
    | succ i ih => have := hf i (i + 1) (by omega); omega
  let i0 := M
  let M1 := freshNat (List.ofFn cN ++ List.ofFn (b i0))
  have hM1_bi0 : ∀ r : Fin n, b i0 r < M1 := by
    intro r
    have hmem : b i0 r ∈ List.ofFn cN ++ List.ofFn (b i0) :=
      List.mem_append_right _ (List.mem_ofFn.mpr ⟨r, rfl⟩)
    have hfold : ∀ (K : List Nat) (acc : Nat), ∀ x ∈ K, x ≤ K.foldl max acc := by
      intro K; induction K with
      | nil => intro _ _ hx; cases hx
      | cons y ys ihy =>
        intro acc x hx; dsimp only [List.foldl]
        rcases List.mem_cons.mp hx with rfl | hys
        · have hacc : ∀ (Q : List Nat) (a : Nat), a ≤ Q.foldl max a := by
            intro Q; induction Q with
            | nil => intro a; exact Nat.le_refl a
            | cons z zs ihz => intro a; dsimp only [List.foldl]; exact Nat.le_trans (Nat.le_max_left a z) (ihz _)
          exact Nat.le_trans (Nat.le_max_right acc x) (hacc ys _)
        · exact ihy _ x hys
    have := hfold _ 0 (b i0 r) hmem
    unfold M1 freshNat; omega
  let j0 := M1 + i0 + 1
  -- Check that swapping i0 and j0 preserves all pairwise equalities in (b i0, b j0, c)
  have hcross : ∀ r1 r2 : Fin n, b i0 r1 = b j0 r2 ↔ b j0 r1 = b i0 r2 := by
    intro r1 r2
    rcases hb_coords r1 with ⟨v1, hv1⟩ | hinc1 <;> rcases hb_coords r2 with ⟨v2, hv2⟩ | hinc2
    · rw [hv1 i0, hv1 j0, hv2 i0, hv2 j0]
    · have h1 : b i0 r1 < M1 := hM1_bi0 r1
      have h2 : j0 ≤ b j0 r2 := hinc_ge (fun i => b i r2) hinc2 j0
      have h3 : b 0 r1 = v1 := hv1 0
      have h4 : b 0 r1 < M := hM_b0 r1
      have h5 : i0 ≤ b i0 r2 := hinc_ge (fun i => b i r2) hinc2 i0
      have h6 : b j0 r1 = v1 := hv1 j0
      constructor <;> intro h <;> omega
    · have h1 : b i0 r1 ≥ i0 := hinc_ge (fun i => b i r1) hinc1 i0
      have h2 : b j0 r2 = v2 := hv2 j0
      have h3 : b 0 r2 = v2 := hv2 0
      have h4 : b 0 r2 < M := hM_b0 r2
      have h5 : j0 ≤ b j0 r1 := hinc_ge (fun i => b i r1) hinc1 j0
      have h6 : b i0 r2 < M1 := hM1_bi0 r2
      constructor <;> intro h <;> omega
    · have h1 : b i0 r1 < M1 := hM1_bi0 r1
      have h2 : j0 ≤ b j0 r2 := hinc_ge (fun i => b i r2) hinc2 j0
      have h3 : j0 ≤ b j0 r1 := hinc_ge (fun i => b i r1) hinc1 j0
      have h4 : b i0 r2 < M1 := hM1_bi0 r2
      constructor <;> intro h <;> omega
  have hparam : ∀ (r : Fin n) (k : Fin p), b i0 r = c k ↔ b j0 r = c k := by
    intro r k
    rcases hb_coords r with ⟨v, hv⟩ | hinc
    · rw [hv i0, hv j0]
    · have h1 : i0 ≤ b i0 r := hinc_ge (fun i => b i r) hinc i0
      have h2 : j0 ≤ b j0 r := hinc_ge (fun i => b i r) hinc j0
      have h3 : cN k < M := hM_c k
      change b i0 r = cN k ↔ b j0 r = cN k
      constructor <;> intro h <;> omega
  let v1 := appendVal (flattenTuple hn (fun k : Fin 2 => if k.val = 0 then b i0 else b j0)) c
  let v2 := appendVal (flattenTuple hn (fun k : Fin 2 => if k.val = 0 then b j0 else b i0)) c
  have hpat : ∀ u w : Fin (2 * n + p), v1 u = v1 w ↔ v2 u = v2 w := by
    intro u w
    -- Unpack each of u, w into: block 0 (< n), block 1 (n ≤ · < 2n), or param (≥ 2n)
    have hval : ∀ (x : Fin (2 * n + p)),
        (∃ r : Fin n, v1 x = b i0 r ∧ v2 x = b j0 r) ∨
        (∃ r : Fin n, v1 x = b j0 r ∧ v2 x = b i0 r) ∨
        (∃ k : Fin p, v1 x = c k ∧ v2 x = c k) := by
      intro x
      by_cases hx : x.val < 2 * n
      · by_cases hx0 : x.val / n = 0
        · left
          refine ⟨⟨x.val % n, Nat.mod_lt x.val hn⟩, ?_, ?_⟩ <;>
            (dsimp only [v1, v2, appendVal, flattenTuple]; simp only [hx, hx0, ↓reduceDIte, ↓reduceIte])
        · right; left
          refine ⟨⟨x.val % n, Nat.mod_lt x.val hn⟩, ?_, ?_⟩ <;>
            (dsimp only [v1, v2, appendVal, flattenTuple]; simp only [hx, hx0, ↓reduceDIte, ↓reduceIte])
      · right; right
        refine ⟨⟨x.val - 2 * n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hx) x.isLt⟩, ?_, ?_⟩ <;>
          (dsimp only [v1, v2, appendVal]; simp only [hx, ↓reduceDIte]; rfl)
    rcases hval u with ⟨r1, hu1, hu2⟩ | ⟨r1, hu1, hu2⟩ | ⟨k1, hu1, hu2⟩ <;>
    rcases hval w with ⟨r2, hw1, hw2⟩ | ⟨r2, hw1, hw2⟩ | ⟨k2, hw1, hw2⟩ <;>
    rw [hu1, hu2, hw1, hw2]
    · exact hb_pairs r1 r2 i0 j0
    · exact hcross r1 r2
    · exact hparam r1 k2
    · constructor <;> intro h
      · exact ((hcross r2 r1).mp h.symm).symm
      · exact ((hcross r2 r1).mpr h.symm).symm
    · exact (hb_pairs r1 r2 i0 j0).symm
    · exact (hparam r1 k2).symm
    · constructor <;> intro h
      · exact ((hparam r2 k1).mp h.symm).symm
      · exact ((hparam r2 k1).mpr h.symm).symm
    · constructor <;> intro h
      · exact ((hparam r2 k1).mpr h.symm).symm
      · exact ((hparam r2 k1).mp h.symm).symm
  have heq : evalForm PureInfSet φ v1 ↔ evalForm PureInfSet φ v2 := by
    rw [he v1, he v2]
    exact evalForm_eq_pattern ψ hq v1 v2 hpat
  have hlt : g i0 < g j0 := hg_mono i0 j0 (by omega)
  have h1 : evalForm PureInfSet φ v1 := (ha (g i0) (g j0)).mp hlt
  have h2 : evalForm PureInfSet φ v2 := heq.mp h1
  have hgt : g j0 < g i0 := (ha (g j0) (g i0)).mpr h2
  omega

-- ============================================================================
-- Part 4: Negative Resolution of Question 1 & Non-Transitivity
-- ============================================================================

private lemma pureInfSet_wti_pairOrder : WeaklyTraceInterprets PureInfSet PairOrderGraph := by
  let f : PairOrderGraph.Carrier → Fin 2 → Nat :=
    fun p k => if k.val = 0 then p.val.1 else p.val.2
  have hfinj : ∀ a b, f a = f b → a = b := by
    intro a b hab
    have h0 := congrFun hab ⟨0, by omega⟩
    have h1 := congrFun hab ⟨1, by omega⟩
    dsimp only [f] at h0 h1
    apply Subtype.ext
    exact Prod.ext h0 h1
  refine ⟨2, by omega, f, hfinj, fun r => ?_⟩
  cases r
  let φ : Form EmptySig (2 * 2) := Form.eq ⟨1, by omega⟩ ⟨2, by omega⟩
  refine ⟨φ, fun t => Iff.rfl⟩

private def orderFormulaPairGraph : Form BinRelSig 2 :=
  -- ∃ z (var 2), E(x (0), z (2)) ∧ ∃ w (var 3), E(z (2), w (3)) ∧ E(y (1), w (3))
  Form.ex (fAnd
    (Form.rel () (fun k : Fin 2 => if k.val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩))
    (Form.ex (fAnd
      (Form.rel () (fun k : Fin 2 => if k.val = 0 then ⟨2, by omega⟩ else ⟨3, by omega⟩))
      (Form.rel () (fun k : Fin 2 => if k.val = 0 then ⟨1, by omega⟩ else ⟨3, by omega⟩)))))

private lemma eval_orderFormulaPairGraph (i j : Nat) :
    i < j ↔ evalForm PairOrderGraph orderFormulaPairGraph
      (fun k : Fin 2 => if k.val = 0 then ⟨(0, i + 1), by omega⟩ else ⟨(0, j + 1), by omega⟩) := by
  unfold orderFormulaPairGraph
  simp only [evalForm, eval_fAnd, PairOrderGraph, snocVal]
  constructor
  · intro hij
    refine ⟨⟨(i + 1, j + 1), by omega⟩, rfl, ⟨(j + 1, j + 2), by omega⟩, rfl, rfl⟩
  · rintro ⟨⟨⟨z1, z2⟩, hz⟩, h1, ⟨⟨w1, w2⟩, _⟩, h2, h3⟩
    change i + 1 = z1 at h1
    change z2 = w1 at h2
    change j + 1 = w1 at h3
    omega

private lemma pairOrder_wti_natOrder : WeaklyTraceInterprets PairOrderGraph NatOrderStruct := by
  let f : Nat → Fin 1 → PairOrderGraph.Carrier := fun i _ => ⟨(0, i + 1), by omega⟩
  have hfinj : ∀ a b, f a = f b → a = b := by
    intro a b hab
    have h := congrFun hab ⟨0, Nat.zero_lt_one⟩
    have hv := congrArg (fun x => x.val.2) h
    dsimp only [f] at hv
    omega
  refine ⟨1, Nat.zero_lt_one, f, hfinj, fun r => ?_⟩
  cases r
  let g : Fin 2 → Fin (2 * 1) := fun k => ⟨k.val, by omega⟩
  refine ⟨reindexForm g orderFormulaPairGraph, fun t => ?_⟩
  let t0 : Nat := t ⟨0, Nat.zero_lt_succ 1⟩
  let t1 : Nat := t ⟨1, Nat.lt_succ_self 1⟩
  have h1 := eval_orderFormulaPairGraph t0 t1
  have hfun : (fun i : Fin 2 => flattenTuple Nat.zero_lt_one (fun j => f (t j)) (g i)) =
      (fun k : Fin 2 => if k.val = 0 then ⟨(0, t0 + 1), by omega⟩
                        else ⟨(0, t1 + 1), by omega⟩) := by
    funext i
    rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl <;> (dsimp only [flattenTuple, g, f, t0, t1]; simp; rfl)
  rw [← hfun] at h1
  exact h1.trans (evalForm_reindex PairOrderGraph g orderFormulaPairGraph _).symm

private lemma pairOrder_hasOrderProperty : HasOrderProperty PairOrderGraph :=
  (hasOrderProperty_iff_wtiParam_nat PairOrderGraph).mpr
    (wti_imp_wtiParam PairOrderGraph NatOrderStruct pairOrder_wti_natOrder)

end OMA.P_mo_394205

open OMA.S_mo_394205 OMA.P_mo_394205 in
theorem OMA.solution : type_of% @OMA.S_mo_394205.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun M N => traceDefines_imp_wtiParam M N,
           fun M N => wti_imp_wtiParam M N,
           fun M => refl_traceDefines_and_wti M,
           fun M1 M2 M3 => traceDefines_trans M1 M2 M3,
           fun he => iso_imp_traceDefines_and_wti he⟩
  · exact ⟨fun M N => stability_transfer M N,
           fun M => hasOrderProperty_iff_wtiParam_nat M⟩
  · exact ⟨fun _ φ => pureInfSet_qe φ, pureInfSet_stronglyMinimal, pureInfSet_stable⟩
  · have hnotTD : ¬ TraceDefines PureInfSet PairOrderGraph :=
      fun htd => stability_transfer PureInfSet PairOrderGraph htd pureInfSet_stable pairOrder_hasOrderProperty
    have hnotWTI : ¬ WeaklyTraceInterpretsParam PureInfSet NatOrderStruct :=
      fun hw => pureInfSet_stable ((hasOrderProperty_iff_wtiParam_nat PureInfSet).mpr hw)
    exact ⟨pureInfSet_wti_pairOrder, pairOrder_hasOrderProperty, hnotTD,
           pairOrder_wti_natOrder, hnotWTI,
           EmptySig, BinRelSig, PureInfSet, PairOrderGraph,
           pureInfSet_stronglyMinimal, pureInfSet_stable,
           pureInfSet_wti_pairOrder, fun h => h pairOrder_hasOrderProperty, hnotTD⟩

