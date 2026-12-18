import OMAStatements.S_mo_501698

namespace OMA.S_mo_501698

/-! ### Part 1: First-Order Arithmetic Reducibility & Join -/

private def liftTerm : ArithTerm → ArithTerm
  | .var k => .var (k + 1)
  | .zero => .zero
  | .succ t => .succ (liftTerm t)
  | .add t₁ t₂ => .add (liftTerm t₁) (liftTerm t₂)
  | .mul t₁ t₂ => .mul (liftTerm t₁) (liftTerm t₂)
  | .pow2 t => .pow2 (liftTerm t)

private lemma evalTerm_lift (env : Nat → Nat) (v : Nat) (t : ArithTerm) :
    evalTerm (extendEnv env v) (liftTerm t) = evalTerm env t := by
  induction t with
  | var k => rfl
  | zero => rfl
  | succ t ih => simp only [liftTerm, evalTerm, ih]
  | add t₁ t₂ ih₁ ih₂ => simp only [liftTerm, evalTerm, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp only [liftTerm, evalTerm, ih₁, ih₂]
  | pow2 t ih => simp only [liftTerm, evalTerm, ih]

private def substOracle (ψ : ArithForm) : ArithForm → ArithForm
  | .eq t₁ t₂ => .eq t₁ t₂
  | .oracle t => .ex (.and (.eq (.var 0) (liftTerm t)) ψ)
  | .neg φ => .neg (substOracle ψ φ)
  | .and φ₁ φ₂ => .and (substOracle ψ φ₁) (substOracle ψ φ₂)
  | .or φ₁ φ₂ => .or (substOracle ψ φ₁) (substOracle ψ φ₂)
  | .ex φ => .ex (substOracle ψ φ)

private lemma evalForm_substOracle {y z : Cantor} {ψ : ArithForm}
    (hψ : ∀ (n : Nat) (env : Nat → Nat), y n = true ↔ evalForm z (extendEnv env n) ψ)
    (φ : ArithForm) :
    ∀ env : Nat → Nat, evalForm z env (substOracle ψ φ) ↔ evalForm y env φ := by
  induction φ with
  | eq t₁ t₂ => intro _; exact Iff.rfl
  | oracle t =>
    intro env
    simp only [substOracle, evalForm, evalTerm, extendEnv, evalTerm_lift]
    constructor
    · rintro ⟨v, hv_eq, hv⟩
      rw [hv_eq] at hv
      exact (hψ _ env).mpr hv
    · intro ht
      exact ⟨evalTerm env t, rfl, (hψ _ env).mp ht⟩
  | neg φ ih =>
    intro env
    simp only [substOracle, evalForm]
    exact not_congr (ih env)
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro env
    simp only [substOracle, evalForm]
    exact and_congr (ih₁ env) (ih₂ env)
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro env
    simp only [substOracle, evalForm]
    exact or_congr (ih₁ env) (ih₂ env)
  | ex φ ih =>
    intro env
    simp only [substOracle, evalForm]
    exact exists_congr (fun v => ih (extendEnv env v))

private lemma arithLe_refl (x : Cantor) : ArithLe x x :=
  ⟨.oracle (.var 0), fun _ _ => Iff.rfl⟩

private lemma arithLe_trans {x y z : Cantor} (hxy : ArithLe x y) (hyz : ArithLe y z) :
    ArithLe x z := by
  rcases hxy with ⟨φ, hφ⟩
  rcases hyz with ⟨ψ, hψ⟩
  refine ⟨substOracle ψ φ, fun n env => ?_⟩
  rw [evalForm_substOracle hψ φ (extendEnv env n)]
  exact hφ n env

private lemma arithEquiv_symm {x y : Cantor} (h : ArithEquiv x y) : ArithEquiv y x :=
  ⟨h.2, h.1⟩

private def twoTerm : ArithTerm := .succ (.succ .zero)

private lemma arithLe_join_left (x y : Cantor) : ArithLe x (arithJoin x y) := by
  refine ⟨.oracle (.mul twoTerm (.var 0)), fun n env => ?_⟩
  simp only [evalForm, evalTerm, twoTerm, extendEnv, arithJoin]
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  rw [if_pos hmod, hdiv]

private lemma arithLe_join_right (x y : Cantor) : ArithLe y (arithJoin x y) := by
  refine ⟨.oracle (.succ (.mul twoTerm (.var 0))), fun n env => ?_⟩
  simp only [evalForm, evalTerm, twoTerm, extendEnv, arithJoin]
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [if_neg hmod, hdiv]

private lemma arithLe_join_lub {x y z : Cantor} (hx : ArithLe x z) (hy : ArithLe y z) :
    ArithLe (arithJoin x y) z := by
  rcases hx with ⟨φx, hφx⟩
  rcases hy with ⟨φy, hφy⟩
  refine ⟨.or (.ex (.and (.eq (.var 1) (.mul twoTerm (.var 0))) φx))
              (.ex (.and (.eq (.var 1) (.succ (.mul twoTerm (.var 0)))) φy)), fun n env => ?_⟩
  simp only [evalForm, evalTerm, twoTerm, extendEnv, arithJoin]
  by_cases hmod : n % 2 = 0
  · rw [if_pos hmod]
    constructor
    · intro h
      left
      exact ⟨n / 2, by omega, (hφx (n / 2) (extendEnv env n)).mp h⟩
    · rintro (⟨k, hk, hxk⟩ | ⟨k, hk, _⟩)
      · have hk' : k = n / 2 := by omega
        rw [hk'] at hxk
        exact (hφx (n / 2) (extendEnv env n)).mpr hxk
      · omega
  · rw [if_neg hmod]
    constructor
    · intro h
      right
      exact ⟨n / 2, by omega, (hφy (n / 2) (extendEnv env n)).mp h⟩
    · rintro (⟨k, hk, _⟩ | ⟨k, hk, hyk⟩)
      · omega
      · have hk' : k = n / 2 := by omega
        rw [hk'] at hyk
        exact (hφy (n / 2) (extendEnv env n)).mpr hyk

/-! ### Part 2: Perfect Trees, Uncountability, and Coding Trees -/

private lemma closed_append (T : PerfectTree) (s t : List Bool)
    (h : T.mem (s ++ t) = true) : T.mem s = true := by
  have haux : ∀ (u : List Bool) (s : List Bool), T.mem (s ++ u.reverse) = true → T.mem s = true := by
    intro u
    induction u with
    | nil => intro s hs; simpa using hs
    | cons b u ih =>
      intro s hs
      rw [List.reverse_cons, ← List.append_assoc] at hs
      exact ih s (T.prefix_closed (s ++ u.reverse) b hs)
  rw [← List.reverse_reverse t] at h
  exact haux t.reverse s h

private lemma init_len (x : Cantor) (n : Nat) : (prefixOf x n).length = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [prefixOf, List.length_append, ih]

private lemma init_eq_take (x : Cantor) (n : Nat) :
    (prefixOf x n).length = n ∧ ∀ k (hk : k < n), (prefixOf x n)[k]'(by rw [init_len]; exact hk) = x k := by
  induction n with
  | zero => exact ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ m ih =>
    rcases ih with ⟨hlen, hget⟩
    refine ⟨init_len x (m + 1), fun k hk => ?_⟩
    by_cases hkm : k < m
    · simp only [prefixOf]
      rw [List.getElem_append_left (by rw [hlen]; exact hkm)]
      exact hget k hkm
    · have heq : k = m := by omega
      subst heq
      simp only [prefixOf]
      rw [List.getElem_append_right (by rw [hlen]; exact Nat.le_refl k)]
      have h0 : k - (prefixOf x k).length = 0 := by rw [hlen]; omega
      simp [h0]

private lemma perfect_uncountable (T : PerfectTree) (g : Nat → Cantor) :
    ∃ x : Cantor, IsBranch T x ∧ ∀ n : Nat, x ≠ g n := by
  -- Construct a strictly growing chain of nodes s_n ∈ T avoiding g n at step n.
  let step : Nat → { s : List Bool // T.mem s = true } → { s : List Bool // T.mem s = true } :=
    fun n ⟨s, hs⟩ =>
      let t := Classical.choose (T.perfect s hs)
      let ht := Classical.choose_spec (T.perfect s hs)
      if g n (s ++ t).length = true then
        ⟨s ++ t ++ [false], ht.1⟩
      else
        ⟨s ++ t ++ [true], ht.2⟩
  let chain : Nat → { s : List Bool // T.mem s = true } :=
    fun n => Nat.rec ⟨[], T.nonempty⟩ step n
  have hstep_val : ∀ n, (chain (n + 1)).1 =
      if g n ((chain n).1 ++ Classical.choose (T.perfect (chain n).1 (chain n).2)).length = true
      then (chain n).1 ++ Classical.choose (T.perfect (chain n).1 (chain n).2) ++ [false]
      else (chain n).1 ++ Classical.choose (T.perfect (chain n).1 (chain n).2) ++ [true] := by
    intro n
    dsimp only [chain, step]
    split <;> rfl
  have hstep_pref : ∀ n, ∃ u : List Bool, u.length ≥ 1 ∧ (chain (n + 1)).1 = (chain n).1 ++ u := by
    intro n
    rw [hstep_val n]
    let t := Classical.choose (T.perfect (chain n).1 (chain n).2)
    by_cases hg : g n ((chain n).1 ++ t).length = true
    · rw [if_pos hg]
      exact ⟨t ++ [false], by simp [List.length_append], by rw [List.append_assoc]⟩
    · rw [if_neg hg]
      exact ⟨t ++ [true], by simp [List.length_append], by rw [List.append_assoc]⟩
  have hlen_ge : ∀ n, n ≤ (chain n).1.length := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 0
    | succ m ih =>
      rcases hstep_pref m with ⟨u, hu, hEq⟩
      rw [hEq, List.length_append]
      omega
  have hchain_pref : ∀ m n, m ≤ n → ∃ u : List Bool, (chain n).1 = (chain m).1 ++ u := by
    intro m n hmn
    induction n with
    | zero =>
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm0; exact ⟨[], by simp⟩
    | succ k ih =>
      by_cases hmk : m ≤ k
      · rcases ih hmk with ⟨u1, hu1⟩
        rcases hstep_pref k with ⟨u2, _, hu2⟩
        exact ⟨u1 ++ u2, by rw [hu2, hu1, List.append_assoc]⟩
      · have heq : m = k + 1 := by omega
        subst heq; exact ⟨[], by simp⟩
  let x : Cantor := fun k => (chain (k + 1)).1[k]'(by have := hlen_ge (k + 1); omega)
  have hx_eq : ∀ n k (hk : k < (chain n).1.length), (chain n).1[k]'hk = x k := by
    have hget_app : ∀ {l1 l2 u : List Bool} {k : Nat} (h1 : k < l1.length) (h2 : k < l2.length),
        l1 = l2 ++ u → l1[k]'h1 = l2[k]'h2 := by
      intro l1 l2 u k h1 h2 heq
      subst heq
      exact List.getElem_append_left h2
    intro n k hk
    dsimp only [x]
    by_cases hle : k + 1 ≤ n
    · rcases hchain_pref (k + 1) n hle with ⟨u, hu⟩
      have hk1 : k < (chain (k + 1)).1.length := by have := hlen_ge (k + 1); omega
      exact hget_app hk hk1 hu
    · have hle2 : n ≤ k + 1 := by omega
      rcases hchain_pref n (k + 1) hle2 with ⟨u, hu⟩
      have hk1 : k < (chain (k + 1)).1.length := by have := hlen_ge (k + 1); omega
      exact (hget_app hk1 hk hu).symm
  have hpref_eq : ∀ n, prefixOf x (chain n).1.length = (chain n).1 := by
    intro n
    apply List.ext_getElem
    · exact (init_eq_take x (chain n).1.length).1
    · intro k h1 h2
      rw [(init_eq_take x (chain n).1.length).2 k h2]
      exact (hx_eq n k h2).symm
  refine ⟨x, ?_, ?_⟩
  · intro n
    have hle : n ≤ (chain n).1.length := hlen_ge n
    have hsplit : (chain n).1 = prefixOf x n ++ (chain n).1.drop n := by
      rw [← hpref_eq n]
      have htake : (prefixOf x (chain n).1.length).take n = prefixOf x n := by
        apply List.ext_getElem
        · rw [List.length_take, (init_eq_take x _).1, (init_eq_take x n).1]
          exact Nat.min_eq_left hle
        · intro k h1 h2
          have h2' : k < n := by rwa [init_len] at h2
          rw [List.getElem_take, (init_eq_take x _).2 k (Nat.lt_of_lt_of_le h2' hle),
              (init_eq_take x n).2 k h2']
      rw [← htake]
      exact (List.take_append_drop n (prefixOf x (chain n).1.length)).symm
    have hmem : T.mem (prefixOf x n ++ (chain n).1.drop n) = true := by
      rw [← hsplit]; exact (chain n).2
    exact closed_append T (prefixOf x n) _ hmem
  · intro n hxeq
    let s := (chain n).1
    let hs := (chain n).2
    let t := Classical.choose (T.perfect s hs)
    let k := (s ++ t).length
    have hnext : (chain (n + 1)).1 =
        if g n k = true then s ++ t ++ [false] else s ++ t ++ [true] := hstep_val n
    have hk_lt : k < (chain (n + 1)).1.length := by
      rw [hnext]
      split <;> simp [List.length_append, k]
    have hxk : x k = (chain (n + 1)).1[k]'hk_lt := (hx_eq (n + 1) k hk_lt).symm
    have hgk : x k = g n k := congrFun hxeq k
    rw [hgk] at hxk
    have hget_last : ∀ (b : Bool) (l : List Bool) (hl : k < l.length),
        l = s ++ t ++ [b] → l[k]'hl = b := by
      rintro b _ hl rfl
      rw [List.getElem_append_right (Nat.le_refl k)]
      simp [k]
    cases hg : g n k
    · rw [hg] at hxk
      have hnext' : (chain (n + 1)).1 = s ++ t ++ [true] := by rw [hnext, hg]; rfl
      rw [hget_last true _ hk_lt hnext'] at hxk
      exact Bool.noConfusion hxk
    · rw [hg] at hxk
      have hnext' : (chain (n + 1)).1 = s ++ t ++ [false] := by rw [hnext, hg]; rfl
      rw [hget_last false _ hk_lt hnext'] at hxk
      exact Bool.noConfusion hxk

/-! ### Countability of ArithForm (via Cantor Pairing) -/

private def pairNat (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + a

private def unpairNat : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let p := unpairNat n
    if p.2 = 0 then (0, p.1 + 1) else (p.1 + 1, p.2 - 1)

private lemma unpair_le_fst (n : Nat) : (unpairNat n).1 ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    dsimp only [unpairNat]
    split <;> omega

private lemma unpair_le_snd (n : Nat) : (unpairNat n).2 ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    dsimp only [unpairNat]
    have h1 := unpair_le_fst k
    split <;> omega

private lemma unpair_surj (a b : Nat) : ∃ n : Nat, unpairNat n = (a, b) := by
  have haux : ∀ s a b : Nat, a + b = s → ∃ n, unpairNat n = (a, b) := by
    intro s
    induction s with
    | zero =>
      intro a b h
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; exact ⟨0, rfl⟩
    | succ s ih =>
      intro a
      induction a with
      | zero =>
        intro b h
        have hb : b = s + 1 := by omega
        subst hb
        rcases ih s 0 (Nat.add_zero s) with ⟨n, hn⟩
        exact ⟨n + 1, by dsimp only [unpairNat]; rw [hn]; rfl⟩
      | succ a' iha =>
        intro b h
        rcases iha (b + 1) (by omega) with ⟨n, hn⟩
        exact ⟨n + 1, by dsimp only [unpairNat]; rw [hn]; simp⟩
  exact haux (a + b) a b rfl

private def decodeTerm (n : Nat) : ArithTerm :=
  if h0 : n % 6 = 0 then .var (n / 6)
  else if h1 : n % 6 = 1 then .zero
  else if h2 : n % 6 = 2 then
    have : n / 6 < n := Nat.div_lt_self (by omega) (by decide)
    .succ (decodeTerm (n / 6))
  else if h3 : n % 6 = 3 then
    have hlt : n / 6 < n := Nat.div_lt_self (by omega) (by decide)
    have ha : (unpairNat (n / 6)).1 < n := Nat.lt_of_le_of_lt (unpair_le_fst _) hlt
    have hb : (unpairNat (n / 6)).2 < n := Nat.lt_of_le_of_lt (unpair_le_snd _) hlt
    .add (decodeTerm (unpairNat (n / 6)).1) (decodeTerm (unpairNat (n / 6)).2)
  else if h4 : n % 6 = 4 then
    have hlt : n / 6 < n := Nat.div_lt_self (by omega) (by decide)
    have ha : (unpairNat (n / 6)).1 < n := Nat.lt_of_le_of_lt (unpair_le_fst _) hlt
    have hb : (unpairNat (n / 6)).2 < n := Nat.lt_of_le_of_lt (unpair_le_snd _) hlt
    .mul (decodeTerm (unpairNat (n / 6)).1) (decodeTerm (unpairNat (n / 6)).2)
  else
    have : n / 6 < n := Nat.div_lt_self (by omega) (by decide)
    .pow2 (decodeTerm (n / 6))
termination_by n

private lemma decodeTerm_surj (t : ArithTerm) : ∃ n : Nat, decodeTerm n = t := by
  induction t with
  | var k =>
    refine ⟨6 * k, ?_⟩
    rw [decodeTerm]
    have hm : (6 * k) % 6 = 0 := by omega
    have hd : (6 * k) / 6 = k := by omega
    simp [hm, hd]
  | zero =>
    exact ⟨1, by rw [decodeTerm]; rfl⟩
  | succ t ih =>
    rcases ih with ⟨m, rfl⟩
    refine ⟨6 * m + 2, ?_⟩
    rw [decodeTerm]
    have hm : (6 * m + 2) % 6 = 2 := by omega
    have hd : (6 * m + 2) / 6 = m := by omega
    simp [hm, hd]
  | add t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨m₁, rfl⟩
    rcases ih₂ with ⟨m₂, rfl⟩
    rcases unpair_surj m₁ m₂ with ⟨p, hp⟩
    refine ⟨6 * p + 3, ?_⟩
    rw [decodeTerm]
    have hm : (6 * p + 3) % 6 = 3 := by omega
    have hd : (6 * p + 3) / 6 = p := by omega
    simp [hm, hd, hp]
  | mul t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨m₁, rfl⟩
    rcases ih₂ with ⟨m₂, rfl⟩
    rcases unpair_surj m₁ m₂ with ⟨p, hp⟩
    refine ⟨6 * p + 4, ?_⟩
    rw [decodeTerm]
    have hm : (6 * p + 4) % 6 = 4 := by omega
    have hd : (6 * p + 4) / 6 = p := by omega
    simp [hm, hd, hp]
  | pow2 t ih =>
    rcases ih with ⟨m, rfl⟩
    refine ⟨6 * m + 5, ?_⟩
    rw [decodeTerm]
    have hm : (6 * m + 5) % 6 = 5 := by omega
    have hd : (6 * m + 5) / 6 = m := by omega
    simp [hm, hd]

private def decodeForm (n : Nat) : ArithForm :=
  if h0 : n % 6 = 0 then
    .eq (decodeTerm (unpairNat (n / 6)).1) (decodeTerm (unpairNat (n / 6)).2)
  else if h1 : n % 6 = 1 then
    .oracle (decodeTerm (n / 6))
  else if h2 : n % 6 = 2 then
    have : n / 6 < n := Nat.div_lt_self (by omega) (by decide)
    .neg (decodeForm (n / 6))
  else if h3 : n % 6 = 3 then
    have hlt : n / 6 < n := Nat.div_lt_self (by omega) (by decide)
    have ha : (unpairNat (n / 6)).1 < n := Nat.lt_of_le_of_lt (unpair_le_fst _) hlt
    have hb : (unpairNat (n / 6)).2 < n := Nat.lt_of_le_of_lt (unpair_le_snd _) hlt
    .and (decodeForm (unpairNat (n / 6)).1) (decodeForm (unpairNat (n / 6)).2)
  else if h4 : n % 6 = 4 then
    have hlt : n / 6 < n := Nat.div_lt_self (by omega) (by decide)
    have ha : (unpairNat (n / 6)).1 < n := Nat.lt_of_le_of_lt (unpair_le_fst _) hlt
    have hb : (unpairNat (n / 6)).2 < n := Nat.lt_of_le_of_lt (unpair_le_snd _) hlt
    .or (decodeForm (unpairNat (n / 6)).1) (decodeForm (unpairNat (n / 6)).2)
  else
    have : n / 6 < n := Nat.div_lt_self (by omega) (by decide)
    .ex (decodeForm (n / 6))
termination_by n

private lemma decodeForm_surj (φ : ArithForm) : ∃ n : Nat, decodeForm n = φ := by
  induction φ with
  | eq t₁ t₂ =>
    rcases decodeTerm_surj t₁ with ⟨m₁, rfl⟩
    rcases decodeTerm_surj t₂ with ⟨m₂, rfl⟩
    rcases unpair_surj m₁ m₂ with ⟨p, hp⟩
    refine ⟨6 * p, ?_⟩
    rw [decodeForm]
    have hm : (6 * p) % 6 = 0 := by omega
    have hd : (6 * p) / 6 = p := by omega
    simp [hm, hd, hp]
  | oracle t =>
    rcases decodeTerm_surj t with ⟨m, rfl⟩
    refine ⟨6 * m + 1, ?_⟩
    rw [decodeForm]
    have hm : (6 * m + 1) % 6 = 1 := by omega
    have hd : (6 * m + 1) / 6 = m := by omega
    simp [hm, hd]
  | neg φ ih =>
    rcases ih with ⟨m, rfl⟩
    refine ⟨6 * m + 2, ?_⟩
    rw [decodeForm]
    have hm : (6 * m + 2) % 6 = 2 := by omega
    have hd : (6 * m + 2) / 6 = m := by omega
    simp [hm, hd]
  | and φ₁ φ₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨m₁, rfl⟩
    rcases ih₂ with ⟨m₂, rfl⟩
    rcases unpair_surj m₁ m₂ with ⟨p, hp⟩
    refine ⟨6 * p + 3, ?_⟩
    rw [decodeForm]
    have hm : (6 * p + 3) % 6 = 3 := by omega
    have hd : (6 * p + 3) / 6 = p := by omega
    simp [hm, hd, hp]
  | or φ₁ φ₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨m₁, rfl⟩
    rcases ih₂ with ⟨m₂, rfl⟩
    rcases unpair_surj m₁ m₂ with ⟨p, hp⟩
    refine ⟨6 * p + 4, ?_⟩
    rw [decodeForm]
    have hm : (6 * p + 4) % 6 = 4 := by omega
    have hd : (6 * p + 4) / 6 = p := by omega
    simp [hm, hd, hp]
  | ex φ ih =>
    rcases ih with ⟨m, rfl⟩
    refine ⟨6 * m + 5, ?_⟩
    rw [decodeForm]
    have hm : (6 * m + 5) % 6 = 5 := by omega
    have hd : (6 * m + 5) / 6 = m := by omega
    simp [hm, hd]

private lemma escape_lower_cone (T : PerfectTree) (c : Cantor) :
    ∃ x : Cantor, IsBranch T x ∧ ¬ ArithLe x c := by
  let g : Nat → Cantor := fun n k =>
    @decide (evalForm c (extendEnv (fun _ => 0) k) (decodeForm n)) (Classical.propDecidable _)
  rcases perfect_uncountable T g with ⟨x, hxT, hne⟩
  refine ⟨x, hxT, ?_⟩
  rintro ⟨φ, hφ⟩
  rcases decodeForm_surj φ with ⟨n, rfl⟩
  apply hne n
  funext k
  have hk := hφ k (fun _ => 0)
  dsimp only [g]
  by_cases h : evalForm c (extendEnv (fun _ => 0) k) (decodeForm n)
  · simp [h, hk.mpr h]
  · simp only [h, decide_false]
    cases hx : x k
    · rfl
    · exact absurd (hk.mp hx) h

/-! ### Arithmetical Pointedness of `codingTree c` -/

private lemma codingTree_branch_even (c x : Cantor) (hx : IsBranch (codingTree c) x) (k : Nat) :
    x (2 * k) = c k := by
  have hmem := hx (2 * k + 1)
  dsimp only [codingTree, codingTreeMem] at hmem
  rw [List.all_eq_true] at hmem
  have hlen : (prefixOf x (2 * k + 1)).length = 2 * k + 1 := (init_eq_take x _).1
  have hlt : 2 * k < (prefixOf x (2 * k + 1)).length := by omega
  have hstep := hmem ⟨2 * k, hlt⟩ (List.mem_finRange ⟨2 * k, hlt⟩)
  have hpar : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  dsimp only at hstep
  rw [if_pos hpar, hdiv, List.get_eq_getElem] at hstep
  dsimp only at hstep
  have hget := (init_eq_take x (2 * k + 1)).2 (2 * k) (by omega)
  rw [hget] at hstep
  exact beq_iff_eq.mp hstep

private lemma codingTree_branch_ge (c x : Cantor) (hx : IsBranch (codingTree c) x) :
    ArithLe c x := by
  refine ⟨.oracle (.mul twoTerm (.var 0)), fun k env => ?_⟩
  simp only [evalForm, evalTerm, twoTerm, extendEnv, codingTree_branch_even c x hx k]

private lemma decodeBinAux_len_and_get (m : Nat) (hm : 1 ≤ m) :
    (∀ i, i < (decodeBinAux m).length ↔ 2 ^ (i + 1) ≤ m) ∧
    (∀ i (hi : i < (decodeBinAux m).length),
      (decodeBinAux m)[i]'hi = ((m / 2 ^ i) % 2 == 1)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h1 : m ≤ 1
    · have hm1 : m = 1 := by omega
      subst hm1
      rw [decodeBinAux]
      simp only [Nat.le_refl, dite_true, List.length_nil]
      refine ⟨fun i => ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => ?_⟩,
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      have h2 : 2 ≤ 2 ^ (i + 1) := by
        rw [Nat.pow_succ]; have : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide); omega
      omega
    · have h2 : 2 ≤ m := by omega
      have hdiv_lt : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
      have hdiv_ge : 1 ≤ m / 2 := by omega
      rcases ih (m / 2) hdiv_lt hdiv_ge with ⟨hlen_ih, hget_ih⟩
      have hunf : decodeBinAux m = (m % 2 == 1) :: decodeBinAux (m / 2) := by
        rw [decodeBinAux, dif_neg h1]
      rw [hunf]
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · cases i with
        | zero =>
          simp only [List.length_cons, Nat.zero_add, Nat.pow_one]
          exact ⟨fun _ => h2, fun _ => Nat.zero_lt_succ _⟩
        | succ j =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff, hlen_ih j]
          rw [Nat.pow_succ 2 (j + 1)]
          constructor
          · intro hle
            have := Nat.mul_le_mul_right 2 hle
            omega
          · intro hle
            omega
      · cases i with
        | zero =>
          simp [Nat.pow_zero]
        | succ j =>
          simp only [List.getElem_cons_succ]
          have hj : j < (decodeBinAux (m / 2)).length := by
            simp only [List.length_cons] at hi; omega
          rw [hget_ih j hj, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]

private lemma codingTree_pointed (c : Cantor) :
    IsArithPointed (codingTree c) ∧ ∀ x : Cantor, IsBranch (codingTree c) x → ArithLe c x := by
  refine ⟨?_, codingTree_branch_ge c⟩
  intro x hx
  -- Formula for: ∀ k, 2^(2*k + 1) ≤ n + 1 → (((n + 1) / 2^(2*k)) % 2 = 1 ↔ x (2*k) = true)
  -- Encoded with ¬ ∃ k, (∃ d, 2^(2*k + 1) + d = n + 1) ∧ ¬ (bit_is_one ↔ x (2*k) = true)
  -- Inside ∃ k (var 0 = k, var 1 = n):
  --   twoK := 2 * var 0
  --   pow2_2k := 2 ^ (2 * var 0)
  --   inRange := ∃ d, 2 ^ (2 * var 1 + 1) + var 0 = var 2 + 1
  --   bitIsOne := ∃ q, ∃ r, (∃ d, var 1 + d + 1 = 2 ^ (2 * var 3)) ∧
  --               var 4 + 1 = (2 * var 2 + 1) * 2 ^ (2 * var 3) + var 1
  let leForm (a b : ArithTerm) : ArithForm :=
    .ex (.eq (.add (liftTerm a) (.var 0)) (liftTerm b))
  let ltForm (a b : ArithTerm) : ArithForm :=
    leForm (.succ a) b
  let iffForm (p q : ArithForm) : ArithForm :=
    .or (.and p q) (.and (.neg p) (.neg q))
  -- Under env with var 0 = k, var 1 = n:
  let inRange : ArithForm :=
    leForm (.pow2 (.succ (.mul twoTerm (.var 0)))) (.succ (.var 1))
  -- Under env with var 0 = r, var 1 = q, var 2 = k, var 3 = n:
  let bitCond : ArithForm :=
    .and (ltForm (.var 0) (.pow2 (.mul twoTerm (.var 2))))
         (.eq (.succ (.var 3))
              (.add (.mul (.succ (.mul twoTerm (.var 1))) (.pow2 (.mul twoTerm (.var 2)))) (.var 0)))
  let bitIsOne : ArithForm := .ex (.ex bitCond)
  let φ : ArithForm :=
    .neg (.ex (.and inRange (.neg (iffForm bitIsOne (.oracle (.mul twoTerm (.var 0)))))))
  refine ⟨φ, fun n env => ?_⟩
  have hle_eval : ∀ (e : Nat → Nat) (a b : ArithTerm),
      evalForm x e (leForm a b) ↔ evalTerm e a ≤ evalTerm e b := by
    intro e a b
    simp only [leForm, evalForm, evalTerm, evalTerm_lift, extendEnv]
    exact ⟨fun ⟨d, hd⟩ => by omega, fun h => ⟨evalTerm e b - evalTerm e a, by omega⟩⟩
  have hlt_eval : ∀ (e : Nat → Nat) (a b : ArithTerm),
      evalForm x e (ltForm a b) ↔ evalTerm e a < evalTerm e b := by
    intro e a b
    simp only [ltForm, hle_eval, evalTerm]; omega
  have hbit_eval : ∀ k : Nat,
      evalForm x (extendEnv (extendEnv env n) k) bitIsOne ↔ ((n + 1) / 2 ^ (2 * k)) % 2 = 1 := by
    intro k
    simp only [bitIsOne, bitCond, evalForm, hlt_eval, evalTerm, twoTerm, extendEnv]
    constructor
    · rintro ⟨q, r, hr, hEq⟩
      have hdiv : (n + 1) / 2 ^ (2 * k) = 2 * q + 1 := by
        have hEq' : n + 1 = 2 ^ (2 * k) * (2 * q + 1) + r := by
          rw [Nat.mul_comm]; exact hEq
        have hr' : r < 2 ^ (2 * k) := hr
        rw [hEq', Nat.mul_add_div (Nat.pow_pos (a := 2) (by decide)),
            Nat.div_eq_of_lt hr', Nat.add_zero]
      rw [hdiv]; omega
    · intro hmod
      let q := ((n + 1) / 2 ^ (2 * k)) / 2
      let r := (n + 1) % 2 ^ (2 * k)
      refine ⟨q, r, Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
      have h1 : (n + 1) / 2 ^ (2 * k) = 2 * q + 1 := by omega
      have h2 := Nat.div_add_mod (n + 1) (2 ^ (2 * k))
      rw [Nat.mul_comm, h1] at h2
      exact h2.symm
  have hφ_eval : evalForm x (extendEnv env n) φ ↔
      ∀ k : Nat, 2 ^ (2 * k + 1) ≤ n + 1 → (((n + 1) / 2 ^ (2 * k)) % 2 = 1 ↔ x (2 * k) = true) := by
    simp only [φ, inRange, iffForm, evalForm, hle_eval, hbit_eval, evalTerm, twoTerm, extendEnv]
    constructor
    · intro h k hk
      exact Classical.byContradiction (fun hnot => h ⟨k, hk, fun hcase => by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hnot ⟨fun _ => h2, fun _ => h1⟩
        · exact hnot ⟨fun ha => absurd ha h1, fun hb => absurd hb h2⟩⟩)
    · intro h
      rintro ⟨k, hk, hnot⟩
      have hiff := h k hk
      apply hnot
      by_cases hb : x (2 * k) = true
      · exact Or.inl ⟨hiff.mpr hb, hb⟩
      · exact Or.inr ⟨fun ha => hb (hiff.mp ha), hb⟩
  rw [hφ_eval]
  dsimp only [codeTree, codingTree, codingTreeMem, decodeBin]
  rw [List.all_eq_true]
  rcases decodeBinAux_len_and_get (n + 1) (Nat.succ_pos n) with ⟨hlen, hget⟩
  constructor
  · intro hall k hk
    have hlt : 2 * k < (decodeBinAux (n + 1)).length := (hlen (2 * k)).mpr hk
    have hstep := hall ⟨2 * k, hlt⟩ (List.mem_finRange ⟨2 * k, hlt⟩)
    have hpar : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    dsimp only at hstep
    rw [if_pos hpar, hdiv, List.get_eq_getElem, hget (2 * k) hlt] at hstep
    have heq := beq_iff_eq.mp hstep
    rw [codingTree_branch_even c x hx k, ← heq]
    exact beq_iff_eq.symm
  · intro hall i _
    rcases i with ⟨idx, hidx⟩
    dsimp only
    by_cases hpar : idx % 2 = 0
    · rw [if_pos hpar, List.get_eq_getElem, hget idx hidx]
      have h2k : 2 * (idx / 2) = idx := by omega
      have hk : 2 ^ (2 * (idx / 2) + 1) ≤ n + 1 := by
        rw [h2k]; exact (hlen idx).mp hidx
      have hiff := hall (idx / 2) hk
      rw [codingTree_branch_even c x hx (idx / 2), h2k] at hiff
      rw [beq_iff_eq]
      cases hc : c (idx / 2)
      · cases hbit : ((n + 1) / 2 ^ idx) % 2 == 1
        · rfl
        · have h1 := beq_iff_eq.mp hbit
          have h2 := hiff.mp h1
          rw [hc] at h2; exact Bool.noConfusion h2
      · rw [beq_iff_eq]; exact hiff.mpr hc
    · rw [if_neg hpar]

private lemma upper_cone_dichotomy (f : Cantor → Cantor) (c : Cantor)
    (h : (∀ x y : Cantor, ArithLe c x → ArithLe c y → f x = f y) ∨
         (∀ x y : Cantor, ArithLe c x → ArithLe c y → f x = f y → x = y)) :
    HasArithPointedDichotomy f := by
  refine ⟨codingTree c, (codingTree_pointed c).1, ?_⟩
  rcases h with hconst | hinj
  · left
    intro x y hx hy
    exact hconst x y (codingTree_branch_ge c x hx) (codingTree_branch_ge c y hy)
  · right
    intro x y hx hy hxy
    exact hinj x y (codingTree_branch_ge c x hx) (codingTree_branch_ge c y hy) hxy

private lemma strict_upper_degree (c : Cantor) :
    ∃ y : Cantor, ArithLe c y ∧ ¬ ArithLe y c := by
  rcases escape_lower_cone (codingTree c) c with ⟨y, hy, hnot⟩
  exact ⟨y, codingTree_branch_ge c y hy, hnot⟩

/-! ### Part 3: Structural Obstructions -/

private lemma part3a (f : Cantor → Cantor) (hle : ∀ x : Cantor, ArithLe x (f x)) :
    (∀ T : PerfectTree, ¬ ∀ x y : Cantor, IsBranch T x → IsBranch T y → f x = f y) ∧
    (HasArithPointedDichotomy f →
      ∃ T : PerfectTree, IsArithPointed T ∧
        ∀ x y : Cantor, IsBranch T x → IsBranch T y → f x = f y → x = y) := by
  have hnc : ∀ T : PerfectTree, ¬ ∀ x y : Cantor, IsBranch T x → IsBranch T y → f x = f y := by
    intro T hconst
    rcases perfect_uncountable T (fun _ => arithZero) with ⟨x0, hx0, _⟩
    rcases escape_lower_cone T (f x0) with ⟨y, hy, hnot⟩
    have hfy : f y = f x0 := hconst y x0 hy hx0
    exact hnot (hfy ▸ hle y)
  refine ⟨hnc, ?_⟩
  rintro ⟨T, hTp, hconst | hinj⟩
  · exact absurd hconst (hnc T)
  · exact ⟨T, hTp, hinj⟩

private lemma part3b (f : Cantor → Cantor) (T : PerfectTree)
    (heq : ∀ x y : Cantor, ArithEquiv x y → f x = f y)
    (hinj : ∀ x y : Cantor, IsBranch T x → IsBranch T y → f x = f y → x = y) :
    ∀ x y : Cantor, IsBranch T x → IsBranch T y → x ≠ y → ¬ ArithEquiv x y :=
  fun x y hx hy hne hae => hne (hinj x y hx hy (heq x y hae))

/-! ### Part 4: Explicit Separating Witnesses -/

private lemma cantorShift_equiv (x : Cantor) : ArithEquiv (cantorShift x) x := by
  constructor
  · exact ⟨.oracle (.succ (.var 0)), fun _ _ => Iff.rfl⟩
  · by_cases hx0 : x 0 = true
    · refine ⟨.or (.eq (.var 0) .zero) (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.oracle (.var 0)))),
        fun n env => ?_⟩
      simp only [evalForm, evalTerm, extendEnv, cantorShift]
      cases n with
      | zero => exact ⟨fun _ => Or.inl rfl, fun _ => hx0⟩
      | succ k =>
        constructor
        · intro h; exact Or.inr ⟨k, rfl, h⟩
        · rintro (h | ⟨j, hj, hxj⟩)
          · exact absurd h (Nat.succ_ne_zero k)
          · have : j = k := by omega
            subst this; exact hxj
    · refine ⟨.ex (.and (.eq (.var 1) (.succ (.var 0))) (.oracle (.var 0))), fun n env => ?_⟩
      simp only [evalForm, evalTerm, extendEnv, cantorShift]
      cases n with
      | zero => exact ⟨fun h => absurd h hx0, fun ⟨_, hj, _⟩ => absurd hj.symm (Nat.succ_ne_zero _)⟩
      | succ k =>
        constructor
        · intro h; exact ⟨k, rfl, h⟩
        · rintro ⟨j, hj, hxj⟩
          have : j = k := by omega
          subst this; exact hxj

private lemma part4a :
    IsArithInvariant cantorShift ∧
    (∀ x : Cantor, ArithEquiv (cantorShift x) x) ∧
    (¬ ∀ x y : Cantor, cantorShift x = cantorShift y) ∧
    (¬ ∀ x y : Cantor, cantorShift x = cantorShift y → x = y) ∧
    HasArithPointedDichotomy cantorShift := by
  refine ⟨fun x y hxy => ⟨arithLe_trans (cantorShift_equiv x).1 (arithLe_trans hxy.1 (cantorShift_equiv y).2),
                          arithLe_trans (cantorShift_equiv y).1 (arithLe_trans hxy.2 (cantorShift_equiv x).2)⟩,
          cantorShift_equiv, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun (h arithZero arithOne) 0
    exact Bool.noConfusion h0
  · intro h
    let x1 : Cantor := fun n => if n = 0 then true else false
    have hshift : cantorShift arithZero = cantorShift x1 := funext fun n => by
      simp [cantorShift, arithZero, x1]
    have h0 := congrFun (h arithZero x1 hshift) 0
    exact Bool.noConfusion h0
  · refine ⟨codingTree arithZero, (codingTree_pointed arithZero).1, Or.inr ?_⟩
    intro x y hx hy hshift
    funext n
    cases n with
    | zero =>
      have hx0 := codingTree_branch_even arithZero x hx 0
      have hy0 := codingTree_branch_even arithZero y hy 0
      exact hx0.trans hy0.symm
    | succ k => exact congrFun hshift k

private lemma part4b :
    ∃ f : Cantor → Cantor,
      (∀ x : Cantor, (ArithLe x arithZero → f x = arithZero) ∧
                     (¬ ArithLe x arithZero → f x = arithOne)) ∧
      IsArithInvariant f ∧
      (¬ ∀ x y : Cantor, IsBranch (codingTree arithZero) x → IsBranch (codingTree arithZero) y → f x = f y) ∧
      (∀ T : PerfectTree, ¬ ∀ x y : Cantor, IsBranch T x → IsBranch T y → f x = f y → x = y) ∧
      HasArithPointedDichotomy f := by
  classical
  let f : Cantor → Cantor := fun x => if ArithLe x arithZero then arithZero else arithOne
  have hf_spec : ∀ x : Cantor, (ArithLe x arithZero → f x = arithZero) ∧
                               (¬ ArithLe x arithZero → f x = arithOne) := fun x =>
    ⟨fun h => if_pos h, fun h => if_neg h⟩
  refine ⟨f, hf_spec, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have hiff : ArithLe x arithZero ↔ ArithLe y arithZero :=
      ⟨fun hx => arithLe_trans hxy.2 hx, fun hy => arithLe_trans hxy.1 hy⟩
    by_cases hx : ArithLe x arithZero
    · rw [(hf_spec x).1 hx, (hf_spec y).1 (hiff.mp hx)]
      exact ⟨arithLe_refl _, arithLe_refl _⟩
    · rw [(hf_spec x).2 hx, (hf_spec y).2 (fun hy => hx (hiff.mpr hy))]
      exact ⟨arithLe_refl _, arithLe_refl _⟩
  · intro hconst
    have hz_branch : IsBranch (codingTree arithZero) arithZero := by
      intro n
      dsimp only [codingTree, codingTreeMem]
      rw [List.all_eq_true]
      intro i _
      rcases i with ⟨k, hk⟩
      dsimp only
      by_cases hpar : k % 2 = 0
      · rw [if_pos hpar, List.get_eq_getElem,
            (init_eq_take arithZero n).2 k (by have := (init_eq_take arithZero n).1; omega)]
        rfl
      · rw [if_neg hpar]
    rcases escape_lower_cone (codingTree arithZero) arithZero with ⟨y, hy, hnot⟩
    have hfeq := hconst arithZero y hz_branch hy
    rw [(hf_spec arithZero).1 (arithLe_refl _), (hf_spec y).2 hnot] at hfeq
    exact Bool.noConfusion (congrFun hfeq 0)
  · intro T hinj
    rcases perfect_uncountable T (fun _ => arithZero) with ⟨x1, hx1, _⟩
    rcases perfect_uncountable T (fun _ => x1) with ⟨x2, hx2, hx2ne⟩
    rcases perfect_uncountable T (fun n => if n = 0 then x1 else x2) with ⟨x3, hx3, hx3ne⟩
    have h12 : x1 ≠ x2 := (hx2ne 0).symm
    have h13 : x1 ≠ x3 := (hx3ne 0).symm
    have h23 : x2 ≠ x3 := (hx3ne 1).symm
    by_cases h1 : ArithLe x1 arithZero <;> by_cases h2 : ArithLe x2 arithZero <;> by_cases h3 : ArithLe x3 arithZero
    · exact h12 (hinj x1 x2 hx1 hx2 (by rw [(hf_spec x1).1 h1, (hf_spec x2).1 h2]))
    · exact h12 (hinj x1 x2 hx1 hx2 (by rw [(hf_spec x1).1 h1, (hf_spec x2).1 h2]))
    · exact h13 (hinj x1 x3 hx1 hx3 (by rw [(hf_spec x1).1 h1, (hf_spec x3).1 h3]))
    · exact h23 (hinj x2 x3 hx2 hx3 (by rw [(hf_spec x2).2 h2, (hf_spec x3).2 h3]))
    · exact h23 (hinj x2 x3 hx2 hx3 (by rw [(hf_spec x2).1 h2, (hf_spec x3).1 h3]))
    · exact h13 (hinj x1 x3 hx1 hx3 (by rw [(hf_spec x1).2 h1, (hf_spec x3).2 h3]))
    · exact h12 (hinj x1 x2 hx1 hx2 (by rw [(hf_spec x1).2 h1, (hf_spec x2).2 h2]))
    · exact h12 (hinj x1 x2 hx1 hx2 (by rw [(hf_spec x1).2 h1, (hf_spec x2).2 h2]))
  · rcases strict_upper_degree arithZero with ⟨c, _, hc_not⟩
    apply upper_cone_dichotomy f c
    left
    intro x y hcx hcy
    have hx : ¬ ArithLe x arithZero := fun h => hc_not (arithLe_trans hcx h)
    have hy : ¬ ArithLe y arithZero := fun h => hc_not (arithLe_trans hcy h)
    rw [(hf_spec x).2 hx, (hf_spec y).2 hy]

end OMA.S_mo_501698

theorem OMA.solution : type_of% @OMA.S_mo_501698.main :=
  ⟨⟨OMA.S_mo_501698.arithLe_refl,
    fun _ _ _ => OMA.S_mo_501698.arithLe_trans,
    fun _ _ => OMA.S_mo_501698.arithEquiv_symm,
    fun x y => ⟨OMA.S_mo_501698.arithLe_join_left x y,
                OMA.S_mo_501698.arithLe_join_right x y,
                fun _ => OMA.S_mo_501698.arithLe_join_lub⟩,
    OMA.S_mo_501698.strict_upper_degree⟩,
   ⟨OMA.S_mo_501698.perfect_uncountable,
    OMA.S_mo_501698.escape_lower_cone,
    OMA.S_mo_501698.codingTree_pointed,
    OMA.S_mo_501698.upper_cone_dichotomy⟩,
   ⟨OMA.S_mo_501698.part3a, OMA.S_mo_501698.part3b⟩,
   ⟨OMA.S_mo_501698.part4a, OMA.S_mo_501698.part4b⟩⟩
