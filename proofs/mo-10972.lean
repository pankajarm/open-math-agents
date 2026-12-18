import OMAStatements.S_mo_10972

namespace OMA.P_mo_10972

open OMA.S_mo_10972

/-- Substitute every `.ask` in `c` with `h`. -/
def substAsk {q r q' r' : Ty} (h : Code q' r' q r) : ∀ {a b : Ty}, Code q r a b → Code q' r' a b
  | _, _, .ident => .ident
  | _, _, .const v => .const v
  | _, _, .prim p => .prim p
  | _, _, .fst => .fst
  | _, _, .snd => .snd
  | _, _, .seq f g => .seq (substAsk h f) (substAsk h g)
  | _, _, .pair f g => .pair (substAsk h f) (substAsk h g)
  | _, _, .branch t y n => .branch (substAsk h t) (substAsk h y) (substAsk h n)
  | _, _, .loop cnt w init step =>
      .loop (substAsk h cnt) (substAsk h w) (substAsk h init) (substAsk h step)
  | _, _, .ask => h

lemma runLoop_congr {β σ : Type} {step₁ step₂ : β → σ → β × σ} {clip : β → β}
    (hstep : ∀ v s, step₁ v s = step₂ v s) (start : β) (s : σ) (n : ℕ) :
    runLoop step₁ clip start s n = runLoop step₂ clip start s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [runLoop, ih, hstep]

lemma run_substAsk {q r q' r' : Ty} {σ : Type} (h : Code q' r' q r)
    (o' : Oracle q' r' σ) :
    ∀ {a b : Ty} (c : Code q r a b) (x : a.Val) (s : σ),
      (substAsk h c).run o' x s = c.run (fun y t => h.run o' y t) x s := by
  intro a b c
  induction c with
  | ident => intros; rfl
  | const v => intros; rfl
  | prim p => intros; rfl
  | fst => intros; rfl
  | snd => intros; rfl
  | seq f g ihf ihg =>
    intro x s
    simp only [substAsk, Code.run, ihf]
    exact ihg _ _
  | pair f g ihf ihg =>
    intro x s
    simp only [substAsk, Code.run, ihf]
    simp only [ihg]
  | branch t y n iht ihy ihn =>
    intro x s
    simp only [substAsk, Code.run, iht]
    split_ifs <;> [exact ihy _ _; exact ihn _ _]
  | loop cnt w init step ihc ihw ihi ihs =>
    intro x s
    simp only [substAsk, Code.run, ihc, ihw, ihi]
    exact runLoop_congr (fun v t => ihs (x, v) t) _ _ _
  | ask => intros; rfl

/-- Simulation of `Code.run` when two oracles return the same values (ignoring state). -/
lemma run_fst_congr {q r : Ty} {σ₁ σ₂ : Type} (o₁ : Oracle q r σ₁) (o₂ : Oracle q r σ₂)
    (ho : ∀ x s₁ s₂, (o₁ x s₁).1 = (o₂ x s₂).1) :
    ∀ {a b : Ty} (c : Code q r a b) (x : a.Val) (s₁ : σ₁) (s₂ : σ₂),
      (c.run o₁ x s₁).1 = (c.run o₂ x s₂).1 := by
  intro a b c
  induction c with
  | ident => intros; rfl
  | const v => intros; rfl
  | prim p => intros; rfl
  | fst => intros; rfl
  | snd => intros; rfl
  | seq f g ihf ihg =>
    intro x s₁ s₂
    simp only [Code.run]
    have hf := ihf x s₁ s₂
    rw [hf]
    exact ihg _ _ _
  | pair f g ihf ihg =>
    intro x s₁ s₂
    simp only [Code.run]
    exact Prod.ext (ihf x s₁ s₂) (ihg x _ _)
  | branch t y n iht ihy ihn =>
    intro x s₁ s₂
    simp only [Code.run]
    rw [iht x s₁ s₂]
    split_ifs <;> [exact ihy x _ _; exact ihn x _ _]
  | loop cnt w init step ihc ihw ihi ihs =>
    intro x s₁ s₂
    simp only [Code.run]
    rw [ihc x s₁ s₂, ihw x _ _, ihi x _ _]
    have hloop : ∀ (n : ℕ) (clip : _) (start : _) (t₁ : σ₁) (t₂ : σ₂),
        (runLoop (fun i => step.run o₁ (x, i)) clip start t₁ n).1 =
        (runLoop (fun i => step.run o₂ (x, i)) clip start t₂ n).1 := by
      intro n clip
      induction n with
      | zero => intros; rfl
      | succ n ih =>
        intro start t₁ t₂
        simp only [runLoop]
        have h1 := ih start t₁ t₂
        rw [h1]
        exact congrArg clip (ihs (x, _) _ _)
    exact hloop _ _ _ _ _
  | ask =>
    intro x s₁ s₂
    exact ho x s₁ s₂

/-- Lift a `Pure` program to any oracle type, preserving state. -/
def liftPure {q r : Ty} : ∀ {a b : Ty}, Pure a b → Code q r a b
  | _, _, .ident => .ident
  | _, _, .const v => .const v
  | _, _, .prim p => .prim p
  | _, _, .fst => .fst
  | _, _, .snd => .snd
  | _, _, .seq f g => .seq (liftPure f) (liftPure g)
  | _, _, .pair f g => .pair (liftPure f) (liftPure g)
  | _, _, .branch t y n => .branch (liftPure t) (liftPure y) (liftPure n)
  | _, _, .loop cnt w init step =>
      .loop (liftPure cnt) (liftPure w) (liftPure init) (liftPure step)
  | _, _, .ask => .const ()

lemma run_liftPure {q r : Ty} {σ : Type} (o : Oracle q r σ) :
    ∀ {a b : Ty} (c : Pure a b) (x : a.Val) (s : σ),
      (liftPure c).run o x s = (c.eval x, s) := by
  intro a b c
  induction c with
  | ident => intros; rfl
  | const v => intros; rfl
  | prim p => intros; rfl
  | fst => intros; rfl
  | snd => intros; rfl
  | seq f g ihf ihg =>
    intro x s
    simp only [liftPure, Code.run, Pure.eval, ihf, ihg]
  | pair f g ihf ihg =>
    intro x s
    simp only [liftPure, Code.run, Pure.eval, ihf, ihg]
  | branch t y n iht ihy ihn =>
    intro x s
    simp only [liftPure, Code.run, Pure.eval, iht]
    split_ifs <;> [exact ihy x s; exact ihn x s]
  | loop cnt w init step ihc ihw ihi ihs =>
    intro x s
    simp only [liftPure, Code.run, Pure.eval, ihc, ihw, ihi]
    have hloop : ∀ (n : ℕ) (clip : _) (start : _),
        runLoop (fun i t => (liftPure step).run o (x, i) t) clip start s n =
        ((runLoop (fun i t => step.run (fun _ s => ((), s)) (x, i) t) clip start () n).1, s) := by
      intro n clip
      induction n with
      | zero => intros; rfl
      | succ n ih =>
        intro start
        simp only [runLoop]
        rw [ih start]
        simp only [ihs]
        rfl
    exact hloop _ _ _
  | ask => intros; rfl

/-! ### Part 1: `BunchOfMonkeys = BPP` -/

def coinGadget : Code .word .word .unit .bit :=
  .seq (.const [false]) (.seq .ask (.prim .head))

lemma run_coinGadget (tape : ℕ → Bool) (x : Unit) (i : ℕ) :
    coinGadget.run (batch tape) x i = coin tape x i := by
  simp [coinGadget, Code.run, batch, chunk, Prim.eval, coin]

def batchGadget : Code .unit .bit .word .word :=
  .loop .ident .ident (.const []) (.seq (.pair .snd (.seq (.const ()) .ask)) (.prim .snoc))

lemma runLoop_batchGadget (tape : ℕ → Bool) (req : Word) (i : ℕ) :
    ∀ k ≤ req.length,
      runLoop (fun w s => ((Code.seq (.pair .snd (.seq (.const ()) .ask)) (.prim .snoc) :
          Code .unit .bit (.prod .word .word) .word).run (coin tape) (req, w) s))
        (Ty.clip .word req.length) (Ty.clip .word req.length []) i k =
      (chunk tape i k, i + k) := by
  intro k hk
  induction k with
  | zero =>
    simp [runLoop, chunk, Ty.clip]
  | succ k ih =>
    have hlen : (chunk tape i k).length = k := by
      clear ih hk
      induction k with
      | zero => rfl
      | succ m ihm => simp [chunk, ihm]
    simp only [runLoop]
    rw [ih (Nat.le_of_succ_le hk)]
    simp only [Code.run, coin, Prim.eval, Ty.clip, chunk]
    refine Prod.ext ?_ (by omega)
    exact List.take_of_length_le (by simp [hlen]; omega)

lemma run_batchGadget (tape : ℕ → Bool) (req : Word) (i : ℕ) :
    batchGadget.run (coin tape) req i = batch tape req i := by
  simp only [batchGadget, Code.run, batch]
  exact runLoop_batchGadget tape req i req.length le_rfl

lemma bpp_eq_bunchOfMonkeys : BunchOfMonkeys = BPP := by
  ext L
  constructor
  · rintro ⟨c, p, hbound, hacc⟩
    refine ⟨substAsk batchGadget c, p, ?_, ?_⟩
    · intro x tape
      rw [run_substAsk]
      have heq : (fun y t => batchGadget.run (coin tape) y t) = batch tape :=
        funext₂ (run_batchGadget tape)
      rw [heq]
      exact hbound x tape
    · intro x
      have hsucc : successes L (substAsk batchGadget c) coin x (p.eval x.length) =
          successes L c batch x (p.eval x.length) := by
        ext seed
        simp only [successes, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [run_substAsk]
        have heq : (fun y t => batchGadget.run (coin (seedTape seed)) y t) = batch (seedTape seed) :=
          funext₂ (run_batchGadget (seedTape seed))
        rw [heq]
      rw [hsucc]
      exact hacc x
  · rintro ⟨c, p, hbound, hacc⟩
    refine ⟨substAsk coinGadget c, p, ?_, ?_⟩
    · intro x tape
      rw [run_substAsk]
      have heq : (fun y t => coinGadget.run (batch tape) y t) = coin tape :=
        funext₂ (run_coinGadget tape)
      rw [heq]
      exact hbound x tape
    · intro x
      have hsucc : successes L (substAsk coinGadget c) batch x (p.eval x.length) =
          successes L c coin x (p.eval x.length) := by
        ext seed
        simp only [successes, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [run_substAsk]
        have heq : (fun y t => coinGadget.run (batch (seedTape seed)) y t) = coin (seedTape seed) :=
          funext₂ (run_coinGadget (seedTape seed))
        rw [heq]
      rw [hsucc]
      exact hacc x

/-! ### Part 2: `AskAndReceive = PNP` -/

lemma pnp_sub_askAndReceive {L : Set Word} (h : PNP L) : AskAndReceive L := by
  classical
  rcases h with ⟨q, V, c, hcorr⟩
  refine ⟨q, V, substAsk (.seq .ask .fst) c, ?_⟩
  intro σ o ho x s
  rw [run_substAsk]
  have h1 : (c.run (fun y t => (Code.seq Code.ask Code.fst).run o y t) x s).1 =
      (c.run (membership V) x ()).1 := by
    refine run_fst_congr _ _ ?_ c x s ()
    intro y t _
    simp only [Code.run, membership]
    have hresp := ho y t
    unfold Response at hresp
    split_ifs at hresp with hbit
    · rw [hbit]
      symm
      rw [decide_eq_true_iff]
      exact ⟨(o y t).1.2, hresp⟩
    · have hfalse : (o y t).1.1 = false := Bool.eq_false_iff.mpr hbit
      rw [hfalse]
      symm
      rw [decide_eq_false_iff_not]
      exact hresp.2
  rw [h1]
  exact hcorr x ()

def segVerifier {q : Ty} (V : Verifier q) : Verifier (.prod q .word) where
  bound := .seq .fst V.bound
  test := .branch
    (.seq (.pair (.seq .fst .snd) .snd) (.prim .initialSegment))
    (.seq (.pair (.seq .fst .fst) .snd) V.test)
    (.const false)

lemma segVerifier_accepts {q : Ty} (V : Verifier q) (x : q.Val) (pref w : Word) :
    (segVerifier V).accepts (x, pref) w ↔ V.accepts x w ∧ pref <+: w := by
  simp only [Verifier.accepts, segVerifier, Pure.eval, Code.run, Prim.eval]
  by_cases hpref : pref <+: w <;> simp [hpref]

/-- Given `x : q.Val`, search for a witness of `V.accepts x` using `membership (segVerifier V)`. -/
def searchGadget {q : Ty} (V : Verifier q) : Code (.prod q .word) .bit q Reply :=
  .branch
    (.seq (.pair .ident (.const [])) .ask)
    (.pair (.const true)
      (.loop (liftPure V.bound) (liftPure V.bound) (.const [])
        (.branch
          (.seq (.pair .fst (.seq (.pair .snd (.const false)) (.prim .snoc))) .ask)
          (.seq (.pair .snd (.const false)) (.prim .snoc))
          (.branch
            (.seq (.pair .fst (.seq (.pair .snd (.const true)) (.prim .snoc))) .ask)
            (.seq (.pair .snd (.const true)) (.prim .snoc))
            .snd))))
    (.const (false, []))

lemma run_searchGadget_response {q : Ty} (V : Verifier q) (x : q.Val) :
    Response V.accepts x ((searchGadget V).run (membership (segVerifier V)) x ()).1 := by
  classical
  simp only [searchGadget, Code.run]
  by_cases h0 : (membership (segVerifier V) (x, []) ()).1 = true
  · simp only [h0, ite_true, Response, run_liftPure]
    have hex : ∃ w, V.accepts x w := by
      unfold membership at h0
      rcases of_decide_eq_true h0 with ⟨w, hw⟩
      exact ⟨w, ((segVerifier_accepts V x [] w).mp hw).1⟩
    let N := (V.bound.eval x).length
    let stepFn : Word → Unit → Word × Unit := fun w _ =>
      if decide (∃ u, V.accepts x u ∧ (w ++ [false]) <+: u) then (w ++ [false], ())
      else if decide (∃ u, V.accepts x u ∧ (w ++ [true]) <+: u) then (w ++ [true], ())
      else (w, ())
    have hstep_eq : ∀ w u,
        (if (membership (segVerifier V) (x, Prim.snoc.eval (w, false)) u).1 = true then
          (Prim.snoc.eval (w, false), (membership (segVerifier V) (x, Prim.snoc.eval (w, false)) u).2)
        else
          if (membership (segVerifier V) (x, Prim.snoc.eval (w, true))
                (membership (segVerifier V) (x, Prim.snoc.eval (w, false)) u).2).1 = true then
            (Prim.snoc.eval (w, true),
              (membership (segVerifier V) (x, Prim.snoc.eval (w, true))
                (membership (segVerifier V) (x, Prim.snoc.eval (w, false)) u).2).2)
          else
            (w, (membership (segVerifier V) (x, Prim.snoc.eval (w, true))
              (membership (segVerifier V) (x, Prim.snoc.eval (w, false)) u).2).2)) = stepFn w u := by
      intro w u
      have hd1 : (membership (segVerifier V) (x, w ++ [false]) u).1 =
          decide (∃ u, V.accepts x u ∧ (w ++ [false]) <+: u) := by
        unfold membership
        exact decide_eq_decide.mpr (exists_congr fun u => segVerifier_accepts V x (w ++ [false]) u)
      have hd2 : (membership (segVerifier V) (x, w ++ [true]) u).1 =
          decide (∃ u, V.accepts x u ∧ (w ++ [true]) <+: u) := by
        unfold membership
        exact decide_eq_decide.mpr (exists_congr fun u => segVerifier_accepts V x (w ++ [true]) u)
      simp only [Prim.eval, stepFn, hd1, hd2]
    suffices hgoal : V.accepts x (runLoop stepFn (Ty.clip .word N) (Ty.clip .word N []) () N).1 by
      convert hgoal using 2
      exact runLoop_congr hstep_eq _ _ _
    have hinv : ∀ k ≤ N,
        let w := (runLoop stepFn (Ty.clip .word N) (Ty.clip .word N []) () k).1
        (∃ u, V.accepts x u ∧ w <+: u) ∧ (w.length = k ∨ ∀ u, V.accepts x u → w <+: u → u = w) := by
      intro k hk
      induction k with
      | zero =>
        simp only [runLoop, Ty.clip, List.take_nil, List.nil_prefix, and_true, List.length_nil]
        exact ⟨hex, Or.inl trivial⟩
      | succ k ih =>
        rcases ih (Nat.le_of_succ_le hk) with ⟨⟨u, hu, hpref⟩, hlen_or⟩
        set w := (runLoop stepFn (Ty.clip .word N) (Ty.clip .word N []) () k).1
        have hw_le : w.length ≤ N := le_trans hpref.length_le hu.1
        simp only [runLoop, stepFn]
        split_ifs with h0 h1
        · rcases of_decide_eq_true h0 with ⟨u0, hu0, hpref0⟩
          have hlen0 : (w ++ [false]).length ≤ N := le_trans hpref0.length_le hu0.1
          have hclip : Ty.clip .word N (w ++ [false]) = w ++ [false] :=
            List.take_of_length_le hlen0
          rw [hclip]
          refine ⟨⟨u0, hu0, hpref0⟩, Or.inl ?_⟩
          rcases hlen_or with hwk | hmax
          · simp [hwk]
          · exfalso
            have hu0eq : u0 = w := hmax u0 hu0 (List.IsPrefix.trans ⟨[false], rfl⟩ hpref0)
            have hle : (w ++ [false]).length ≤ u0.length := hpref0.length_le
            rw [hu0eq] at hle
            simp at hle
        · rcases of_decide_eq_true h1 with ⟨u1, hu1, hpref1⟩
          have hlen1 : (w ++ [true]).length ≤ N := le_trans hpref1.length_le hu1.1
          have hclip : Ty.clip .word N (w ++ [true]) = w ++ [true] :=
            List.take_of_length_le hlen1
          rw [hclip]
          refine ⟨⟨u1, hu1, hpref1⟩, Or.inl ?_⟩
          rcases hlen_or with hwk | hmax
          · simp [hwk]
          · exfalso
            have hu1eq : u1 = w := hmax u1 hu1 (List.IsPrefix.trans ⟨[true], rfl⟩ hpref1)
            have hle : (w ++ [true]).length ≤ u1.length := hpref1.length_le
            rw [hu1eq] at hle
            simp at hle
        · have hclip : Ty.clip .word N w = w := List.take_of_length_le hw_le
          rw [hclip]
          refine ⟨⟨u, hu, hpref⟩, Or.inr fun u' hu' hpref' => ?_⟩
          rcases hpref' with ⟨t, rfl⟩
          cases t with
          | nil => simp
          | cons b bs =>
            cases b
            · exfalso
              exact h0 (decide_eq_true ⟨w ++ false :: bs, hu', ⟨bs, by simp [w, stepFn]⟩⟩)
            · exfalso
              exact h1 (decide_eq_true ⟨w ++ true :: bs, hu', ⟨bs, by simp [w, stepFn]⟩⟩)
    rcases hinv N le_rfl with ⟨⟨u, hu, hpref⟩, hlen_or⟩
    rcases hlen_or with hlenN | hmax
    · have heq : (runLoop stepFn (Ty.clip .word N) (Ty.clip .word N []) () N).1 = u :=
        hpref.eq_of_length (le_antisymm hpref.length_le (by rw [hlenN]; exact hu.1))
      rwa [heq]
    · rwa [← hmax u hu hpref]
  · simp only [h0, ite_false, Response, Bool.false_eq_true]
    refine ⟨trivial, ?_⟩
    rintro ⟨w, hw⟩
    apply h0
    unfold membership
    exact decide_eq_true ⟨w, (segVerifier_accepts V x [] w).mpr ⟨hw, List.nil_prefix⟩⟩

lemma askAndReceive_sub_pnp {L : Set Word} (h : AskAndReceive L) : PNP L := by
  rcases h with ⟨q, V, c, hsearch⟩
  refine ⟨.prod q .word, segVerifier V, substAsk (searchGadget V) c, ?_⟩
  intro x s
  rw [run_substAsk]
  exact hsearch Unit (fun y t => (searchGadget V).run (membership (segVerifier V)) y t)
    (fun y _ => run_searchGadget_response V y) x ()

lemma askAndReceive_eq_pnp : AskAndReceive = PNP := by
  ext L
  exact ⟨askAndReceive_sub_pnp, pnp_sub_askAndReceive⟩

/-! ### Part 3: `Parallel = PNP` -/

def parVerifier {q : Ty} (V : Verifier q) (W : Pure (.prod q .word) Reply) : Verifier q where
  bound := V.bound
  test :=
    .branch
      (.seq (.pair (.seq .fst V.bound) .snd) (.prim .leLength))
      (.branch
        (.seq W .fst)
        (.branch
          (.seq (.pair (.seq W .snd) (.seq .fst V.bound)) (.prim .leLength))
          (.seq (.pair .fst (.seq W .snd)) V.test)
          (.const false))
        (.const false))
      (.const false)

lemma parVerifier_accepts {q : Ty} (V : Verifier q) (W : Pure (.prod q .word) Reply)
    (x : q.Val) (branch : Word) :
    (parVerifier V W).accepts x branch ↔
      branch.length = (V.bound.eval x).length ∧
      (W.eval (x, branch)).1 = true ∧ V.accepts x (W.eval (x, branch)).2 := by
  simp only [Verifier.accepts, parVerifier, Pure.eval, Code.run, Prim.eval]
  by_cases hge : (V.bound.run (fun _ s => ((), s)) x ()).1.length ≤ branch.length
  · by_cases hok : (W.run (fun _ s => ((), s)) (x, branch) ()).1.1 = true
    · by_cases hlen : (W.run (fun _ s => ((), s)) (x, branch) ()).1.2.length ≤
          (V.bound.run (fun _ s => ((), s)) x ()).1.length
      · simp only [hge, decide_true, ite_true, hok, hlen, true_and]
        exact ⟨fun ⟨hle, ht⟩ => ⟨le_antisymm hle hge, ht⟩, fun ⟨heq, ht⟩ => ⟨le_of_eq heq, ht⟩⟩
      · simp [hge, hok, hlen]
    · simp [hge, hok]
  · simp [hge]
    intro heq
    exact (hge (le_of_eq heq.symm)).elim

def parSearchGadget {q : Ty} (W : Pure (.prod q .word) Reply) : Code q Reply q Reply :=
  .seq (.pair .ident .ask)
    (.branch (.seq .snd .fst)
      (liftPure (.seq (.pair .fst (.seq .snd .snd)) W))
      (.const (false, [])))

lemma parallel_sub_askAndReceive {L : Set Word} (h : Parallel L) : AskAndReceive L := by
  rcases h with ⟨q, V, W, c, hsearch⟩
  refine ⟨q, parVerifier V W, substAsk (parSearchGadget W) c, ?_⟩
  intro σ o ho x s
  rw [run_substAsk]
  refine hsearch σ (fun y t => (parSearchGadget W).run o y t) ?_ x s
  intro y t
  simp only [parSearchGadget, Code.run, run_liftPure]
  have hresp := ho y t
  unfold Response at hresp
  split_ifs at hresp with hbit
  · rw [parVerifier_accepts] at hresp
    rcases hresp with ⟨hlen, hok, hacc⟩
    rw [if_pos hbit]
    change Response (ParallelCandidates V W) y (W.eval (y, (o y t).1.2))
    simp only [Response, hok, ite_true]
    exact ⟨hacc, (o y t).1.2, hlen, Prod.ext hok rfl⟩
  · rw [if_neg hbit]
    simp only [Response, Bool.false_eq_true, ite_false]
    refine ⟨trivial, ?_⟩
    rintro ⟨w, hw, branch, hblen, hW⟩
    apply hresp.2
    refine ⟨branch, (parVerifier_accepts V W y branch).mpr ?_⟩
    rw [hW]
    exact ⟨hblen, rfl, hw⟩

def unpadStep : Pure (.prod (.prod q .word) Reply) Reply :=
  .branch (.seq .snd .fst)
    .snd
    (.branch (.seq (.pair (.seq .snd .snd) (.const [])) (.prim .equal))
      (.const (false, []))
      (.branch
        (.seq (.pair (.seq .snd .snd)
          (.seq (.pair (.seq (.seq .snd .snd) (.prim .dropLast)) (.const true)) (.prim .snoc)))
          (.prim .equal))
        (.pair (.const true) (.seq (.seq .snd .snd) (.prim .dropLast)))
        (.pair (.const false) (.seq (.seq .snd .snd) (.prim .dropLast)))))

def unpadWorker {q : Ty} : Pure (.prod q .word) Reply :=
  .loop .snd .snd (.pair (.const false) .snd) unpadStep

lemma runLoop_unpadStep_true {q : Ty} (x : q.Val) (branch : Word) (N : ℕ) (w : Word)
    (hw : w.length ≤ N) (k : ℕ) :
    (runLoop (fun i t => unpadStep.run (fun _ s => ((), s)) ((x, branch), i) t)
      (Reply.clip N) (true, w) () k).1 = (true, w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runLoop]
    rw [ih]
    simp [unpadStep, Code.run, Reply, Ty.clip, List.take_of_length_le hw]

lemma runLoop_add_unit {β : Type} (step : β → Unit → β × Unit) (clip : β → β)
    (start : β) (a b : ℕ) :
    (runLoop step clip start () (a + b)).1 =
    (runLoop step clip (runLoop step clip start () a).1 () b).1 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [runLoop, ih]

lemma runLoop_unpadStep_false_zeros {q : Ty} (x : q.Val) (branch : Word) (N : ℕ) (w : Word) :
    ∀ m, (w ++ [true] ++ List.replicate m false).length ≤ N →
      (runLoop (fun i t => unpadStep.run (fun _ s => ((), s)) ((x, branch), i) t)
        (Reply.clip N) (false, w ++ [true] ++ List.replicate m false) () (m + 1)).1 = (true, w) := by
  intro m hm
  induction m with
  | zero =>
    simp only [List.replicate_zero, List.append_nil] at hm ⊢
    simp only [runLoop, unpadStep, Code.run, Prim.eval, Reply, Ty.clip]
    have hdl : (w ++ [true]).dropLast = w := by simp
    simp only [Bool.false_eq_true, ite_false, List.append_eq_nil_iff, List.cons_ne_self,
      and_false, decide_false, hdl, decide_true, ite_true]
    refine Prod.ext rfl (List.take_of_length_le ?_)
    simp at hm; omega
  | succ m ih =>
    have hstep1 :
        (runLoop (fun i t => unpadStep.run (fun _ s => ((), s)) ((x, branch), i) t)
          (Reply.clip N) (false, w ++ [true] ++ List.replicate (m + 1) false) () 1).1 =
        (false, w ++ [true] ++ List.replicate m false) := by
      have hrep : w ++ [true] ++ List.replicate (m + 1) false =
          (w ++ [true] ++ List.replicate m false) ++ [false] := by
        rw [List.replicate_succ', ← List.append_assoc]
      rw [hrep]
      simp only [runLoop, unpadStep, Code.run, Prim.eval, Reply, Ty.clip]
      have hdl : ((w ++ [true] ++ List.replicate m false) ++ [false]).dropLast =
          w ++ [true] ++ List.replicate m false := List.dropLast_concat
      simp only [Bool.false_eq_true, ite_false, List.append_eq_nil_iff, List.cons_ne_self,
        and_false, decide_false, hdl, List.append_cancel_left_eq, List.cons.injEq, and_true,
        Bool.false_eq_true]
      refine Prod.ext rfl (List.take_of_length_le ?_)
      simp at hm ⊢; omega
    rw [show m + 1 + 1 = 1 + (m + 1) by omega, runLoop_add_unit, hstep1]
    exact ih (by simp at hm ⊢; omega)

lemma eval_unpadWorker {q : Ty} (x : q.Val) (w : Word) (m : ℕ) :
    unpadWorker.eval (x, w ++ [true] ++ List.replicate m false) = (true, w) := by
  let branch := w ++ [true] ++ List.replicate m false
  have hlen : branch.length = (m + 1) + w.length := by simp [branch]; omega
  simp only [unpadWorker, Pure.eval, Code.run]
  have hclip : Reply.clip branch.length (false, branch) = (false, branch) := by
    simp [Reply, Ty.clip]
  rw [hclip]
  change (runLoop (fun i t => unpadStep.run (fun _ s => ((), s)) ((x, branch), i) t)
    (Reply.clip branch.length) (false, branch) () branch.length).1 = (true, w)
  have h1 : (runLoop (fun i t => unpadStep.run (fun _ s => ((), s)) ((x, branch), i) t)
      (Reply.clip branch.length) (false, branch) () ((m + 1) + w.length)).1 = (true, w) := by
    rw [runLoop_add_unit]
    rw [runLoop_unpadStep_false_zeros x branch branch.length w m le_rfl]
    exact runLoop_unpadStep_true x branch branch.length w (by omega) w.length
  rwa [← hlen] at h1

def padVerifier {q : Ty} (V : Verifier q) : Verifier q where
  bound := .seq (.pair V.bound (.const [false])) (.prim .append)
  test := .branch (.seq (.pair .snd (.seq .fst V.bound)) (.prim .leLength)) V.test (.const false)

lemma padVerifier_accepts {q : Ty} (V : Verifier q) (x : q.Val) (w : Word) :
    (padVerifier V).accepts x w ↔ V.accepts x w := by
  simp only [Verifier.accepts, padVerifier, Pure.eval, Code.run, Prim.eval, List.length_append,
    List.length_singleton]
  by_cases hle : w.length ≤ (V.bound.run (fun _ s => ((), s)) x ()).1.length
  · simp [hle, Nat.le_succ_of_le hle]
  · simp [hle]

lemma pnp_sub_parallel {L : Set Word} (h : PNP L) : Parallel L := by
  classical
  rcases h with ⟨q, V, c, hcorr⟩
  refine ⟨q, padVerifier V, unpadWorker, substAsk (.seq .ask .fst) c, ?_⟩
  intro σ o ho x s
  rw [run_substAsk]
  have h1 : (c.run (fun y t => (Code.seq Code.ask Code.fst).run o y t) x s).1 =
      (c.run (membership V) x ()).1 := by
    refine run_fst_congr _ _ ?_ c x s ()
    intro y t _
    simp only [Code.run, membership]
    have hresp := ho y t
    unfold Response at hresp
    split_ifs at hresp with hbit
    · rw [hbit]
      symm
      rw [decide_eq_true_iff]
      exact ⟨(o y t).1.2, (padVerifier_accepts V y _).mp hresp.1⟩
    · have hfalse : (o y t).1.1 = false := Bool.eq_false_iff.mpr hbit
      rw [hfalse]
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨w, hw⟩
      apply hresp.2
      refine ⟨w, (padVerifier_accepts V y w).mpr hw, ?_⟩
      let m := (V.bound.eval y).length - w.length
      refine ⟨w ++ [true] ++ List.replicate m false, ?_, eval_unpadWorker y w m⟩
      simp only [padVerifier, Pure.eval, Code.run, Prim.eval, List.length_append,
        List.length_singleton, List.length_replicate, m]
      have hle : w.length ≤ (V.bound.eval y).length := hw.1
      unfold Pure.eval at hle
      omega
  rw [h1]
  exact hcorr x ()

lemma parallel_eq_pnp : Parallel = PNP := by
  ext L
  exact ⟨fun h => askAndReceive_sub_pnp (parallel_sub_askAndReceive h), pnp_sub_parallel⟩

end OMA.P_mo_10972

theorem OMA.solution : type_of% @OMA.S_mo_10972.main :=
  ⟨OMA.P_mo_10972.askAndReceive_eq_pnp,
   OMA.P_mo_10972.parallel_eq_pnp,
   OMA.P_mo_10972.bpp_eq_bunchOfMonkeys⟩
