import OMAStatements.S_mo_510179
import Mathlib
-- Credit: @pankajarm
namespace OMA.S_mo_510179

theorem dual_dual (A : LLForm) : A.dual.dual = A := by
  induction A <;> simp [LLForm.dual, *]

theorem llLift_dual (c d : Nat) (A : LLForm) : llLift c d A.dual = (llLift c d A).dual := by
  induction A generalizing c with
  | var n b => simp only [LLForm.dual, llLift]; split_ifs <;> rfl
  | nvar n b => simp only [LLForm.dual, llLift]; split_ifs <;> rfl
  | _ => simp [LLForm.dual, llLift, *]

theorem llSubst_dual (A : LLForm) : ∀ (k : Nat) (P : Bool → LLForm),
    llSubst k P A.dual = (llSubst k P A).dual := by
  induction A with
  | var n b => intro k P; simp only [LLForm.dual, llSubst]; split_ifs <;> rfl
  | nvar n b => intro k P; simp only [LLForm.dual, llSubst]; split_ifs <;> simp [dual_dual, LLForm.dual]
  | _ => intro k P; simp [LLForm.dual, llSubst, *]

theorem llSubst_lift_var (B : LLForm) : ∀ k : Nat,
    llSubst k (fun b => .var k b) (llLift (k + 1) 1 B) = B := by
  induction B with
  | var n b =>
    intro k
    by_cases h : n < k + 1
    · simp only [llLift, h, if_true, llSubst]
      split_ifs with h1 h2
      · rfl
      · subst h2; rfl
      · omega
    · simp only [llLift, h, if_false, llSubst]
      split_ifs with h1 h2
      · omega
      · omega
      · simp
  | nvar n b =>
    intro k
    by_cases h : n < k + 1
    · simp only [llLift, h, if_true, llSubst]
      split_ifs with h1 h2
      · rfl
      · subst h2; rfl
      · omega
    · simp only [llLift, h, if_false, llSubst]
      split_ifs with h1 h2
      · omega
      · omega
      · simp
  | all A ih =>
    intro k
    simp only [llLift, llSubst, Nat.not_lt_zero, if_false]
    try simp only [Nat.add_zero]
    rw [ih (k + 1)]
  | ex A ih =>
    intro k
    simp only [llLift, llSubst, Nat.not_lt_zero, if_false]
    try simp only [Nat.add_zero]
    rw [ih (k + 1)]
  | _ => intro k; simp [llLift, llSubst, *]

theorem lkToLL_lift (A : LKForm) : ∀ c d : Nat, lkToLL (lkLift c d A) = llLift c d (lkToLL A) := by
  induction A with
  | var n b => intro c d; simp only [lkLift, lkToLL, llLift]; split_ifs <;> rfl
  | bot => intro c d; rfl
  | imp A B iha ihb => intro c d; simp [lkLift, lkToLL, llLift, iha, ihb, llLift_dual]
  | all A ih => intro c d; simp [lkLift, lkToLL, llLift, ih]

/-! structural -/

theorem perm_aux {l1 l2 : List LLForm} (p : l1.Perm l2) :
    ∀ Γ₁ : List LLForm, LLProof (Γ₁ ++ l1) → LLProof (Γ₁ ++ l2) := by
  induction p with
  | nil => exact fun _ h => h
  | cons x _ ih =>
    intro Γ₁ h
    have := ih (Γ₁ ++ [x]) (by simpa using h)
    simpa using this
  | swap x y l => intro Γ₁ h; exact LLProof.exch h
  | trans _ _ ih1 ih2 => exact fun Γ₁ h => ih2 Γ₁ (ih1 Γ₁ h)

theorem perm_ll {l1 l2 : List LLForm} (h : LLProof l1) (p : l1.Perm l2) : LLProof l2 :=
  perm_aux p [] h

theorem swap2 {A B : LLForm} (h : LLProof [A, B]) : LLProof [B, A] :=
  perm_ll h (List.Perm.swap _ _ _)

theorem ax_swap (X : LLForm) : LLProof [X.dual, X] := swap2 (LLProof.ax X)

theorem derel_ax (X : LLForm) : LLProof [X.dual, .whynot X] :=
  swap2 (LLProof.derel (LLProof.ax X))

def wmap (Γ : List LKForm) : List LLForm := Γ.map (fun B => .whynot (lkToLL B).dual)

theorem allWhynot_wmap (Γ : List LKForm) : AllWhynot (wmap Γ) := by
  induction Γ with
  | nil => trivial
  | cons B Γ ih => exact ih

theorem wk_wmap (Γ : List LKForm) {Δ : List LLForm} (h : LLProof Δ) : LLProof (wmap Γ ++ Δ) := by
  induction Γ with
  | nil => exact h
  | cons B Γ ih => exact LLProof.wk _ ih

theorem contr_wmap (Γ : List LKForm) : ∀ {Δ : List LLForm},
    LLProof (wmap Γ ++ wmap Γ ++ Δ) → LLProof (wmap Γ ++ Δ) := by
  induction Γ with
  | nil => intro Δ h; simpa [wmap] using h
  | cons B Γ ih =>
    intro Δ h
    simp only [wmap, List.map_cons] at h ⊢
    have h1 := perm_ll h (l2 := LLForm.whynot (lkToLL B).dual :: LLForm.whynot (lkToLL B).dual
      :: (wmap Γ ++ wmap Γ ++ Δ)) (List.perm_iff_count.2 fun _ => by
        simp [wmap, List.count_cons]; omega)
    have h2 := LLProof.contr h1
    have h3 := perm_ll h2 (l2 := wmap Γ ++ wmap Γ ++ (LLForm.whynot (lkToLL B).dual :: Δ))
      (List.perm_iff_count.2 fun _ => by simp [wmap, List.count_cons]; omega)
    have h4 := ih h3
    exact perm_ll h4 (List.perm_iff_count.2 fun _ => by simp [wmap, List.count_cons]; omega)

end OMA.S_mo_510179
namespace OMA.S_mo_510179

theorem coalg (A : LKForm) : LLProof [.bang (lkToLL A).dual, lkToLL A] := by
  induction A with
  | var n b => exact LLProof.bang (Γ := [.whynot (.var n b)]) trivial (ax_swap _)
  | bot => exact swap2 (LLProof.bot (LLProof.bang (Γ := []) trivial LLProof.one))
  | imp A B _ ihb =>
    have t1 : LLProof [.bang (lkToLL A).dual.dual, .whynot (lkToLL A).dual] :=
      LLProof.bang (Γ := [.whynot (lkToLL A).dual]) trivial
        (swap2 (LLProof.derel (LLProof.ax (lkToLL A).dual)))
    have t2 : LLProof [(lkToLL B).dual, .whynot (lkToLL B)] := derel_ax _
    have t3 := LLProof.tens t1 t2
    have t4 := LLProof.bang (Γ := [.whynot (lkToLL A).dual, .whynot (lkToLL B)]) trivial t3
    have t5 := perm_ll t4 (l2 := [.whynot (lkToLL B), .bang (.tens (.bang (lkToLL A).dual.dual) (lkToLL B).dual),
      .whynot (lkToLL A).dual])
      (List.perm_iff_count.2 fun _ => by simp [List.count_cons]; omega)
    have t6 := LLProof.cut (.whynot (lkToLL B)) t5 ihb
    have t7 := perm_ll t6 (l2 := [.whynot (lkToLL A).dual, lkToLL B,
      .bang (.tens (.bang (lkToLL A).dual.dual) (lkToLL B).dual)])
      (List.perm_iff_count.2 fun _ => by simp [List.count_cons]; omega)
    exact swap2 (LLProof.par t7)
  | all A ih =>
    have h1 : LLProof [(lkToLL A).dual, .whynot (lkToLL A)] := derel_ax _
    have h2 : LLProof [llSubst 0 (fun b => .var 0 b) (llLift (0 + 1) 1 (lkToLL A).dual),
        .whynot (lkToLL A)] := by
      rw [llSubst_lift_var]; exact h1
    have h3 := LLProof.ex (Γ := [.whynot (lkToLL A)]) _ h2
    have h4 := LLProof.bang (Γ := [.whynot (lkToLL A)]) trivial h3
    have h5 := LLProof.cut (.whynot (lkToLL A)) (swap2 h4) ih
    have h6 : LLProof (lkToLL A :: List.map (llLift 0 1) [.bang (lkToLL A).dual.ex]) := swap2 h5
    exact swap2 (LLProof.all h6)

theorem imp_cong {X1 X2 Y1 Y2 : LLForm} (h2 : LLProof [X2.dual, X1])
    (hY : LLProof [Y1.dual, Y2]) :
    LLProof [(LLForm.par (.whynot X1.dual) Y1).dual, .par (.whynot X2.dual) Y2] := by
  have a1 : LLProof [X1.dual.dual, .whynot X2.dual] := by
    rw [dual_dual]; exact swap2 (LLProof.derel h2)
  have a2 := LLProof.bang (Γ := [.whynot X2.dual]) trivial a1
  have a3 := LLProof.tens a2 hY
  have a4 := perm_ll a3 (l2 := [.whynot X2.dual, Y2, .tens (.bang X1.dual.dual) Y1.dual])
      (List.perm_iff_count.2 fun _ => by simp [List.count_cons]; omega)
  exact swap2 (LLProof.par a4)

theorem all_cong {X Y : LLForm} (h : LLProof [X.dual, Y]) :
    LLProof [(LLForm.all X).dual, .all Y] := by
  have h2 : LLProof [llSubst 0 (fun b => .var 0 b) (llLift (0 + 1) 1 X.dual), Y] := by
    rw [llSubst_lift_var]; exact h
  have h3 := LLProof.ex (Γ := [Y]) _ h2
  exact swap2 (LLProof.all (Γ := [X.dual.ex]) (swap2 h3))

theorem subst_eqv (A : LKForm) : ∀ (k : Nat) (P : Bool → LKForm),
    LLProof [(llSubst k (fun b => lkToLL (P b)) (lkToLL A)).dual, lkToLL (lkSubst k P A)] ∧
    LLProof [(lkToLL (lkSubst k P A)).dual, llSubst k (fun b => lkToLL (P b)) (lkToLL A)] := by
  induction A with
  | var n b =>
    intro k P
    simp only [lkToLL, llSubst, lkSubst]
    split_ifs with h1 h2
    · exact ⟨ax_swap _, ax_swap _⟩
    · exact ⟨coalg (P b), derel_ax _⟩
    · exact ⟨ax_swap _, ax_swap _⟩
  | bot => intro k P; exact ⟨ax_swap _, ax_swap _⟩
  | imp A B iha ihb =>
    intro k P
    simp only [lkToLL, llSubst, lkSubst, llSubst_dual]
    exact ⟨imp_cong (iha k P).2 (ihb k P).1, imp_cong (iha k P).1 (ihb k P).2⟩
  | all A ih =>
    intro k P
    have := ih (k + 1) (fun b => lkLift 0 1 (P b))
    simp only [lkToLL_lift] at this
    simp only [lkToLL, llSubst, lkSubst]
    exact ⟨all_cong this.1, all_cong this.2⟩

theorem dne_aux (a : LLForm) :
    LLProof [.bang (LLForm.par (.whynot a.dual) .bot).dual.dual, .whynot a] := by
  rw [dual_dual]
  have b1 : LLProof [.whynot a.dual, .whynot a] := LLProof.derel (derel_ax a)
  have b2 := perm_ll (LLProof.bot b1) (l2 := [.whynot a.dual, .bot, .whynot a])
    (List.Perm.swap _ _ _)
  exact LLProof.bang (Γ := [.whynot a]) trivial (LLProof.par b2)

theorem dne_ll (A : LKForm) : LLProof [lkToLL (lkDNE A)] := by
  have c1 := LLProof.tens (Γ := [.whynot (lkToLL A)]) (Δ := []) (dne_aux (lkToLL A)) LLProof.one
  have c2 := swap2 (LLProof.derel c1)
  have c3 := LLProof.cut (.whynot (lkToLL A)) c2 (coalg A)
  exact LLProof.par c3

end OMA.S_mo_510179
namespace OMA.S_mo_510179

theorem wmap_lift (Γ : List LKForm) :
    wmap (Γ.map (lkLift 0 1)) = (wmap Γ).map (llLift 0 1) := by
  simp [wmap, List.map_map, Function.comp_def, lkToLL_lift, llLift_dual, llLift]

theorem lk_sound {Γ : List LKForm} {A : LKForm} (h : LKProof Γ A) :
    LLProof (lkToLL A :: wmap Γ) := by
  induction h with
  | @ax Γ A hm =>
    have b1 : LLProof [lkToLL A, .whynot (lkToLL A).dual] :=
      swap2 (LLProof.derel (ax_swap (lkToLL A)))
    have b2 := wk_wmap (Γ.erase A) b1
    refine perm_ll b2 ?_
    have p1 : (wmap Γ).Perm (wmap (A :: Γ.erase A)) := (List.perm_cons_erase hm).map _
    refine List.perm_append_comm.trans ?_
    exact List.Perm.cons _ p1.symm
  | @impI Γ A B _ ih =>
    have := LLProof.exch (Γ₁ := []) ih
    exact LLProof.par this
  | @impE Γ A B _ _ ih1 ih2 =>
    have e1 : LLProof (.bang (lkToLL A).dual.dual :: wmap Γ) := by
      rw [dual_dual]; exact LLProof.bang (allWhynot_wmap Γ) ih2
    have e2 := LLProof.tens e1 (ax_swap (lkToLL B))
    have e3 := LLProof.cut _ ih1 e2
    have e4 : LLProof (wmap Γ ++ wmap Γ ++ [lkToLL B]) := by simpa using e3
    exact perm_ll (contr_wmap Γ e4) (List.perm_append_comm)
  | @dne Γ A _ ih =>
    have f1 := LLProof.cut _ ih LLProof.one
    simp only [List.append_nil] at f1
    have f2 := LLProof.cut _ f1 (dne_aux (lkToLL A))
    have f3 := perm_ll f2 (List.perm_append_comm (l₁ := wmap Γ))
    have f4 := LLProof.cut _ f3 (coalg A)
    exact perm_ll f4 (List.perm_append_comm)
  | @allI Γ A _ ih =>
    rw [wmap_lift] at ih
    exact LLProof.all ih
  | @allE Γ A P _ ih =>
    have g1 : LLProof [(llSubst 0 (fun b => lkToLL (P b)) (lkToLL A)).dual,
        lkToLL (lkSubst 0 P A)] := (subst_eqv A 0 P).1
    rw [← llSubst_dual] at g1
    have g2 := LLProof.ex (Γ := [lkToLL (lkSubst 0 P A)]) _ g1
    have g3 := LLProof.cut _ ih g2
    exact perm_ll g3 (List.perm_append_comm)

theorem part4 :
    LKProof [] (lkOr (witnessP false) (witnessP true)) ∧
     LKProof [] exExample ∧
     LLProof [lkToLL exExample] ∧
     LLProof [.bang (.par (.whynot (.var 0 false)) (.whynot (.bang (.nvar 0 false))))] ∧
     LLProof [.whynot (.ex (.bang (.par (.whynot (.var 0 false)) (.whynot (.var 0 true)))))] := by
  have p1 : ∀ Γ : List LKForm, LKProof Γ (lkOr (witnessP false) (witnessP true)) := fun Γ =>
    LKProof.impI (LKProof.ax (List.mem_cons_self))
  have p2 : LKProof [] exExample := by
    refine LKProof.impI ?_
    have q1 := LKProof.allE (Γ := [LKForm.all (lkNot (lkOr (.var 0 false) (.var 0 true)))])
      witnessP (LKProof.ax List.mem_cons_self)
    exact LKProof.impE q1 (p1 _)
  refine ⟨p1 [], p2, lk_sound p2, ?_, ?_⟩
  · have r1 := LLProof.bang (Γ := [.whynot (.var 0 false)]) trivial (derel_ax (.var 0 false))
    exact LLProof.bang (Γ := []) trivial (LLProof.par (swap2 (LLProof.derel r1)))
  · have r1 : LLProof [.whynot .top, .whynot .top] := LLProof.derel (LLProof.top _)
    have r2 := LLProof.bang (Γ := []) trivial (LLProof.par r1)
    exact LLProof.derel (LLProof.ex (Γ := []) (fun _ => .top) r2)

end OMA.S_mo_510179
namespace OMA.S_mo_510179

theorem foldr_dual_and (L : List (Bool → Q4)) (f : (Bool → Q4) → Q4) :
    L.foldr (fun x acc => q4Or (q4Dual (f x)) acc) (false, false) =
      q4Dual (L.foldr (fun x acc => q4And (f x) acc) (true, true)) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.foldr_cons, ih]
    generalize f x = a
    generalize List.foldr (fun x acc => q4And (f x) acc) (true, true) L = r
    revert a r; decide

theorem foldr_dual_or (L : List (Bool → Q4)) (f : (Bool → Q4) → Q4) :
    L.foldr (fun x acc => q4And (q4Dual (f x)) acc) (true, true) =
      q4Dual (L.foldr (fun x acc => q4Or (f x) acc) (false, false)) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.foldr_cons, ih]
    generalize f x = a
    generalize List.foldr (fun x acc => q4Or (f x) acc) (false, false) L = r
    revert a r; decide

theorem q4_dd : ∀ x : Q4, q4Dual (q4Dual x) = x := by decide
theorem q4_dm1 : ∀ x y : Q4, q4Or (q4Dual x) (q4Dual y) = q4Dual (q4And x y) := by decide
theorem q4_dm2 : ∀ x y : Q4, q4And (q4Dual x) (q4Dual y) = q4Dual (q4Or x y) := by decide
theorem q4_dm3 : ∀ x : Q4, q4Whynot (q4Dual x) = q4Dual (q4Bang x) := by decide
theorem q4_dm4 : ∀ x : Q4, q4Bang (q4Dual x) = q4Dual (q4Whynot x) := by decide

theorem evalLL_dual (A : LLForm) : ∀ ρ, evalLL ρ A.dual = q4Dual (evalLL ρ A) := by
  induction A with
  | var n b => intro ρ; rfl
  | nvar n b => intro ρ; simp [LLForm.dual, evalLL, q4_dd]
  | one => intro ρ; rfl
  | bot => intro ρ; rfl
  | top => intro ρ; rfl
  | zero => intro ρ; rfl
  | tens A B iha ihb => intro ρ; simp [LLForm.dual, evalLL, iha, ihb, q4_dm1]
  | par A B iha ihb => intro ρ; simp [LLForm.dual, evalLL, iha, ihb, q4_dm2]
  | withF A B iha ihb => intro ρ; simp [LLForm.dual, evalLL, iha, ihb, q4_dm1]
  | plus A B iha ihb => intro ρ; simp [LLForm.dual, evalLL, iha, ihb, q4_dm2]
  | bang A ih => intro ρ; simp [LLForm.dual, evalLL, ih, q4_dm3]
  | whynot A ih => intro ρ; simp [LLForm.dual, evalLL, ih, q4_dm4]
  | all A ih =>
    intro ρ
    simp only [LLForm.dual, evalLL, ih]
    exact foldr_dual_and _ (fun x => evalLL (envCons x ρ) A)
  | ex A ih =>
    intro ρ
    simp only [LLForm.dual, evalLL, ih]
    exact foldr_dual_or _ (fun x => evalLL (envCons x ρ) A)

theorem evalLL_lift (A : LLForm) : ∀ (c d : Nat) (ρ ρ' : Nat → Bool → Q4),
    (∀ n, ρ' (if n < c then n else n + d) = ρ n) → evalLL ρ' (llLift c d A) = evalLL ρ A := by
  induction A with
  | var n b =>
    intro c d ρ ρ' h
    have := h n
    by_cases hn : n < c
    · simp only [hn, if_true] at this; simp [llLift, hn, evalLL, this]
    · simp only [hn, if_false] at this; simp [llLift, hn, evalLL, this]
  | nvar n b =>
    intro c d ρ ρ' h
    have := h n
    by_cases hn : n < c
    · simp only [hn, if_true] at this; simp [llLift, hn, evalLL, this]
    · simp only [hn, if_false] at this; simp [llLift, hn, evalLL, this]
  | all A ih =>
    intro c d ρ ρ' h
    simp only [llLift, evalLL]
    congr 1; funext x acc; congr 1
    apply ih
    intro n
    cases n with
    | zero => simp [envCons]
    | succ n =>
      have := h n
      by_cases hn : n < c
      · have h' : n + 1 < c + 1 := by omega
        simp only [hn, if_true] at this; simp only [h', if_true, envCons, this]
      · have h' : ¬ n + 1 < c + 1 := by omega
        simp only [hn, if_false] at this
        simp only [h', if_false]
        rw [show n + 1 + d = (n + d) + 1 by omega]
        simp only [envCons, this]
  | ex A ih =>
    intro c d ρ ρ' h
    simp only [llLift, evalLL]
    congr 1; funext x acc; congr 1
    apply ih
    intro n
    cases n with
    | zero => simp [envCons]
    | succ n =>
      have := h n
      by_cases hn : n < c
      · have h' : n + 1 < c + 1 := by omega
        simp only [hn, if_true] at this; simp only [h', if_true, envCons, this]
      · have h' : ¬ n + 1 < c + 1 := by omega
        simp only [hn, if_false] at this
        simp only [h', if_false]
        rw [show n + 1 + d = (n + d) + 1 by omega]
        simp only [envCons, this]
  | _ => intro c d ρ ρ' h; simp_all [llLift, evalLL]

theorem evalLL_lift01 (A : LLForm) (x : Bool → Q4) (ρ : Nat → Bool → Q4) :
    evalLL (envCons x ρ) (llLift 0 1 A) = evalLL ρ A :=
  evalLL_lift A 0 1 ρ (envCons x ρ) (fun n => by simp [envCons])

def insEnv (k : Nat) (x : Bool → Q4) (ρ : Nat → Bool → Q4) : Nat → Bool → Q4 :=
  fun n => if n < k then ρ n else if n = k then x else ρ (n - 1)

theorem insEnv_cons (k : Nat) (x y : Bool → Q4) (ρ : Nat → Bool → Q4) :
    insEnv (k + 1) x (envCons y ρ) = envCons y (insEnv k x ρ) := by
  funext n
  cases n with
  | zero => simp [insEnv, envCons]
  | succ n =>
    simp only [insEnv, envCons]
    by_cases h1 : n < k
    · simp [h1]
    · by_cases h2 : n = k
      · subst h2; simp
      · have h3 : ¬ n + 1 < k + 1 := by omega
        have h4 : n + 1 ≠ k + 1 := by omega
        simp only [h1, h2, h3, h4, if_false]
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp [envCons]

theorem evalLL_subst (A : LLForm) : ∀ (k : Nat) (P : Bool → LLForm) (ρ : Nat → Bool → Q4),
    evalLL ρ (llSubst k P A) = evalLL (insEnv k (fun b => evalLL ρ (P b)) ρ) A := by
  induction A with
  | var n b =>
    intro k P ρ
    simp only [llSubst]
    split_ifs <;> simp [evalLL, insEnv, *]
  | nvar n b =>
    intro k P ρ
    simp only [llSubst]
    split_ifs <;> simp [evalLL, insEnv, evalLL_dual, *]
  | all A ih =>
    intro k P ρ
    simp only [llSubst, evalLL]
    congr 1; funext y acc; congr 1
    rw [ih]
    simp only [evalLL_lift01, insEnv_cons]
  | ex A ih =>
    intro k P ρ
    simp only [llSubst, evalLL]
    congr 1; funext y acc; congr 1
    rw [ih]
    simp only [evalLL_lift01, insEnv_cons]
  | _ => intro k P ρ; simp_all [llSubst, evalLL]

end OMA.S_mo_510179
namespace OMA.S_mo_510179

theorem evalSeq_append (ρ : Nat → Bool → Q4) (Γ Δ : List LLForm) :
    evalSeq ρ (Γ ++ Δ) = q4Or (evalSeq ρ Γ) (evalSeq ρ Δ) := by
  induction Γ with
  | nil =>
    simp only [List.nil_append, evalSeq]
    generalize evalSeq ρ Δ = r; revert r; decide
  | cons A Γ ih =>
    simp only [List.cons_append, evalSeq, ih]
    generalize evalSeq ρ Δ = r
    generalize evalSeq ρ Γ = s
    generalize evalLL ρ A = a
    revert a r s; decide

theorem evalSeq_lift (ρ : Nat → Bool → Q4) (x : Bool → Q4) (Γ : List LLForm) :
    evalSeq (envCons x ρ) (Γ.map (llLift 0 1)) = evalSeq ρ Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => simp [evalSeq, ih, evalLL_lift01]

theorem evalSeq_diag (ρ : Nat → Bool → Q4) (Γ : List LLForm) (h : AllWhynot Γ) :
    ∃ v : Bool, evalSeq ρ Γ = (v, v) := by
  induction Γ with
  | nil => exact ⟨false, rfl⟩
  | cons A Γ ih =>
    cases A with
    | whynot B =>
      obtain ⟨v, hv⟩ := ih h
      refine ⟨(evalLL ρ B).1 || (evalLL ρ B).2 || v, ?_⟩
      simp only [evalSeq, evalLL, hv, q4Or, q4Whynot]
    | _ => exact absurd h id

theorem mem_allPred4 (x : Bool → Q4) : x ∈ allPred4 := by
  have : x = fun b => if b then x true else x false := by
    funext b; cases b <;> rfl
  rw [this]
  generalize x true = p
  generalize x false = q
  revert p q
  decide

theorem q4_and_ok : ∀ a r g : Q4, q4Or a g = (true, true) → q4Or r g = (true, true) →
    q4Or (q4And a r) g = (true, true) := by decide
theorem q4_or_l : ∀ a r g : Q4, q4Or a g = (true, true) → q4Or (q4Or a r) g = (true, true) := by
  decide
theorem q4_or_r : ∀ a r g : Q4, q4Or r g = (true, true) → q4Or (q4Or a r) g = (true, true) := by
  decide
theorem q4_top : ∀ g : Q4, q4Or (true, true) g = (true, true) := by decide

theorem foldr_and_ok (L : List (Bool → Q4)) (f : (Bool → Q4) → Q4) (g : Q4)
    (h : ∀ x, q4Or (f x) g = (true, true)) :
    q4Or (L.foldr (fun x acc => q4And (f x) acc) (true, true)) g = (true, true) := by
  induction L with
  | nil => exact q4_top g
  | cons x L ih => exact q4_and_ok _ _ _ (h x) ih

theorem foldr_or_ok (L : List (Bool → Q4)) (f : (Bool → Q4) → Q4) (g : Q4) (x : Bool → Q4)
    (hx : x ∈ L) (h : q4Or (f x) g = (true, true)) :
    q4Or (L.foldr (fun x acc => q4Or (f x) acc) (false, false)) g = (true, true) := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact q4_or_l _ _ _ h
    · exact q4_or_r _ _ _ (ih hx')

theorem q4_bang_ok : ∀ (a : Q4) (v : Bool), q4Or a (v, v) = (true, true) →
    q4Or (q4Bang a) (v, v) = (true, true) := by decide

theorem insEnv_zero (x : Bool → Q4) (ρ : Nat → Bool → Q4) : insEnv 0 x ρ = envCons x ρ := by
  funext n
  cases n with
  | zero => simp [insEnv, envCons]
  | succ n => simp [insEnv, envCons]

theorem ll_sound {Γ : List LLForm} (h : LLProof Γ) : ∀ ρ, evalSeq ρ Γ = (true, true) := by
  induction h with
  | ax A =>
    intro ρ
    simp only [evalSeq, evalLL_dual]
    generalize evalLL ρ A = a; revert a; decide
  | exch _ ih =>
    intro ρ
    have := ih ρ
    rw [evalSeq_append] at this ⊢
    simp only [evalSeq] at this ⊢
    revert this
    generalize evalSeq ρ _ = g
    generalize evalSeq ρ _ = s
    generalize evalLL ρ _ = a
    generalize evalLL ρ _ = b
    revert a b g s; decide
  | one => intro ρ; rfl
  | bot _ ih =>
    intro ρ
    have := ih ρ
    simp only [evalSeq, evalLL]
    revert this; generalize evalSeq ρ _ = g; revert g; decide
  | top Γ => intro ρ; simp only [evalSeq, evalLL]; generalize evalSeq ρ Γ = g; revert g; decide
  | tens _ _ ih1 ih2 =>
    intro ρ
    have h1 := ih1 ρ
    have h2 := ih2 ρ
    simp only [evalSeq, evalLL, evalSeq_append] at h1 h2 ⊢
    revert h1 h2
    generalize evalSeq ρ _ = g1
    generalize evalSeq ρ _ = g2
    generalize evalLL ρ _ = a
    generalize evalLL ρ _ = b
    revert a b g1 g2; decide
  | par _ ih =>
    intro ρ
    have h1 := ih ρ
    simp only [evalSeq, evalLL] at h1 ⊢
    revert h1
    generalize evalSeq ρ _ = g
    generalize evalLL ρ _ = a
    generalize evalLL ρ _ = b
    revert a b g; decide
  | withR _ _ ih1 ih2 =>
    intro ρ
    have h1 := ih1 ρ
    have h2 := ih2 ρ
    simp only [evalSeq, evalLL] at h1 h2 ⊢
    revert h1 h2
    generalize evalSeq ρ _ = g
    generalize evalLL ρ _ = a
    generalize evalLL ρ _ = b
    revert a b g; decide
  | plusL _ ih =>
    intro ρ
    have h1 := ih ρ
    simp only [evalSeq, evalLL] at h1 ⊢
    revert h1
    generalize evalSeq ρ _ = g
    generalize evalLL ρ _ = a
    generalize evalLL ρ _ = b
    revert a b g; decide
  | plusR _ ih =>
    intro ρ
    have h1 := ih ρ
    simp only [evalSeq, evalLL] at h1 ⊢
    revert h1
    generalize evalSeq ρ _ = g
    generalize evalLL ρ _ = a
    generalize evalLL ρ _ = b
    revert a b g; decide
  | @bang Γ A hw _ ih =>
    intro ρ
    have h1 := ih ρ
    obtain ⟨v, hv⟩ := evalSeq_diag ρ Γ hw
    simp only [evalSeq, evalLL, hv] at h1 ⊢
    exact q4_bang_ok _ _ h1
  | wk A _ ih =>
    intro ρ
    have h1 := ih ρ
    simp only [evalSeq, evalLL, h1]
    generalize evalLL ρ A = a
    revert a; decide
  | contr _ ih =>
    intro ρ
    have h1 := ih ρ
    simp only [evalSeq, evalLL] at h1 ⊢
    revert h1
    generalize evalSeq ρ _ = g
    generalize evalLL ρ _ = a
    revert a g; decide
  | derel _ ih =>
    intro ρ
    have h1 := ih ρ
    simp only [evalSeq, evalLL] at h1 ⊢
    revert h1
    generalize evalSeq ρ _ = g
    generalize evalLL ρ _ = a
    revert a g; decide
  | @all Γ A _ ih =>
    intro ρ
    simp only [evalSeq, evalLL]
    apply foldr_and_ok
    intro x
    have h1 := ih (envCons x ρ)
    simp only [evalSeq, evalSeq_lift] at h1
    exact h1
  | @ex Γ A P _ ih =>
    intro ρ
    have h1 := ih ρ
    simp only [evalSeq, evalLL_subst, insEnv_zero] at h1
    simp only [evalSeq, evalLL]
    exact foldr_or_ok _ (fun x => evalLL (envCons x ρ) A) _ _ (mem_allPred4 _) h1
  | cut A _ _ ih1 ih2 =>
    intro ρ
    have h1 := ih1 ρ
    have h2 := ih2 ρ
    simp only [evalSeq, evalLL_dual, evalSeq_append] at h1 h2 ⊢
    revert h1 h2
    generalize evalSeq ρ _ = g1
    generalize evalSeq ρ _ = g2
    generalize evalLL ρ A = a
    revert a g1 g2; decide

theorem part1 :
    ((∀ (Γ : List LLForm), LLProof Γ → ∀ (ρ : Nat → Bool → Q4), evalSeq ρ Γ = (true, true)) ∧
     ¬ LLProof [.plus (.bang (.var 0 false)) (.bang (.nvar 0 false))] ∧
     ¬ LLProof [.whynot (.plus (.bang (.var 0 false)) (.bang (.nvar 0 false)))] ∧
     ¬ LLProof [.whynot (.plus (.bang (.var 0 false)) (.bang (.bang (.nvar 0 false))))]) := by
  refine ⟨fun Γ h => ll_sound h, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have := ll_sound h (fun _ _ => (true, false))
    revert this
    decide

end OMA.S_mo_510179
theorem OMA.solution : type_of% @OMA.S_mo_510179.main :=
  ⟨OMA.S_mo_510179.part1,
    ⟨OMA.S_mo_510179.coalg, fun k P A => OMA.S_mo_510179.subst_eqv A k P,
      OMA.S_mo_510179.dne_ll⟩,
    fun _ _ h => OMA.S_mo_510179.lk_sound h,
    OMA.S_mo_510179.part4⟩
