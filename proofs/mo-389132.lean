import OMAStatements.S_mo_389132

open OMA.S_mo_389132

/-! ### Part 1: Basic HA arithmetic and nonstandard elements -/

private lemma ha_zero_or_succ (M : HAModel) (x : M.carrier) :
    x = M.zero ∨ ∃ y : M.carrier, x = M.succ y := by
  let φ : ArithFormula := .or (.eq (.var 0) .zero) (.ex 1 (.eq (.var 0) (.succ (.var 1))))
  have h := M.ind φ 0 (fun _ => M.zero)
    (Or.inl rfl)
    (fun y _ => Or.inr ⟨y, rfl⟩)
    x
  simpa [φ, ArithStruct.Sat, ArithStruct.evalTerm, updateEnv] using h

private lemma ha_zero_add (M : HAModel) (x : M.carrier) :
    M.add M.zero x = x := by
  let φ : ArithFormula := .eq (.add .zero (.var 0)) (.var 0)
  have h := M.ind φ 0 (fun _ => M.zero)
    (M.add_zero M.zero)
    (fun y ih => by
      simp only [φ, ArithStruct.Sat, ArithStruct.evalTerm, updateEnv, ite_true] at ih ⊢
      rw [M.add_succ, ih])
    x
  simpa [φ, ArithStruct.Sat, ArithStruct.evalTerm, updateEnv] using h

private lemma ha_succ_add (M : HAModel) (x y : M.carrier) :
    M.add (M.succ x) y = M.succ (M.add x y) := by
  let φ : ArithFormula := .eq (.add (.succ (.var 1)) (.var 0)) (.succ (.add (.var 1) (.var 0)))
  have h := M.ind φ 0 (fun _ => x)
    (by
      simp only [φ, ArithStruct.Sat, ArithStruct.evalTerm, updateEnv]
      simp [M.add_zero])
    (fun z ih => by
      simp only [φ, ArithStruct.Sat, ArithStruct.evalTerm, updateEnv] at ih ⊢
      simp only [if_true, show (1 : ℕ) ≠ 0 by decide, if_false] at ih ⊢
      rw [M.add_succ, M.add_succ, ih])
    y
  simpa [φ, ArithStruct.Sat, ArithStruct.evalTerm, updateEnv] using h

private lemma ha_nonstd_gt_numeral (M : HAModel) (a : M.carrier)
    (ha : ¬ M.toArithStruct.isStd a) (n : ℕ) :
    M.toArithStruct.lt (M.toArithStruct.numeral n) a := by
  induction n with
  | zero =>
    rcases ha_zero_or_succ M a with rfl | ⟨z, rfl⟩
    · exact (ha ⟨0, rfl⟩).elim
    · exact ⟨z, ha_zero_add M (M.succ z)⟩
  | succ n ih =>
    rcases ih with ⟨z, hz⟩
    rcases ha_zero_or_succ M z with rfl | ⟨w, rfl⟩
    · rw [M.add_succ, M.add_zero] at hz
      exact (ha ⟨n + 1, hz⟩).elim
    · refine ⟨w, ?_⟩
      change M.add (M.succ (M.toArithStruct.numeral n)) (M.succ w) = a
      rw [ha_succ_add, ← M.add_succ]
      exact hz

/-! ### Part 2: Numeral homomorphism, injectivity, and bounded `lt` -/

private lemma ha_numeral_add (M : HAModel) (m n : ℕ) :
    M.toArithStruct.numeral (m + n) =
      M.add (M.toArithStruct.numeral m) (M.toArithStruct.numeral n) := by
  induction n with
  | zero => exact (M.add_zero _).symm
  | succ n ih =>
    change M.succ (M.toArithStruct.numeral (m + n)) =
      M.add (M.toArithStruct.numeral m) (M.succ (M.toArithStruct.numeral n))
    rw [M.add_succ, ih]

private lemma ha_numeral_mul (M : HAModel) (m n : ℕ) :
    M.toArithStruct.numeral (m * n) =
      M.mul (M.toArithStruct.numeral m) (M.toArithStruct.numeral n) := by
  induction n with
  | zero => exact (M.mul_zero _).symm
  | succ n ih =>
    rw [Nat.mul_succ, ha_numeral_add, ih]
    exact (M.mul_succ _ _).symm

private lemma ha_numeral_inj (M : HAModel) {m n : ℕ}
    (h : M.toArithStruct.numeral m = M.toArithStruct.numeral n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact (M.succ_ne_zero _ h.symm).elim
  | succ m ih =>
    cases n with
    | zero => exact (M.succ_ne_zero _ h).elim
    | succ n => exact congrArg Nat.succ (ih (M.succ_inj _ _ h))

private lemma ha_evalTerm_numeral (M : HAModel) (ρ : ℕ → ℕ) (t : ArithTerm) :
    M.toArithStruct.evalTerm (fun k => M.toArithStruct.numeral (ρ k)) t =
      M.toArithStruct.numeral (stdStruct.evalTerm ρ t) := by
  induction t with
  | var k => rfl
  | zero => rfl
  | succ t ih => simp only [ArithStruct.evalTerm, ih]; rfl
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [ArithStruct.evalTerm, ih₁, ih₂]
    exact (ha_numeral_add M _ _).symm
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [ArithStruct.evalTerm, ih₁, ih₂]
    exact (ha_numeral_mul M _ _).symm

private lemma evalTerm_updateEnv_of_avoids {S : ArithStruct} {z : ℕ} {t : ArithTerm}
    (ht : termAvoids z t) (ρ : ℕ → S.carrier) (x : S.carrier) :
    S.evalTerm (updateEnv ρ z x) t = S.evalTerm ρ t := by
  induction t with
  | var k => simp [ArithStruct.evalTerm, updateEnv, show k ≠ z from ht]
  | zero => rfl
  | succ t ih => simp only [ArithStruct.evalTerm, ih ht]
  | add t₁ t₂ ih₁ ih₂ => simp only [ArithStruct.evalTerm, ih₁ ht.1, ih₂ ht.2]
  | mul t₁ t₂ ih₁ ih₂ => simp only [ArithStruct.evalTerm, ih₁ ht.1, ih₂ ht.2]

private lemma std_evalTerm_updateEnv_of_avoids {z : ℕ} {t : ArithTerm}
    (ht : termAvoids z t) (ρ : ℕ → ℕ) (x : ℕ) :
    stdStruct.evalTerm (updateEnv ρ z x) t = stdStruct.evalTerm ρ t :=
  evalTerm_updateEnv_of_avoids (S := stdStruct) ht ρ x

private lemma ha_lt_numeral_iff (M : HAModel) (n : ℕ) (x : M.carrier) :
    M.toArithStruct.lt x (M.toArithStruct.numeral n) ↔
      ∃ k : ℕ, k < n ∧ x = M.toArithStruct.numeral k := by
  induction n with
  | zero =>
    constructor
    · rintro ⟨z, hz⟩
      rw [M.add_succ] at hz
      exact (M.succ_ne_zero _ hz).elim
    · rintro ⟨k, hk, _⟩
      omega
  | succ n ih =>
    constructor
    · rintro ⟨z, hz⟩
      change M.add x (M.succ z) = M.succ (M.toArithStruct.numeral n) at hz
      rw [M.add_succ] at hz
      have h1 : M.add x z = M.toArithStruct.numeral n := M.succ_inj _ _ hz
      rcases ha_zero_or_succ M z with rfl | ⟨w, rfl⟩
      · rw [M.add_zero] at h1
        exact ⟨n, Nat.lt_succ_self n, h1⟩
      · rcases (ih.mp ⟨w, h1⟩) with ⟨k, hk, rfl⟩
        exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨M.toArithStruct.numeral (n - k), ?_⟩
      change M.add (M.toArithStruct.numeral k) (M.toArithStruct.numeral (n - k + 1)) =
        M.toArithStruct.numeral (n + 1)
      rw [← ha_numeral_add]
      congr 1
      omega

private lemma updateEnv_numeral (M : HAModel) (ρ : ℕ → ℕ) (v n : ℕ) :
    updateEnv (fun k => M.toArithStruct.numeral (ρ k)) v (M.toArithStruct.numeral n) =
      fun k => M.toArithStruct.numeral (updateEnv ρ v n k) := by
  funext k
  unfold updateEnv
  split <;> rfl

private lemma delta0_iff (M : HAModel) {φ : ArithFormula} (hφ : IsDelta0 φ) :
    ∀ ρ : ℕ → ℕ,
      stdStruct.Sat ρ φ ↔ M.toArithStruct.Sat (fun k => M.toArithStruct.numeral (ρ k)) φ := by
  induction hφ with
  | eq t₁ t₂ =>
    intro ρ
    simp only [ArithStruct.Sat, ha_evalTerm_numeral]
    exact ⟨congrArg M.toArithStruct.numeral, ha_numeral_inj M⟩
  | bot =>
    intro _; exact Iff.rfl
  | imp _ _ ih₁ ih₂ =>
    intro ρ
    simp only [ArithStruct.Sat, ih₁ ρ, ih₂ ρ]
  | and _ _ ih₁ ih₂ =>
    intro ρ
    simp only [ArithStruct.Sat, ih₁ ρ, ih₂ ρ]
  | or _ _ ih₁ ih₂ =>
    intro ρ
    simp only [ArithStruct.Sat, ih₁ ρ, ih₂ ρ]
  | @ball v z t _ hvz hzt hvt _ ih =>
    intro ρ
    let m : ℕ := stdStruct.evalTerm ρ t
    simp only [ArithStruct.Sat, ArithStruct.evalTerm]
    constructor
    · intro h x ⟨z', hz⟩
      rw [evalTerm_updateEnv_of_avoids hzt, evalTerm_updateEnv_of_avoids hvt, ha_evalTerm_numeral] at hz
      simp only [updateEnv, ite_true, hvz, ite_false] at hz
      rcases (ha_lt_numeral_iff M m x).mp ⟨z', hz⟩ with ⟨k, hk, rfl⟩
      rw [updateEnv_numeral]
      apply (ih (updateEnv ρ v k)).mp
      apply h k
      refine ⟨(m - k - 1 : ℕ), ?_⟩
      erw [std_evalTerm_updateEnv_of_avoids hzt, std_evalTerm_updateEnv_of_avoids hvt]
      simp only [updateEnv, ite_true, hvz, ite_false]
      change k + (m - k - 1 + 1) = m
      omega
    · intro h (k : ℕ) ⟨(z' : ℕ), hz⟩
      erw [std_evalTerm_updateEnv_of_avoids hzt, std_evalTerm_updateEnv_of_avoids hvt] at hz
      simp only [updateEnv, ite_true, hvz, ite_false] at hz
      have hlt : k < m := by
        change k + (z' + 1) = m at hz
        omega
      apply (ih (updateEnv ρ v k)).mpr
      rw [← updateEnv_numeral]
      apply h (M.toArithStruct.numeral k)
      rcases (ha_lt_numeral_iff M m (M.toArithStruct.numeral k)).mpr ⟨k, hlt, rfl⟩ with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      rw [evalTerm_updateEnv_of_avoids hzt, evalTerm_updateEnv_of_avoids hvt, ha_evalTerm_numeral]
      simp only [updateEnv, ite_true, hvz, ite_false]
      exact hw
  | @bex v z t _ hvz hzt hvt _ ih =>
    intro ρ
    let m : ℕ := stdStruct.evalTerm ρ t
    simp only [ArithStruct.Sat, ArithStruct.evalTerm]
    constructor
    · rintro ⟨(k : ℕ), ⟨(z' : ℕ), hz⟩, hsat⟩
      erw [std_evalTerm_updateEnv_of_avoids hzt, std_evalTerm_updateEnv_of_avoids hvt] at hz
      simp only [updateEnv, ite_true, hvz, ite_false] at hz
      have hlt : k < m := by
        change k + (z' + 1) = m at hz
        omega
      rcases (ha_lt_numeral_iff M m (M.toArithStruct.numeral k)).mpr ⟨k, hlt, rfl⟩ with ⟨w, hw⟩
      refine ⟨M.toArithStruct.numeral k, ⟨w, ?_⟩, ?_⟩
      · rw [evalTerm_updateEnv_of_avoids hzt, evalTerm_updateEnv_of_avoids hvt, ha_evalTerm_numeral]
        simp only [updateEnv, ite_true, hvz, ite_false]
        exact hw
      · rw [updateEnv_numeral]
        exact (ih (updateEnv ρ v k)).mp hsat
    · rintro ⟨x, ⟨z', hz⟩, hsat⟩
      rw [evalTerm_updateEnv_of_avoids hzt, evalTerm_updateEnv_of_avoids hvt, ha_evalTerm_numeral] at hz
      simp only [updateEnv, ite_true, hvz, ite_false] at hz
      rcases (ha_lt_numeral_iff M m x).mp ⟨z', hz⟩ with ⟨k, hk, rfl⟩
      rw [updateEnv_numeral] at hsat
      refine ⟨k, ⟨(m - k - 1 : ℕ), ?_⟩, (ih (updateEnv ρ v k)).mpr hsat⟩
      erw [std_evalTerm_updateEnv_of_avoids hzt, std_evalTerm_updateEnv_of_avoids hvt]
      simp only [updateEnv, ite_true, hvz, ite_false]
      change k + (m - k - 1 + 1) = m
      omega

private lemma sigma1_upward (M : HAModel) {φ : ArithFormula} (hφ : IsSigma1 φ) :
    ∀ ρ : ℕ → ℕ,
      stdStruct.Sat ρ φ →
      M.toArithStruct.Sat (fun k => M.toArithStruct.numeral (ρ k)) φ := by
  induction hφ with
  | delta0 h => intro ρ hsat; exact (delta0_iff M h ρ).mp hsat
  | and _ _ ih₁ ih₂ => intro ρ ⟨h1, h2⟩; exact ⟨ih₁ ρ h1, ih₂ ρ h2⟩
  | or _ _ ih₁ ih₂ => intro ρ h; exact h.elim (fun h1 => Or.inl (ih₁ ρ h1)) (fun h2 => Or.inr (ih₂ ρ h2))
  | ex v _ ih =>
    intro ρ ⟨(n : ℕ), hn⟩
    refine ⟨M.toArithStruct.numeral n, ?_⟩
    rw [updateEnv_numeral]
    exact ih (updateEnv ρ v n) hn

/-! ### Part 3: Computable inseparability of `insepA` and `insepB` -/

private lemma insep_disjoint (n : ℕ) : ¬ (insepA n ∧ insepB n) := by
  rintro ⟨hA, hB⟩
  unfold insepA at hA
  unfold insepB at hB
  have heq : Part.some (0 : ℕ) = Part.some 1 := hA.symm.trans hB
  have h01 : (0 : ℕ) = 1 := Part.some_inj.mp heq
  omega

private lemma insep_inseparable :
    ¬ ∃ f : ℕ → Bool, Computable f ∧
      (∀ n : ℕ, insepA n → f n = true) ∧ (∀ n : ℕ, insepB n → f n = false) := by
  rintro ⟨f, hf, hA, hB⟩
  let g : ℕ → ℕ := fun n => bif f n then 1 else 0
  have hg : Computable g := Computable.cond hf (Computable.const 1) (Computable.const 0)
  rcases Nat.Partrec.Code.exists_code.mp hg.partrec with ⟨c, hc⟩
  let e : ℕ := c.encodeCode
  have heval : (Nat.Partrec.Code.ofNatCode e).eval e = Part.some (g e) := by
    have hcode : Nat.Partrec.Code.ofNatCode e = c := Option.some.inj (Encodable.encodek c)
    rw [hcode]
    simpa using congrFun hc e
  cases hfe : f e with
  | true =>
    have hge : g e = 1 := by simp [g, hfe]
    have hBe : insepB e := by unfold insepB; rw [heval, hge]
    have := hB e hBe
    rw [hfe] at this
    cases this
  | false =>
    have hge : g e = 0 := by simp [g, hfe]
    have hAe : insepA e := by unfold insepA; rw [heval, hge]
    have := hA e hAe
    rw [hfe] at this
    cases this

private lemma not_churchThesis0 : ¬ ChurchThesis0 := by
  intro hCT
  let R : ℕ → Bool → Prop := fun n b => (b = true ∧ insepA n) ∨ (b = false ∧ ¬ insepA n)
  have htot : ∀ n, ∃ b, R n b := fun n =>
    (Classical.em (insepA n)).elim (fun h => ⟨true, Or.inl ⟨rfl, h⟩⟩)
      (fun h => ⟨false, Or.inr ⟨rfl, h⟩⟩)
  rcases hCT R htot with ⟨f, hf, hRf⟩
  apply insep_inseparable
  refine ⟨f, hf, fun n hAn => ?_, fun n hBn => ?_⟩
  · rcases hRf n with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact (h2 hAn).elim
  · rcases hRf n with ⟨_, h1⟩ | ⟨h2, _⟩
    · exact (insep_disjoint n ⟨h1, hBn⟩).elim
    · exact h2

theorem OMA.solution : type_of% @OMA.S_mo_389132.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ha_nonstd_gt_numeral
  · intro M φ v ρ x h
    exact h (fun y _ => Classical.em _)
  · exact ⟨insep_disjoint, insep_inseparable⟩
  · intro M φ ρ hφ hsat
    exact sigma1_upward M hφ ρ hsat
  · intro hCT
    exact (not_churchThesis0 hCT).elim
  · intro hCT
    exact (not_churchThesis0 hCT).elim
