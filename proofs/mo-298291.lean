import OMAStatements.S_mo_298291
import Mathlib.Tactic

namespace W24T
open OMA.S_mo_298291

/-! Part 1 -/

theorem part1T (M : ITTM) (init : ℕ → Bool) (α : WOrd) (cfg₁ cfg₂ : Config)
    (h1 : RunsTo M init α cfg₁) (h2 : RunsTo M init α cfg₂) : cfg₁ = cfg₂ := by
  induction h1 generalizing cfg₂ with
  | zero => cases h2; rfl
  | succ h ih =>
    cases h2 with
    | succ h' => rw [ih _ h']
  | @lim f cs cfg hcs hst hhd htape ih =>
    cases h2 with
    | @lim _ cs' _ hcs' hst' hhd' htape' =>
      have hc : ∀ n, cs n = cs' n := fun n => ih n _ (hcs' n)
      obtain ⟨s1, h1', t1⟩ := cfg
      obtain ⟨s2, h2', t2⟩ := cfg₂
      simp only at hst hhd hst' hhd' htape htape'
      subst hst hhd hst' hhd'
      congr 1
      funext c
      apply Bool.eq_iff_iff.2
      rw [htape, htape']
      simp only [hc]

/-! Part 2 -/

def MW : ITTM := ⟨fun q b => if q = 0 then (if b then (3, true, Dir.left) else (0, false, Dir.right))
  else (3, true, Dir.left)⟩

def csW (init : ℕ → Bool) (n : ℕ) : Config := (step MW)^[n] ⟨0, 0, init⟩

theorem csW_succ (init : ℕ → Bool) (n : ℕ) : csW init (n + 1) = step MW (csW init n) := by
  rw [csW, Function.iterate_succ_apply']; rfl

theorem csW_runs (init : ℕ → Bool) : ∀ n, RunsTo MW init (finOrd n) (csW init n)
  | 0 => RunsTo.zero
  | n + 1 => by rw [csW_succ]; exact RunsTo.succ (csW_runs init n)

theorem step0F (head : ℕ) (tape : ℕ → Bool) (h : tape head = false) :
    step MW ⟨0, head, tape⟩ = ⟨0, head + 1, tape⟩ := by
  simp only [step, MW, h]
  simp only [Nat.zero_ne_one, if_false, if_true, Bool.false_eq_true, Config.mk.injEq, true_and]
  funext c
  by_cases hc : c = head
  · subst hc; simp [h]
  · simp [hc]

theorem step0T (head : ℕ) (tape : ℕ → Bool) (h : tape head = true) :
    (step MW ⟨0, head, tape⟩).state = 3 := by
  simp [step, MW, h]

theorem step3 (cfg : Config) (h : cfg.state = 3) :
    step MW cfg = ⟨3, cfg.head - 1, fun c => if c = cfg.head then true else cfg.tape c⟩ := by
  obtain ⟨s, hd, t⟩ := cfg
  simp only at h
  subst h
  simp [step, MW]

theorem phaseA (init : ℕ → Bool) (N : ℕ) (hN : ∀ c < N, init c = false) :
    ∀ n ≤ N, csW init n = ⟨0, n, init⟩ := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [csW_succ, ih (by omega), step0F _ _ (hN n (by omega))]

theorem phase3 (init : ℕ → Bool) (s : ℕ) (hs : (csW init s).state = 3) :
    ∀ j, (csW init (s + j)).state = 3 ∧ (csW init (s + j)).head = (csW init s).head - j := by
  intro j
  induction j with
  | zero => exact ⟨hs, rfl⟩
  | succ j ih =>
    rw [← add_assoc, csW_succ, step3 _ ih.1]
    refine ⟨rfl, ?_⟩
    show (csW init (s + j)).head - 1 = _
    rw [ih.2]
    omega

theorem part2T : ∃ M : ITTM,
      (∀ init : Nat → Bool, init 0 = false → (∀ k : Nat, init (k + 1) = false) →
        ∃ cfg : Config, RunsTo M init omegaOrd cfg ∧ cfg.tape 0 = false) ∧
      (∀ init : Nat → Bool, init 0 = false → (∃ k : Nat, init (k + 1) = true) →
        ∃ cfg : Config, RunsTo M init omegaOrd cfg ∧ cfg.tape 0 = true) := by
  classical
  refine ⟨MW, ?_, ?_⟩
  · intro init h0 hk
    have hall : ∀ c, init c = false := by
      intro c; cases c with
      | zero => exact h0
      | succ c => exact hk c
    have hcs : ∀ n, csW init n = ⟨0, n, init⟩ := fun n => phaseA init n (fun c _ => hall c) n le_rfl
    refine ⟨⟨2, 0, fun c => decide (∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ (csW init n).tape c = true)⟩,
      RunsTo.lim (fun n => csW_runs init n) rfl rfl (fun c => by simp), ?_⟩
    simp only [hcs, hall]
    simp
  · intro init h0 hk
    let k := Nat.find hk
    have hkspec : init (k + 1) = true := Nat.find_spec hk
    have hlow : ∀ c < k + 1, init c = false := by
      intro c hc
      cases c with
      | zero => exact h0
      | succ c =>
        have := Nat.find_min hk (show c < k by omega)
        simpa using this
    have hA := phaseA init (k + 1) hlow (k + 1) le_rfl
    have hs : (csW init (k + 2)).state = 3 := by
      rw [csW_succ, hA]; exact step0T _ _ hkspec
    have hhead : (csW init (k + 2)).head = k := by
      rw [csW_succ, hA]; simp [step, MW, hkspec]
    have hev : ∀ n, k + 2 + k + 1 ≤ n → (csW init n).tape 0 = true := by
      intro n hn
      obtain ⟨j, rfl⟩ : ∃ j, n = (k + 2 + (k + j)) + 1 := ⟨n - (k + 2 + k) - 1, by omega⟩
      have h3 := phase3 init (k + 2) hs (k + j)
      rw [csW_succ, step3 _ h3.1, h3.2, hhead]
      simp
    refine ⟨⟨2, 0, fun c => decide (∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ (csW init n).tape c = true)⟩,
      RunsTo.lim (fun n => csW_runs init n) rfl rfl (fun c => by simp), ?_⟩
    simp only [decide_eq_true_eq]
    intro K
    exact ⟨max K (k + 2 + k + 1), le_max_left _ _, hev _ (le_max_right _ _)⟩

/-! Part 3 -/

theorem part3T (φ : ℕ → ℕ → Option ℕ) (hD : HasDiag φ) (hCT : FormalCT φ) :
    ¬ ∃ h : ℕ → ℕ, ∀ e : ℕ, (∃ y : ℕ, φ e e = some y) ↔ h e = 0 := by
  rintro ⟨h, hh⟩
  obtain ⟨d, hd⟩ := hD h (hCT h)
  have := hh d
  rw [hd d] at this
  by_cases hd0 : h d = 0
  · rw [if_pos hd0] at this
    obtain ⟨y, hy⟩ := this.2 hd0
    cases hy
  · rw [if_neg hd0] at this
    exact hd0 (this.1 ⟨0, rfl⟩)

/-! Logic -/

inductive HDW (P : IFormula → Prop) (Γ : List IFormula) : IFormula → Prop
  | hyp {φ : IFormula} : φ ∈ Γ → HDW P Γ φ
  | ax {φ : IFormula} : P φ → HDW P Γ φ
  | mp {φ ψ : IFormula} : HDW P Γ (.imp φ ψ) → HDW P Γ φ → HDW P Γ ψ

theorem hdw_id {P : IFormula → Prop} (hI : ∀ φ, IProv φ → P φ) (Γ : List IFormula)
    (A : IFormula) : HDW P Γ (.imp A A) :=
  HDW.mp (HDW.mp (HDW.ax (hI _ (IProv.axS A (.imp A A) A))) (HDW.ax (hI _ (IProv.axK A (.imp A A)))))
    (HDW.ax (hI _ (IProv.axK A A)))

theorem dedW {P : IFormula → Prop} (hI : ∀ φ, IProv φ → P φ) {Γ : List IFormula}
    {A B : IFormula} (h : HDW P (A :: Γ) B) : HDW P Γ (.imp A B) := by
  induction h with
  | hyp hm =>
    rcases List.mem_cons.1 hm with rfl | hm'
    · exact hdw_id hI Γ _
    · exact HDW.mp (HDW.ax (hI _ (IProv.axK _ _))) (HDW.hyp hm')
  | ax hp => exact HDW.mp (HDW.ax (hI _ (IProv.axK _ _))) (HDW.ax hp)
  | mp _ _ ih1 ih2 => exact HDW.mp (HDW.mp (HDW.ax (hI _ (IProv.axS _ _ _))) ih1) ih2

theorem closeW {P : IFormula → Prop} (hmp : ∀ φ ψ, P (.imp φ ψ) → P φ → P ψ) {φ : IFormula}
    (h : HDW P [] φ) : P φ := by
  induction h with
  | hyp hm => cases hm
  | ax hp => exact hp
  | mp _ _ ih1 ih2 => exact hmp _ _ ih1 ih2

theorem iI : ∀ φ, IProv φ → IProv φ := fun _ h => h
theorem iC : ∀ φ, IProv φ → CProv φ := fun _ h => CProv.ofIProv h
theorem mI : ∀ φ ψ, IProv (.imp φ ψ) → IProv φ → IProv ψ := fun _ _ => IProv.mp
theorem mC : ∀ φ ψ, CProv (.imp φ ψ) → CProv φ → CProv ψ := fun _ _ => CProv.mp

/-- `¬¬¬q → ¬q` -/
theorem tnegI (q : IFormula) : IProv (.imp (ineg (ineg (ineg q))) (ineg q)) := by
  apply closeW mI
  apply dedW iI
  apply dedW iI
  have hnnq : HDW IProv [q, ineg (ineg (ineg q))] (ineg (ineg q)) := by
    apply dedW iI
    exact HDW.mp (φ := q) (HDW.hyp (by simp [ineg])) (HDW.hyp (by simp))
  exact HDW.mp (φ := ineg (ineg q)) (HDW.hyp (by simp [ineg])) hnnq

theorem stabI : ∀ φ : IFormula, IProv (.imp (ineg (ineg (dnTrans φ))) (dnTrans φ))
  | .atom p => tnegI (ineg (.atom p))
  | .bot => by
      apply closeW mI
      apply dedW iI
      exact HDW.mp (φ := ineg .bot) (HDW.hyp (by simp [ineg, dnTrans])) (hdw_id iI _ _)
  | .imp A B => by
      have sB := stabI B
      apply closeW mI
      apply dedW iI
      apply dedW iI
      -- context [A*, ¬¬(A* → B*)] ⊢ B*
      refine HDW.mp (HDW.ax sB) ?_
      apply dedW iI
      -- [¬B*, A*, ¬¬(A*→B*)] ⊢ ⊥
      refine HDW.mp (φ := ineg (.imp (dnTrans A) (dnTrans B))) (HDW.hyp (by simp [ineg, dnTrans])) ?_
      apply dedW iI
      refine HDW.mp (φ := dnTrans B) (HDW.hyp (by simp [ineg])) ?_
      exact HDW.mp (φ := dnTrans A) (HDW.hyp (by simp)) (HDW.hyp (by simp))
  | .and A B => by
      have sA := stabI A
      have sB := stabI B
      apply closeW mI
      apply dedW iI
      refine HDW.mp (HDW.mp (HDW.ax (IProv.axAndI _ _)) ?_) ?_
      · refine HDW.mp (HDW.ax sA) ?_
        apply dedW iI
        refine HDW.mp (φ := ineg (.and (dnTrans A) (dnTrans B))) (HDW.hyp (by simp [ineg, dnTrans])) ?_
        apply dedW iI
        refine HDW.mp (φ := dnTrans A) (HDW.hyp (by simp [ineg])) ?_
        exact HDW.mp (HDW.ax (IProv.axAndEL (dnTrans A) (dnTrans B))) (HDW.hyp (by simp))
      · refine HDW.mp (HDW.ax sB) ?_
        apply dedW iI
        refine HDW.mp (φ := ineg (.and (dnTrans A) (dnTrans B))) (HDW.hyp (by simp [ineg, dnTrans])) ?_
        apply dedW iI
        refine HDW.mp (φ := dnTrans B) (HDW.hyp (by simp [ineg])) ?_
        exact HDW.mp (HDW.ax (IProv.axAndER (dnTrans A) (dnTrans B))) (HDW.hyp (by simp))
  | .or A B => tnegI (.and (ineg (dnTrans A)) (ineg (dnTrans B)))

theorem transAxI : ∀ φ : IFormula, IProv φ → IProv (dnTrans φ) := by
  intro φ h
  induction h with
  | axK φ ψ => exact IProv.axK _ _
  | axS φ ψ χ => exact IProv.axS _ _ _
  | axEFQ φ => exact IProv.axEFQ _
  | axAndI φ ψ => exact IProv.axAndI _ _
  | axAndEL φ ψ => exact IProv.axAndEL _ _
  | axAndER φ ψ => exact IProv.axAndER _ _
  | axOrIL φ ψ =>
    show IProv (.imp (dnTrans φ) (ineg (.and (ineg (dnTrans φ)) (ineg (dnTrans ψ)))))
    apply closeW mI
    apply dedW iI
    apply dedW iI
    refine HDW.mp (φ := dnTrans φ) ?_ (HDW.hyp (by simp))
    exact HDW.mp (HDW.ax (IProv.axAndEL (ineg (dnTrans φ)) (ineg (dnTrans ψ)))) (HDW.hyp (by simp))
  | axOrIR φ ψ =>
    show IProv (.imp (dnTrans ψ) (ineg (.and (ineg (dnTrans φ)) (ineg (dnTrans ψ)))))
    apply closeW mI
    apply dedW iI
    apply dedW iI
    refine HDW.mp (φ := dnTrans ψ) ?_ (HDW.hyp (by simp))
    exact HDW.mp (HDW.ax (IProv.axAndER (ineg (dnTrans φ)) (ineg (dnTrans ψ)))) (HDW.hyp (by simp))
  | axOrE φ ψ χ =>
    show IProv (.imp (.imp (dnTrans φ) (dnTrans χ)) (.imp (.imp (dnTrans ψ) (dnTrans χ))
      (.imp (ineg (.and (ineg (dnTrans φ)) (ineg (dnTrans ψ)))) (dnTrans χ))))
    apply closeW mI
    apply dedW iI
    apply dedW iI
    apply dedW iI
    refine HDW.mp (HDW.ax (stabI χ)) ?_
    apply dedW iI
    refine HDW.mp (φ := .and (ineg (dnTrans φ)) (ineg (dnTrans ψ))) (HDW.hyp (by simp [ineg])) ?_
    refine HDW.mp (HDW.mp (HDW.ax (IProv.axAndI _ _)) ?_) ?_
    · apply dedW iI
      refine HDW.mp (φ := dnTrans χ) (HDW.hyp (by simp [ineg])) ?_
      exact HDW.mp (φ := dnTrans φ) (HDW.hyp (by simp)) (HDW.hyp (by simp))
    · apply dedW iI
      refine HDW.mp (φ := dnTrans χ) (HDW.hyp (by simp [ineg])) ?_
      exact HDW.mp (φ := dnTrans ψ) (HDW.hyp (by simp)) (HDW.hyp (by simp))
  | mp _ _ ih1 ih2 => exact IProv.mp ih1 ih2

theorem part4T : ∀ φ : IFormula, CProv (.imp φ (dnTrans φ)) ∧ CProv (.imp (dnTrans φ) φ)
  | .atom p => by
      refine ⟨?_, CProv.axDNE _⟩
      apply closeW mC
      apply dedW iC
      apply dedW iC
      exact HDW.mp (φ := .atom p) (HDW.hyp (by simp [ineg])) (HDW.hyp (by simp))
  | .bot => by
      constructor <;> exact CProv.ofIProv (closeW mI (hdw_id iI [] IFormula.bot))
  | .imp A B => by
      obtain ⟨a1, a2⟩ := part4T A
      obtain ⟨b1, b2⟩ := part4T B
      constructor
      · apply closeW mC
        apply dedW iC
        apply dedW iC
        refine HDW.mp (HDW.ax b1) ?_
        refine HDW.mp (φ := A) (HDW.hyp (by simp)) ?_
        exact HDW.mp (HDW.ax a2) (HDW.hyp (by simp))
      · apply closeW mC
        apply dedW iC
        apply dedW iC
        refine HDW.mp (HDW.ax b2) ?_
        refine HDW.mp (φ := dnTrans A) (HDW.hyp (by simp [dnTrans])) ?_
        exact HDW.mp (HDW.ax a1) (HDW.hyp (by simp))
  | .and A B => by
      obtain ⟨a1, a2⟩ := part4T A
      obtain ⟨b1, b2⟩ := part4T B
      constructor
      · apply closeW mC
        apply dedW iC
        refine HDW.mp (HDW.mp (HDW.ax (iC _ (IProv.axAndI _ _))) ?_) ?_
        · exact HDW.mp (HDW.ax a1) (HDW.mp (HDW.ax (iC _ (IProv.axAndEL A B))) (HDW.hyp (by simp)))
        · exact HDW.mp (HDW.ax b1) (HDW.mp (HDW.ax (iC _ (IProv.axAndER A B))) (HDW.hyp (by simp)))
      · apply closeW mC
        apply dedW iC
        refine HDW.mp (HDW.mp (HDW.ax (iC _ (IProv.axAndI _ _))) ?_) ?_
        · exact HDW.mp (HDW.ax a2) (HDW.mp (HDW.ax (iC _ (IProv.axAndEL (dnTrans A) (dnTrans B))))
            (HDW.hyp (by simp [dnTrans])))
        · exact HDW.mp (HDW.ax b2) (HDW.mp (HDW.ax (iC _ (IProv.axAndER (dnTrans A) (dnTrans B))))
            (HDW.hyp (by simp [dnTrans])))
  | .or A B => by
      obtain ⟨a1, a2⟩ := part4T A
      obtain ⟨b1, b2⟩ := part4T B
      constructor
      · show CProv (.imp (.or A B) (ineg (.and (ineg (dnTrans A)) (ineg (dnTrans B)))))
        apply closeW mC
        apply dedW iC
        apply dedW iC
        refine HDW.mp (HDW.mp (HDW.mp (HDW.ax (iC _ (IProv.axOrE A B .bot))) ?_) ?_)
          (HDW.hyp (by simp))
        · apply dedW iC
          refine HDW.mp (φ := dnTrans A) ?_ (HDW.mp (HDW.ax a1) (HDW.hyp (by simp)))
          exact HDW.mp (HDW.ax (iC _ (IProv.axAndEL (ineg (dnTrans A)) (ineg (dnTrans B)))))
            (HDW.hyp (by simp))
        · apply dedW iC
          refine HDW.mp (φ := dnTrans B) ?_ (HDW.mp (HDW.ax b1) (HDW.hyp (by simp)))
          exact HDW.mp (HDW.ax (iC _ (IProv.axAndER (ineg (dnTrans A)) (ineg (dnTrans B)))))
            (HDW.hyp (by simp))
      · show CProv (.imp (ineg (.and (ineg (dnTrans A)) (ineg (dnTrans B)))) (.or A B))
        apply closeW mC
        apply dedW iC
        refine HDW.mp (HDW.ax (CProv.axDNE (.or A B))) ?_
        apply dedW iC
        refine HDW.mp (φ := .and (ineg (dnTrans A)) (ineg (dnTrans B))) (HDW.hyp (by simp [ineg])) ?_
        refine HDW.mp (HDW.mp (HDW.ax (iC _ (IProv.axAndI _ _))) ?_) ?_
        · apply dedW iC
          refine HDW.mp (φ := .or A B) (HDW.hyp (by simp [ineg])) ?_
          exact HDW.mp (HDW.ax (iC _ (IProv.axOrIL _ _))) (HDW.mp (HDW.ax a2) (HDW.hyp (by simp)))
        · apply dedW iC
          refine HDW.mp (φ := .or A B) (HDW.hyp (by simp [ineg])) ?_
          exact HDW.mp (HDW.ax (iC _ (IProv.axOrIR _ _))) (HDW.mp (HDW.ax b2) (HDW.hyp (by simp)))

theorem part5T (φ : IFormula) : CProv φ ↔ IProv (dnTrans φ) := by
  constructor
  · intro h
    induction h with
    | ofIProv h => exact transAxI _ h
    | axDNE φ => exact stabI φ
    | mp _ _ ih1 ih2 => exact IProv.mp ih1 ih2
  · intro h
    exact CProv.mp (part4T φ).2 (CProv.ofIProv h)

theorem part6T (φ : IFormula) : IProv (ineg (ineg (.or φ (ineg φ)))) := by
  apply closeW mI
  apply dedW iI
  refine HDW.mp (φ := .or φ (ineg φ)) (HDW.hyp (by simp [ineg])) ?_
  refine HDW.mp (HDW.ax (IProv.axOrIR _ _)) ?_
  apply dedW iI
  refine HDW.mp (φ := .or φ (ineg φ)) (HDW.hyp (by simp [ineg])) ?_
  exact HDW.mp (HDW.ax (IProv.axOrIL _ _)) (HDW.hyp (by simp))

end W24T

theorem OMA.solution : type_of% @OMA.S_mo_298291.main :=
  ⟨fun M init α c1 c2 h1 h2 => W24T.part1T M init α c1 c2 h1 h2, W24T.part2T,
    fun φ hD hCT => W24T.part3T φ hD hCT, W24T.part4T, W24T.part5T, W24T.part6T⟩
