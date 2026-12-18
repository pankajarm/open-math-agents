import OMAStatements.S_mo_507467

namespace OMA_mo_507467_Proof

open OMA.S_mo_507467
open Classical

/-! ### Part 1: Block Factorization -/

def dummyStrat1 {X : Type} (x₀ : X) : (n : Nat) → LongStrat1 X n
  | 0 => ()
  | n + 1 => (fun _ => x₀, fun _ => dummyStrat1 x₀ n)

def dummyStrat2 {X : Type} (x₀ : X) : (n : Nat) → LongStrat2 X n
  | 0 => ()
  | n + 1 => (fun _ => x₀, fun _ => dummyStrat2 x₀ n)

theorem not_wins1_and_wins2 {X : Type} {n : Nat} {A : Play X n → Prop}
    {σ : LongStrat1 X n} {τ : LongStrat2 X n} (h1 : Wins1 A σ) (h2 : Wins2 A τ) : False :=
  h2 σ (h1 τ)

theorem part1 (X : Type) (hX : Nonempty X) (n : Nat) (A : Play X (n + 1) → Prop) :
    ((∃ σ : LongStrat1 X (n + 1), Wins1 A σ) ↔
      (∃ σ₁ : List X → X, OmegaWins1 (winSlice1 A) σ₁)) ∧
    ((∃ τ : LongStrat2 X (n + 1), Wins2 A τ) ↔
      (∃ τ₁ : List X → X, OmegaWins2 (fun x => ¬ winSlice2 A x) τ₁)) ∧
    ((∀ x : Nat → X, Determined (slicePayoff A x)) →
      (Determined A ↔ OmegaDetermined (winSlice1 A))) := by
  rcases hX with ⟨x₀⟩
  have h1 : (∃ σ : LongStrat1 X (n + 1), Wins1 A σ) ↔
      (∃ σ₁ : List X → X, OmegaWins1 (winSlice1 A) σ₁) := by
    constructor
    · rintro ⟨⟨σ₁, σTail⟩, hW⟩
      refine ⟨σ₁, fun τ₁ => ⟨σTail (playOmega σ₁ τ₁), fun τTail => ?_⟩⟩
      exact hW (τ₁, fun _ => τTail)
    · rintro ⟨σ₁, hW⟩
      let σTail : (Nat → X) → LongStrat1 X n := fun x =>
        if h : winSlice1 A x then Classical.choose h else dummyStrat1 x₀ n
      refine ⟨(σ₁, σTail), fun ⟨τ₁, τTail⟩ => ?_⟩
      have hslice : winSlice1 A (playOmega σ₁ τ₁) := hW τ₁
      change slicePayoff A (playOmega σ₁ τ₁) (playLong (σTail (playOmega σ₁ τ₁)) (τTail (playOmega σ₁ τ₁)))
      simp only [σTail, dif_pos hslice]
      exact Classical.choose_spec hslice (τTail (playOmega σ₁ τ₁))
  have h2 : (∃ τ : LongStrat2 X (n + 1), Wins2 A τ) ↔
      (∃ τ₁ : List X → X, OmegaWins2 (fun x => ¬ winSlice2 A x) τ₁) := by
    constructor
    · rintro ⟨⟨τ₁, τTail⟩, hW⟩
      refine ⟨τ₁, fun σ₁ hnot => hnot ⟨τTail (playOmega σ₁ τ₁), fun σTail => ?_⟩⟩
      exact hW (σ₁, fun _ => σTail)
    · rintro ⟨τ₁, hW⟩
      let τTail : (Nat → X) → LongStrat2 X n := fun x =>
        if h : winSlice2 A x then Classical.choose h else dummyStrat2 x₀ n
      refine ⟨(τ₁, τTail), fun ⟨σ₁, σTail⟩ => ?_⟩
      have hslice : winSlice2 A (playOmega σ₁ τ₁) :=
        Classical.byContradiction fun hn => hW σ₁ hn
      change ¬ slicePayoff A (playOmega σ₁ τ₁) (playLong (σTail (playOmega σ₁ τ₁)) (τTail (playOmega σ₁ τ₁)))
      simp only [τTail, dif_pos hslice]
      exact Classical.choose_spec hslice (σTail (playOmega σ₁ τ₁))
  refine ⟨h1, h2, fun hDet => ?_⟩
  have hEq : (fun x => ¬ winSlice2 A x) = winSlice1 A := by
    funext x
    apply propext
    constructor
    · intro hnot2
      rcases hDet x with (h1x | h2x)
      · exact h1x
      · exact False.elim (hnot2 h2x)
    · rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩
      exact not_wins1_and_wins2 hσ hτ
  rw [hEq] at h2
  exact or_congr h1 h2

/-! ### Part 2: Gale-Stewart (Length ω) and Finitely Dependent Determinacy -/

theorem histStep_length {X : Type} (σ τ : List X → X) : ∀ m : Nat, (histStep σ τ m).length = m
  | 0 => rfl
  | m + 1 => by simp [histStep, histStep_length σ τ m]

/-- `MatchesHist h x` means `x` starts with the moves recorded in reversed history `h`. -/
def MatchesHist {X : Type} (h : List X) (x : Nat → X) : Prop :=
  ∀ i : Nat, (hi : i < h.length) → x i = h.reverse[i]'(by simpa using hi)

theorem matchesHist_nil {X : Type} (x : Nat → X) : MatchesHist [] x :=
  fun _ hi => False.elim (Nat.not_lt_zero _ hi)

theorem matchesHist_cons {X : Type} {a : X} {h : List X} {x : Nat → X} :
    MatchesHist (a :: h) x ↔ MatchesHist h x ∧ x h.length = a := by
  constructor
  · intro hm
    refine ⟨fun i hi => ?_, ?_⟩
    · have hi' : i < (a :: h).length := by simp; omega
      have h1 := hm i hi'
      simp only [List.reverse_cons] at h1
      have h2 : (h.reverse ++ [a])[i]'(by simp; omega) = h.reverse[i]'(by simpa using hi) :=
        List.getElem_append_left (by simpa using hi)
      exact h1.trans h2
    · have hi' : h.length < (a :: h).length := by simp
      have h1 := hm h.length hi'
      simp only [List.reverse_cons] at h1
      have h2 : (h.reverse ++ [a])[h.length]'(by simp) = a := by
        have hlen : h.reverse.length = h.length := List.length_reverse
        rw [List.getElem_append_right (by omega)]
        simp [hlen]
      exact h1.trans h2
  · rintro ⟨hm, hlast⟩ i hi
    simp only [List.length_cons] at hi
    simp only [List.reverse_cons]
    by_cases hlt : i < h.length
    · rw [List.getElem_append_left (by simpa using hlt)]
      exact hm i hlt
    · have heq : i = h.length := by omega
      subst heq
      have hlen : h.reverse.length = h.length := List.length_reverse
      rw [List.getElem_append_right (by omega)]
      simp [hlen, hlast]

theorem matchesHist_histStep {X : Type} (σ τ : List X → X) :
    ∀ m : Nat, MatchesHist (histStep σ τ m) (playOmega σ τ)
  | 0 => matchesHist_nil _
  | m + 1 => by
      simp only [histStep]
      rw [matchesHist_cons]
      refine ⟨matchesHist_histStep σ τ m, ?_⟩
      rw [histStep_length]
      rfl

theorem matchesHist_agreePrefix {X : Type} {h : List X} {x y : Nat → X}
    (hx : MatchesHist h x) (hy : MatchesHist h y) : AgreePrefix h.length x y :=
  fun i hi => (hx i hi).trans (hy i hi).symm

/-- Replay a reversed history `h` on plies `< h.length`, then follow `σ`. -/
def replayStrat {X : Type} (h : List X) (σ : List X → X) : List X → X :=
  fun l =>
    if hl : l.length < h.length then
      h.reverse[l.length]'(by simpa using hl)
    else
      σ l

theorem replayStrat_nil {X : Type} (σ : List X → X) : replayStrat [] σ = σ := by
  funext l
  simp [replayStrat]

theorem histStep_replay {X : Type} (h : List X) (σ τ : List X → X) :
    histStep (replayStrat h σ) (replayStrat h τ) h.length = h := by
  have haux : ∀ k : Nat, (hk : k ≤ h.length) →
      (histStep (replayStrat h σ) (replayStrat h τ) k).reverse = h.reverse.take k := by
    intro k
    induction k with
    | zero => intro _; simp [histStep]
    | succ k ih =>
        intro hk
        have hlt : k < h.length := by omega
        have hprev := ih (by omega)
        simp only [histStep, List.reverse_cons]
        rw [hprev]
        have hlen : (histStep (replayStrat h σ) (replayStrat h τ) k).length = k := histStep_length _ _ k
        have hmove : (if k % 2 = 0 then replayStrat h σ (histStep (replayStrat h σ) (replayStrat h τ) k)
                      else replayStrat h τ (histStep (replayStrat h σ) (replayStrat h τ) k)) =
                     h.reverse[k]'(by simpa using hlt) := by
          by_cases hev : k % 2 = 0 <;> simp [hev, replayStrat, hlen, hlt]
        rw [hmove]
        have htake : h.reverse.take (k + 1) = h.reverse.take k ++ [h.reverse[k]'(by simpa using hlt)] :=
          List.take_succ_eq_append_getElem (by simpa using hlt)
        exact htake.symm
  have h1 := haux h.length (Nat.le_refl _)
  rw [List.take_of_length_le (by simp)] at h1
  have h2 := congrArg List.reverse h1
  simpa using h2

theorem matchesHist_replay {X : Type} (h : List X) (σ τ : List X → X) :
    MatchesHist h (playOmega (replayStrat h σ) (replayStrat h τ)) := by
  have h1 := matchesHist_histStep (replayStrat h σ) (replayStrat h τ) h.length
  rwa [histStep_replay] at h1

/-- Position-relative winning for Player I from reversed history `h`. -/
def Wins1From {X : Type} (B : (Nat → X) → Prop) (h : List X) : Prop :=
  ∃ σ : List X → X, ∀ τ : List X → X, B (playOmega (replayStrat h σ) (replayStrat h τ))

/-- Position-relative winning for Player II from reversed history `h`. -/
def Wins2From {X : Type} (B : (Nat → X) → Prop) (h : List X) : Prop :=
  ∃ τ : List X → X, ∀ σ : List X → X, ¬ B (playOmega (replayStrat h σ) (replayStrat h τ))

theorem playOmega_eq_of_hist_ge {X : Type} {σ₁ τ₁ σ₂ τ₂ : List X → X} {n : Nat}
    (hHist : ∀ k : Nat, histStep σ₁ τ₁ (n + k) = histStep σ₂ τ₂ (n + k)) :
    playOmega σ₁ τ₁ = playOmega σ₂ τ₂ := by
  funext m
  have hm : MatchesHist (histStep σ₁ τ₁ (n + m + 1)) (playOmega σ₁ τ₁) := matchesHist_histStep σ₁ τ₁ _
  have hm2 : MatchesHist (histStep σ₂ τ₂ (n + m + 1)) (playOmega σ₂ τ₂) := matchesHist_histStep σ₂ τ₂ _
  have heq : histStep σ₁ τ₁ (n + m + 1) = histStep σ₂ τ₂ (n + m + 1) := hHist (m + 1)
  rw [heq] at hm
  have hlt : m < (histStep σ₂ τ₂ (n + m + 1)).length := by rw [histStep_length]; omega
  exact (hm m hlt).trans (hm2 m hlt).symm

theorem galeStewart_open_step {X : Type} {B : (Nat → X) → Prop} {h : List X}
    (hev : h.length % 2 = 0) (hNo : ¬ Wins1From B h) (a : X) :
    ∃ b : X, ¬ Wins1From B (b :: a :: h) := by
  apply Classical.byContradiction
  intro hAll
  have hWin : ∀ b : X, Wins1From B (b :: a :: h) :=
    fun b => Classical.byContradiction fun hn => hAll ⟨b, hn⟩
  apply hNo
  let σ : List X → X := fun l =>
    if l = h then a
    else if hlen : h.length + 2 ≤ l.length then
      let b := l.reverse[h.length + 1]'(by simp; omega)
      Classical.choose (hWin b) l
    else a
  refine ⟨σ, fun τ => ?_⟩
  let σr := replayStrat h σ
  let τr := replayStrat h τ
  have hstep0 : histStep σr τr h.length = h := histStep_replay h σ τ
  have hstep1 : histStep σr τr (h.length + 1) = a :: h := by
    simp only [histStep, hstep0, hev, ite_true]
    have hlt_not : ¬ h.length < h.length := Nat.lt_irrefl _
    simp [σr, replayStrat, hlt_not, σ]
  let b := τ (a :: h)
  have hstep2 : histStep σr τr (h.length + 2) = b :: a :: h := by
    have hodd : (h.length + 1) % 2 ≠ 0 := by omega
    have hlt_not : ¬ (a :: h).length < h.length := by simp
    change (if (h.length + 1) % 2 = 0 then σr (histStep σr τr (h.length + 1))
            else τr (histStep σr τr (h.length + 1))) :: histStep σr τr (h.length + 1) = _
    simp only [hodd, ite_false, hstep1, τr, replayStrat, dif_neg hlt_not, b]
  let σb := Classical.choose (hWin b)
  have hσb : B (playOmega (replayStrat (b :: a :: h) σb) (replayStrat (b :: a :: h) τ)) :=
    Classical.choose_spec (hWin b) τ
  have hAgree : ∀ k : Nat, histStep σr τr (h.length + 2 + k) =
      histStep (replayStrat (b :: a :: h) σb) (replayStrat (b :: a :: h) τ) (h.length + 2 + k) := by
    intro k
    induction k with
    | zero =>
        simpa [hstep2] using (histStep_replay (b :: a :: h) σb τ).symm
    | succ k ih =>
        have hlen_l : (histStep σr τr (h.length + 2 + k)).length = h.length + 2 + k := histStep_length _ _ _
        change histStep σr τr (h.length + 2 + k + 1) =
               histStep (replayStrat (b :: a :: h) σb) (replayStrat (b :: a :: h) τ) (h.length + 2 + k + 1)
        simp only [histStep]
        rw [← ih]
        let l := histStep σr τr (h.length + 2 + k)
        have hlen_l' : l.length = h.length + 2 + k := hlen_l
        change (if (h.length + 2 + k) % 2 = 0 then σr l else τr l) :: l =
               (if (h.length + 2 + k) % 2 = 0 then replayStrat (b :: a :: h) σb l
                else replayStrat (b :: a :: h) τ l) :: l
        have hne : l ≠ h := fun heq => by have := congrArg List.length heq; omega
        have hge : h.length + 2 ≤ l.length := by omega
        have hlt1 : ¬ l.length < h.length := by omega
        have hlt2 : ¬ l.length < (b :: a :: h).length := by simp; omega
        have hm : MatchesHist l (playOmega σr τr) := matchesHist_histStep σr τr _
        have hm2 : MatchesHist (b :: a :: h) (playOmega σr τr) := by
          rw [← hstep2]; exact matchesHist_histStep σr τr _
        have hb_eq : l.reverse[h.length + 1]'(by simp; omega) = b := by
          have h1 := (hm (h.length + 1) (by omega)).symm
          have h2 := (matchesHist_cons.mp hm2).2
          simp only [List.length_cons] at h2
          exact h1.trans h2
        by_cases hevk : (h.length + 2 + k) % 2 = 0
        · simp only [hevk, ite_true]
          have h1 : σr l = σb l := by
            simp only [σr, replayStrat, dif_neg hlt1, σ, hne, ite_false, dif_pos hge]
            exact congrFun (congrArg (fun b' => Classical.choose (hWin b')) hb_eq) l
          have h2 : replayStrat (b :: a :: h) σb l = σb l := by
            simp only [replayStrat, dif_neg hlt2]
          rw [h1, h2]
        · simp only [hevk, ite_false]
          have h1 : τr l = τ l := by simp only [τr, replayStrat, dif_neg hlt1]
          have h2 : replayStrat (b :: a :: h) τ l = τ l := by simp only [replayStrat, dif_neg hlt2]
          rw [h1, h2]
  rw [playOmega_eq_of_hist_ge hAgree]
  exact hσb

theorem galeStewart_open {X : Type} (hX : Nonempty X) (B : (Nat → X) → Prop)
    (hOpen : IsOpenOmega B) : OmegaDetermined B := by
  rcases hX with ⟨x₀⟩
  by_cases h1 : ∃ σ : List X → X, OmegaWins1 B σ
  · exact Or.inl h1
  · right
    have hNo0 : ¬ Wins1From B [] := by
      rintro ⟨σ, hσ⟩
      apply h1
      refine ⟨σ, fun τ => ?_⟩
      simpa [replayStrat_nil] using hσ τ
    let τ : List X → X := fun l =>
      match l with
      | [] => x₀
      | a :: h =>
          if cond : h.length % 2 = 0 ∧ ¬ Wins1From B h then
            Classical.choose (galeStewart_open_step cond.1 cond.2 a)
          else x₀
    refine ⟨τ, fun σ hB => ?_⟩
    have hInv : ∀ k : Nat, ¬ Wins1From B (histStep σ τ (2 * k)) := by
      intro k
      induction k with
      | zero => exact hNo0
      | succ k ih =>
          have hlen : (histStep σ τ (2 * k)).length = 2 * k := histStep_length σ τ (2 * k)
          have hev : (histStep σ τ (2 * k)).length % 2 = 0 := by omega
          have h1step : histStep σ τ (2 * k + 1) = σ (histStep σ τ (2 * k)) :: histStep σ τ (2 * k) := by
            simp [histStep, show (2 * k) % 2 = 0 by omega]
          have h2step : histStep σ τ (2 * (k + 1)) =
              τ (σ (histStep σ τ (2 * k)) :: histStep σ τ (2 * k)) ::
              σ (histStep σ τ (2 * k)) :: histStep σ τ (2 * k) := by
            have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
            change (if (2 * k + 1) % 2 = 0 then σ (histStep σ τ (2 * k + 1))
                    else τ (histStep σ τ (2 * k + 1))) :: histStep σ τ (2 * k + 1) = _
            simp only [hodd, ite_false, h1step]
          rw [h2step]
          have hcond : (histStep σ τ (2 * k)).length % 2 = 0 ∧ ¬ Wins1From B (histStep σ τ (2 * k)) :=
            ⟨hev, ih⟩
          simp only [τ, dif_pos hcond]
          exact Classical.choose_spec (galeStewart_open_step hcond.1 hcond.2 (σ (histStep σ τ (2 * k))))
    rcases hOpen (playOmega σ τ) hB with ⟨k, hk⟩
    apply hInv k
    refine ⟨fun _ => x₀, fun τ' => ?_⟩
    apply hk
    have hm1 := matchesHist_histStep σ τ (2 * k)
    have hm2 := matchesHist_replay (histStep σ τ (2 * k)) (fun _ => x₀) τ'
    have hAg := matchesHist_agreePrefix hm1 hm2
    rw [histStep_length] at hAg
    exact fun i hi => hAg i (by omega)

theorem galeStewart_closed_step {X : Type} (x₀ : X) {B : (Nat → X) → Prop} {h : List X}
    (hev : h.length % 2 = 0) (hNo : ¬ Wins2From B h) :
    ∃ a : X, ∀ b : X, ¬ Wins2From B (b :: a :: h) := by
  apply Classical.byContradiction
  intro hNot
  have hAll : ∀ a : X, ∃ b : X, Wins2From B (b :: a :: h) := fun a =>
    Classical.byContradiction fun hn =>
      hNot ⟨a, fun b hb => hn ⟨b, hb⟩⟩
  apply hNo
  let τ : List X → X := fun l =>
    match l with
    | [] => x₀
    | a :: h' =>
        if h' = h then Classical.choose (hAll a)
        else if hlen : h.length + 2 ≤ l.length then
          let a0 := l.reverse[h.length]'(by simp; omega)
          Classical.choose (Classical.choose_spec (hAll a0)) l
        else x₀
  refine ⟨τ, fun σ => ?_⟩
  let σr := replayStrat h σ
  let τr := replayStrat h τ
  have hstep0 : histStep σr τr h.length = h := histStep_replay h σ τ
  let a := σ h
  have hstep1 : histStep σr τr (h.length + 1) = a :: h := by
    have hlt_not : ¬ h.length < h.length := Nat.lt_irrefl _
    simp only [histStep, hstep0, hev, ite_true]
    simp [σr, replayStrat, hlt_not, a]
  let b := Classical.choose (hAll a)
  have hstep2 : histStep σr τr (h.length + 2) = b :: a :: h := by
    have hodd : (h.length + 1) % 2 ≠ 0 := by omega
    have hlt_not : ¬ (a :: h).length < h.length := by simp
    change (if (h.length + 1) % 2 = 0 then σr (histStep σr τr (h.length + 1))
            else τr (histStep σr τr (h.length + 1))) :: histStep σr τr (h.length + 1) = _
    simp only [hodd, ite_false, hstep1, τr, replayStrat, dif_neg hlt_not, τ, ite_true, b]
  let τa := Classical.choose (Classical.choose_spec (hAll a))
  have hτa : ¬ B (playOmega (replayStrat (b :: a :: h) σ) (replayStrat (b :: a :: h) τa)) :=
    Classical.choose_spec (Classical.choose_spec (hAll a)) σ
  have hAgree : ∀ k : Nat, histStep σr τr (h.length + 2 + k) =
      histStep (replayStrat (b :: a :: h) σ) (replayStrat (b :: a :: h) τa) (h.length + 2 + k) := by
    intro k
    induction k with
    | zero =>
        simpa [hstep2] using (histStep_replay (b :: a :: h) σ τa).symm
    | succ k ih =>
        have hlen_l : (histStep σr τr (h.length + 2 + k)).length = h.length + 2 + k := histStep_length _ _ _
        change histStep σr τr (h.length + 2 + k + 1) =
               histStep (replayStrat (b :: a :: h) σ) (replayStrat (b :: a :: h) τa) (h.length + 2 + k + 1)
        simp only [histStep]
        rw [← ih]
        let l := histStep σr τr (h.length + 2 + k)
        have hlen_l' : l.length = h.length + 2 + k := hlen_l
        change (if (h.length + 2 + k) % 2 = 0 then σr l else τr l) :: l =
               (if (h.length + 2 + k) % 2 = 0 then replayStrat (b :: a :: h) σ l
                else replayStrat (b :: a :: h) τa l) :: l
        have hge : h.length + 2 ≤ l.length := by omega
        have hlt1 : ¬ l.length < h.length := by omega
        have hlt2 : ¬ l.length < (b :: a :: h).length := by simp; omega
        by_cases hevk : (h.length + 2 + k) % 2 = 0
        · simp only [hevk, ite_true]
          have h1 : σr l = σ l := by simp only [σr, replayStrat, dif_neg hlt1]
          have h2 : replayStrat (b :: a :: h) σ l = σ l := by simp only [replayStrat, dif_neg hlt2]
          rw [h1, h2]
        · simp only [hevk, ite_false]
          have hm : MatchesHist l (playOmega σr τr) := matchesHist_histStep σr τr _
          have hm1 : MatchesHist (a :: h) (playOmega σr τr) := by
            rw [← hstep1]; exact matchesHist_histStep σr τr _
          have ha_eq : l.reverse[h.length]'(by simpa using (by omega : h.length < l.length)) = a := by
            have h1 := (hm h.length (by omega)).symm
            have h2 := (matchesHist_cons.mp hm1).2
            exact h1.trans h2
          cases hl : l with
          | nil => rw [hl] at hge; simp at hge
          | cons hd tl =>
              have htl_ne : tl ≠ h := fun heq => by
                have := congrArg List.length hl; rw [heq] at this; simp at this; omega
              have hge' : h.length + 2 ≤ (hd :: tl).length := hl ▸ hge
              have hlt1' : ¬ (hd :: tl).length < h.length := hl ▸ hlt1
              have hlt2' : ¬ (hd :: tl).length < (b :: a :: h).length := hl ▸ hlt2
              have ha_eq' : (hd :: tl).reverse[h.length]'(by simpa using (by omega : h.length < (hd :: tl).length)) = a := by
                simpa [hl] using ha_eq
              have h1 : τr (hd :: tl) = τa (hd :: tl) := by
                simp only [τr, replayStrat, dif_neg hlt1', τ, htl_ne, ite_false, dif_pos hge']
                exact congrFun (congrArg (fun a0 => Classical.choose (Classical.choose_spec (hAll a0))) ha_eq') (hd :: tl)
              have h2 : replayStrat (b :: a :: h) τa (hd :: tl) = τa (hd :: tl) := by
                simp only [replayStrat, dif_neg hlt2']
              rw [h1, h2]
  rw [playOmega_eq_of_hist_ge hAgree]
  exact hτa

theorem galeStewart_closed {X : Type} (hX : Nonempty X) (B : (Nat → X) → Prop)
    (hClosed : IsClosedOmega B) : OmegaDetermined B := by
  rcases hX with ⟨x₀⟩
  by_cases h2 : ∃ τ : List X → X, OmegaWins2 B τ
  · exact Or.inr h2
  · left
    have hNo0 : ¬ Wins2From B [] := by
      rintro ⟨τ, hτ⟩
      apply h2
      refine ⟨τ, fun σ => ?_⟩
      simpa [replayStrat_nil] using hτ σ
    let σ : List X → X := fun h =>
      if cond : h.length % 2 = 0 ∧ ¬ Wins2From B h then
        Classical.choose (galeStewart_closed_step x₀ cond.1 cond.2)
      else x₀
    refine ⟨σ, fun τ => Classical.byContradiction fun hnB => ?_⟩
    have hInv : ∀ k : Nat, ¬ Wins2From B (histStep σ τ (2 * k)) := by
      intro k
      induction k with
      | zero => exact hNo0
      | succ k ih =>
          have hlen : (histStep σ τ (2 * k)).length = 2 * k := histStep_length σ τ (2 * k)
          have hev : (histStep σ τ (2 * k)).length % 2 = 0 := by omega
          have hcond : (histStep σ τ (2 * k)).length % 2 = 0 ∧ ¬ Wins2From B (histStep σ τ (2 * k)) :=
            ⟨hev, ih⟩
          have h1step : histStep σ τ (2 * k + 1) =
              Classical.choose (galeStewart_closed_step x₀ hcond.1 hcond.2) :: histStep σ τ (2 * k) := by
            simp only [histStep, show (2 * k) % 2 = 0 by omega, ite_true, σ, dif_pos hcond]
          have h2step : histStep σ τ (2 * (k + 1)) =
              τ (Classical.choose (galeStewart_closed_step x₀ hcond.1 hcond.2) :: histStep σ τ (2 * k)) ::
              Classical.choose (galeStewart_closed_step x₀ hcond.1 hcond.2) :: histStep σ τ (2 * k) := by
            have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
            change (if (2 * k + 1) % 2 = 0 then σ (histStep σ τ (2 * k + 1))
                    else τ (histStep σ τ (2 * k + 1))) :: histStep σ τ (2 * k + 1) = _
            simp only [hodd, ite_false, h1step]
          rw [h2step]
          exact Classical.choose_spec (galeStewart_closed_step x₀ hcond.1 hcond.2) _
    rcases hClosed (playOmega σ τ) hnB with ⟨k, hk⟩
    apply hInv k
    refine ⟨fun _ => x₀, fun σ' => ?_⟩
    apply hk
    have hm1 := matchesHist_histStep σ τ (2 * k)
    have hm2 := matchesHist_replay (histStep σ τ (2 * k)) σ' (fun _ => x₀)
    have hAg := matchesHist_agreePrefix hm1 hm2
    rw [histStep_length] at hAg
    exact fun i hi => hAg i (by omega)

theorem agreeLong_refl {X : Type} : ∀ {n : Nat} (ks : Fin n → Nat) (p : Play X n),
    AgreeLong ks p p
  | 0, _, _ => trivial
  | _ + 1, ks, (_, r) => ⟨fun _ _ => rfl, agreeLong_refl (fun i => ks i.succ) r⟩

theorem finDep_determined {X : Type} (hX : Nonempty X) :
    ∀ (n : Nat) (A : Play X n → Prop), IsFinitelyDependent A → Determined A
  | 0, A, _ => by
      by_cases h : A ()
      · exact Or.inl ⟨(), fun _ => h⟩
      · exact Or.inr ⟨(), fun _ => h⟩
  | n + 1, A, ⟨ks, hks⟩ => by
      have hSliceDet : ∀ x : Nat → X, Determined (slicePayoff A x) := fun x =>
        finDep_determined hX n (slicePayoff A x)
          ⟨fun i => ks i.succ, fun r s hrs => hks (x, r) (x, s) ⟨fun _ _ => rfl, hrs⟩⟩
      rw [(part1 X hX n A).2.2 hSliceDet]
      apply galeStewart_open hX
      intro x hx
      refine ⟨ks ⟨0, Nat.zero_lt_succ n⟩, fun y hxy => ?_⟩
      rcases hx with ⟨σ, hσ⟩
      refine ⟨σ, fun τ => ?_⟩
      have hEq : A (x, playLong σ τ) ↔ A (y, playLong σ τ) :=
        hks (x, playLong σ τ) (y, playLong σ τ) ⟨hxy, agreeLong_refl _ _⟩
      exact hEq.mp (hσ τ)

theorem part2 :
    (∀ (X : Type) (_ : Nonempty X) (B : (Nat → X) → Prop),
      (IsOpenOmega B → OmegaDetermined B) ∧
      (IsClosedOmega B → OmegaDetermined B)) ∧
    (∀ (X : Type) (_ : Nonempty X) (n : Nat) (A : Play X n → Prop),
      IsFinitelyDependent A →
        IsOpenLong A ∧ IsClosedLong A ∧ Determined A) := by
  refine ⟨fun X hX B => ⟨galeStewart_open hX B, galeStewart_closed hX B⟩,
    fun X hX n A hFD => ?_⟩
  rcases hFD with ⟨ks, hks⟩
  exact ⟨fun p hp => ⟨ks, fun q hq => (hks p q hq).mp hp⟩,
         fun p hnp => ⟨ks, fun q hq hqA => hnp ((hks p q hq).mpr hqA)⟩,
         finDep_determined hX n A ⟨ks, hks⟩⟩

/-! ### Part 3: Projective Determinacy Lower Bound -/

def evenSeq (b : Nat → Nat) : Nat → Nat := fun k => b (2 * k)
def oddSeq (b : Nat → Nat) : Nat → Nat := fun k => b (2 * k + 1)

def forceEven (y : Nat → Nat) : List Nat → Nat := fun l => y (l.length / 2)
def forceOdd (y : Nat → Nat) : List Nat → Nat := fun l => y (l.length / 2)

theorem evenSeq_forceEven (y : Nat → Nat) (τ : List Nat → Nat) :
    evenSeq (playOmega (forceEven y) τ) = y := by
  funext k
  simp only [evenSeq, playOmega, show (2 * k) % 2 = 0 by omega, ite_true, forceEven, histStep_length]
  congr 1; omega

theorem oddSeq_forceOdd (σ : List Nat → Nat) (y : Nat → Nat) :
    oddSeq (playOmega σ (forceOdd y)) = y := by
  funext k
  simp only [oddSeq, playOmega, show (2 * k + 1) % 2 ≠ 0 by omega, ite_false, forceOdd, histStep_length]
  congr 1; omega

theorem agreePrefix_evenSeq {k : Nat} {b₁ b₂ : Nat → Nat}
    (h : AgreePrefix (2 * k) b₁ b₂) : AgreePrefix k (evenSeq b₁) (evenSeq b₂) :=
  fun i hi => h (2 * i) (by omega)

theorem agreePrefix_oddSeq {k : Nat} {b₁ b₂ : Nat → Nat}
    (h : AgreePrefix (2 * k + 1) b₁ b₂) : AgreePrefix k (oddSeq b₁) (oddSeq b₂) :=
  fun i hi => h (2 * i + 1) (by omega)

theorem agreeLong_snoc {m : Nat} {ks : Fin (m + 1) → Nat} {p q : Play Nat m} {y z : Nat → Nat}
    (hpq : AgreeLong (fun i => ks i.castSucc) p q)
    (hyz : AgreePrefix (ks (Fin.last m)) y z) :
    AgreeLong ks (snocPlay p y) (snocPlay q z) := by
  induction m with
  | zero => exact ⟨hyz, trivial⟩
  | succ m ih =>
      rcases p with ⟨px, pr⟩
      rcases q with ⟨qx, qr⟩
      exact ⟨hpq.1, ih hpq.2 hyz⟩

/- Unwind a `ProjPi n m S` or `ProjSigma n m S` predicate into an open/closed
game `G : Play Nat m → Play Nat n → Prop` whose length-`ω · n` game from `p`
is won by Player I iff `S p` (and by Player II iff `¬ S p`). -/
mutual
  theorem unwind_pi : ∀ (n m : Nat) (S : Play Nat m → Prop), ProjPi n m S →
      ∃ G : Play Nat m → Play Nat n → Prop,
        (∀ p : Play Nat m,
          (∀ σ : LongStrat1 Nat n, Wins1 (G p) σ → S p) ∧
          (∀ τ : LongStrat2 Nat n, Wins2 (G p) τ → ¬ S p)) ∧
        (if n % 2 = 1 then
          ∀ p r, G p r → ∃ ks : Fin m → Nat, ∃ ls : Fin n → Nat,
            ∀ q s, AgreeLong ks p q → AgreeLong ls r s → G q s
         else
          ∀ p r, ¬ G p r → ∃ ks : Fin m → Nat, ∃ ls : Fin n → Nat,
            ∀ q s, AgreeLong ks p q → AgreeLong ls r s → ¬ G q s)
    | 0, m, S, hClosed => by
        refine ⟨fun p _ => S p, fun p => ⟨fun _ hW => hW (), fun _ hW => hW ()⟩, ?_⟩
        simp only [show (0 : Nat) % 2 = 1 ↔ False by decide, ite_false]
        intro p _ hnp
        rcases hClosed p hnp with ⟨ks, hks⟩
        exact ⟨ks, fun i => Fin.elim0 i, fun q _ hpq _ => hks q hpq⟩
    | n + 1, m, S, ⟨R, hSig, hEquiv⟩ => by
        rcases unwind_sigma n (m + 1) R hSig with ⟨G', hWin', hTop'⟩
        let G : Play Nat m → Play Nat (n + 1) → Prop :=
          fun p (b, r) => G' (snocPlay p (oddSeq b)) r
        refine ⟨G, fun p => ⟨?_, ?_⟩, ?_⟩
        · intro ⟨σ₁, σTail⟩ hW
          rw [hEquiv]
          intro y
          let τ₁ := forceOdd y
          have hy : oddSeq (playOmega σ₁ τ₁) = y := oddSeq_forceOdd σ₁ y
          have hW' : Wins1 (G' (snocPlay p y)) (σTail (playOmega σ₁ τ₁)) := by
            intro τTail
            have h1 := hW (τ₁, fun _ => τTail)
            change G' (snocPlay p (oddSeq (playOmega σ₁ τ₁))) (playLong (σTail (playOmega σ₁ τ₁)) τTail) at h1
            rwa [hy] at h1
          exact (hWin' (snocPlay p y)).1 _ hW'
        · intro ⟨τ₁, τTail⟩ hW hSp
          rw [hEquiv] at hSp
          let σ₁ : List Nat → Nat := fun _ => 0
          let y := oddSeq (playOmega σ₁ τ₁)
          have hW' : Wins2 (G' (snocPlay p y)) (τTail (playOmega σ₁ τ₁)) := by
            intro σTail
            exact hW (σ₁, fun _ => σTail)
          exact (hWin' (snocPlay p y)).2 _ hW' (hSp y)
        · by_cases hodd : (n + 1) % 2 = 1
          · have hev : n % 2 ≠ 1 := by omega
            simp only [hodd, ite_true]
            simp only [hev, ite_false] at hTop'
            -- Wait: n+1 odd means n even, so ProjSigma n is OPEN!
            -- Let's check: ProjSigma 0 = Open, ProjSigma 1 = Closed, so ProjSigma n has n%2=1 -> Closed, n%2=0 -> Open!
            intro p ⟨b, r⟩ hG
            rcases hTop' (snocPlay p (oddSeq b)) r hG with ⟨ks, ls, hks⟩
            refine ⟨fun i => ks i.castSucc,
              Fin.cases (2 * ks (Fin.last m) + 1) ls, ?_⟩
            intro q ⟨b', r'⟩ hpq ⟨hb, hr⟩
            exact hks (snocPlay q (oddSeq b')) r'
              (agreeLong_snoc hpq (agreePrefix_oddSeq hb)) hr
          · have hodd_n : n % 2 = 1 := by omega
            simp only [hodd, ite_false]
            simp only [hodd_n, ite_true] at hTop'
            intro p ⟨b, r⟩ hnG
            rcases hTop' (snocPlay p (oddSeq b)) r hnG with ⟨ks, ls, hks⟩
            refine ⟨fun i => ks i.castSucc,
              Fin.cases (2 * ks (Fin.last m) + 1) ls, ?_⟩
            intro q ⟨b', r'⟩ hpq ⟨hb, hr⟩
            exact hks (snocPlay q (oddSeq b')) r'
              (agreeLong_snoc hpq (agreePrefix_oddSeq hb)) hr

  theorem unwind_sigma : ∀ (n m : Nat) (S : Play Nat m → Prop), ProjSigma n m S →
      ∃ G : Play Nat m → Play Nat n → Prop,
        (∀ p : Play Nat m,
          (∀ σ : LongStrat1 Nat n, Wins1 (G p) σ → S p) ∧
          (∀ τ : LongStrat2 Nat n, Wins2 (G p) τ → ¬ S p)) ∧
        (if n % 2 = 1 then
          ∀ p r, ¬ G p r → ∃ ks : Fin m → Nat, ∃ ls : Fin n → Nat,
            ∀ q s, AgreeLong ks p q → AgreeLong ls r s → ¬ G q s
         else
          ∀ p r, G p r → ∃ ks : Fin m → Nat, ∃ ls : Fin n → Nat,
            ∀ q s, AgreeLong ks p q → AgreeLong ls r s → G q s)
    | 0, m, S, hOpen => by
        refine ⟨fun p _ => S p, fun p => ⟨fun _ hW => hW (), fun _ hW => hW ()⟩, ?_⟩
        simp only [show (0 : Nat) % 2 = 1 ↔ False by decide, ite_false]
        intro p _ hp
        rcases hOpen p hp with ⟨ks, hks⟩
        exact ⟨ks, fun i => Fin.elim0 i, fun q _ hpq _ => hks q hpq⟩
    | n + 1, m, S, ⟨R, hPi, hEquiv⟩ => by
        rcases unwind_pi n (m + 1) R hPi with ⟨G', hWin', hTop'⟩
        let G : Play Nat m → Play Nat (n + 1) → Prop :=
          fun p (b, r) => G' (snocPlay p (evenSeq b)) r
        refine ⟨G, fun p => ⟨?_, ?_⟩, ?_⟩
        · intro ⟨σ₁, σTail⟩ hW
          rw [hEquiv]
          let τ₁ : List Nat → Nat := fun _ => 0
          let y := evenSeq (playOmega σ₁ τ₁)
          refine ⟨y, ?_⟩
          have hW' : Wins1 (G' (snocPlay p y)) (σTail (playOmega σ₁ τ₁)) := by
            intro τTail
            exact hW (τ₁, fun _ => τTail)
          exact (hWin' (snocPlay p y)).1 _ hW'
        · intro ⟨τ₁, τTail⟩ hW hSp
          rw [hEquiv] at hSp
          rcases hSp with ⟨y, hRy⟩
          let σ₁ := forceEven y
          have hy : evenSeq (playOmega σ₁ τ₁) = y := evenSeq_forceEven y τ₁
          have hW' : Wins2 (G' (snocPlay p y)) (τTail (playOmega σ₁ τ₁)) := by
            intro σTail
            have h1 := hW (σ₁, fun _ => σTail)
            change ¬ G' (snocPlay p (evenSeq (playOmega σ₁ τ₁))) (playLong σTail (τTail (playOmega σ₁ τ₁))) at h1
            rwa [hy] at h1
          exact (hWin' (snocPlay p y)).2 _ hW' hRy
        · by_cases hodd : (n + 1) % 2 = 1
          · have hev : n % 2 ≠ 1 := by omega
            simp only [hodd, ite_true]
            simp only [hev, ite_false] at hTop'
            intro p ⟨b, r⟩ hnG
            rcases hTop' (snocPlay p (evenSeq b)) r hnG with ⟨ks, ls, hks⟩
            refine ⟨fun i => ks i.castSucc,
              Fin.cases (2 * ks (Fin.last m)) ls, ?_⟩
            intro q ⟨b', r'⟩ hpq ⟨hb, hr⟩
            exact hks (snocPlay q (evenSeq b')) r'
              (agreeLong_snoc hpq (agreePrefix_evenSeq hb)) hr
          · have hodd_n : n % 2 = 1 := by omega
            simp only [hodd, ite_false]
            simp only [hodd_n, ite_true] at hTop'
            intro p ⟨b, r⟩ hG
            rcases hTop' (snocPlay p (evenSeq b)) r hG with ⟨ks, ls, hks⟩
            refine ⟨fun i => ks i.castSucc,
              Fin.cases (2 * ks (Fin.last m)) ls, ?_⟩
            intro q ⟨b', r'⟩ hpq ⟨hb, hr⟩
            exact hks (snocPlay q (evenSeq b')) r'
              (agreeLong_snoc hpq (agreePrefix_evenSeq hb)) hr
end

theorem projPi_det (n : Nat)
    (hDet : ∀ A : Play Nat (n + 1) → Prop,
      (if n % 2 = 1 then IsOpenLong A else IsClosedLong A) → Determined A)
    (S : Play Nat 1 → Prop) (hS : ProjPi n 1 S) :
    OmegaDetermined (fun x => S (x, ())) := by
  rcases unwind_pi n 1 S hS with ⟨G, hWin, hTop⟩
  let A : Play Nat (n + 1) → Prop := fun (x, r) => G (x, ()) r
  have hATop : if n % 2 = 1 then IsOpenLong A else IsClosedLong A := by
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ite_true] at hTop ⊢
      rintro ⟨x, r⟩ hA
      rcases hTop (x, ()) r hA with ⟨ks, ls, hks⟩
      refine ⟨Fin.cases (ks ⟨0, Nat.zero_lt_one⟩) ls, ?_⟩
      rintro ⟨y, s⟩ ⟨hxy, hrs⟩
      exact hks (y, ()) s ⟨hxy, trivial⟩ hrs
    · simp only [hodd, ite_false] at hTop ⊢
      rintro ⟨x, r⟩ hnA
      rcases hTop (x, ()) r hnA with ⟨ks, ls, hks⟩
      refine ⟨Fin.cases (ks ⟨0, Nat.zero_lt_one⟩) ls, ?_⟩
      rintro ⟨y, s⟩ ⟨hxy, hrs⟩
      exact hks (y, ()) s ⟨hxy, trivial⟩ hrs
  rcases hDet A hATop with (⟨⟨σ₁, σTail⟩, hW⟩ | ⟨⟨τ₁, τTail⟩, hW⟩)
  · left
    refine ⟨σ₁, fun τ₁ => ?_⟩
    exact (hWin (playOmega σ₁ τ₁, ())).1 (σTail (playOmega σ₁ τ₁))
      (fun τTail => hW (τ₁, fun _ => τTail))
  · right
    refine ⟨τ₁, fun σ₁ => ?_⟩
    exact (hWin (playOmega σ₁ τ₁, ())).2 (τTail (playOmega σ₁ τ₁))
      (fun σTail => hW (σ₁, fun _ => σTail))

theorem projSigma_det (n : Nat)
    (hDet : ∀ A : Play Nat (n + 1) → Prop,
      (if n % 2 = 1 then IsClosedLong A else IsOpenLong A) → Determined A)
    (S : Play Nat 1 → Prop) (hS : ProjSigma n 1 S) :
    OmegaDetermined (fun x => S (x, ())) := by
  rcases unwind_sigma n 1 S hS with ⟨G, hWin, hTop⟩
  let A : Play Nat (n + 1) → Prop := fun (x, r) => G (x, ()) r
  have hATop : if n % 2 = 1 then IsClosedLong A else IsOpenLong A := by
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ite_true] at hTop ⊢
      rintro ⟨x, r⟩ hnA
      rcases hTop (x, ()) r hnA with ⟨ks, ls, hks⟩
      refine ⟨Fin.cases (ks ⟨0, Nat.zero_lt_one⟩) ls, ?_⟩
      rintro ⟨y, s⟩ ⟨hxy, hrs⟩
      exact hks (y, ()) s ⟨hxy, trivial⟩ hrs
    · simp only [hodd, ite_false] at hTop ⊢
      rintro ⟨x, r⟩ hA
      rcases hTop (x, ()) r hA with ⟨ks, ls, hks⟩
      refine ⟨Fin.cases (ks ⟨0, Nat.zero_lt_one⟩) ls, ?_⟩
      rintro ⟨y, s⟩ ⟨hxy, hrs⟩
      exact hks (y, ()) s ⟨hxy, trivial⟩ hrs
  rcases hDet A hATop with (⟨⟨σ₁, σTail⟩, hW⟩ | ⟨⟨τ₁, τTail⟩, hW⟩)
  · left
    refine ⟨σ₁, fun τ₁ => ?_⟩
    exact (hWin (playOmega σ₁ τ₁, ())).1 (σTail (playOmega σ₁ τ₁))
      (fun τTail => hW (τ₁, fun _ => τTail))
  · right
    refine ⟨τ₁, fun σ₁ => ?_⟩
    exact (hWin (playOmega σ₁ τ₁, ())).2 (τTail (playOmega σ₁ τ₁))
      (fun σTail => hW (σ₁, fun _ => σTail))

theorem part3 :
    (∀ (n : Nat),
      (∀ A : Play Nat (n + 1) → Prop,
        (if n % 2 = 1 then IsOpenLong A else IsClosedLong A) → Determined A) →
      ∀ S : Play Nat 1 → Prop, ProjPi n 1 S →
        OmegaDetermined (fun x => S (x, ()))) ∧
    (∀ (n : Nat),
      (∀ A : Play Nat (n + 1) → Prop,
        (if n % 2 = 1 then IsClosedLong A else IsOpenLong A) → Determined A) →
      ∀ S : Play Nat 1 → Prop, ProjSigma n 1 S →
        OmegaDetermined (fun x => S (x, ()))) ∧
    ((∀ A : Play Nat 2 → Prop, IsOpenLong A → Determined A) →
      ∀ S : Play Nat 1 → Prop, ProjPi 1 1 S →
        OmegaDetermined (fun x => S (x, ()))) ∧
    ((∀ A : Play Nat 2 → Prop, IsClosedLong A → Determined A) →
      ∀ S : Play Nat 1 → Prop, ProjSigma 1 1 S →
        OmegaDetermined (fun x => S (x, ()))) :=
  ⟨projPi_det, projSigma_det, projPi_det 1, projSigma_det 1⟩

/-! ### Part 4: Concrete Length-ω · 2 Open Games -/

theorem part4 :
    (IsOpenLong openGameI ∧ ¬ IsFinitelyDependent openGameI ∧
      ∃ σ : LongStrat1 Nat 2, Wins1 openGameI σ) ∧
    (IsOpenLong openGameII ∧ ¬ IsFinitelyDependent openGameII ∧
      ∃ τ : LongStrat2 Nat 2, Wins2 openGameII τ) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨x, y, ⟨⟩⟩ h
    refine ⟨Fin.cases 1 (Fin.cases (2 * x 0 + 1) Fin.elim0), ?_⟩
    rintro ⟨x', y', ⟨⟩⟩ ⟨hx, hy, _⟩
    have hx0 : x 0 = x' 0 := hx 0 Nat.zero_lt_one
    have hy0 : y (2 * x 0) = y' (2 * x 0) := hy (2 * x 0) (Nat.lt_succ_self _)
    change y' (2 * x' 0) = 0
    rw [← hx0, ← hy0]
    exact h
  · rintro ⟨ks, hks⟩
    let k1 := ks ⟨1, by omega⟩
    let x : Nat → Nat := fun _ => k1
    let y1 : Nat → Nat := fun _ => 0
    let y2 : Nat → Nat := fun m => if m < k1 then 0 else 1
    have hAg : AgreeLong ks (x, (y1, ())) (x, (y2, ())) := by
      refine ⟨fun _ _ => rfl, fun i hi => ?_, trivial⟩
      change 0 = (if i < k1 then 0 else 1)
      have hi' : i < k1 := hi
      simp [hi']
    have hEq := (hks (x, (y1, ())) (x, (y2, ())) hAg).mp rfl
    change (if 2 * k1 < k1 then 0 else 1) = 0 at hEq
    have hnot : ¬ 2 * k1 < k1 := by omega
    simp [hnot] at hEq
  · refine ⟨(fun _ => 0, fun _ => (fun _ => 0, fun _ => ())), fun ⟨τ₁, τ₂⟩ => ?_⟩
    change playOmega (fun _ => 0) (τ₂ (playOmega (fun _ => 0) τ₁)).1 (2 * playOmega (fun _ => 0) τ₁ 0) = 0
    simp [playOmega]
  · rintro ⟨x, y, ⟨⟩⟩ h
    refine ⟨Fin.cases 1 (Fin.cases (2 * x 0 + 2) Fin.elim0), ?_⟩
    rintro ⟨x', y', ⟨⟩⟩ ⟨hx, hy, _⟩
    have hx0 : x 0 = x' 0 := hx 0 Nat.zero_lt_one
    have hy0 : y (2 * x 0 + 1) = y' (2 * x 0 + 1) := hy (2 * x 0 + 1) (Nat.lt_succ_self _)
    change y' (2 * x' 0 + 1) = 0
    rw [← hx0, ← hy0]
    exact h
  · rintro ⟨ks, hks⟩
    let k1 := ks ⟨1, by omega⟩
    let x : Nat → Nat := fun _ => k1
    let y1 : Nat → Nat := fun _ => 0
    let y2 : Nat → Nat := fun m => if m < k1 then 0 else 1
    have hAg : AgreeLong ks (x, (y1, ())) (x, (y2, ())) := by
      refine ⟨fun _ _ => rfl, fun i hi => ?_, trivial⟩
      change 0 = (if i < k1 then 0 else 1)
      have hi' : i < k1 := hi
      simp [hi']
    have hEq := (hks (x, (y1, ())) (x, (y2, ())) hAg).mp rfl
    change (if 2 * k1 + 1 < k1 then 0 else 1) = 0 at hEq
    have hnot : ¬ 2 * k1 + 1 < k1 := by omega
    simp [hnot] at hEq
  · refine ⟨(fun _ => 0, fun _ => (fun _ => 1, fun _ => ())), fun ⟨σ₁, σ₂⟩ => ?_⟩
    change playOmega (σ₂ (playOmega σ₁ (fun _ => 0))).1 (fun _ => 1) (2 * playOmega σ₁ (fun _ => 0) 0 + 1) ≠ 0
    simp only [playOmega, show ∀ k, (2 * k + 1) % 2 ≠ 0 by intro k; omega, ite_false]
    decide

end OMA_mo_507467_Proof

theorem OMA.solution : type_of% @OMA.S_mo_507467.main :=
  ⟨OMA_mo_507467_Proof.part1,
   OMA_mo_507467_Proof.part2,
   OMA_mo_507467_Proof.part3,
   OMA_mo_507467_Proof.part4⟩

