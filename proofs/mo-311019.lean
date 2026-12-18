import OMAStatements.S_mo_311019
import Mathlib.Tactic.Choose

open OMA.S_mo_311019

/-! ### Part 1: General Two-Step Quotient Factoring via Forcing Projections -/

private lemma projFilter_generic {ℙ ℚ : ForcingPoset} (π : ForcingProjection ℙ ℚ)
    (H : ℙ.P → Prop) (hH : IsGeneric ℙ H) :
    IsGeneric ℚ (projFilter π H) := by
  rcases hH with ⟨⟨hHtop, hHup, hHdir⟩, hHgen⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact ⟨ℙ.top, hHtop, π.map_top ▸ ℚ.le_refl ℚ.top⟩
  · rintro q₁ q₂ ⟨p, hHp, hle⟩ hq
    exact ⟨p, hHp, ℚ.le_trans hle hq⟩
  · rintro q₁ q₂ ⟨p₁, hHp₁, hle₁⟩ ⟨p₂, hHp₂, hle₂⟩
    rcases hHdir hHp₁ hHp₂ with ⟨r, hHr, hr₁, hr₂⟩
    exact ⟨π.proj r, ⟨r, hHr, ℚ.le_refl _⟩,
      ℚ.le_trans (π.mono hr₁) hle₁, ℚ.le_trans (π.mono hr₂) hle₂⟩
  · rintro q D ⟨p, hHp, hle⟩ hD
    let E : ℙ.P → Prop := fun r => ∃ q', D q' ∧ ℚ.le (π.proj r) q'
    have hE_dense : IsDenseBelow ℙ p E := by
      intro p' hp'
      have hqp' : ℚ.le (π.proj p') q := ℚ.le_trans (π.mono hp') hle
      rcases hD (π.proj p') hqp' with ⟨q', hq'le, hDq'⟩
      rcases π.lift p' q' hq'le with ⟨r, hrp', hprq'⟩
      exact ⟨r, hrp', q', hDq', hprq'⟩
    rcases hHgen p E hHp hE_dense with ⟨r, hHr, q', hDq', hprq'⟩
    exact ⟨q', ⟨r, hHr, hprq'⟩, hDq'⟩

private lemma quotient_filter {ℙ ℚ : ForcingPoset} (π : ForcingProjection ℙ ℚ)
    (H : ℙ.P → Prop) (hH : IsGeneric ℙ H) (hTop : projFilter π H ℚ.top) :
    IsFilter (QuotientPoset π (projFilter π H) hTop) (fun x => H x.1) := by
  rcases hH.1 with ⟨hHtop, hHup, hHdir⟩
  refine ⟨hHtop, ?_, ?_⟩
  · intro x y hHx hxy
    exact hHup hHx hxy
  · intro x y hHx hHy
    rcases hHdir hHx hHy with ⟨r, hHr, hrx, hry⟩
    exact ⟨⟨r, ⟨r, hHr, ℚ.le_refl _⟩⟩, hHr, hrx, hry⟩

private lemma liftFilter_generic {ℙ ℚ : ForcingPoset} (π : ForcingProjection ℙ ℚ)
    (G : ℚ.P → Prop) (hG : IsGeneric ℚ G)
    (H : (QuotientPoset π G hG.1.1).P → Prop)
    (hH : IsGeneric (QuotientPoset π G hG.1.1) H) :
    IsGeneric ℙ (liftFilter π G hG.1.1 H) := by
  rcases hG with ⟨⟨hGtop, hGup, _⟩, hGgen⟩
  rcases hH with ⟨⟨hHtop, hHup, hHdir⟩, hHgen⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact ⟨π.map_top ▸ hGtop, hHtop⟩
  · rintro p q ⟨hpG, hpH⟩ hpq
    have hqG : G (π.proj q) := hGup hpG (π.mono hpq)
    exact ⟨hqG, hHup hpH hpq⟩
  · rintro p q ⟨hpG, hpH⟩ ⟨hqG, hqH⟩
    rcases hHdir hpH hqH with ⟨r, hrH, hrp, hrq⟩
    exact ⟨r.1, ⟨r.2, hrH⟩, hrp, hrq⟩
  · rintro p D ⟨hpG, hpH⟩ hD
    let E : (QuotientPoset π G hGtop).P → Prop := fun x => D x.1
    have hE_dense : IsDenseBelow (QuotientPoset π G hGtop) ⟨p, hpG⟩ E := by
      intro x hxp
      let F : ℚ.P → Prop := fun q' => ∃ r : ℙ.P, ℙ.le r x.1 ∧ D r ∧ π.proj r = q'
      have hF_dense : IsDenseBelow ℚ (π.proj x.1) F := by
        intro q hqx
        rcases π.lift x.1 q hqx with ⟨r₀, hr₀x, hpr₀q⟩
        rcases hD r₀ (ℙ.le_trans hr₀x hxp) with ⟨r, hrr₀, hDr⟩
        exact ⟨π.proj r, ℚ.le_trans (π.mono hrr₀) hpr₀q, r, ℙ.le_trans hrr₀ hr₀x, hDr, rfl⟩
      rcases hGgen (π.proj x.1) F x.2 hF_dense with ⟨q', hq'G, r, hrx, hDr, hprq'⟩
      have hrG : G (π.proj r) := hprq' ▸ hq'G
      exact ⟨⟨r, hrG⟩, hrx, hDr⟩
    rcases hHgen ⟨p, hpG⟩ E hpH hE_dense with ⟨r, hrH, hDr⟩
    exact ⟨r.1, ⟨r.2, hrH⟩, hDr⟩

/-! ### Part 2: Finite-Stage Projection and Finite-Tuple Decision -/

private lemma finProd_projection (a b : Nat) (hab : a ≤ b) (Q : Fin b → ForcingPoset) :
    ∃ π : ForcingProjection (finProdPoset b Q)
        (finProdPoset a (fun i => Q ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩)),
      ∀ p i, π.proj p i = p ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩ := by
  let π : ForcingProjection (finProdPoset b Q)
      (finProdPoset a (fun i => Q ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩)) :=
    { proj := fun p i => p ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩
      mono := fun h i => h ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩
      map_top := rfl
      lift := fun p q hq => by
        let r : (finProdPoset b Q).P := fun j =>
          if h : j.1 < a then q ⟨j.1, h⟩ else p j
        refine ⟨r, fun j => ?_, fun i => ?_⟩
        · dsimp only [r]
          split
          · next hj => exact hq ⟨j.1, hj⟩
          · exact (Q j).le_refl (p j)
        · dsimp only [r]
          rw [dif_pos i.2]
          exact (Q ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩).le_refl (q i) }
  exact ⟨π, fun _ _ => rfl⟩

private lemma finite_tuple_dense (ℙ : ForcingPoset) :
    ∀ (k : Nat) (I : Type) (τ : Fin k → I → ℙ.P → Prop),
      IsNameForFunc ℙ τ →
      IsDense ℙ (fun p => ∃ g : Fin k → I, ∀ a : Fin k, τ a (g a) p) := by
  intro k
  induction k with
  | zero =>
    intro I τ _ p
    exact ⟨p, ℙ.le_refl p, Fin.elim0, fun a => Fin.elim0 a⟩
  | succ k ih =>
    intro I τ hτ p
    let τ' : Fin k → I → ℙ.P → Prop := fun a => τ a.castSucc
    have hτ' : IsNameForFunc ℙ τ' := fun a => hτ a.castSucc
    rcases ih I τ' hτ' p with ⟨q₁, hq₁p, g₁, hg₁⟩
    rcases (hτ (Fin.last k)).1.1 q₁ with ⟨q₂, hq₂q₁, i_last, hi_last⟩
    let g : Fin (k + 1) → I := fun a =>
      if h : a.1 < k then g₁ ⟨a.1, h⟩ else i_last
    refine ⟨q₂, ℙ.le_trans hq₂q₁ hq₁p, g, fun a => ?_⟩
    dsimp only [g]
    split
    · next ha =>
      cases a with
      | mk av ah =>
        exact (hτ ⟨av, ah⟩).2 hq₂q₁ (hg₁ ⟨av, ha⟩)
    · next ha =>
      have hlast : a = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      rw [hlast]
      exact hi_last

/-! ### Part 3: Countable Closure Implies Countable Distributivity and `ω`-Sequence Decision -/

private lemma countablyDistributive_of_countablyClosed (ℙ : ForcingPoset)
    (hcc : IsCountablyClosed ℙ) :
    IsCountablyDistributive ℙ := by
  intro D hD p
  have hstep : ∀ n (x : ℙ.P), ∃ y, ℙ.le y x ∧ D n y := fun n x => (hD n).1 x
  let f : Nat → ℙ.P :=
    Nat.rec (Classical.choose (hstep 0 p)) (fun n acc => Classical.choose (hstep (n + 1) acc))
  have hf0 : ℙ.le (f 0) p ∧ D 0 (f 0) := Classical.choose_spec (hstep 0 p)
  have hf_succ : ∀ n, ℙ.le (f (n + 1)) (f n) ∧ D (n + 1) (f (n + 1)) :=
    fun n => Classical.choose_spec (hstep (n + 1) (f n))
  rcases hcc f (fun n => (hf_succ n).1) with ⟨q, hq⟩
  refine ⟨q, ℙ.le_trans (hq 0) hf0.1, fun n => ?_⟩
  cases n with
  | zero => exact (hD 0).2 (hq 0) hf0.2
  | succ n => exact (hD (n + 1)).2 (hq (n + 1)) (hf_succ n).2

private lemma omega_seq_dense_of_countablyClosed (ℙ : ForcingPoset)
    (hcc : IsCountablyClosed ℙ) (I : Type) (τ : Nat → I → ℙ.P → Prop)
    (hτ : IsNameForFunc ℙ τ) :
    IsDense ℙ (fun p => ∃ g : Nat → I, ∀ n : Nat, τ n (g n) p) := by
  intro p
  have hcd := countablyDistributive_of_countablyClosed ℙ hcc
  rcases hcd (fun n q => ∃ i : I, τ n i q) (fun n => (hτ n).1) p with ⟨q, hqp, hdec⟩
  choose g hg using hdec
  exact ⟨q, hqp, g, hg⟩

/-! ### Part 4: Counterexample `Col(ω, Nat → Bool)` -/

private lemma col_escape_denseOpen (g : Nat → (Nat → Bool)) :
    IsDenseOpen (colPoset (Nat → Bool))
      (fun (p : List (Nat → Bool)) =>
        ∃ k : Nat, ∃ x : Nat → Bool, p[k]? = some x ∧ ∀ m : Nat, g m ≠ x) := by
  constructor
  · intro (p : List (Nat → Bool))
    let diag : Nat → Bool := fun n => !(g n n)
    refine ⟨p ++ [diag], ⟨[diag], rfl⟩, p.length, diag, ?_, ?_⟩
    · simp
    · intro m heq
      have hm := congrFun heq m
      dsimp only [diag] at hm
      cases h : g m m <;> simp [h] at hm
  · rintro (p : List (Nat → Bool)) (q : List (Nat → Bool)) ⟨r, rfl⟩ ⟨k, x, hk, hne⟩
    have hlt : k < p.length := by
      cases Nat.lt_or_ge k p.length with
      | inl h => exact h
      | inr h => rw [List.getElem?_eq_none h] at hk; cases hk
    refine ⟨k, x, ?_, hne⟩
    rw [List.getElem?_append_left hlt]
    exact hk

private lemma col_not_countablyDistributive :
    ¬ IsCountablyDistributive (colPoset (Nat → Bool)) := by
  intro hcd
  let D : Nat → List (Nat → Bool) → Prop := fun n p => n < p.length
  have hD : ∀ n, IsDenseOpen (colPoset (Nat → Bool)) (D n) := by
    intro n
    constructor
    · intro (p : List (Nat → Bool))
      let r : List (Nat → Bool) := List.replicate (n + 1) (fun _ => false)
      refine ⟨p ++ r, ⟨r, rfl⟩, ?_⟩
      simp [D, r]
      omega
    · rintro (p : List (Nat → Bool)) (q : List (Nat → Bool)) ⟨r, rfl⟩ hlt
      simp only [D, List.length_append]
      omega
  rcases hcd D hD [] with ⟨p, _, hp⟩
  exact Nat.lt_irrefl p.length (hp p.length)

theorem OMA.solution : type_of% @OMA.S_mo_311019.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ℙ ℚ π
    exact ⟨fun H hH => ⟨projFilter_generic π H hH, quotient_filter π H hH⟩,
      fun G hG H hH => liftFilter_generic π G hG H hH⟩
  · exact ⟨finProd_projection, finite_tuple_dense⟩
  · intro ℙ hcc
    exact ⟨countablyDistributive_of_countablyClosed ℙ hcc,
      omega_seq_dense_of_countablyClosed ℙ hcc⟩
  · refine ⟨col_escape_denseOpen, col_not_countablyDistributive, ?_⟩
    intro hcc
    exact col_not_countablyDistributive (countablyDistributive_of_countablyClosed _ hcc)
