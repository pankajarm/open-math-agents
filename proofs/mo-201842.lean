import OMAStatements.S_mo_201842
import Mathlib
-- Credit: @pankajarm
namespace OMA.X210w5B
open OMA.S_mo_201842

theorem ah_zero {A B : Type} [AddCommGroup A] [AddCommGroup B] {f : A → B}
    (hf : IsAddHom f) : f 0 = 0 := by
  have := hf 0 0
  rw [add_zero] at this
  simpa using this

theorem ah_sub {A B : Type} [AddCommGroup A] [AddCommGroup B] {f : A → B}
    (hf : IsAddHom f) (a b : A) : f (a - b) = f a - f b := by
  have := hf (a - b) b
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

theorem ah_inj {A B : Type} [AddCommGroup A] [AddCommGroup B] {f : A → B}
    (hf : IsAddHom f) (h : ∀ x, f x = 0 → x = 0) (a1 a2 : A) (he : f a1 = f a2) : a1 = a2 := by
  have := h (a1 - a2) (by rw [ah_sub hf, he, sub_self])
  exact sub_eq_zero.mp this

section
variable {c : ℕ} {H E : ℤ → ℕ → Type}
  [∀ m i, AddCommGroup (H m i)] [∀ m i, AddCommGroup (E m i)]
  {α : ∀ m i, H (m - 1) i → H m i}
  {β : ∀ m i, H m i → E m i}
  {δ : ∀ m i, E m i → H (m - 1) (i + 1)}

theorem stepUp (hL : IsBlowupLES H E α β δ) (m : ℤ) (i : ℕ)
    (h1 : IsSubsingletonGroup (H (m - 1) i)) (h2 : IsSubsingletonGroup (E m i)) :
    IsSubsingletonGroup (H m i) := by
  intro x
  obtain ⟨hα, hβ, _, _, hex, _, _⟩ := hL
  obtain ⟨a, ha⟩ := ((hex m i) x).1 (h2 _)
  rw [← ha, h1 a]
  exact ah_zero (hα m i)

theorem Evan (hV : IsProjectiveFiberVanishing c E) (m : ℤ) (i : ℕ) (hi : 1 ≤ i)
    (hm : m < (c : ℤ)) : IsSubsingletonGroup (E m i) := by
  by_cases h : i = c - 1
  · subst h; exact hV.2.2 m hm
  · exact hV.2.1 m i hi h

theorem stepDown (hc : 2 ≤ c) (hL : IsBlowupLES H E α β δ) (hV : IsProjectiveFiberVanishing c E)
    (hsurj : ∀ (m : Int) (e : E m 0), m ≤ 0 → ∃ x : H m 0, β m 0 x = e)
    (m : ℤ) (hm0 : m ≤ 0) (hm : ∀ i : ℕ, 1 ≤ i → IsSubsingletonGroup (H m i)) :
    ∀ i : ℕ, 1 ≤ i → IsSubsingletonGroup (H (m - 1) i) := by
  intro i hi x
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨hα, hβ, hδ, _, _, hex2, hex3⟩ := hL
  obtain ⟨e, he⟩ := ((hex3 m j) x).1 (hm (j + 1) (by omega) _)
  rw [← he]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    obtain ⟨y, hy⟩ := hsurj m e hm0
    rw [← hy]
    exact ((hex2 m 0) (β m 0 y)).2 ⟨y, rfl⟩
  · rw [Evan hV m j hj (by omega) e]
    exact ah_zero (hδ m j)

theorem isoα (hL : IsBlowupLES H E α β δ) (hV : IsProjectiveFiberVanishing c E)
    (m : ℤ) (hm : 1 ≤ m) : IsGroupIso (α m 0) := by
  obtain ⟨hα, hβ, hδ, hinj, hex, _, _⟩ := hL
  refine ⟨hα m 0, hinj m, fun b => ?_⟩
  exact ((hex m 0) b).1 (hV.1 m hm _)

theorem compose (m : ℤ)
    (h : ∃ φ : H 0 0 → H (m - 1) 0, IsGroupIso φ) (hi : IsGroupIso (α m 0)) :
    ∃ ψ : H 0 0 → H m 0, IsGroupIso ψ := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  obtain ⟨g1, g2, g3⟩ := hi
  refine ⟨fun x => α m 0 (φ x), ?_, ?_, ?_⟩
  · intro x y; simp only; rw [h1, g1]
  · intro a b hab; exact h2 _ _ (g2 _ _ hab)
  · intro b
    obtain ⟨a, rfl⟩ := g3 b
    obtain ⟨a', rfl⟩ := h3 a
    exact ⟨a', rfl⟩

theorem sol' (c : Nat) (H E : Int → Nat → Type)
      [∀ m i, AddCommGroup (H m i)] [∀ m i, AddCommGroup (E m i)]
      (α : ∀ m i, H (m - 1) i → H m i)
      (β : ∀ m i, H m i → E m i)
      (δ : ∀ m i, E m i → H (m - 1) (i + 1))
      (hc : 2 ≤ c)
      (hL : IsBlowupLES H E α β δ)
      (hV : IsProjectiveFiberVanishing c E)
      (h0 : ∀ i : Nat, 1 ≤ i → IsSubsingletonGroup (H 0 i))
      (hsurj : ∀ (m : Int) (e : E m 0), m ≤ 0 → ∃ x : H m 0, β m 0 x = e) :
      (∀ n : Nat, ∃ φ : H 0 0 → H (n : Int) 0, IsGroupIso φ) ∧
      (∀ (k : Int) (i : Nat), k ≤ ((c - 1 : Nat) : Int) → 1 ≤ i → IsSubsingletonGroup (H k i)) ∧
      (∀ (k : Int) (i : Nat), 1 ≤ i → i ≠ c - 1 → IsSubsingletonGroup (H k i)) ∧
      (IsGroupIso (α 1 0) ∧
       (∀ i : Nat, 1 ≤ i → IsSubsingletonGroup (H 1 i)) ∧
       IsShortExact (α 0 0) (β 0 0) ∧
       (∀ i : Nat, 1 ≤ i → IsSubsingletonGroup (H (-1) i)) ∧
       (∀ m : Int, m ≤ 0 → IsShortExact (α m 0) (β m 0))) ∧
      ((∀ m : Int, (c : Int) ≤ m → IsShortExact (α m (c - 1)) (β m (c - 1))) ∧
       IsGroupIso (β (c : Int) (c - 1))) := by
  -- part 1
  have P1 : ∀ n : Nat, ∃ φ : H 0 0 → H (n : Int) 0, IsGroupIso φ := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun x => x, fun _ _ => rfl, fun _ _ h => h, fun b => ⟨b, rfl⟩⟩
    | succ n ih =>
      apply compose
      · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring]; exact ih
      · exact isoα hL hV _ (by omega)
  -- downward
  have Pdown : ∀ n : ℕ, ∀ i : ℕ, 1 ≤ i → IsSubsingletonGroup (H (-(n : ℤ)) i) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by push_cast; ring]
      exact stepDown hc hL hV hsurj _ (by omega) ih
  have Pneg : ∀ k : ℤ, k ≤ 0 → ∀ i : ℕ, 1 ≤ i → IsSubsingletonGroup (H k i) := by
    intro k hk
    rw [show k = -(((-k).toNat : ℕ) : ℤ) by omega]
    exact Pdown _
  -- upward to c - 1
  have Pup : ∀ n : ℕ, (n : ℤ) ≤ ((c - 1 : ℕ) : ℤ) → ∀ i : ℕ, 1 ≤ i →
      IsSubsingletonGroup (H (n : ℤ) i) := by
    intro n
    induction n with
    | zero => intro _; simpa using h0
    | succ n ih =>
      intro hn i hi
      apply stepUp hL
      · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring]
        exact ih (by omega) i hi
      · exact Evan hV _ i hi (by omega)
  have P2 : ∀ (k : Int) (i : Nat), k ≤ ((c - 1 : Nat) : Int) → 1 ≤ i →
      IsSubsingletonGroup (H k i) := by
    intro k i hk hi
    rcases le_or_gt k 0 with h | h
    · exact Pneg k h i hi
    · rw [show k = ((k.toNat : ℕ) : ℤ) by omega]
      exact Pup _ (by omega) i hi
  have Pup3 : ∀ n : ℕ, ∀ i : ℕ, 1 ≤ i → i ≠ c - 1 → IsSubsingletonGroup (H (n : ℤ) i) := by
    intro n
    induction n with
    | zero => intro i hi _; simpa using h0 i hi
    | succ n ih =>
      intro i hi hic
      apply stepUp hL
      · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring]
        exact ih i hi hic
      · exact hV.2.1 _ i hi hic
  have P3 : ∀ (k : Int) (i : Nat), 1 ≤ i → i ≠ c - 1 → IsSubsingletonGroup (H k i) := by
    intro k i hi hic
    rcases le_or_gt k 0 with h | h
    · exact Pneg k h i hi
    · rw [show k = ((k.toNat : ℕ) : ℤ) by omega]
      exact Pup3 _ i hi hic
  have SE : ∀ m : Int, m ≤ 0 → IsShortExact (α m 0) (β m 0) := by
    intro m hm
    obtain ⟨hα, hβ, hδ, hinj, hex, _, _⟩ := hL
    exact ⟨hα m 0, hβ m 0, hinj m, hex m 0, fun e => hsurj m e hm⟩
  refine ⟨P1, P2, P3, ⟨isoα hL hV 1 le_rfl, fun i hi => P2 1 i (by omega) hi, SE 0 le_rfl,
    fun i hi => P2 (-1) i (by omega) hi, SE⟩, ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, c = j + 2 := ⟨c - 2, by omega⟩
  rw [show j + 2 - 1 = j + 1 from rfl] at P2 P3 ⊢
  obtain ⟨hα, hβ, hδ, hinj, hex, hex2, hex3⟩ := hL
  have surjβ : ∀ m : ℤ, ((j + 2 : ℕ) : ℤ) ≤ m → ∀ e : E m (j + 1), ∃ y, β m (j + 1) y = e := by
    intro m hm e
    refine ((hex2 m (j + 1)) e).1 ?_
    exact P3 (m - 1) (j + 1 + 1) (by omega) (by omega) _
  refine ⟨fun m hm => ⟨hα m (j + 1), hβ m (j + 1), ?_, hex m (j + 1), surjβ m hm⟩, ?_⟩
  · apply ah_inj (hα m (j + 1))
    intro x hx
    obtain ⟨e, rfl⟩ := ((hex3 m j) x).1 hx
    have hE : IsSubsingletonGroup (E m j) := by
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj; exact hV.1 m (by omega)
      · exact hV.2.1 m j hj (by omega)
    rw [hE e]
    exact ah_zero (hδ m j)
  · refine ⟨hβ _ (j + 1), ?_, surjβ _ le_rfl⟩
    apply ah_inj (hβ _ (j + 1))
    intro x hx
    obtain ⟨a, rfl⟩ := ((hex _ (j + 1)) x).1 hx
    rw [P2 _ (j + 1) (by omega) (by omega) a]
    exact ah_zero (hα _ (j + 1))

end

end OMA.X210w5B

theorem OMA.solution : type_of% @OMA.S_mo_201842.main := by
  intro c H E _ _ α β δ hc hL hV h0 hs
  exact OMA.X210w5B.sol' c H E α β δ hc hL hV h0 hs
