import OMAStatements.S_mo_385592
import Mathlib

namespace OMA_H_S
open OMA.S_mo_385592

lemma aux {X : Type} (f : ℕ → X) (m : ℕ) (L : List ℕ) (h : ∀ i ∈ L, i < m) :
    L.filterMap (fun i => (history f m)[i]?) = L.map f := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ha : (history f m)[a]? = some (f a) := by
      simp [history, h a (by simp)]
    simp [ha, ih (fun i hi => h i (by simp [hi]))]

lemma closed {X : Type} (F : List X → X) (b : ℕ) (hb : b < 2) :
    ∃ σ : List X → X, ∀ f : ℕ → X, (∀ n, f (2 * n + b) = σ (history f (2 * n + b))) →
      ∀ l : List X, (∀ x ∈ l, x ∈ Set.range f) → F l ∈ Set.range f := by
  refine ⟨fun h => F ((Denumerable.ofNat (List ℕ) (h.length / 2).unpair.1).filterMap (fun i => h[i]?)), ?_⟩
  intro f hf l hl
  have key : ∀ l : List X, (∀ x ∈ l, x ∈ Set.range f) → ∃ L : List ℕ, L.map f = l := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons a l ih =>
      intro h
      obtain ⟨i, hi⟩ := h a (by simp)
      obtain ⟨L, hL⟩ := ih (fun x hx => h x (by simp [hx]))
      exact ⟨i :: L, by simp [hi, hL]⟩
  obtain ⟨L, hL⟩ := key l hl
  set n := Nat.pair (Encodable.encode L) (L.sum + 1) with hn
  refine ⟨2 * n + b, ?_⟩
  rw [hf n]
  have hlen : (history f (2 * n + b)).length = 2 * n + b := by simp [history]
  have h2 : (2 * n + b) / 2 = n := by omega
  have h3 : n.unpair.1 = Encodable.encode L := by rw [hn, Nat.unpair_pair]
  simp only [hlen, h2, h3, Denumerable.ofNat_encode]
  congr 1
  have hlt : ∀ i ∈ L, i < 2 * n + b := by
    intro i hi
    have h4 : i ≤ L.sum := List.le_sum_of_mem hi
    have h5 : L.sum + 1 ≤ n := Nat.right_le_pair _ _
    omega
  rw [← hL]
  exact aux f _ L hlt

lemma play {X : Type} (σ : List X → X) (b : ℕ) (hb : b < 2) (M : Set X) (hc : M.Countable)
    (hne : M.Nonempty) (hcl : ∀ l : List X, (∀ x ∈ l, x ∈ M) → σ l ∈ M) :
    ∃ f : ℕ → X, (∀ n, f (2 * n + b) = σ (history f (2 * n + b))) ∧ Set.range f = M := by
  obtain ⟨e, he⟩ := hc.exists_eq_range hne
  let g : ℕ → List X → X := fun n h => if n % 2 = b then σ h else e (n / 2)
  let H : ℕ → List X := fun n => Nat.rec [] (fun n h => h ++ [g n h]) n
  let f : ℕ → X := fun n => g n (H n)
  have hH : ∀ n, history f n = H n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have : history f (n+1) = history f n ++ [f n] := by simp [history, List.range_succ]
      rw [this, ih]
  have hmov : ∀ n, f (2 * n + b) = σ (history f (2 * n + b)) := by
    intro n
    rw [hH]
    have : (2 * n + b) % 2 = b := by omega
    exact if_pos this
  have hmem : ∀ n, ∀ x ∈ H n, x ∈ M := by
    intro n
    induction n with
    | zero => intro x hx; exact absurd hx (List.not_mem_nil)
    | succ n ih =>
      intro x hx
      change x ∈ H n ++ [g n (H n)] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ih x hx
      · rw [List.mem_singleton] at hx
        subst hx
        simp only [g]
        split_ifs
        · exact hcl _ ih
        · rw [he]
          exact ⟨_, rfl⟩
  refine ⟨f, hmov, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine hmem (n+1) _ ?_
    change f n ∈ H n ++ [g n (H n)]
    simp [f]
  · intro x hx
    rw [he] at hx
    obtain ⟨k, rfl⟩ := hx
    refine ⟨2 * k + (1 - b), ?_⟩
    have h1 : ¬ (2 * k + (1 - b)) % 2 = b := by omega
    have h2 : (2 * k + (1 - b)) / 2 = k := by omega
    simp only [f, g, if_neg h1, h2]

end OMA_H_S

open OMA.S_mo_385592 in
theorem OMA.solution : type_of% @OMA.S_mo_385592.main := by
  intro X _ A
  have h1 : IWins A ↔ ContainsClub A := by
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, fun M hc hne hcl => ?_⟩
      obtain ⟨f, hf, hr⟩ := OMA_H_S.play σ 0 (by norm_num) M hc hne hcl
      exact hr ▸ hσ f hf
    · rintro ⟨F, hF⟩
      obtain ⟨σ, hσ⟩ := OMA_H_S.closed F 0 (by norm_num)
      exact ⟨σ, fun f hf => hF _ (Set.countable_range f) (Set.range_nonempty f) (hσ f hf)⟩
  have h2 : IIWins A ↔ ContainsClub Aᶜ := by
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, fun M hc hne hcl => ?_⟩
      obtain ⟨f, hf, hr⟩ := OMA_H_S.play σ 1 (by norm_num) M hc hne hcl
      exact hr ▸ hσ f hf
    · rintro ⟨F, hF⟩
      obtain ⟨σ, hσ⟩ := OMA_H_S.closed F 1 (by norm_num)
      exact ⟨σ, fun f hf => hF _ (Set.countable_range f) (Set.range_nonempty f) (hσ f hf)⟩
  exact ⟨h1, h2, or_congr h1 h2⟩
