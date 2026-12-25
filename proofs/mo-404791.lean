import OMAStatements.S_mo_404791
import Mathlib

namespace OMA_H_S

theorem path (d : ℕ) (δ : ℕ → ℕ → Fin (d + 1)) :
    ∃! f : ℕ → Fin (d + 1), OMA.S_mo_404791.IsTruePath δ f := by
  classical
  have step : ∀ (n : ℕ) (g : ℕ → Fin (d+1)), (∀ S, ∃ s ≥ S, ∀ i < n, δ s i = g i) →
      ∃ a : Fin (d+1), (∀ S, ∃ s ≥ S, (∀ i < n, δ s i = g i) ∧ δ s n = a) ∧
        (∃ s0, ∀ s ≥ s0, (∀ i < n, δ s i = g i) → a ≤ δ s n) := by
    intro n g hg
    let P : Fin (d+1) → Prop := fun a => ∀ S, ∃ s ≥ S, (∀ i < n, δ s i = g i) ∧ δ s n = a
    have hfin : ∀ a, ¬ P a → ∃ S, ∀ s ≥ S, (∀ i < n, δ s i = g i) → δ s n ≠ a := by
      intro a ha
      simp only [P, not_forall, not_exists, not_and] at ha
      obtain ⟨S, hS⟩ := ha
      exact ⟨S, fun s hs h => hS s hs h⟩
    have hex : ∃ a, P a := by
      by_contra hne
      push Not at hne
      choose F hF using fun a => hfin a (hne a)
      obtain ⟨s, hs, h⟩ := hg (Finset.univ.sup F)
      exact hF (δ s n) s (le_trans (Finset.le_sup (Finset.mem_univ _)) hs) h rfl
    have hne : (Finset.univ.filter P).Nonempty := by
      obtain ⟨a, ha⟩ := hex
      exact ⟨a, by simpa using ha⟩
    refine ⟨(Finset.univ.filter P).min' hne, ?_, ?_⟩
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    · have : ∀ a, ∃ S, a < (Finset.univ.filter P).min' hne →
          ∀ s ≥ S, (∀ i < n, δ s i = g i) → δ s n ≠ a := by
        intro a
        by_cases h : a < (Finset.univ.filter P).min' hne
        · have : ¬ P a := fun hp =>
            absurd (Finset.min'_le (Finset.univ.filter P) a (by simpa using hp)) (not_le.mpr h)
          obtain ⟨S, hS⟩ := hfin a this
          exact ⟨S, fun _ => hS⟩
        · exact ⟨0, fun h' => absurd h' h⟩
      choose F hF using this
      refine ⟨Finset.univ.sup F, fun s hs h => ?_⟩
      by_contra hlt
      exact hF (δ s n) (not_le.mp hlt) s (le_trans (Finset.le_sup (Finset.mem_univ _)) hs) h rfl
  let good : (n : ℕ) → (ℕ → Fin (d+1)) → Fin (d+1) → Prop := fun n g a =>
    (∀ S, ∃ s ≥ S, (∀ i < n, δ s i = g i) ∧ δ s n = a) ∧
        (∃ s0, ∀ s ≥ s0, (∀ i < n, δ s i = g i) → a ≤ δ s n)
  let ext : (n : ℕ) → (Fin n → Fin (d+1)) → ℕ → Fin (d+1) := fun n h i =>
    if hi : i < n then h ⟨i, hi⟩ else 0
  let f : ℕ → Fin (d+1) := fun n => Nat.strongRecOn n (fun n ih =>
    if h : ∃ a, good n (ext n (fun i => ih i.1 i.2)) a then h.choose else 0)
  have feq : ∀ n, f n = if h : ∃ a, good n (ext n (fun i => f i.1)) a then h.choose else 0 := by
    intro n
    simp only [f]
    rw [Nat.strongRecOn_eq]
  have exteq : ∀ n, ∀ i < n, ext n (fun i => f i.1) i = f i := by
    intro n i hi
    simp [ext, hi]
  have conv : ∀ n s, (∀ i < n, δ s i = ext n (fun i => f i.1) i) ↔ (∀ i < n, δ s i = f i) := by
    intro n s
    constructor
    · intro h i hi; rw [h i hi, exteq n i hi]
    · intro h i hi; rw [h i hi, exteq n i hi]
  have key : ∀ n, (∀ S, ∃ s ≥ S, ∀ i < n, δ s i = f i) → good n (ext n (fun i => f i.1)) (f n) := by
    intro n hn
    have h : ∃ a, good n (ext n (fun i => f i.1)) a := by
      apply step
      intro S
      obtain ⟨s, hs, h⟩ := hn S
      exact ⟨s, hs, (conv n s).2 h⟩
    rw [feq n, dif_pos h]
    exact h.choose_spec
  have inf : ∀ n S, ∃ s ≥ S, ∀ i < n, δ s i = f i := by
    intro n
    induction n with
    | zero => intro S; exact ⟨S, le_refl _, fun i hi => by omega⟩
    | succ n ih =>
      intro S
      obtain ⟨s, hs, h1, h2⟩ := (key n ih).1 S
      refine ⟨s, hs, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact (conv n s).1 h1 i h
      · subst h; exact h2
  have left : ∀ n : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ j < n, (∀ i < j, δ s i = f i) → f j ≤ δ s j := by
    intro n
    induction n with
    | zero => exact ⟨0, fun s _ j hj => by omega⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := (key n (inf n)).2
      refine ⟨max a b, fun s hs j hj h => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | h'
      · exact ha s (le_trans (le_max_left _ _) hs) j h' h
      · subst h'
        exact hb s (le_trans (le_max_right _ _) hs) ((conv j s).2 h)
  refine ⟨f, ⟨inf, left⟩, ?_⟩
  intro g hg
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have le : ∀ p q : ℕ → Fin (d+1), OMA.S_mo_404791.IsTruePath δ p →
        OMA.S_mo_404791.IsTruePath δ q → (∀ i < n, p i = q i) → p n ≤ q n := by
      intro p q hp hq h
      obtain ⟨s0, h0⟩ := hp.2 (n+1)
      obtain ⟨s, hs, h1⟩ := hq.1 (n+1) s0
      have := h0 s hs n (by omega) (fun i hi => by rw [h1 i (by omega), h i hi])
      rwa [h1 n (by omega)] at this
    exact le_antisymm (le g f hg ⟨inf, left⟩ ih) (le f g ⟨inf, left⟩ hg (fun i hi => (ih i hi).symm))

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_404791.main := by
  classical
  refine ⟨OMA_H_S.path, ?_, ?_⟩
  · intro A acted r hA hloc hres hstab
    have bound : ∀ n, (∀ e < n, Set.Finite {s | acted s = some e}) →
        ∃ S, ∀ s ≥ S, ∀ e < n, acted s ≠ some e := by
      intro n h
      have : Set.Finite (⋃ e ∈ Set.Iio n, {s | acted s = some e}) :=
        (Set.finite_Iio n).biUnion h
      obtain ⟨S, hS⟩ := this.bddAbove
      refine ⟨S+1, fun s hs e he hc => ?_⟩
      have : s ≤ S := hS (Set.mem_biUnion (Set.mem_Iio.mpr he) hc)
      omega
    have fin : ∀ e, Set.Finite {s | acted s = some e} := by
      intro e
      induction e using Nat.strong_induction_on with
      | _ e ih =>
        obtain ⟨S, hS⟩ := bound e ih
        exact hloc e S hS
    refine ⟨fin, fun i => ?_⟩
    obtain ⟨S, hS⟩ := bound (i+1) (fun e _ => fin e)
    have hq : ∀ s ≥ S, ∀ e ≤ i, acted s ≠ some e := fun s hs e he => hS s hs e (by omega)
    have hr : ∀ s ≥ S, r i s = r i S := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => rfl
      | succ s hs ih => rw [hstab i s (hq s hs), ih]
    refine ⟨S, hq, hr, fun s hs x hx => ?_⟩
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih =>
      rw [← ih]
      constructor
      · intro h
        by_contra hn
        obtain ⟨e, he, h2⟩ := hres s x h hn
        have : i < e := by
          by_contra hc
          exact hq s hs e (by omega) he
        have := h2 i this
        rw [hr s hs] at this
        omega
      · exact fun h => hA s h
  · intro W hW
    have mono : ∀ e, Monotone (W e) := fun e => monotone_nat_of_le_succ (hW e)
    let Q : ℕ → ℕ → Prop := fun e t => ∃ x ∈ W e t, 2 * e < x
    let c : ℕ → ℕ := fun e => if h : ∃ t, Q e t then (Nat.find_spec h).choose else 0
    have cspec : ∀ e (h : ∃ t, Q e t), c e ∈ W e (Nat.find h) ∧ 2 * e < c e := by
      intro e h
      simp only [c, dif_pos h]
      exact (Nat.find_spec h).choose_spec
    let A : ℕ → Finset ℕ := fun s =>
      ((Finset.range (s+1)).filter (fun e => ∃ t ≤ s, Q e t)).image c
    have memA : ∀ s x, x ∈ A s ↔ ∃ e, (e < s+1 ∧ ∃ t ≤ s, Q e t) ∧ c e = x := by
      intro s x
      simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    have Amono : Monotone A := by
      intro a b hab x hx
      rw [memA] at hx ⊢
      obtain ⟨e, ⟨he, t, ht, hQ⟩, hc⟩ := hx
      exact ⟨e, ⟨by omega, t, le_trans ht hab, hQ⟩, hc⟩
    have card : ∀ n s, (A s ∩ Finset.range (2 * n)).card ≤ n := by
      intro n s
      have : A s ∩ Finset.range (2 * n) ⊆ (Finset.range n).image c := by
        intro x hx
        rw [Finset.mem_inter, memA, Finset.mem_range] at hx
        obtain ⟨⟨e, ⟨_, t, _, hQ⟩, hc⟩, hlt⟩ := hx
        have := (cspec e ⟨t, hQ⟩).2
        exact Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr (by omega), hc⟩
      exact le_trans (Finset.card_le_card this) (le_trans Finset.card_image_le (by simp))
    refine ⟨A, fun s => Amono (Nat.le_succ s), ?_, card, ?_⟩
    · intro e hinf
      obtain ⟨x, hx, hlt⟩ := hinf.exists_gt (2*e)
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx
      have h : ∃ t, Q e t := ⟨t, x, ht, hlt⟩
      refine ⟨max e (Nat.find h), c e, mono e (le_max_right _ _) (cspec e h).1, ?_⟩
      rw [memA]
      exact ⟨e, ⟨by omega, Nat.find h, le_max_right _ _, Nat.find_spec h⟩, rfl⟩
    · intro hfin
      obtain ⟨N, hN⟩ := hfin.bddAbove
      have all : ∀ x, N < x → ∃ s, x ∈ A s := by
        intro x hx
        by_contra h
        have : x ≤ N := hN (by
          simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_coe]
          exact h)
        omega
      have fs : ∀ F : Finset ℕ, (∀ x ∈ F, N < x) → ∃ s, F ⊆ A s := by
        intro F
        induction F using Finset.induction with
        | empty => intro _; exact ⟨0, Finset.empty_subset _⟩
        | insert a F _ ih =>
          intro h
          obtain ⟨s, hs⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
          obtain ⟨t, ht⟩ := all a (h a (Finset.mem_insert_self _ _))
          refine ⟨max s t, Finset.insert_subset (Amono (le_max_right _ _) ht) ?_⟩
          exact hs.trans (Amono (le_max_left _ _))
      obtain ⟨s, hs⟩ := fs (Finset.Ico (N+1) (2*(N+2))) (fun x hx => by
        rw [Finset.mem_Ico] at hx; omega)
      have : Finset.Ico (N+1) (2*(N+2)) ⊆ A s ∩ Finset.range (2*(N+2)) := by
        intro x hx
        refine Finset.mem_inter.mpr ⟨hs hx, ?_⟩
        rw [Finset.mem_Ico] at hx
        exact Finset.mem_range.mpr hx.2
      have h1 := le_trans (Finset.card_le_card this) (card (N+2) s)
      rw [Nat.card_Ico] at h1
      omega
