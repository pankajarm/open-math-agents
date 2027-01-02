import OMAStatements.S_mo_424726_c2
import Mathlib

namespace K67w7_424726
open OMA.S_mo_424726_c2 Ordinal Cardinal

private lemma lt_le {f g : ℕ → ℕ} (h : EvLt f g) : EvLe f g := by
  obtain ⟨N, h⟩ := h; exact ⟨N, fun n hn => (h n hn).le⟩

private lemma le_trans' {f g h : ℕ → ℕ} (h1 : EvLe f g) (h2 : EvLe g h) : EvLe f h := by
  obtain ⟨N, h1⟩ := h1
  obtain ⟨M, h2⟩ := h2
  exact ⟨max N M, fun n hn => (h1 n (by omega)).trans (h2 n (by omega))⟩

private lemma irrefl (f : ℕ → ℕ) : ¬ EvLt f f := fun ⟨N, h⟩ => lt_irrefl _ (h (N + 1) (by omega))

private lemma succ_lt (f : ℕ → ℕ) : EvLt f (fun n => f n + 1) := ⟨0, fun n _ => Nat.lt_succ_self _⟩

/-- countably many functions have a common strict bound -/
private lemma bound {ι : Type*} [Countable ι] (h : ι → ℕ → ℕ) : ∃ g, ∀ i, EvLt (h i) g := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun i => hι.elim i⟩
  · obtain ⟨s, hs⟩ := exists_surjective_nat ι
    refine ⟨fun n => ∑ k ∈ Finset.range (n + 1), h (s k) n + 1, fun i => ?_⟩
    obtain ⟨k, rfl⟩ := hs i
    refine ⟨k, fun n hn => Nat.lt_succ_of_le ?_⟩
    exact Finset.single_le_sum (f := fun k => h (s k) n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))

private lemma ctbl {β : Ordinal.{0}} (h : β < ω₁) : Countable (Set.Iio β) := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal]
  have h1 : β.card < ℵ₁ := Cardinal.lt_omega_iff_card_lt.1 h
  have h2 : β.card ≤ ℵ₀ := by
    rw [← Cardinal.succ_aleph0] at h1
    exact Order.lt_succ_iff.1 h1
  exact Cardinal.lift_le_aleph0.2 h2

/-- an unbounded set of countable ordinals is collapsed onto all countable ordinals -/
private lemma collapse {X : Type} (ψ : X → Ordinal.{0}) (h1 : ∀ x, ψ x < ω₁)
    (h2 : ∀ α < ω₁, ∃ x, α ≤ ψ x) :
    ∃ φ : X → Ordinal.{0}, Set.range φ = Set.Iio ω₁ ∧ ∀ x y, ψ x ≤ ψ y → φ x ≤ φ y := by
  let S : Set Ordinal.{0} := Set.range ψ ∪ Set.Ici ω₁
  have hS : ¬ BddAbove S := by
    rintro ⟨b, hb⟩
    have h3 : max b ω₁ + 1 ∈ S := Or.inr ((le_max_right b ω₁).trans (le_self_add))
    have h4 := hb h3
    have h5 : max b ω₁ < max b ω₁ + 1 := lt_add_one _
    exact absurd (h5.trans_le (h4.trans (le_max_left _ _))) (lt_irrefl _)
  have h3 : ∀ β < ω₁, enumOrd S β < ω₁ := by
    intro β
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro hβ
      have := ctbl hβ
      have hs : ⨆ γ : Set.Iio β, (enumOrd S γ + 1) < ω₁ := by
        refine Ordinal.iSup_lt_omega_one fun γ => ?_
        exact (Cardinal.isSuccLimit_omega 1).succ_lt (ih γ γ.2 (γ.2.trans hβ))
      obtain ⟨x, hx⟩ := h2 _ hs
      refine (enumOrd_le_of_forall_lt (Or.inl ⟨x, rfl⟩) fun γ hγ => ?_).trans_lt (h1 x)
      refine lt_of_lt_of_le (lt_add_one _) (le_trans ?_ hx)
      exact Ordinal.le_iSup (fun γ : Set.Iio β => enumOrd S γ + 1) ⟨γ, hγ⟩
  choose φ hφ using fun x => enumOrd_surjective hS (show ψ x ∈ S from Or.inl ⟨x, rfl⟩)
  refine ⟨φ, ?_, fun x y h => ?_⟩
  · ext β
    constructor
    · rintro ⟨x, rfl⟩
      exact (le_enumOrd_self hS).trans_lt ((hφ x).trans_lt (h1 x))
    · intro hβ
      rcases enumOrd_mem hS β with ⟨x, hx⟩ | h
      · exact ⟨x, enumOrd_injective hS ((hφ x).trans hx)⟩
      · exact absurd (h3 β hβ) (not_lt.2 h)
  · rw [← hφ x, ← hφ y] at h
    exact (enumOrd_le_enumOrd hS).1 h

private lemma build (h : SmallUnbounded) : ∃ φ : (ℕ → ℕ) → Ordinal.{0}, Set.range φ = Set.Iio ω₁ ∧
    ∀ f g, EvLt f g ∨ EvLe f g → φ f ≤ φ g := by
  classical
  obtain ⟨U, hU, hub⟩ := h
  have hj : Nonempty (U ↪ Set.Iio (ω₁ : Ordinal.{0})) := by
    rw [← Cardinal.lift_mk_le', Cardinal.mk_Iio_ordinal, Ordinal.card_omega]
    simpa using hU
  obtain ⟨j⟩ := hj
  let e : Ordinal.{0} → ℕ → ℕ := fun α => if h : ∃ u : U, (j u : Ordinal) = α then h.choose else 0
  have he : ∀ u : U, e (j u) = u := by
    intro u
    have h : ∃ v : U, (j v : Ordinal) = j u := ⟨u, rfl⟩
    simp only [e, dif_pos h]
    exact congrArg Subtype.val (j.injective (Subtype.ext h.choose_spec))
  have hne : ∀ f, ∃ α < ω₁, ¬ EvLe (e α) f := fun f => by
    obtain ⟨u, hu, hf⟩ := hub f
    exact ⟨j ⟨u, hu⟩, (j ⟨u, hu⟩).2, by rw [he]; exact hf⟩
  let ψ : (ℕ → ℕ) → Ordinal.{0} := fun f => sInf {α | ¬ EvLe (e α) f}
  have hψ : ∀ f, ¬ EvLe (e (ψ f)) f := fun f => by
    obtain ⟨α, _, hα⟩ := hne f
    exact csInf_mem (s := {α | ¬ EvLe (e α) f}) ⟨α, hα⟩
  have hmin : ∀ f α, ¬ EvLe (e α) f → ψ f ≤ α := fun f α h => csInf_le' h
  obtain ⟨φ, hr, hφ⟩ := collapse ψ (fun f => by
      obtain ⟨α, h1, hα⟩ := hne f
      exact (hmin f α hα).trans_lt h1) (fun α hα => by
      have := ctbl hα
      obtain ⟨g, hg⟩ := bound (fun β : Set.Iio α => e β)
      refine ⟨g, ?_⟩
      by_contra hlt
      exact hψ g (lt_le (hg ⟨ψ g, not_le.1 hlt⟩)))
  refine ⟨φ, hr, fun f g hfg => hφ f g (hmin f _ fun h => hψ g (le_trans' h ?_))⟩
  exact hfg.elim lt_le id

private lemma chain : ∃ F : Ordinal.{0} → ℕ → ℕ, ∀ α < ω₁, ∀ β < α, EvLt (F β) (F α) := by
  classical
  let F : Ordinal.{0} → ℕ → ℕ := WellFounded.fix (wellFounded_lt (α := Ordinal.{0}))
    fun α ih => if h : ∃ g, ∀ β : Set.Iio α, EvLt (ih β β.2) g then h.choose else 0
  refine ⟨F, fun α hα β hβ => ?_⟩
  have := ctbl hα
  have h : ∃ g, ∀ β : Set.Iio α, EvLt (F β) g := bound fun β : Set.Iio α => F β
  have h1 : F α = h.choose := by
    change WellFounded.fix _ _ α = _
    rw [WellFounded.fix_eq]
    exact dif_pos h
  rw [h1]
  exact h.choose_spec ⟨β, hβ⟩

end K67w7_424726

open OMA.S_mo_424726_c2 K67w7_424726 Ordinal Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_424726_c2.main := by
  have hback : SmallUnbounded →
      ∃ φ : (ℕ → ℕ) → Ordinal.{0}, Set.range φ = Set.Iio ω₁ ∧ ∀ f g, EvLt f g → φ f ≤ φ g := by
    intro h
    obtain ⟨φ, hr, hφ⟩ := build h
    exact ⟨φ, hr, fun f g h => hφ f g (Or.inl h)⟩
  refine ⟨⟨?_, hback⟩, build, fun hch => hback ⟨Set.univ, ?_, fun g => ?_⟩, ?_⟩
  · rintro ⟨φ, hr, hφ⟩
    have h1 : ∀ α : Set.Iio (ω₁ : Ordinal.{0}), ∃ f, φ f = α := fun α => by
      have : (α : Ordinal) ∈ Set.range φ := by rw [hr]; exact α.2
      exact this
    choose p hp using h1
    refine ⟨Set.range p, ?_, fun g => ?_⟩
    · have h2 := Cardinal.mk_range_le_lift (f := p)
      rw [Cardinal.mk_Iio_ordinal, Ordinal.card_omega] at h2
      simpa using h2
    · by_contra hcon
      push Not at hcon
      have h3 : φ (fun n => g n + 1) < ω₁ := by
        have : φ (fun n => g n + 1) ∈ Set.range φ := ⟨_, rfl⟩
        rw [hr] at this; exact this
      have h4 := (Cardinal.isSuccLimit_omega 1).succ_lt h3
      have h5 := hcon _ ⟨⟨_, h4⟩, rfl⟩
      have h6 : EvLt (p ⟨_, h4⟩) (fun n => g n + 1) := by
        obtain ⟨N, h5⟩ := h5
        exact ⟨N, fun n hn => Nat.lt_succ_of_le (h5 n hn)⟩
      have h7 := hφ _ _ h6
      rw [hp] at h7
      exact absurd (Order.lt_succ (φ fun n => g n + 1)) (not_lt.2 h7)
  · rw [← hch, Cardinal.mk_univ]
    simp
  · refine ⟨fun n => g n + 1, trivial, ?_⟩
    rintro ⟨N, h⟩
    have := h (N + 1) (by omega)
    simp at this
  · obtain ⟨F, hF⟩ := chain
    have hinj : Set.InjOn F (Set.Iio ω₁) := by
      intro α hα β hβ h
      rcases lt_trichotomy α β with h1 | h1 | h1
      · have := hF β hβ α h1; rw [h] at this; exact absurd this (irrefl _)
      · exact h1
      · have := hF α hα β h1; rw [h] at this; exact absurd this (irrefl _)
    have hl : ∀ α ∈ Set.Iio ω₁, Function.invFunOn F (Set.Iio ω₁) (F α) = α := fun α hα =>
      hinj.leftInvOn_invFunOn hα
    refine ⟨F '' Set.Iio ω₁, Function.invFunOn F (Set.Iio ω₁), ?_, ?_⟩
    · rw [Set.image_image]
      ext α
      constructor
      · rintro ⟨β, hβ, rfl⟩
        change Function.invFunOn F (Set.Iio ω₁) (F β) ∈ _
        rw [hl β hβ]; exact hβ
      · intro hα
        exact ⟨α, hα, hl α hα⟩
    · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ h
      rw [hl α hα, hl β hβ] at h
      exact hF α hα β h
