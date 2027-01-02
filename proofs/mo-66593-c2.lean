import OMAStatements.S_mo_66593_c2
import Mathlib

namespace RealizProof
open OMA.S_mo_66593_c2

lemma app_const (q : ℕ) : ∃ e, ∀ a, App e a q := by
  refine ⟨Encodable.encode (Nat.Partrec.Code.const q), fun a => ?_⟩
  unfold App
  rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_const]
  exact Part.mem_some q

lemma pres_iff (Q P : Set ℕ) : Preserves Q P ↔ ClosedUnder Q P := by
  constructor
  · intro h e he a ha b hab
    by_contra hb
    have h1 : Entails Q (fun _ : Unit => ({a} : Set ℕ)) (fun _ => {b}) :=
      ⟨e, he, fun _ a' ha' => ⟨b, rfl, by rw [Set.mem_singleton_iff.1 ha']; exact hab⟩⟩
    obtain ⟨e', _, h2⟩ := h Unit _ _ h1
    obtain ⟨b', hb', _⟩ := h2 () a ⟨rfl, ha⟩
    have h3 : b' = b := hb'.1
    exact hb (h3 ▸ hb'.2)
  · rintro h X φ ψ ⟨e, he, h1⟩
    refine ⟨e, he, fun x a ha => ?_⟩
    obtain ⟨b, hb, hab⟩ := h1 x a ha.1
    exact ⟨b, ⟨hb, h e he a ha.2 b hab⟩, hab⟩

lemma bad (P : Set ℕ) (h0 : P ≠ ∅) (h1 : P ≠ Set.univ) : ∃ φ ψ : Unit → Set ℕ,
      Entails Set.univ φ ψ ∧ Entails Set.univ ψ φ ∧
      ¬ Entails Set.univ (extract P φ) (extract P ψ) := by
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 h0
  obtain ⟨q, hq⟩ := (Set.ne_univ_iff_exists_notMem P).1 h1
  have key : ∀ r s : ℕ, Entails Set.univ (fun _ : Unit => ({r} : Set ℕ)) (fun _ => {s}) := by
    intro r s
    obtain ⟨e, he⟩ := app_const s
    exact ⟨e, trivial, fun _ a _ => ⟨s, rfl, he a⟩⟩
  refine ⟨fun _ => {p}, fun _ => {q}, key p q, key q p, ?_⟩
  rintro ⟨e, _, h⟩
  obtain ⟨b, hb, _⟩ := h () p ⟨rfl, hp⟩
  have h3 : b = q := hb.1
  exact hq (h3 ▸ hb.2)

lemma univ_iff (P : Set ℕ) : Preserves Set.univ P ↔ P = ∅ ∨ P = Set.univ := by
  constructor
  · intro h
    by_contra hc
    rw [not_or] at hc
    obtain ⟨φ, ψ, h1, _, h3⟩ := bad P hc.1 hc.2
    exact h3 (h Unit φ ψ h1)
  · rw [pres_iff]
    rintro (rfl | rfl) e _ a ha b _
    · exact ha
    · trivial

lemma corefl (Q P : Set ℕ) (hc : ClosedUnder Q P) (X : Type) (φ ψ : X → Set ℕ)
    (hφ : ∀ x, φ x ⊆ P) : Entails Q φ ψ ↔ Entails Q φ (extract P ψ) := by
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨e, he, fun x a ha => ?_⟩
    obtain ⟨b, hb, hab⟩ := h x a ha
    exact ⟨b, ⟨hb, hc e he a (hφ x ha) b hab⟩, hab⟩
  · rintro ⟨e, he, h⟩
    refine ⟨e, he, fun x a ha => ?_⟩
    obtain ⟨b, hb, hab⟩ := h x a ha
    exact ⟨b, hb.1, hab⟩

end RealizProof

theorem OMA.solution : type_of% @OMA.S_mo_66593_c2.main :=
  ⟨RealizProof.pres_iff, RealizProof.univ_iff, RealizProof.bad, RealizProof.corefl⟩
