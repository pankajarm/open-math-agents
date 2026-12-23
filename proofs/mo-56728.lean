import OMAStatements.S_mo_56728
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_56728.Pf
open OMA.S_mo_56728

/-- Semantic tail predicate. -/
def TailP {V : Type} (R : V → V → Prop) : ℕ → V → Prop
  | 0, a => ¬ R a a ∧ ¬ ∃ b, R a b
  | n + 1, a => ∃ b, ¬ R b b ∧ R a b ∧ TailP R n b

theorem third_ne : ∀ u v : Fin 3, spareVar u v ≠ u ∧ spareVar u v ≠ v := by decide

theorem other_ne : ∀ u : Fin 3, nextVar u ≠ u := by decide

theorem tail_eval {V : Type} (R : V → V → Prop) : ∀ (n : ℕ) (u v : Fin 3) (ρ : Fin 3 → V),
    u ≠ v → (PureFml.holds R ρ (chainTo n u v) ↔ TailP R n (ρ u))
  | 0, u, v, ρ, huv => by
    simp only [chainTo, PureFml.holds, TailP, Function.update_self,
      Function.update_of_ne huv]
  | n + 1, u, v, ρ, huv => by
    simp only [chainTo, PureFml.holds, TailP]
    refine exists_congr (fun a => ?_)
    rw [tail_eval R n v u _ (Ne.symm huv)]
    simp only [Function.update_self, Function.update_of_ne huv]

theorem edge_eval {V : Type} (R : V → V → Prop) (u v : Fin 3) (ρ : Fin 3 → V) :
    PureFml.holds R ρ (viaWitness u v) ↔ ∃ w, ¬ R w w ∧ R (ρ u) w ∧ R w (ρ v) := by
  obtain ⟨h1, h2⟩ := third_ne u v
  simp only [viaWitness, PureFml.holds, Function.update_self, Function.update_of_ne h1.symm,
    Function.update_of_ne h2.symm]

/-! Reverse direction: looped-vertex subtype. -/

theorem rev_agree {V : Type} (R : V → V → Prop) :
    ∀ (φ : MixFml) (ρ : Fin 3 → {x // R x x}),
      PureFml.holds R (fun i => (ρ i).1) (relativize φ) ↔
        MixFml.holds (fun a b : {x // R x x} => ∃ w, ¬ R w w ∧ R a.1 w ∧ R w b.1)
          (fun k a => TailP R (k + 2) a.1) ρ φ
  | .atomE u v, ρ => by
    simp only [relativize, MixFml.holds]; exact edge_eval R u v _
  | .atomP k u, ρ => by
    simp only [relativize, MixFml.holds]
    exact tail_eval R (k + 2) u (nextVar u) _ (other_ne u).symm
  | .neg φ, ρ => by
    simp only [relativize, PureFml.holds, MixFml.holds, rev_agree R φ ρ]
  | .conj φ ψ, ρ => by
    simp only [relativize, PureFml.holds, MixFml.holds, rev_agree R φ ρ, rev_agree R ψ ρ]
  | .exi v φ, ρ => by
    have hupd : ∀ a : {x // R x x},
        Function.update (fun i => (ρ i).1) v a.1 = (fun i => (Function.update ρ v a i).1) := by
      intro a; funext i
      by_cases hi : i = v
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    simp only [relativize, PureFml.holds, MixFml.holds, Function.update_self]
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨⟨x, hx⟩, (rev_agree R φ _).mp ?_⟩
      rw [← hupd ⟨x, hx⟩]; exact h
    · rintro ⟨a, h⟩
      refine ⟨a.1, a.2, ?_⟩
      rw [hupd a]; exact (rev_agree R φ _).mpr h

theorem loops_of_sat {V : Type} (R : V → V → Prop) (ρ : Fin 3 → V) (φ : MixFml)
    (h : PureFml.holds R ρ (toPure φ)) : (∀ i, R (ρ i) (ρ i)) ∧ PureFml.holds R ρ (relativize φ) := by
  simp only [toPure, PureFml.holds] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨fun i => ?_, h3⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! Forward direction: explicit model. -/

/-- Vertices of the encoding model. -/
abbrev Vx (A : Type) (B : ℕ) : Type := A ⊕ (A × A) ⊕ (A × Fin B × Fin (B + 2))

/-- Edge relation of the encoding model. -/
def Rm {A : Type} {B : ℕ} (E : A → A → Prop) (P : ℕ → A → Prop) : Vx A B → Vx A B → Prop
  | .inl a, .inl b => a = b
  | .inl a, .inr (.inl (a', _)) => a = a'
  | .inr (.inl (a, b)), .inl b' => b = b' ∧ E a b
  | .inl a, .inr (.inr (a', k, j)) => a = a' ∧ j.val = 0 ∧ P k.val a
  | .inr (.inr (a, k, j)), .inr (.inr (a', k', j')) =>
      a = a' ∧ k = k' ∧ j'.val = j.val + 1 ∧ j.val + 1 < k.val + 2
  | _, _ => False

section fwd
variable {A : Type} {B : ℕ} (E : A → A → Prop) (P : ℕ → A → Prop)

theorem Rm_loop (x : Vx A B) : Rm E P x x ↔ ∃ a, x = .inl a := by
  rcases x with a | ⟨a, b⟩ | ⟨a, k, j⟩
  · simp [Rm]
  · simp [Rm]
  · simp [Rm]

theorem tail_out (a : A) (k : Fin B) (j : Fin (B + 2)) (y : Vx A B) :
    Rm (B := B) E P (.inr (.inr (a, k, j))) y ↔
      ∃ h : j.val + 1 < k.val + 2, y = .inr (.inr (a, k, ⟨j.val + 1, by omega⟩)) := by
  rcases y with b | ⟨b, c⟩ | ⟨b, k', j'⟩
  · simp [Rm]
  · simp [Rm]
  · simp only [Rm, Sum.inr.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, hj, hlt⟩
      exact ⟨hlt, rfl, rfl, Fin.ext hj⟩
    · rintro ⟨hlt, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, hlt⟩

theorem tail_chain (a : A) (k : Fin B) : ∀ (m : ℕ) (j : Fin (B + 2)), j.val ≤ k.val + 1 →
    (TailP (Rm E P) m (.inr (.inr (a, k, j))) ↔ j.val + m = k.val + 1)
  | 0, j, hj => by
    simp only [TailP, Rm_loop, tail_out]
    constructor
    · rintro ⟨_, h⟩
      by_contra hne
      exact h ⟨_, by omega, rfl⟩
    · intro h
      refine ⟨?_, ?_⟩
      · rintro ⟨a', ha'⟩; cases ha'
      · rintro ⟨y, hlt, _⟩; omega
  | m + 1, j, hj => by
    simp only [TailP]
    constructor
    · rintro ⟨y, _, hy, ht⟩
      obtain ⟨hlt, rfl⟩ := (tail_out E P a k j y).mp hy
      have := (tail_chain a k m _ (by simp; omega)).mp ht
      simp at this; omega
    · intro h
      have hlt : j.val + 1 < k.val + 2 := by omega
      refine ⟨_, ?_, (tail_out E P a k j _).mpr ⟨hlt, rfl⟩,
        (tail_chain a k m _ (by simp; omega)).mpr (by simp; omega)⟩
      rw [Rm_loop]; rintro ⟨a', ha'⟩; cases ha'

theorem witness_no_tail (a b : A) (m : ℕ) :
    ¬ TailP (Rm (B := B) E P) (m + 1) (.inr (.inl (a, b))) := by
  rintro ⟨y, hy, he, _⟩
  rcases y with c | ⟨c, d⟩ | ⟨c, k', j'⟩
  · exact hy (by simp [Rm])
  · simp [Rm] at he
  · simp [Rm] at he

theorem tail_start (a : A) (k : ℕ) (hk : k < B) :
    TailP (Rm (B := B) E P) (k + 2) (.inl a) ↔ P k a := by
  show (∃ b, ¬ Rm E P b b ∧ Rm E P (.inl a) b ∧ TailP (Rm E P) (k + 1) b) ↔ P k a
  constructor
  · rintro ⟨y, hy, he, ht⟩
    rcases y with c | ⟨c, d⟩ | ⟨c, k', j'⟩
    · exact absurd (by simp [Rm]) hy
    · exact absurd ht (witness_no_tail E P c d k)
    · simp only [Rm] at he
      obtain ⟨rfl, hj0, hP⟩ := he
      have := (tail_chain E P a k' (k + 1) j' (by omega)).mp ht
      rw [hj0] at this
      have hkk : k'.val = k := by omega
      rw [← hkk]; exact hP
  · intro hP
    refine ⟨.inr (.inr (a, ⟨k, hk⟩, ⟨0, by omega⟩)), ?_, ?_, ?_⟩
    · rw [Rm_loop]; rintro ⟨a', ha'⟩; cases ha'
    · simp [Rm, hP]
    · exact (tail_chain E P a ⟨k, hk⟩ (k + 1) ⟨0, by omega⟩ (by simp)).mpr (by simp)

end fwd

/-- Largest unary-predicate index occurring in a formula. -/
def maxIdx : MixFml → ℕ
  | .atomE _ _ => 0
  | .atomP k _ => k
  | .neg φ => maxIdx φ
  | .conj φ ψ => max (maxIdx φ) (maxIdx ψ)
  | .exi _ φ => maxIdx φ

theorem fwd_agree {A : Type} {B : ℕ} (E : A → A → Prop) (P : ℕ → A → Prop) :
    ∀ (φ : MixFml), maxIdx φ < B → ∀ ρ : Fin 3 → A,
      (PureFml.holds (Rm (B := B) E P) (fun i => .inl (ρ i)) (relativize φ) ↔ MixFml.holds E P ρ φ)
  | .atomE u v, _, ρ => by
    simp only [relativize, MixFml.holds]
    rw [edge_eval]
    constructor
    · rintro ⟨w, hw, h1, h2⟩
      rcases w with c | ⟨c, d⟩ | ⟨c, k', j'⟩
      · exact absurd (by simp [Rm]) hw
      · simp only [Rm] at h1 h2
        obtain ⟨rfl, he⟩ := h2
        rw [h1]; exact he
      · simp [Rm] at h2
    · intro he
      refine ⟨.inr (.inl (ρ u, ρ v)), by simp [Rm], by simp [Rm], by simp [Rm, he]⟩
  | .atomP k u, hB, ρ => by
    simp only [relativize, MixFml.holds]
    rw [tail_eval _ (k + 2) u (nextVar u) _ (other_ne u).symm]
    exact tail_start E P (ρ u) k (by simp [maxIdx] at hB; omega)
  | .neg φ, hB, ρ => by
    simp only [relativize, PureFml.holds, MixFml.holds, fwd_agree E P φ hB ρ]
  | .conj φ ψ, hB, ρ => by
    simp only [maxIdx] at hB
    have h1 : maxIdx φ < B := lt_of_le_of_lt (le_max_left _ _) hB
    have h2 : maxIdx ψ < B := lt_of_le_of_lt (le_max_right _ _) hB
    simp only [relativize, PureFml.holds, MixFml.holds, fwd_agree E P φ h1 ρ, fwd_agree E P ψ h2 ρ]
  | .exi v φ, hB, ρ => by
    have hupd : ∀ a : A, Function.update (fun i => (Sum.inl (ρ i) : Vx A B)) v (.inl a) =
        (fun i => .inl (Function.update ρ v a i)) := by
      intro a; funext i
      by_cases hi : i = v
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    simp only [relativize, PureFml.holds, MixFml.holds, Function.update_self]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨a, rfl⟩ := (Rm_loop E P x).mp hx
      refine ⟨a, (fwd_agree E P φ hB _).mp ?_⟩
      rw [← hupd a]; exact h
    · rintro ⟨a, h⟩
      refine ⟨.inl a, by simp [Rm], ?_⟩
      rw [hupd a]; exact (fwd_agree E P φ hB _).mpr h

theorem fwd_sat {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) (ρ : Fin 3 → A)
    (φ : MixFml) (h : MixFml.holds E P ρ φ) :
    PureFml.holds (Rm (B := maxIdx φ + 1) E P) (fun i => .inl (ρ i)) (toPure φ) := by
  simp only [toPure, PureFml.holds]
  exact ⟨by simp [Rm], by simp [Rm], by simp [Rm], (fwd_agree E P φ (by omega) ρ).mpr h⟩

theorem rev_sat {V : Type} (R : V → V → Prop) (ρ : Fin 3 → V) (φ : MixFml)
    (h : PureFml.holds R ρ (toPure φ)) :
    ∃ hl : ∀ i, R (ρ i) (ρ i),
      MixFml.holds (fun a b : {x // R x x} => ∃ w, ¬ R w w ∧ R a.1 w ∧ R w b.1)
        (fun k a => TailP R (k + 2) a.1) (fun i => ⟨ρ i, hl i⟩) φ := by
  obtain ⟨hl, h'⟩ := loops_of_sat R ρ φ h
  exact ⟨hl, (rev_agree R φ (fun i => ⟨ρ i, hl i⟩)).mp h'⟩

theorem sat_iff (φ : MixFml) : MixFml.Satisfiable φ ↔ PureFml.Satisfiable (toPure φ) := by
  constructor
  · rintro ⟨A, _, E, P, ρ, h⟩
    exact ⟨Vx A (maxIdx φ + 1), ⟨.inl (ρ 0)⟩, Rm E P, _, fwd_sat E P ρ φ h⟩
  · rintro ⟨V, _, R, ρ, h⟩
    obtain ⟨hl, h'⟩ := rev_sat R ρ φ h
    exact ⟨{x // R x x}, ⟨⟨ρ 0, hl 0⟩⟩, _, _, _, h'⟩

theorem finsat_iff (φ : MixFml) : MixFml.FinSatisfiable φ ↔ PureFml.FinSatisfiable (toPure φ) := by
  constructor
  · rintro ⟨A, _, _, E, P, ρ, h⟩
    exact ⟨Vx A (maxIdx φ + 1), inferInstance, ⟨.inl (ρ 0)⟩, Rm E P, _, fwd_sat E P ρ φ h⟩
  · rintro ⟨V, _, _, R, ρ, h⟩
    obtain ⟨hl, h'⟩ := rev_sat R ρ φ h
    exact ⟨{x // R x x}, Fintype.ofFinite _, ⟨⟨ρ 0, hl 0⟩⟩, _, _, _, h'⟩

theorem validBin_not (ψ : PureFml) : PureFml.Valid (.neg ψ) ↔ ¬ PureFml.Satisfiable ψ := by
  constructor
  · rintro h ⟨A, _, R, ρ, hs⟩
    exact h A R ρ hs
  · intro h A _ R ρ hs
    exact h ⟨A, inferInstance, R, ρ, hs⟩

theorem validBinUn_iff (φ : MixFml) : MixFml.Valid φ ↔ ¬ MixFml.Satisfiable (.neg φ) := by
  constructor
  · rintro h ⟨A, _, E, P, ρ, hs⟩
    exact hs (h A E P ρ)
  · intro h A _ E P ρ
    by_contra hs
    exact h ⟨A, inferInstance, E, P, ρ, hs⟩

theorem valid_iff (φ : MixFml) : MixFml.Valid φ ↔ PureFml.Valid (toPureValid φ) := by
  rw [validBinUn_iff, sat_iff]
  exact (validBin_not _).symm

theorem embed_eval {A : Type} (E : A → A → Prop) (P : ℕ → A → Prop) :
    ∀ (ψ : PureFml) (ρ : Fin 3 → A), MixFml.holds E P ρ (liftPure ψ) ↔ PureFml.holds E ρ ψ
  | .atomR u v, ρ => by simp only [liftPure, MixFml.holds, PureFml.holds]
  | .neg φ, ρ => by simp only [liftPure, MixFml.holds, PureFml.holds, embed_eval E P φ ρ]
  | .conj φ ψ, ρ => by
    simp only [liftPure, MixFml.holds, PureFml.holds, embed_eval E P φ ρ, embed_eval E P ψ ρ]
  | .exi v φ, ρ => by
    simp only [liftPure, MixFml.holds, PureFml.holds]
    exact exists_congr (fun a => embed_eval E P φ _)

theorem embed_part (ψ : PureFml) :
    (PureFml.Satisfiable ψ ↔ MixFml.Satisfiable (liftPure ψ)) ∧
      (PureFml.FinSatisfiable ψ ↔ MixFml.FinSatisfiable (liftPure ψ)) ∧
      (PureFml.Valid ψ ↔ MixFml.Valid (liftPure ψ)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨A, hn, R, ρ, h⟩
    exact ⟨A, hn, R, fun _ _ => True, ρ, (embed_eval R _ ψ ρ).mpr h⟩
  · rintro ⟨A, hn, E, P, ρ, h⟩
    exact ⟨A, hn, E, ρ, (embed_eval E P ψ ρ).mp h⟩
  · rintro ⟨A, hf, hn, R, ρ, h⟩
    exact ⟨A, hf, hn, R, fun _ _ => True, ρ, (embed_eval R _ ψ ρ).mpr h⟩
  · rintro ⟨A, hf, hn, E, P, ρ, h⟩
    exact ⟨A, hf, hn, E, ρ, (embed_eval E P ψ ρ).mp h⟩
  · intro h A _ E P ρ
    exact (embed_eval E P ψ ρ).mpr (h A E ρ)
  · intro h A _ R ρ
    exact (embed_eval R (fun _ _ => True) ψ ρ).mp (h A R _ ρ)

theorem final : type_of% @OMA.S_mo_56728.main :=
  ⟨sat_iff, finsat_iff, valid_iff, embed_part⟩

end OMA.S_mo_56728.Pf

theorem OMA.solution : type_of% @OMA.S_mo_56728.main := OMA.S_mo_56728.Pf.final
