import OMAStatements.S_arxiv_2507_14009_c2
import Mathlib.Algebra.Group.Equiv.Basic

open OMA.S_arxiv_2507_14009_c2

namespace RatScl

variable {G : Type} [Group G]

private lemma concat (v w : List (G × G)) : word (v ++ w) = word v * word w := by
  induction v with
  | nil => simp [word]
  | cons p v ih =>
    obtain ⟨x,y⟩ := p
    simp [word, ih, mul_assoc]

private lemma copyWord (w : List (G × G)) (m : Nat) :
    ∃ v : List (G × G), word v = word w ^ m ∧ v.length = m * w.length := by
  induction m with
  | zero => exact ⟨[], by simp [word], by simp⟩
  | succ m ih =>
    obtain ⟨v, hv, hl⟩ := ih
    refine ⟨v ++ w, ?_, ?_⟩
    · rw [concat, hv, pow_succ]
    · rw [List.length_append, hl, Nat.succ_mul]

private lemma transport (e : G ≃* G) (w : List (G × G)) :
    ∃ v : List (G × G), word v = e (word w) ∧ v.length = w.length := by
  induction w with
  | nil => exact ⟨[], by simp [word], rfl⟩
  | cons p w ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨v,hv,hl⟩ := ih
    refine ⟨(e x,e y) :: v, ?_, by simp [hl]⟩
    simp only [word, hv, map_mul, map_inv]

private lemma ratesMap (g : G) (e : G ≃* G) (u v : Nat) :
    below (e g) u v → below g u v := by
  intro h k w hk hw
  obtain ⟨W, he, hl⟩ := transport e w
  rw [hw, map_pow] at he
  rw [← hl]
  exact h k W hk he

private lemma power (g : G) {m : Nat} (hm : 0 < m) (u v : Nat) :
    below (g^m) u v ↔ below g u (m*v) := by
  constructor
  · intro h k w hk hw
    obtain ⟨W, he, hl⟩ := copyWord w m
    rw [hw, ← pow_mul, Nat.mul_comm, pow_mul] at he
    have hh := h k W hk he
    rwa [hl, ← Nat.mul_assoc, Nat.mul_comm v m] at hh
  · intro h k w hk hw
    rw [← pow_mul] at hw
    have hh := h (m*k) w (Nat.mul_pos hm hk) hw
    rw [Nat.mul_left_comm u m k, Nat.mul_assoc m v] at hh
    exact Nat.le_of_mul_le_mul_left hh hm

private lemma scale (g : G) {n : Nat} (hn : 0 < n) (u v : Nat) :
    below g (n*u) (n*v) ↔ below g u v := by
  constructor
  · intro h k w hk hw
    have hh := h k w hk hw
    rw [Nat.mul_assoc, Nat.mul_assoc] at hh
    exact Nat.le_of_mul_le_mul_left hh hn
  · intro h k w hk hw
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left n (h k w hk hw)

end RatScl

open RatScl

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_14009_c2.main := by
  intro G inst g h e m n a b hm hn he hs
  obtain ⟨hb, ⟨k,w,hk,hw⟩, hcut⟩ := hs
  refine ⟨Nat.mul_pos hb hn, ?_, ?_⟩
  · obtain ⟨v,hv,_⟩ := copyWord w m
    obtain ⟨W,hW,_⟩ := transport e v
    refine ⟨n*k, W, Nat.mul_pos hn hk, ?_⟩
    rw [hW, hv, hw, ← pow_mul, Nat.mul_comm k m, pow_mul g, map_pow, ← he, pow_mul]
  · intro u v hv
    have iso : below (e (g^m)) (n*u) v ↔ below (g^m) (n*u) v := by
      refine ⟨ratesMap _ e _ _, ?_⟩
      simpa using ratesMap (e (g^m)) e.symm (n*u) v
    rw [← RatScl.scale h hn, ← power h hn, he, iso, power g hm,
      hcut _ _ (Nat.mul_pos hm hv), Nat.mul_assoc n u b, Nat.mul_comm n (u*b),
      Nat.mul_assoc u b n, Nat.mul_assoc a m v]
