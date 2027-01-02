import OMAStatements.S_arxiv_2504_09901_c2
import Mathlib.Init

open OMA.S_arxiv_2504_09901_c2

namespace FanDistance

private def bound (k : Nat) (u : Slope) : Prop :=
  u.1 ≠ 0 → u.2.natAbs ≤ k * u.1.natAbs

private lemma transfer {k : Nat} {u v : Slope} (hu : bound k u) (h : same v u) :
    bound k v := by
  rcases h with h | h
  · rwa [h]
  · rw [h]
    simpa [bound] using hu

private lemma grow {k : Nat} {u v : Slope} (hu : bound k u)
    (hne : u.1 ≠ 0) (hadj : adjacent u v) : bound (k+1) v := by
  intro hnv
  have ha : 0 < u.1.natAbs := by omega
  have hb : 0 < v.1.natAbs := by omega
  have hd := Int.natAbs_add_le (u.1*v.2-u.2*v.1) (u.2*v.1)
  unfold adjacent at hadj
  rw [Int.sub_add_cancel, hadj, Int.natAbs_mul, Int.natAbs_mul] at hd
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ ≤ 1 + u.2.natAbs * v.1.natAbs := hd
    _ ≤ u.1.natAbs * v.1.natAbs + (k * u.1.natAbs) * v.1.natAbs :=
      Nat.add_le_add (Nat.mul_pos ha hb) (Nat.mul_le_mul_right _ (hu hne))
    _ = _ := by
      rw [Nat.add_mul k 1, Nat.one_mul, Nat.mul_add, Nat.mul_comm k,
        Nat.mul_assoc, Nat.add_comm]

private lemma reachBound {n : Nat} {s : Triangle} (h : layered n s) :
    ∀ x, s x → bound (n+1) x := by
  induction h with
  | base =>
    intro x hx
    rcases hx with h | h | h
    · exact transfer (by simp [bound]) h
    · exact transfer (by simp [bound]) h
    · exact transfer (by simp [bound]) h
  | @add n s t hs hf ih =>
    obtain ⟨a,b,c,d,rfl,rfl,hab,_,_,had,hbd,_⟩ := hf
    have ha := ih a (Or.inl (Or.inl rfl))
    have hb := ih b (Or.inr (Or.inl (Or.inl rfl)))
    intro x hx
    rcases hx with h | h | h
    · apply transfer _ h
      intro hne
      exact Nat.le_trans (ha hne) (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · apply transfer _ h
      intro hne
      exact Nat.le_trans (hb hne) (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · apply transfer _ h
      by_cases hn : a.1 = 0
      · have hn' : b.1 ≠ 0 := by
          intro he
          simp [adjacent, hn, he] at hab
        exact grow hb hn' hbd
      · exact grow ha hn had

private def fan (n : Nat) : Triangle := tri (-1,n) (0,1) (-1,(n : Int)+1)

private lemma fanFlip (n : Nat) : flip (fan n) (fan (n+1)) := by
  refine ⟨(0,1), (-1,(n : Int)+1), (-1,n), (-1,(n : Int)+2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext x
    simp [fan, tri, or_left_comm, or_comm]
  · funext x
    have he : (n : Int) + 1 + 1 = (n : Int) + 2 := by omega
    simp only [fan, tri, he, Int.natCast_add, Int.natCast_one]
    simp [or_left_comm]
  · simp [adjacent]
  · simp [adjacent]
  · simp [adjacent]; omega
  · simp [adjacent]
  · simp [adjacent]; omega
  · simp [same]; omega

private lemma fanLayers (n : Nat) : layered n (fan n) := by
  induction n with
  | zero => exact layered.base
  | succ n ih => exact layered.add ih (fanFlip n)

private lemma existsFilling (p : Nat) (hp : 2 ≤ p) : filling p (p-2) := by
  let n := p - 2
  have he : (p : Int) = (n : Int) + 2 := by omega
  refine ⟨fan n, fan (n+1), fanLayers n, fanFlip n, ?_, ?_⟩
  · right; right; left
    simp only [Prod.mk.injEq]
    exact ⟨trivial, by omega⟩
  · simp [fan, tri, same]
    omega

private lemma lower {p n : Nat} (h : filling p n) : p ≤ n + 2 := by
  obtain ⟨s,t,hf,ht,hm,_⟩ := h
  have hbound := reachBound (layered.add hf ht) (-1,(p : Int)) hm
  simpa [bound] using hbound

end FanDistance

open FanDistance

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09901_c2.main := by
  intro p q hp hq
  constructor
  · exact ⟨p-2, q-2, existsFilling p hp, existsFilling q hq, by omega⟩
  · rintro k ⟨m,n,hm,hn,rfl⟩
    have := lower hm
    have := lower hn
    omega
