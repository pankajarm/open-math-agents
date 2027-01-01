import OMAStatements.S_oeis_a196079_c2
import Mathlib.Init

open OMA.S_oeis_a196079_c2

private theorem coprimeTwo (i : Nat) : Nat.Coprime i 2 ↔ i%2 = 1 := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm,Nat.gcd_rec]
  have h : i%2 = 0 ∨ i%2 = 1 := by omega
  rcases h with he | he <;> simp [he]

private theorem pairHit (m i : Nat) (hm : m%2 = 1) :
    hit (2*m) i + hit (2*m) (i+m) = hit m i := by
  have h : Nat.Coprime (i+m) m ↔ Nat.Coprime i m := by
    unfold Nat.Coprime
    rw [Nat.gcd_add_self_left]
  simp only [hit,Nat.coprime_mul_iff_right,coprimeTwo,h]
  by_cases hi : i%2 = 1
  · have he : (i+m)%2 ≠ 1 := by omega
    simp [hi,he]
  · have he : (i+m)%2 = 1 := by omega
    simp [hi,he]

private theorem combine (m n : Nat) (hm : m%2 = 1) :
    total (hit (2*m)) (n+m) + total (hit (2*m)) n =
    total (hit (2*m)) m + total (hit m) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.succ_add,total,total,total]
    have := pairHit m n hm
    omega

private theorem doublePhi (m : Nat) (hm : m%2 = 1) : phi (2*m) = phi m := by
  have hh := combine m m hm
  rw [show m+m = 2*m by omega] at hh
  unfold phi
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a196079_c2.main := by
  refine ⟨doublePhi,?_⟩
  rintro t lo hi ⟨hlo,el,hhi,eh,h⟩
  have hle := (h lo hlo el).2
  have he : hi%2 = 0 := by
    by_cases ho : hi%2 = 1
    · have hu := (h (2*hi) (by omega) ((doublePhi hi ho).trans eh)).2
      omega
    · omega
  refine ⟨he,by omega,?_⟩
  intro hc
  obtain ⟨y,hy,hne,heq⟩ := hc lo hlo
  have := h y hy (heq.trans el)
  omega
