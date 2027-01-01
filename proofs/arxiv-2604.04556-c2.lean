import OMAStatements.S_arxiv_2604_04556_c2
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2604_04556_c2

variable {R : Type} [CommRing R] {k : ℕ} {q : R}
  {F : ℕ → ℕ → ℕ → R} {C : ℕ → ℕ → R}

private def gauge (F : ℕ → ℕ → ℕ → R) (a : ℕ) : ℕ → R
  | 0 => 0
  | b+1 => gauge F a b + F a b 1

private lemma gaugeSuc (F : ℕ → ℕ → ℕ → R) (a b : ℕ) :
    gauge F a (b+1) = gauge F a b + F a b 1 := rfl

private lemma assocEq (h : Coherent k F C) (a b c : ℕ) :
    F a b c = gauge F a (b+c) + gauge F b c - gauge F (a+b) c - gauge F a b := by
  induction c with
  | zero => simp [gauge,(h.normF a b).2.2]
  | succ c ih =>
    have hh := h.pentagon a b c 1
    rw [ih] at hh
    calc
      _ = F b c 1 + F a (b+c) 1 +
          (gauge F a (b+c) + gauge F b c - gauge F (a+b) c - gauge F a b) -
          F (a+b) c 1 := by rw [← hh]; ring
      _ = _ := by
        rw [← Nat.add_assoc b c 1, gaugeSuc F a (b+c), gaugeSuc F b c, gaugeSuc F (a+b) c]
        ring

private lemma genEq (h : Coherent k F C) (hq : C 1 1 = q) (a : ℕ) :
    C a 1 = (a:R)*q + gauge F 1 a := by
  induction a with
  | zero => simp [gauge,(h.normC 1).2]
  | succ a ih =>
    rw [h.hexLeft a 1 1, ih, hq, gaugeSuc F 1 a, Nat.cast_add, Nat.cast_one]
    ring

private lemma braidEq (h : Coherent k F C) (hq : C 1 1 = q) (a b : ℕ) :
    C a b = (a:R)*(b:R)*q + gauge F b a - gauge F a b := by
  induction b with
  | zero =>
    have hz : gauge F 0 a = 0 := by
      induction a with
      | zero => rfl
      | succ a ih => rw [gauge,ih,(h.normF a 1).1,zero_add]
    simp [hz,gauge,(h.normC a).1]
  | succ b ih =>
    have hz : gauge F b 1 = 0 := by simp [gauge,(h.normF b 1).2.1]
    rw [h.hexRight a b 1, ih, genEq h hq, assocEq h b 1 a, Nat.add_comm 1 a,
      gaugeSuc F b a, hz, gaugeSuc F a b, Nat.cast_add, Nat.cast_one]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_04556_c2.main := by
  intro R _ k q F C _ ht h hq
  have per (a b : ℕ) : gauge F (a+k) b = gauge F a b := by
    induction b with
    | zero => rfl
    | succ b ih => rw [gauge,ih,(h.periodicF a b 1).1,gaugeSuc F a b]
  refine ⟨gauge F, ?_, ?_, assocEq h, braidEq h hq⟩
  · intro a b
    refine ⟨per a b, ?_⟩
    have eq := (h.periodicC b a).1
    rw [braidEq h hq,braidEq h hq,per, Nat.cast_add] at eq
    have term : ((b:R)+k)*a*q = b*(a:R)*q := by
      calc
        _ = (b:R)*a*q + a*((k:R)*q) := by ring
        _ = _ := by rw [ht,mul_zero,add_zero]
    rw [term] at eq
    have hh := congrArg (fun x => x + gauge F b a) eq
    simp only [sub_add_cancel,add_right_inj] at hh
    exact hh
  intro a
  refine ⟨rfl, ?_⟩
  induction a with
  | zero => rfl
  | succ a ih => rw [gauge,ih,(h.normF a 1).1,zero_add]
