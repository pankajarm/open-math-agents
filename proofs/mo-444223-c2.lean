import OMAStatements.S_mo_444223_c2
import Mathlib

namespace LogCurve

open OMA.S_mo_444223_c2

variable {Q : Type} [AddCancelCommMonoid Q]

private def hG (r : Q) : Q × ℕ × ℕ →+ Q where
  toFun z := z.1 + z.2.2 • r
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel

private def hH (r : Q) : Q × ℕ × ℕ →+ Q where
  toFun z := z.1 + z.2.1 • r
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel

private def hd : Q × ℕ × ℕ →+ ℤ where
  toFun z := (z.2.1 : ℤ) - z.2.2
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

private lemma lef {M : Type} [AddCommMonoid M] (r : Q) (f : Q × ℕ × ℕ →+ M) (h : f (r, 0, 0) = f (0, 1, 1)) :
    nodeCon Q r ≤ AddCon.ker f := by
  refine AddCon.addConGen_le.2 ?_
  rintro _ _ ⟨rfl, rfl⟩; exact h

private def mG (r : Q) : Node Q r →+ Q := AddCon.lift _ (hG r) (lef r _ (by simp [hG]))
private def mH (r : Q) : Node Q r →+ Q := AddCon.lift _ (hH r) (lef r _ (by simp [hH]))
private def md (r : Q) : Node Q r →+ ℤ := AddCon.lift _ hd (lef r _ (by simp [hd]))

private lemma gen (r : Q) : IsGen r (mG r) (mH r) := fun _ _ _ => ⟨rfl, rfl⟩
private lemma slo (r : Q) : IsSlope r (md r) := fun _ _ _ => rfl

private lemma ex (r : Q) (x : Node Q r) : ∃ q a b, x = cls r q a b := by
  induction x using AddCon.induction_on with
  | H z => exact ⟨z.1, z.2.1, z.2.2, rfl⟩

private lemma shift (r q : Q) (a b k : ℕ) : cls r q (a + k) (b + k) = cls r (q + k • r) a b := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    have h : nodeCon Q r (r, 0, 0) (0, 1, 1) := AddConGen.Rel.of _ _ ⟨rfl, rfl⟩
    have h2 := (nodeCon Q r).add ((nodeCon Q r).refl (q, a + k, b + k)) h
    have h3 : cls r (q + r) (a + k) (b + k) = cls r q (a + (k + 1)) (b + (k + 1)) := by
      have := (AddCon.eq _).2 h2
      simpa [cls, add_assoc] using this
    rw [← h3, ih, succ_nsmul]; congr 1; abel

private lemma inj (r : Q) (hr : ∀ n : ℕ, n • r = 0 → n = 0) (x y : Node Q r) (h1 : mG r x = mG r y)
    (h2 : mH r x = mH r y) : x = y := by
  have key : ∀ (q q' : Q) (a b a' b' : ℕ), a' ≤ a → q + b • r = q' + b' • r → q + a • r = q' + a' • r →
      cls r q a b = cls r q' a' b' := by
    intro q q' a b a' b' hle e1 e2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e3 : q' = q + k • r := by
      rw [add_smul] at e2
      have : a' • r + (q + k • r) = a' • r + q' := by rw [← add_comm q', ← e2]; abel
      exact (add_left_cancel this).symm
    subst e3
    have e4 : b = b' + k := by
      have e5 : b • r = (b' + k) • r := by
        have : q + b • r = q + (b' + k) • r := by rw [e1, add_smul]; abel
        exact add_left_cancel this
      rcases le_total b (b' + k) with h | h
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
        rw [hj, add_smul] at e5
        have := hr j (by simpa using e5.symm)
        omega
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
        rw [hj, add_smul] at e5
        have := hr j (by simpa using e5)
        omega
    rw [e4]; exact shift r q a' b' k
  obtain ⟨q, a, b, rfl⟩ := ex r x
  obtain ⟨q', a', b', rfl⟩ := ex r y
  change q + b • r = q' + b' • r at h1
  change q + a • r = q' + a' • r at h2
  rcases le_total a' a with h | h
  · exact key _ _ _ _ _ _ h h1 h2
  · exact (key _ _ _ _ _ _ h h1.symm h2.symm).symm

private lemma slopeOf (r : Q) (x : Node Q r) : Slope r (mG r x) (mH r x) (md r x) := by
  obtain ⟨q, a, b, rfl⟩ := ex r x
  change q + a • r + (-((a : ℤ) - b)).toNat • r = q + b • r + ((a : ℤ) - b).toNat • r
  rw [add_assoc, add_assoc, ← add_smul, ← add_smul]
  congr 2; omega

private lemma ofSlope (r fs ft : Q) (n : ℤ) (h : Slope r fs ft n) :
    ∃ x : Node Q r, mG r x = fs ∧ mH r x = ft ∧ md r x = n := by
  unfold Slope at h
  rcases le_total 0 n with h0 | h0
  · have e : (-n).toNat = 0 := by omega
    rw [e, zero_smul, add_zero] at h
    refine ⟨cls r fs n.toNat 0, ?_, ?_, ?_⟩
    · change fs + 0 • r = fs; simp
    · exact h.symm
    · change (n.toNat : ℤ) - (0 : ℕ) = n; omega
  · have e : n.toNat = 0 := by omega
    rw [e, zero_smul, add_zero] at h
    refine ⟨cls r ft 0 (-n).toNat, h, ?_, ?_⟩
    · change ft + 0 • r = ft; simp
    · change ((0 : ℕ) : ℤ) - ((-n).toNat : ℤ) = n; omega

private lemma dker (r : Q) (x y : Node Q r) :
    md r x = md r y ↔ ∃ q q' : Q, x + cls r q 0 0 = y + cls r q' 0 0 := by
  constructor
  · obtain ⟨q, a, b, rfl⟩ := ex r x
    obtain ⟨q', a', b', rfl⟩ := ex r y
    intro h
    change (a : ℤ) - b = a' - b' at h
    have hadd : ∀ (p p' : Q) (c d : ℕ), cls r p c d + cls r p' 0 0 = cls r (p + p') c d := fun _ _ _ _ => rfl
    rcases le_total a' a with h1 | h1
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
      have : b = b' + k := by omega
      subst this
      refine ⟨q', q + k • r, ?_⟩
      rw [shift, hadd, hadd]; congr 1; abel
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
      have : b' = b + k := by omega
      subst this
      refine ⟨q' + k • r, q, ?_⟩
      rw [shift, hadd, hadd]; congr 1; abel
  · rintro ⟨q, q', h⟩
    have := congrArg (md r) h
    rw [map_add, map_add] at this
    have e : ∀ p : Q, md r (cls r p 0 0) = 0 := fun p => by rw [slo]; simp
    simpa [e] using this

end LogCurve

open OMA.S_mo_444223_c2 LogCurve in
theorem OMA.solution : type_of% @OMA.S_mo_444223_c2.main := by
  refine ⟨?_, ?_⟩
  · intro Q V E _ s t r hr
    refine ⟨fun e => mG (r e), fun e => mH (r e), fun e => md (r e), fun e => ⟨gen _, slo _⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨f, x⟩ hx ⟨f', y⟩ hy h
      change f = f' at h
      subst h
      congr 1
      funext e
      exact inj _ (hr e) _ _ ((hx e).1.trans (hy e).1.symm) ((hx e).2.trans (hy e).2.symm)
    · intro f
      constructor
      · rintro ⟨m, hm, rfl⟩ e
        refine ⟨md (r e) (m.2 e), ?_⟩
        rw [← (hm e).1, ← (hm e).2]; exact slopeOf _ _
      · intro h
        choose n hn using h
        choose x h1 h2 _ using fun e => ofSlope _ _ _ _ (hn e)
        exact ⟨(f, x), fun e => ⟨h1 e, h2 e⟩, rfl⟩
    · intro e
      refine ⟨fun n => ⟨cls (r e) 0 n.toNat (-n).toNat, ?_⟩, dker _⟩
      rw [slo]; omega
    · intro c
      constructor
      · rintro ⟨m, hm, h⟩
        refine ⟨m.1, fun e => ?_⟩
        rw [← (hm e).1, ← (hm e).2, ← h e]; exact slopeOf _ _
      · rintro ⟨f, h⟩
        choose x h1 h2 h3 using fun e => ofSlope _ _ _ _ (h e)
        exact ⟨(f, x), fun e => ⟨h1 e, h2 e⟩, h3⟩
    · intro m hm e he
      have h := slopeOf _ (m.2 e)
      rw [(hm e).1, (hm e).2, he] at h
      have h' := add_left_cancel h
      change md (r e) (m.2 e) = 0
      generalize md (r e) (m.2 e) = n at h'
      rcases le_total 0 n with h0 | h0
      · have e1 : (-n).toNat = 0 := by omega
        rw [e1, zero_smul] at h'
        have := hr e _ h'.symm; omega
      · have e1 : n.toNat = 0 := by omega
        rw [e1, zero_smul] at h'
        have := hr e _ h'; omega
  · intro P B _ _ i hi hc b
    constructor
    · rintro ⟨g, hg⟩ c h1 h2
      have := h2 g b
      rw [hg, h1] at this; omega
    · intro hb
      classical
      have hx : ∀ x, ¬ ((∃ g : P, x = g • b) ∧ ∃ g : P, x = g • i b) := by
        rintro _ ⟨⟨g, rfl⟩, ⟨g', h⟩⟩
        exact hb ⟨g'⁻¹ * g, by rw [mul_smul, h, inv_smul_smul]⟩
      have hi1 : ∀ x, (∃ g : P, i x = g • b) ↔ ∃ g : P, x = g • i b := fun x =>
        exists_congr fun g => ⟨fun h => by rw [← hc, ← h, (hi x).1], fun h => by rw [h, hc, (hi b).1]⟩
      have hi2 : ∀ x, (∃ g : P, i x = g • i b) ↔ ∃ g : P, x = g • b := fun x =>
        exists_congr fun g => ⟨fun h => by rw [← (hi x).1, h, hc, (hi b).1], fun h => by rw [h, hc]⟩
      have hg : ∀ (g : P) (x y : B), (∃ k : P, g • x = k • y) ↔ ∃ k : P, x = k • y := by
        intro g x y
        constructor
        · rintro ⟨k, h⟩; exact ⟨g⁻¹ * k, by rw [mul_smul, ← h, inv_smul_smul]⟩
        · rintro ⟨k, rfl⟩; exact ⟨g * k, by rw [mul_smul]⟩
      refine ⟨fun x => (if ∃ g : P, x = g • b then 1 else 0) - (if ∃ g : P, x = g • i b then 1 else 0), ?_, ?_, ?_, ?_⟩
      · intro x; simp only [hi1, hi2]; ring
      · intro g x; simp only [hg]
      · have h1 : ∃ g : P, b = g • b := ⟨1, (one_smul _ _).symm⟩
        have h2 : ¬ ∃ g : P, b = g • i b := fun h => hx b ⟨h1, h⟩
        simp only [h1, h2, if_true, if_false, sub_zero]
      · intro x h
        have h1 : ¬ ∃ g : P, x = g • b := fun ⟨g, e⟩ => (h g).1 e
        have h2 : ¬ ∃ g : P, x = g • i b := fun ⟨g, e⟩ => (h g).2 e
        simp only [h1, h2, if_false, sub_zero]
